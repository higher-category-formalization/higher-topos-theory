module

public import HigherToposTheory.Chapter7.RelativeDiagramCoreProduct
public import HigherToposTheory.Chapter7.CompactCommaPresheafDiagonalDegrees
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter7.RelativeDiagramCoreProduct
import all HigherToposTheory.Chapter7.CompactCommaPresheafDiagonalDegrees
import all HigherToposTheory.Chapter7.CompactArrowCommaDegrees

/-! # The relative diagram product comparison is an equivalence

The map over the site restricts to the constant-diagram product map on each strict site
fiber. Both projections characterize that comparison. The right-fibration pointwise
criterion then gives a homotopy inverse over the whole site in each simplex degree.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v u

namespace HigherToposTheory

noncomputable section

variable {T P Q S : SSet.{v}} {f : T ⟶ P} {g : T ⟶ Q} {p : P ⟶ S} {q : Q ⟶ S}

private def fiberProductIso (h : IsPullback f g p q) (t : (Δ[0] : SSet.{v}) ⟶ S) :
    pullback (g ≫ q) t ≅ pullback p t ⊗ pullback q t := by
  let : Mono t := stdSimplex.isTerminalObj₀.mono_from t
  let X := pullback (g ≫ q) t
  let P' := pullback p t
  let Q' := pullback q t
  let f' : X ⟶ P' := pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _)
    (by rw [Category.assoc, h.w]; exact pullback.condition)
  let g' : X ⟶ Q' := pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _)
    (by rw [Category.assoc]; exact pullback.condition)
  have hc : (fst P' Q' ≫ pullback.fst p t) ≫ p = (snd P' Q' ≫ pullback.fst q t) ≫ q := by
    simp only [Category.assoc, pullback.condition]
    simpa only [Category.assoc] using congrArg (· ≫ t)
      (stdSimplex.isTerminalObj₀.hom_ext (fst P' Q' ≫ pullback.snd p t)
        (snd P' Q' ≫ pullback.snd q t))
  let l : P' ⊗ Q' ⟶ T := h.lift (fst P' Q' ≫ pullback.fst p t) (snd P' Q' ≫ pullback.fst q t) hc
  let u : P' ⊗ Q' ⟶ X := pullback.lift l (snd P' Q' ≫ pullback.snd q t) (by
    rw [h.lift_snd_assoc, Category.assoc, pullback.condition, Category.assoc])
  refine ⟨lift f' g', u, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply h.hom_ext
      · simp only [Category.assoc, u, pullback.lift_fst_assoc, l, h.lift_fst, Category.id_comp]
        rw [lift_fst_assoc]
        exact pullback.lift_fst _ _ _
      · simp only [Category.assoc, u, pullback.lift_fst_assoc, l, h.lift_snd, Category.id_comp]
        rw [lift_snd_assoc]
        exact pullback.lift_fst _ _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← cancel_mono (pullback.fst p t)]
      simp only [Category.assoc, f', pullback.lift_fst, u, pullback.lift_fst_assoc, l, h.lift_fst,
        Category.id_comp]
      rfl
    · rw [Category.assoc, lift_snd, ← cancel_mono (pullback.fst q t)]
      simp only [Category.assoc, g', pullback.lift_fst, u, pullback.lift_fst_assoc, l, h.lift_snd,
        Category.id_comp]
      rfl

@[reassoc]
private theorem fiberProductIso_hom_fst_fst (h : IsPullback f g p q)
    (t : (Δ[0] : SSet.{v}) ⟶ S) :
    (fiberProductIso h t).hom ≫ fst _ _ ≫ pullback.fst p t = pullback.fst (g ≫ q) t ≫ f := by
  simp only [fiberProductIso, lift_fst_assoc, pullback.lift_fst]

@[reassoc]
private theorem fiberProductIso_hom_snd_fst (h : IsPullback f g p q)
    (t : (Δ[0] : SSet.{v}) ⟶ S) :
    (fiberProductIso h t).hom ≫ snd _ _ ≫ pullback.fst q t = pullback.fst (g ≫ q) t ≫ g := by
  simp only [fiberProductIso, lift_snd_assoc, pullback.lift_fst]

@[reassoc]
private theorem fiberProductIso_inv_fst (h : IsPullback f g p q)
    (t : (Δ[0] : SSet.{v}) ⟶ S) :
    (fiberProductIso h t).inv ≫ pullback.fst (g ≫ q) t ≫ f = fst _ _ ≫ pullback.fst p t := by
  rw [← fiberProductIso_hom_fst_fst h t, Iso.inv_hom_id_assoc]

@[reassoc]
private theorem fiberProductIso_inv_snd (h : IsPullback f g p q)
    (t : (Δ[0] : SSet.{v}) ⟶ S) :
    (fiberProductIso h t).inv ≫ pullback.fst (g ≫ q) t ≫ g = snd _ _ ≫ pullback.fst q t := by
  rw [← fiberProductIso_hom_snd_fst h t, Iso.inv_hom_id_assoc]

private def strictCoreProductFiberSourceIso [S.Quasicategory] (p : P ⟶ S)
    (hq : IsCartesianFibration q) (D : SSet.{v}) (t : (Δ[0] : SSet.{v}) ⟶ S) :
    pullback (pullback.fst p (relativeDiagramCoreBase q D) ≫ p) t ≅
      pullback p t ⊗ (equivalenceCore ((ihom D).obj (pullback q t)) : SSet.{v}) :=
  fiberProductIso (IsPullback.of_hasPullback p (relativeDiagramCoreBase q D)).flip t ≪≫
    (β_ _ _) ≪≫ (Iso.refl _ ⊗ᵢ relativeDiagramCoreFiberIso hq D t)

@[reassoc]
private theorem strictCoreProductFiberSourceIso_fst [S.Quasicategory] (p : P ⟶ S)
    (hq : IsCartesianFibration q) (D : SSet.{v}) (t : (Δ[0] : SSet.{v}) ⟶ S) :
    (strictCoreProductFiberSourceIso p hq D t).hom ≫ fst _ _ ≫ pullback.fst p t =
      pullback.fst _ t ≫ pullback.fst p (relativeDiagramCoreBase q D) := by
  simp only [strictCoreProductFiberSourceIso, Iso.trans_hom, Category.assoc, tensorIso_hom, Iso.refl_hom,
    tensorHom_fst_assoc, Category.id_comp, braiding_hom_fst_assoc, fiberProductIso_hom_snd_fst]

@[reassoc]
private theorem strictCoreProductFiberSourceIso_snd [S.Quasicategory] (p : P ⟶ S)
    (hq : IsCartesianFibration q) (D : SSet.{v}) (t : (Δ[0] : SSet.{v}) ⟶ S) :
    (strictCoreProductFiberSourceIso p hq D t).hom ≫ snd _ _ ≫
      (equivalenceCore ((ihom D).obj (pullback q t))).ι ≫ (ihom D).map (pullback.fst q t) =
        pullback.fst _ t ≫ productCoreRightDiagram p q D := by
  simp only [strictCoreProductFiberSourceIso, Iso.trans_hom, Category.assoc, tensorIso_hom, Iso.refl_hom,
    tensorHom_snd_assoc, relativeDiagramCoreFiberIso_hom_fst, braiding_hom_snd_assoc,
    fiberProductIso_hom_fst_fst_assoc, productCoreRightDiagram]

private theorem uncurry_constantProductDegreeMap_fst {W U : SSet.{v}}
    (D B A : SSet.{v}) [B.KanComplex] [A.Quasicategory]
    (r : W ⟶ B ⊗ (equivalenceCore ((ihom D).obj A) : SSet.{v})) (l : B ⟶ U) :
    uncurry (r ≫ constantProductDegreeMap D B A ≫ (equivalenceCore ((ihom D).obj (B ⊗ A))).ι ≫
      (ihom D).map (fst B A ≫ l)) = snd D W ≫ r ≫ fst _ _ ≫ l := by
  calc
    _ = uncurry ((r ≫ fst _ _) ≫ constantDegreeDiagram D B) ≫ l := by
      rw [← uncurry_natural_right]
      congr 1
      simp only [Functor.map_comp, Category.assoc, constantProductDegreeMap_ι_fst_assoc]
    _ = _ := by
      rw [uncurry_natural_left, constantDegreeDiagram, uncurry_curry, Category.assoc, whiskerLeft_snd_assoc, Category.assoc]

private theorem strictCoreProductFiberMap_eq [S.Quasicategory] (h : IsPullback f g p q)
    (hp : rightFibrations p) (hq : IsCartesianFibration q)
    (D : SSet.{v}) (t : (Δ[0] : SSet.{v}) ⟶ S) :
    let ht := relativeDiagramCoreProductProjection_cartesian h hp hq
    let P' := pullback p t
    let Q' := pullback q t
    let _ : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
    let _ : P'.KanComplex := kanComplex_pullback_of_rightFibrations p hp t
    let _ : InnerFibration q := hq.innerFibration
    let _ : Q'.Quasicategory := quasicategory_of_innerFibration (pullback.snd q t)
    baseChangeMap (relativeDiagramCoreProductMap_base h hp hq D) t ≫
        (relativeDiagramCoreFiberIso ht D t).hom =
      (strictCoreProductFiberSourceIso p hq D t).hom ≫ constantProductDegreeMap D P' Q' ≫
        equivalenceCoreMap ((ihom D).map (fiberProductIso h t).inv) := by
  intro ht P' Q' _ _ _ _
  let W := pullback (pullback.fst p (relativeDiagramCoreBase q D) ≫ p) t
  let T' := pullback (g ≫ q) t
  let r : W ⟶ P' ⊗ (equivalenceCore ((ihom D).obj Q') : SSet.{v}) :=
    (strictCoreProductFiberSourceIso p hq D t).hom
  let z := constantProductDegreeMap D P' Q'
  let e : T' ≅ P' ⊗ Q' := fiberProductIso h t
  let v : T' ⟶ T := pullback.fst (g ≫ q) t
  let m := baseChangeMap (relativeDiagramCoreProductMap_base h hp hq D) t
  let j := (relativeDiagramCoreFiberIso ht D t).hom
  let u := pullback.fst (pullback.fst p (relativeDiagramCoreBase q D) ≫ p) t
  let : Mono t := stdSimplex.isTerminalObj₀.mono_from t
  let : Mono v := inferInstanceAs (Mono (pullback.fst (g ≫ q) t))
  have hL : uncurry (m ≫ j ≫ (equivalenceCore ((ihom D).obj T')).ι ≫ (ihom D).map v) =
      (D ◁ u) ≫ productCoreTotalEval h D := by
    dsimp only [m, j, v, u]
    rw [relativeDiagramCoreFiberIso_hom_fst, baseChangeMap_fst_assoc, relativeDiagramCoreProductMap_ι_assoc,
      uncurry_natural_left]
    have hFst : productCoreToCotensor h D ≫ relativeDiagramForgetBase (g ≫ q) D =
        curry (productCoreTotalEval h D) := pullback.lift_fst _ _ _
    rw [hFst, uncurry_curry]
  have hR {V : SSet.{v}} (k : T ⟶ V) :
      uncurry (r ≫ z ≫ (equivalenceCore ((ihom D).obj (P' ⊗ Q'))).ι ≫
        (ihom D).map e.inv ≫ (ihom D).map v) ≫ k =
      uncurry (r ≫ z ≫ (equivalenceCore ((ihom D).obj (P' ⊗ Q'))).ι ≫
        (ihom D).map (e.inv ≫ v ≫ k)) := by
    rw [← uncurry_natural_right]
    congr 1
  change m ≫ j = r ≫ z ≫ equivalenceCoreMap ((ihom D).map e.inv)
  apply (cancel_mono ((equivalenceCore ((ihom D).obj T')).ι ≫ (ihom D).map v)).1
  apply uncurry_injective
  simp only [Category.assoc, equivalenceCoreMap_ι_assoc, hL]
  apply h.hom_ext
  · rw [hR f]
    change ((D ◁ u) ≫ productCoreTotalEval h D) ≫ f =
      uncurry (r ≫ z ≫ (equivalenceCore ((ihom D).obj (P' ⊗ Q'))).ι ≫
        (ihom D).map ((fiberProductIso h t).inv ≫ pullback.fst (g ≫ q) t ≫ f))
    rw [fiberProductIso_inv_fst, uncurry_constantProductDegreeMap_fst]
    simp only [Category.assoc, productCoreTotalEval_f, whiskerLeft_snd_assoc]
    exact congrArg (snd D W ≫ ·) (strictCoreProductFiberSourceIso_fst p hq D t).symm
  · rw [hR g]
    change ((D ◁ u) ≫ productCoreTotalEval h D) ≫ g =
      uncurry (r ≫ z ≫ (equivalenceCore ((ihom D).obj (P' ⊗ Q'))).ι ≫
        (ihom D).map ((fiberProductIso h t).inv ≫ pullback.fst (g ≫ q) t ≫ g))
    rw [fiberProductIso_inv_snd, Category.assoc, productCoreTotalEval_g, ← uncurry_natural_left]
    congr 1
    change u ≫ productCoreRightDiagram p q D =
      r ≫ z ≫ (equivalenceCore ((ihom D).obj (P' ⊗ Q'))).ι ≫
        (ihom D).map (snd P' Q' ≫ pullback.fst q t)
    rw [Functor.map_comp, show z ≫ (equivalenceCore ((ihom D).obj (P' ⊗ Q'))).ι ≫
      (ihom D).map (snd P' Q') ≫ (ihom D).map (pullback.fst q t) = _ from
      constantProductDegreeMap_ι_snd_assoc D P' Q' ((ihom D).map (pullback.fst q t))]
    exact (strictCoreProductFiberSourceIso_snd p hq D t).symm

/-- On each actual strict site fibre, the over-site map is a geometric weak equivalence
in every simplicial degree. -/
theorem relativeDiagramCoreProductMap_fiber_weakEquivalence [S.Quasicategory]
    (h : IsPullback f g p q) (hp : rightFibrations p) (hq : IsCartesianFibration q)
    (n : ℕ) (t : (Δ[0] : SSet.{v}) ⟶ S) :
    simplicialGeometricWeakEquivalences
      (baseChangeMap (relativeDiagramCoreProductMap_base h hp hq (Δ[n] : SSet.{v})) t) := by
  let D : SSet.{v} := Δ[n]
  let W := simplicialGeometricWeakEquivalences.{v}
  let ht := relativeDiagramCoreProductProjection_cartesian h hp hq
  let e := equivalenceCoreFunctor.mapIso ((ihom D).mapIso (fiberProductIso h t).symm)
  let P' := pullback p t
  let Q' := pullback q t
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let : P'.KanComplex := kanComplex_pullback_of_rightFibrations p hp t
  let : InnerFibration q := hq.innerFibration
  let : Q'.Quasicategory := quasicategory_of_innerFibration (pullback.snd q t)
  have he : IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  apply W.of_postcomp _ (relativeDiagramCoreFiberIso ht D t).hom (W.of_isIso _)
  rw [strictCoreProductFiberMap_eq]
  exact W.comp_mem _ _ (W.of_isIso _) (W.comp_mem (constantProductDegreeMap D P' Q') e.hom
    (constantProductDegreeMap_weakEquivalence n P' Q')
    (@MorphismProperty.of_isIso _ _ W _ _ _ _ e.hom he))

/-- The product comparison over the original site has a simplicial homotopy inverse in
the slice in every simplex degree. -/
theorem hasSimplicialHomotopyInverseOver_relativeDiagramCoreProductMap [S.Quasicategory]
    (h : IsPullback f g p q) (hp : rightFibrations p) (hq : IsCartesianFibration q) (n : ℕ) :
    let D : SSet.{v} := Δ[n]
    let d := relativeDiagramCoreBase q D
    HasSimplicialHomotopyInverseOver
      (Over.homMk (U := Over.mk (pullback.fst p d ≫ p))
        (V := Over.mk (relativeDiagramCoreBase (g ≫ q) D))
        (relativeDiagramCoreProductMap h hp hq D) (relativeDiagramCoreProductMap_base h hp hq D)) := by
  intro D d
  let m := Over.homMk (U := Over.mk (pullback.fst p d ≫ p))
    (V := Over.mk (relativeDiagramCoreBase (g ≫ q) D))
    (relativeDiagramCoreProductMap h hp hq D) (relativeDiagramCoreProductMap_base h hp hq D)
  have hd : rightFibrations d := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_relativeDiagramCoreBase hq D)
  have hmS : rightFibrations (pullback.fst p d ≫ p) := rightFibrations.comp_mem _ _
    (rightFibrations.of_isPullback (IsPullback.of_hasPullback p d).flip hd) hp
  have hmT : rightFibrations (relativeDiagramCoreBase (g ≫ q) D) :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_relativeDiagramCoreBase
      (relativeDiagramCoreProductProjection_cartesian h hp hq) D)
  apply ((rightFibrationPointwiseEquivalence_tfae m hmS hmT).out 1 2).1
  intro t
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let : (pullback (pullback.fst p d ≫ p) t).KanComplex := kanComplex_pullback_of_rightFibrations _ hmS t
  let : (pullback (relativeDiagramCoreBase (g ≫ q) D) t).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hmT t
  change HasSimplicialHomotopyInverse (baseChangeMap (relativeDiagramCoreProductMap_base h hp hq D) t)
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (relativeDiagramCoreProductMap_fiber_weakEquivalence h hp hq n t))

/-- On the opposite site, the literal pointed diagonal's over-site product map is a weak
equivalence on every strict site fibre in each simplex degree. -/
theorem pointedPresheafDiagonalRelativeCoreMap_fiber_weakEquivalence {S J : SSet.{u + 1}}
    [S.op.Quasicategory] (q : J ⟶ S) (b : S ⟶ spaces.{u}) (hq : IsCocartesianFibration q)
    (n : ℕ) (t : (Δ[0] : SSet.{u + 1}) ⟶ S.op) :
    simplicialGeometricWeakEquivalences
      (baseChangeMap (pointedPresheafDiagonalRelativeCoreMap_base q b hq (Δ[n] : SSet.{u + 1})) t) :=
  relativeDiagramCoreProductMap_fiber_weakEquivalence (isPullback_op_pointedPresheafDiagonalTotalMap q b)
    (rightFibrations_op_presheafPointedTotal b) hq n t

/-- In each degree, the comparison into the same literal pointed total has a simplicial
homotopy inverse over the entire opposite site. -/
theorem hasSimplicialHomotopyInverseOver_pointedPresheafDiagonalRelativeCoreMap {S J : SSet.{u + 1}}
    [S.op.Quasicategory] (q : J ⟶ S) (b : S ⟶ spaces.{u}) (hq : IsCocartesianFibration q) (n : ℕ) :
    let p := opFunctor.map (pullback.snd pointedSpacesProjection b)
    let Q := opFunctor.map q
    let g := opFunctor.map (pullback.snd pointedSpacesProjection (q ≫ b))
    let D : SSet.{u + 1} := Δ[n]
    let d := relativeDiagramCoreBase Q D
    HasSimplicialHomotopyInverseOver
      (Over.homMk (U := Over.mk (pullback.fst p d ≫ p))
        (V := Over.mk (relativeDiagramCoreBase (g ≫ Q) D))
        (pointedPresheafDiagonalRelativeCoreMap q b hq D)
        (pointedPresheafDiagonalRelativeCoreMap_base q b hq D)) :=
  hasSimplicialHomotopyInverseOver_relativeDiagramCoreProductMap (isPullback_op_pointedPresheafDiagonalTotalMap q b)
    (rightFibrations_op_presheafPointedTotal b) hq n

end
end HigherToposTheory
