module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceCoefficientRepresentation
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeFixedCoefficient
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceClassifiedInverseImage
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeSectionFibration
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients
import all HigherToposTheory.Chapter7.ToposShape.LTopCoefficientFibrations
import all HigherToposTheory.Chapter7.ToposShape.UniversalClassifierIdentityCoeff
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCoefficientRepresentation
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeCoefficients

public section

/-!
# Exact transport of the actual inverse-image coefficient section

The chosen raw marked section is compared over the whole base to a
representable section, whose classifier edges are inverse images. The
opposite representable section then travels through the matching restricted
span. Its image in the full coefficient chart is the section given by the
same middle representative.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration
open CartesianMonoidalCategory
open scoped Simplicial

universe u v

namespace HigherToposTheory.ToposShape
noncomputable section

/-- The full representable coefficient fibration after taking opposites
of the actual slice fibers. -/
abbrev lTopOppositeRepresentableSpaceCoefficient :
    Over (LTop.{u} : SSet.{u + 2}).op :=
  let B := catInfinity.{u + 1}.op
  let q := lTopOppositeClassifier.{u}
  let w := q.app (op ⦋0⦌) (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})
  (Over.pullback q).obj (Over.mk
    (simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ B)))

private abbrev rawSpacesCoefficientObject : SmallQuasicategory.{u + 1} := ⟨spaces.{u}, inferInstance⟩

private def postOppositeRepresentableSpaceCoefficient :
    let B := catInfinity.{u + 1}.op
    let q := lTopOppositeClassifier.{u}
    let w := categoricalClassifierVertex rawSpacesCoefficientObject.{u}
    let w' := q.app (op ⦋0⦌) (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})
    simplicialOvercategory (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ B) ⟶
      simplicialOvercategory (SSet.const w' : (Δ[0] : SSet.{u + 2}) ⟶ B) := by
  intro B q w w'
  let σ := SSet.opFunctor.map catInfinityOpposite.{u + 1}
  have hw : (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ B) ≫ σ = SSet.const w' := by
    rw [SSet.const_comp]
    rfl
  exact simplicialOvercategoryPostcomp (SSet.const w) σ ≫
    (eqToIso (congrArg simplicialOvercategory hw)).hom

private theorem postOppositeRepresentableSpaceCoefficient_projection :
    let B := catInfinity.{u + 1}.op
    let q := lTopOppositeClassifier.{u}
    let w := categoricalClassifierVertex rawSpacesCoefficientObject.{u}
    let w' := q.app (op ⦋0⦌) (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})
    postOppositeRepresentableSpaceCoefficient.{u} ≫
      simplicialOvercategoryProjection (SSet.const w' : (Δ[0] : SSet.{u + 2}) ⟶ B) =
    simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ B) ≫
      SSet.opFunctor.map catInfinityOpposite.{u + 1} := by
  intro B q w w'
  unfold postOppositeRepresentableSpaceCoefficient
  rw [Category.assoc]
  have hEq : ∀ {p₁ p₂ : (Δ[0] : SSet.{u + 2}) ⟶ B} (h : p₁ = p₂),
      (eqToIso (congrArg simplicialOvercategory h)).hom ≫ simplicialOvercategoryProjection p₂ =
        simplicialOvercategoryProjection p₁ := by rintro _ _ rfl; simp
  have hw : (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ B) ≫
      SSet.opFunctor.map catInfinityOpposite.{u + 1} = SSet.const w' := by
    rw [SSet.const_comp]
    rfl
  rw [hEq hw]
  exact simplicialOvercategoryPostcomp_projection _ _

private theorem postOppositeRepresentableSpaceCoefficient_vertex
    (x : (simplicialOvercategory (SSet.const (categoricalClassifierVertex rawSpacesCoefficientObject.{u}) :
        (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)) _⦋0⦌) :
    let w := categoricalClassifierVertex rawSpacesCoefficientObject.{u}
    let w' := lTopOppositeClassifier.{u}.app (op ⦋0⦌)
      (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})
    overVertexEdge w' (postOppositeRepresentableSpaceCoefficient.{u}.app (op ⦋0⦌) x) =
      overVertexEdge w x ≫ SSet.opFunctor.map catInfinityOpposite.{u + 1} := by
  intro w w'
  let B := catInfinity.{u + 1}.op
  let q := SSet.opFunctor.map catInfinityOpposite.{u + 1}
  have hEq : ∀ {p₁ p₂ : (Δ[0] : SSet.{u + 2}) ⟶ B} (h : p₁ = p₂)
      (y : (simplicialOvercategory p₁) _⦋0⦌),
      (simplicialOvercategoryVertexEquiv p₂
        ((eqToIso (congrArg simplicialOvercategory h)).hom.app (op ⦋0⦌) y)).val =
          (simplicialOvercategoryVertexEquiv p₁ y).val := by rintro _ _ rfl _; rfl
  have hw : (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ B) ≫ q = SSet.const w' := by
    rw [SSet.const_comp]
    rfl
  dsimp only [overVertexEdge, postOppositeRepresentableSpaceCoefficient]
  change (simplicialJoinStdIso 0 0).inv ≫
    (simplicialOvercategoryVertexEquiv (SSet.const w') ((eqToIso (congrArg simplicialOvercategory hw)).hom.app
      (op ⦋0⦌) ((simplicialOvercategoryPostcomp (SSet.const w) q).app (op ⦋0⦌) x))).val = _
  rw [hEq hw, simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryVertexEquiv_apply_val,
    Category.assoc]

private abbrev rawSliceCoefficientClassifier
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) :=
  actualSliceOppositeBase ψ ≫ SSet.opFunctor.map LTop.{u}.ι

set_option backward.isDefEq.respectTransparency false in
private def actualSliceOppositeRepresentableCoefficientToBase
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) :
    (classifierCoefficientOver (rawSliceCoefficientClassifier ψ) rawSpacesCoefficientObject.{u}).left ⟶
      lTopOppositeRepresentableSpaceCoefficient.{u}.left := by
  let S := (LTop.{u} : SSet.{u + 2}).op
  let B := catInfinity.{u + 1}.op
  let b := actualSliceOppositeBase ψ
  let χ := rawSliceCoefficientClassifier ψ
  let q := lTopOppositeClassifier.{u}
  let σ := SSet.opFunctor.map catInfinityOpposite.{u + 1}
  let w := categoricalClassifierVertex rawSpacesCoefficientObject.{u}
  let w' := q.app (op ⦋0⦌) (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})
  let π := simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ B)
  let π' := simplicialOvercategoryProjection (SSet.const w' : (Δ[0] : SSet.{u + 2}) ⟶ B)
  change pullback π χ ⟶ pullback π' q
  refine pullback.lift (pullback.fst π χ ≫ postOppositeRepresentableSpaceCoefficient.{u})
    (pullback.snd π χ ≫ b) ?_
  rw [Category.assoc, postOppositeRepresentableSpaceCoefficient_projection, pullback.condition_assoc, Category.assoc]
  have h : χ ≫ σ = b ≫ q := by
    dsimp only [χ, rawSliceCoefficientClassifier, q, lTopOppositeClassifier, σ]
    rw [Functor.map_comp, Category.assoc]
  change pullback.snd π χ ≫ (χ ≫ σ) = _
  rw [h, Category.assoc]

/-- Postcomposition on the classifier edge takes the raw representable
coefficient section to the opposite representable chart over the same space
diagram. -/
def actualSliceOppositeRepresentableCoefficientMap
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) :
    classifierCoefficientOver (actualSliceOppositeBase ψ ≫ SSet.opFunctor.map LTop.{u}.ι)
        (⟨spaces.{u}, inferInstance⟩ : SmallQuasicategory.{u + 1}) ⟶
      (Over.pullback (actualSliceOppositeBase ψ)).obj lTopOppositeRepresentableSpaceCoefficient.{u} := by
  let P := classifierCoefficientOver (rawSliceCoefficientClassifier ψ) rawSpacesCoefficientObject.{u}
  let Q := lTopOppositeRepresentableSpaceCoefficient.{u}
  let q := actualSliceOppositeBase ψ
  let f := actualSliceOppositeRepresentableCoefficientToBase ψ
  have h : f ≫ Q.hom = P.hom ≫ q := by
    unfold f actualSliceOppositeRepresentableCoefficientToBase
    exact pullback.lift_snd _ _ _
  exact Over.homMk (pullback.lift f P.hom h) (pullback.lift_snd _ _ _)




set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem exists_universalClassifierCoefficient_associatedRight
    (D : SmallQuasicategory.{u + 1})
    (h : (classifierCoefficientOver (𝟙 catInfinity.{u + 1}.op) D).left _⦋0⦌) :
    let B := catInfinity.{u + 1}.op
    let w := categoricalClassifierVertex D
    let π := simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ B)
    let h' := (pullback.fst π (𝟙 B)).app (op ⦋0⦌) h
    let Z := cartesianClassifierPullback (𝟙 B)
    let m := classifierCoefficientPullbackMap (𝟙 B) D
    ∃ (e : B.Edge (π.app (op ⦋0⦌) h') w)
      (g : pullback Z.hom.hom (edgeEndpointPoint (SSet.yonedaEquiv.symm e.edge) 1) ⟶
        pullback Z.hom.hom (edgeEndpointPoint (SSet.yonedaEquiv.symm e.edge) 0)),
      HomotopyCategory.homMk e = HomotopyCategory.homMk (overVertexEdgeStruct w h') ∧
      (IntervalCorrespondence.ofEdge Z.hom.hom (SSet.yonedaEquiv.symm e.edge)).IsAssociatedRight g ∧
      AreEquivalentFunctors (coefficientVertexFunctor (cartesianClassifierPullback_rlp (𝟙 B))
        (m.left.app (op ⦋0⦌) h)) g := by
  intro B w π h' Z m
  let K := catInfinity.lift D
  let P := classifierCoefficientOver (𝟙 B) D
  let p := MarkedSSet.coefficientProjection K Z
  let i := universalClassifierIdVertex D
  let f := pullback.fst π (𝟙 B)
  let : B.Quasicategory := quasicategory_op
  let : InnerFibration P.hom := (isRightFibration_iff_rightFibrations _).2
    (rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection _))) |>.innerFibration
  let : P.left.Quasicategory := quasicategory_of_innerFibration P.hom
  have hf : IsFinal P.left i := isFinal_universalClassifierIdVertex D
  obtain ⟨eU, _, _⟩ := hf.exists_hom h
  let eP := SSet.Edge.mk eU ‹_› ‹_›
  have hi : f.app (op ⦋0⦌) i = overcategoryVertex (SSet.Edge.id w) := by
    have hw := congrArg SSet.yonedaEquiv (universalClassifierIdVertex_fst D)
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hw
    exact hw
  let eSlice := (eP.map f).ofEq (rfl : f.app (op ⦋0⦌) h = h') hi
  let e := (eSlice.map π).ofEq rfl
    (simplicialOvercategoryProjection_overcategoryVertex (SSet.Edge.id w))
  have hEq : HomotopyCategory.homMk e = HomotopyCategory.homMk (overVertexEdgeStruct w h') := by
    have key {b t t' : B _⦋0⦌} (x : B.Edge b t') (y : B.Edge t' t)
        (a : B.Edge b t) (hy : y.edge = (SSet.Edge.id t).edge) (ht : t' = t)
        (h : HomotopyCategory.homMk x ≫ HomotopyCategory.homMk y = HomotopyCategory.homMk a) :
        HomotopyCategory.homMk (x.ofEq rfl ht) = HomotopyCategory.homMk a := by
      subst t'
      rw [show y = SSet.Edge.id t from SSet.Edge.ext hy, HomotopyCategory.homMk_id,
        Category.comp_id] at h
      exact h
    exact key _ _ _ (overVertexEdgeStruct_overcategoryVertex (SSet.Edge.id w)) _
      (overEdge_comp_homMk w eSlice)
  let a := SSet.yonedaEquiv.symm e.edge
  let E := m.left.app (op ⦋1⦌) eP.edge
  have ha : SSet.yonedaEquiv.symm E ≫ p = a := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change (m.left ≫ p).app (op ⦋1⦌) eP.edge = SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)
    have hw : m.left ≫ p = P.hom := Over.w m
    rw [hw, Equiv.apply_symm_apply]
    have hF : f ≫ π = P.hom := pullback.condition.trans (Category.comp_id _)
    rw [← hF]
    rfl
  have hp : IsCartesianFibration Z.hom.hom := classifiesLargeCartesianFibration_universal.{u}.1
  have hZ := cartesianClassifierPullback_rlp (𝟙 B)
  let : InnerFibration Z.hom.hom := hp.innerFibration
  have hQ (t : (Δ[0] : SSet.{u + 2}) ⟶ B) : (pullback Z.hom.hom t).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  let M := IntervalCorrespondence.ofEdge Z.hom.hom (SSet.yonedaEquiv.symm E ≫ p)
  have hM : IsCartesianFibration M.projection := isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback _ _) hp
  obtain ⟨g₀, hg₀⟩ := M.exists_isAssociatedRight hM
  have hS : (MarkedSSet.markedCore _).toSSet.δ 1 E = m.left.app (op ⦋0⦌) h :=
    (NatTrans.naturality_apply m.left (SimplexCategory.δ (1 : Fin 2)).op eP.edge).symm.trans
      (congrArg (m.left.app (op ⦋0⦌)) eP.src_eq)
  have hT : (MarkedSSet.markedCore _).toSSet.δ 0 E = m.left.app (op ⦋0⦌) i :=
    (NatTrans.naturality_apply m.left (SimplexCategory.δ (0 : Fin 2)).op eP.edge).symm.trans
      (congrArg (m.left.app (op ⦋0⦌)) eP.tgt_eq)
  let es (j : Fin 2) := eqToIso (congrArg (fun t ↦ pullback Z.hom.hom t) (edgeEndpointPoint_eq_const_δ p E j))
  have hHom := areHomotopic_of_coefficientEdge hZ E hg₀
  have hCat : SSet.categoricalEquivalences
      (coefficientVertexFunctor hZ ((MarkedSSet.markedCore _).toSSet.δ 0 E)) := by
    rw [hT]
    exact isCategoricalEquivalence_universalClassifierCoeff_id D
  have hEqS : AreEquivalentFunctors (coefficientVertexFunctor hZ (m.left.app (op ⦋0⦌) h))
      (coefficientVertexFunctor hZ ((MarkedSSet.markedCore _).toSSet.δ 1 E) ≫ (es 1).hom) := by
    have hTr : ∀ (v₁ v₂ : (MarkedSSet.markedCore
        (MarkedSSet.coefficientCotensor K Z).left : SSet.{u + 2}) _⦋0⦌) (hv : v₁ = v₂),
        AreEquivalentFunctors (coefficientVertexFunctor hZ v₂) (coefficientVertexFunctor hZ v₁) := by
      rintro _ _ rfl
      exact AreEquivalentFunctors.refl _
    exact (hTr _ _ hS).trans (AreEquivalentFunctors.of_iso (Iso.refl _) (es 1) (by simp))
  have hEqT : AreEquivalentFunctors
      (coefficientVertexFunctor hZ ((MarkedSSet.markedCore _).toSSet.δ 0 E) ≫ (es 0).hom ≫ g₀) g₀ :=
    ⟨coefficientVertexFunctor hZ ((MarkedSSet.markedCore _).toSSet.δ 0 E) ≫ (es 0).hom, 𝟙 _,
      SSet.categoricalEquivalences.comp_mem _ _ hCat (SSet.categoricalEquivalences.of_isIso _),
      SSet.categoricalEquivalences.id_mem _, by rw [Category.comp_id, Category.assoc]; exact .refl _⟩
  have hRes := hEqS.trans ((AreEquivalentFunctors.of_areHomotopic hHom).trans hEqT)
  let J (a : (Δ[1] : SSet.{u + 2}) ⟶ B) : Prop :=
    ∃ g : pullback Z.hom.hom (edgeEndpointPoint a 1) ⟶ pullback Z.hom.hom (edgeEndpointPoint a 0),
      (IntervalCorrespondence.ofEdge Z.hom.hom a).IsAssociatedRight g ∧
      AreEquivalentFunctors (coefficientVertexFunctor hZ (m.left.app (op ⦋0⦌) h)) g
  have hJ : J (SSet.yonedaEquiv.symm E ≫ p) := ⟨g₀, hg₀, hRes⟩
  obtain ⟨g, hg, hgEq⟩ : J a := ha ▸ hJ
  exact ⟨e, g, hEq, hg, hgEq⟩
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
private theorem inverseImage_coefficient_iff_mem_LTop_overVertexEdge
    {S : SSet.{u + 2}} (b : S ⟶ (LTop.{u} : SSet.{u + 2}).op)
    (D : SmallQuasicategory.{u + 1}) (hD : IsInfinityTopos.{u, u + 1} D.1)
    (h : (classifierCoefficientOver (b ≫ opFunctor.map LTop.{u}.ι) D).left _⦋0⦌) :
    let B := catInfinity.{u + 1}.op
    let χ := b ≫ opFunctor.map LTop.{u}.ι
    let w := categoricalClassifierVertex D
    let π := simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ B)
    let h' := (pullback.fst π χ).app (op ⦋0⦌) h
    let x := (classifierCoefficientComparisonOver χ D).left.app (op ⦋0⦌) h
    let F := coefficientVertexFunctor (cartesianClassifierPullback_rlp χ) x
    PresheafAmbient.PreservesSmallColimits.{u} F ∧ IsLeftExact F ↔
      SSet.yonedaEquiv (opEdgeMap (overVertexEdge w h') ≫
        SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1}) ∈ LTop.{u}.obj (op ⦋1⦌) := by
  intro B χ w π h' x F
  let P := classifierCoefficientOver χ D
  let P₀ := classifierCoefficientOver (𝟙 B) D
  let Z := cartesianClassifierPullback (𝟙 B)
  let Z' := cartesianClassifierPullback χ
  let K := catInfinity.lift D
  let p := MarkedSSet.coefficientProjection K Z
  let m := classifierCoefficientPullbackMap (𝟙 B) D
  let i := classifierCoefficientOverBaseChangeIso χ D
  let y : (pullback p χ) _⦋0⦌ := ((i.hom ≫ (Over.pullback χ).map m).left.app (op ⦋0⦌)) h
  let y₀ := (pullback.fst p χ).app (op ⦋0⦌) y
  let hU := ((i.hom.left ≫ pullback.fst P₀.hom χ).app (op ⦋0⦌)) h
  let eU := cartesianClassifierPullbackBaseChangeIso χ
  let hZ := cartesianClassifierPullback_rlp (𝟙 B)
  let hZ' := cartesianClassifierPullback_rlp χ
  have hy : y₀ = m.left.app (op ⦋0⦌) hU := by
    have hMap : (i.hom ≫ (Over.pullback χ).map m).left ≫ pullback.fst p χ =
        (i.hom.left ≫ pullback.fst P₀.hom χ) ≫ m.left := by
      rw [Over.comp_left, Category.assoc, Category.assoc]
      exact congrArg (i.hom.left ≫ ·) (pullback.lift_fst _ _ _)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hMap (op ⦋0⦌)) h
  have hh : (pullback.fst π (𝟙 B)).app (op ⦋0⦌) hU = h' := by
    have hMap : i.hom.left ≫ pullback.fst P₀.hom χ ≫ pullback.fst π (𝟙 B) =
        pullback.fst π χ := by
      have hInvFst : (pullbackLeftPullbackSndIso π (𝟙 B) χ).inv ≫
          pullback.fst P₀.hom χ ≫ pullback.fst π (𝟙 B) = pullback.fst π (χ ≫ 𝟙 B) := by
        rw [Iso.inv_comp_eq]
        exact (pullbackLeftPullbackSndIso_hom_fst π (𝟙 B) χ).symm
      change ((pullback.congrHom rfl (Category.comp_id χ)).symm ≪≫
          (pullbackLeftPullbackSndIso π (𝟙 B) χ).symm).hom ≫ pullback.fst P₀.hom χ ≫
        pullback.fst π (𝟙 B) = _
      dsimp only [Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, hInvFst, pullback.congrHom_inv, pullback.lift_fst, Category.comp_id]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hMap (op ⦋0⦌)) h
  obtain ⟨e, g, he, hg, hEq⟩ := exists_universalClassifierCoefficient_associatedRight D hU
  let a := SSet.yonedaEquiv.symm e.edge
  let H := coefficientVertexFunctor hZ (m.left.app (op ⦋0⦌) hU)
  obtain ⟨fib, hFib⟩ := coefficientVertexFunctor_baseChange_post χ hZ hZ' eU y
  let fm := (coefficientProjectionBaseChangeIso K Z χ).hom ≫
    coefficientProjectionPost K eU.hom
  let x' := fm.left.app (op ⦋0⦌) y
  have hx : x = x' := by
    have hc : classifierCoefficientComparisonOver χ D = (i.hom ≫ (Over.pullback χ).map m) ≫ fm := by
      unfold classifierCoefficientComparisonOver fm eU i m
      simp only [Category.assoc]
      rfl
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun a ↦ a.left) hc) (op ⦋0⦌)) h
  have h₁' : AreEquivalentFunctors (coefficientVertexFunctor hZ' x')
      (coefficientVertexFunctor hZ y₀) := by
    refine AreEquivalentFunctors.of_iso (Iso.refl _) fib ?_
    rw [Iso.refl_hom, Category.id_comp]
    exact hFib
  have hTr : ∀ {T : SSet.{u + 2}} {Z : MarkedSSetOver T} (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
      (u₁ u₂ : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor K Z).left : SSet.{u + 2}) _⦋0⦌)
      (_ : u₁ = u₂),
      AreEquivalentFunctors (coefficientVertexFunctor hZ u₁) (coefficientVertexFunctor hZ u₂) := by
    rintro _ _ _ _ _ rfl
    exact AreEquivalentFunctors.refl _
  have h₁ : AreEquivalentFunctors F (coefficientVertexFunctor hZ y₀) :=
    (hTr hZ' x x' hx).trans h₁'
  have h₂ : AreEquivalentFunctors (coefficientVertexFunctor hZ y₀) H := hTr hZ _ _ hy
  have hEqG := h₁.trans (h₂.trans hEq)
  let : InnerFibration Z.hom.hom := classifiesLargeCartesianFibration_universal.{u}.1.innerFibration
  let : InnerFibration Z'.hom.hom :=
    ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ').1.innerFibration
  have hQ (t : (Δ[0] : SSet.{u + 2}) ⟶ B) : (pullback Z.hom.hom t).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  have := hQ (edgeEndpointPoint a 0)
  have := hQ (edgeEndpointPoint a 1)
  let t : (Δ[0] : SSet.{u + 2}) ⟶ S :=
    SSet.const ((MarkedSSet.coefficientProjection K Z').app (op ⦋0⦌) x)
  let : (pullback Z'.hom.hom t).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Z'.hom.hom t)
  let : K.Quasicategory := (quasicategory_ulift_iff _).2 D.2
  have hSrc : edgeVertex a 0 = π.app (op ⦋0⦌) h' := by
    have H := edge_δ_one a
    dsimp only [a] at H
    rw [Equiv.apply_symm_apply, e.src_eq] at H
    exact H.symm.trans (congrArg (fun y ↦ π.app (op ⦋0⦌) y) hh)
  have hTgt : edgeVertex a 1 = w := by
    have H := edge_δ_zero a
    dsimp only [a] at H
    rw [Equiv.apply_symm_apply, e.tgt_eq] at H
    exact H.symm
  have hπ : π.app (op ⦋0⦌) h' = χ.app (op ⦋0⦌) (P.hom.app (op ⦋0⦌) h) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := π) (g := χ)) (op ⦋0⦌)) h
  have ht₀ : SSet.opObjEquiv (π.app (op ⦋0⦌) h') ∈ LTop.{u}.obj (op ⦋0⦌) := by
    rw [hπ]
    exact (SSet.opObjEquiv (b.app (op ⦋0⦌) (P.hom.app (op ⦋0⦌) h))).property
  have ht₁ : SSet.opObjEquiv w ∈ LTop.{u}.obj (op ⦋0⦌) := by
    change SSet.opObjEquiv (categoricalClassifierVertex D) ∈ _
    rw [mem_LTop_vertex_iff]
    simpa only [categoricalClassifierVertex, Equiv.apply_symm_apply] using hD
  refine (and_congr hEqG.preservesSmallColimits_iff hEqG.isLeftExact_iff).trans ?_
  refine (mem_LTop_reversedEdge_iff_inverseImage_associatedRight a
    (hSrc.symm ▸ ht₀) (hTgt.symm ▸ ht₁) hg).symm.trans ?_
  let pOp := SSet.opFunctor.map catInfinityOpposite.{u + 1}
  refine (isInverseImageOpEdge_op_catInfinityOpposite_iff a
    (hSrc.symm ▸ ht₀) (hTgt.symm ▸ ht₁)).symm.trans ?_
  have hE : HomotopyCategory.homMk (e.map pOp) =
      HomotopyCategory.homMk ((overVertexEdgeStruct w
        ((pullback.fst π (𝟙 B)).app (op ⦋0⦌) hU)).map pOp) := by
    simpa only [mapHomotopyCategory_map_homMk] using congrArg (mapHomotopyCategory pOp).map he
  have hComp (z : B _⦋1⦌) :
      SSet.yonedaEquiv.symm (pOp.app (op ⦋1⦌) z) = SSet.yonedaEquiv.symm z ≫ pOp := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hInv := isInverseImageOpEdge_iff_of_homMk_eq _ _ hE
  change isInverseImageOpEdge (SSet.yonedaEquiv.symm (pOp.app (op ⦋1⦌) e.edge)) ↔
    isInverseImageOpEdge (SSet.yonedaEquiv.symm (pOp.app (op ⦋1⦌) (SSet.yonedaEquiv
      (overVertexEdge w ((pullback.fst π (𝟙 B)).app (op ⦋0⦌) hU))))) at hInv
  rw [hComp, hComp, Equiv.symm_apply_apply] at hInv
  refine hInv.trans ?_
  rw [hh]
  have hs : edgeVertex (overVertexEdge w h') 0 = π.app (op ⦋0⦌) h' :=
    (edge_δ_one (overVertexEdge w h')).symm.trans (overVertexEdgeStruct w h').src_eq
  have ht : edgeVertex (overVertexEdge w h') 1 = w :=
    (edge_δ_zero (overVertexEdge w h')).symm.trans (overVertexEdgeStruct w h').tgt_eq
  exact (isInverseImageOpEdge_op_catInfinityOpposite_iff (overVertexEdge w h')
    (hs.symm ▸ ht₀) (ht.symm ▸ ht₁))




set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_associatedRight_const {X B : SSet.{v}}
    {q : X ⟶ B} (hq : IsCartesianFibration q) (x : B _⦋0⦌)
    {f : pullback q (edgeEndpointPoint (SSet.const x : (Δ[1] : SSet.{v}) ⟶ B) 1) ⟶
        pullback q (edgeEndpointPoint (SSet.const x : (Δ[1] : SSet.{v}) ⟶ B) 0)}
    (hf : (IntervalCorrespondence.ofEdge q (SSet.const x : (Δ[1] : SSet.{v}) ⟶ B)).IsAssociatedRight f) :
    SSet.categoricalEquivalences f := by
  let a : (Δ[1] : SSet.{v}) ⟶ B := SSet.const x
  let b : (Δ[0] : SSet.{v}) ⟶ B := SSet.const x
  let C (i : Fin 2) := pullback q (edgeEndpointPoint a i)
  let M := IntervalCorrespondence.ofEdge q a
  have ht (i : Fin 2) : edgeEndpointPoint a i = b := by
    fin_cases i
    · exact (edgeEndpointPoint_zero a).trans (SSet.comp_const _ _)
    · exact (edgeEndpointPoint_one a).trans (SSet.comp_const _ _)
  let e : C 1 ≅ C 0 := pullback.congrHom rfl ((ht 1).trans (ht 0).symm)
  have he : e.hom ≫ pullback.fst q (edgeEndpointPoint a 0) = pullback.fst q (edgeEndpointPoint a 1) :=
    pullback.lift_fst _ _ _
  have hP : IsPullback (pullback.fst q a) M.projection q a := IsPullback.of_hasPullback _ _
  have hM := isCartesianFibration_of_isPullback hP hq
  let G : C 1 ⊗ (Δ[1] : SSet.{v}) ⟶ M.total :=
    pullback.lift (fst (C 1) (Δ[1] : SSet.{v}) ≫ pullback.fst q (edgeEndpointPoint a 1)) (snd _ _) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      rw [show (fst (C 1) Δ[1] ≫ pullback.snd q (edgeEndpointPoint a 1)) ≫
          edgeEndpointPoint a 1 = _ ≫ b from
        congrArg ((fst (C 1) Δ[1] ≫ pullback.snd q (edgeEndpointPoint a 1)) ≫ ·) (ht 1)]
      rw [SSet.comp_const]
      exact (SSet.comp_const _ _).symm)
  have hS : IntervalCorrespondence.intervalFace (C 1) 0 ≫ G = e.hom ≫ M.sourceInclusion := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
        show IntervalCorrespondence.intervalFace (C 1) 0 ≫ fst (C 1) (Δ[1] : SSet.{v}) =
          𝟙 (C 1) from lift_fst _ _, Category.id_comp, Category.assoc]
      have h := ofEdge_sourceInclusion_fst q a
      exact he.symm.trans (congrArg (e.hom ≫ ·) h.symm)
    · rw [Category.assoc, pullback.lift_snd, Category.assoc]
      have h : M.sourceInclusion ≫ pullback.snd q a = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        change M.source ≫ pullback.fst M.projection _ ≫ M.projection = _
        rw [pullback.condition, SSet.comp_const, SSet.comp_const]
      exact (lift_snd _ _).trans ((congrArg (e.hom ≫ ·) h).trans (SSet.comp_const _ _)).symm
  have hT : IntervalCorrespondence.intervalFace (C 1) 1 ≫ G = M.targetInclusion := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
        show IntervalCorrespondence.intervalFace (C 1) 1 ≫ fst (C 1) (Δ[1] : SSet.{v}) =
          𝟙 (C 1) from lift_fst _ _, Category.id_comp]
      exact (ofEdge_targetInclusion_fst q a).symm
    · rw [Category.assoc, pullback.lift_snd]
      change _ = M.target ≫ pullback.fst M.projection _ ≫ M.projection
      rw [pullback.condition, SSet.comp_const, SSet.comp_const]
      exact lift_snd _ _
  have hG (y : (C 1) _⦋0⦌) :
      IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge y ≫ G) := by
    apply isCartesianEdge_of_isPullback hP
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
      show IntervalCorrespondence.intervalEdge y ≫ fst (C 1) (Δ[1] : SSet.{v}) =
        SSet.const y from lift_fst _ _, SSet.const_comp]
    exact hq.isCartesianEdge_const _
  have hId : M.IsAssociatedRight e.hom := ⟨⟨G, pullback.lift_snd _ _ _, hS, hT⟩, hG⟩
  let : InnerFibration q := hq.innerFibration
  let : (C 0).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  exact categoricalEquivalences_of_areHomotopic
    (M.areHomotopic_of_isAssociatedRight hM hId hf) (SSet.categoricalEquivalences.of_isIso e.hom)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem coefficientVertexFunctor_equivalent_of_vertical_edge {B K : SSet.{v}} [K.Quasicategory]
    {Z : MarkedSSetOver B} (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (e : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor K Z).left : SSet.{v}) _⦋1⦌)
    (hDeg : ∃ x : B _⦋0⦌,
      SSet.yonedaEquiv.symm e ≫ MarkedSSet.coefficientProjection K Z = SSet.const x) :
    AreEquivalentFunctors
      (coefficientVertexFunctor hZ ((MarkedSSet.markedCore _).toSSet.δ 1 e))
      (coefficientVertexFunctor hZ ((MarkedSSet.markedCore _).toSSet.δ 0 e)) := by
  let p := MarkedSSet.coefficientProjection K Z
  let a : (Δ[1] : SSet.{v}) ⟶ B := SSet.yonedaEquiv.symm e ≫ p
  let q := Z.hom.hom
  have hq := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1
  let : InnerFibration q := hq.innerFibration
  have hFib (b : (Δ[0] : SSet.{v}) ⟶ B) : (pullback q b).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  let M := IntervalCorrespondence.ofEdge q a
  have hM : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq
  obtain ⟨g, hg⟩ := M.exists_isAssociatedRight hM
  have hgEq : SSet.categoricalEquivalences g := by
    obtain ⟨x, hx⟩ := hDeg
    change a = _ at hx
    let J (a : (Δ[1] : SSet.{v}) ⟶ B) : Prop :=
      ∀ g : pullback q (edgeEndpointPoint a 1) ⟶ pullback q (edgeEndpointPoint a 0),
        (IntervalCorrespondence.ofEdge q a).IsAssociatedRight g → SSet.categoricalEquivalences g
    have h : J (SSet.const x) := fun _ hg ↦ categoricalEquivalences_associatedRight_const hq x hg
    have h' : J a := hx.symm ▸ h
    exact h' g hg
  have hHom := areHomotopic_of_coefficientEdge hZ e hg
  let i₀ := eqToIso (congrArg (fun t ↦ pullback q t) (edgeEndpointPoint_eq_const_δ p e 0))
  let i₁ := eqToIso (congrArg (fun t ↦ pullback q t) (edgeEndpointPoint_eq_const_δ p e 1))
  exact areEquivalentFunctors_of_coefficient_homotopy (i₁ := i₁) (g := i₀.hom ≫ g)
    (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) hgEq) hHom

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
private theorem coefficientVertexFunctor_equivalent_of_homotopicOver
    {B T K : SSet.{v}} [K.Quasicategory] {Z : MarkedSSetOver B}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    {b : T ⟶ B} {s t : Over.mk b ⟶ Over.mk (MarkedSSet.coefficientProjection K Z)}
    (H : SimplicialHomotopicOver s t) (v : T _⦋0⦌) :
    AreEquivalentFunctors
      (coefficientVertexFunctor hZ (s.left.app (op ⦋0⦌) v))
      (coefficientVertexFunctor hZ (t.left.app (op ⦋0⦌) v)) := by
  obtain ⟨H, hH⟩ := H
  let p := MarkedSSet.coefficientProjection K Z
  let E : (Δ[1] : SSet.{v}) ⟶ _ := IntervalCorrespondence.intervalEdge v ≫ H.h
  let e := SSet.yonedaEquiv E
  have hE : SSet.yonedaEquiv.symm e ≫ p = SSet.const (b.app (op ⦋0⦌) v) := by
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv E) ≫ p = _
    rw [Equiv.symm_apply_apply]
    change (IntervalCorrespondence.intervalEdge v ≫ H.h) ≫ p = _
    have hH' : H.h ≫ p = fst T (Δ[1] : SSet.{v}) ≫ b := hH
    rw [Category.assoc, hH', ← Category.assoc,
      show IntervalCorrespondence.intervalEdge v ≫ fst T (Δ[1] : SSet.{v}) =
        SSet.const v from lift_fst _ _]
    exact SSet.const_comp _ _
  have hs : (MarkedSSet.markedCore _).toSSet.δ 1 e = s.left.app (op ⦋0⦌) v := by
    have hFace : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫
        IntervalCorrespondence.intervalEdge v = (SSet.const v : (Δ[0] : SSet.{v}) ⟶ T) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [IntervalCorrespondence.intervalEdge, SSet.ι₀, SSet.comp_const, stdSimplex.δ_one_eq_const]
    have h : stdSimplex.δ (1 : Fin 2) ≫ E = SSet.const (s.left.app (op ⦋0⦌) v) := by
      change stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge v ≫ H.h = _
      rw [← Category.assoc, hFace, Category.assoc, H.h₀, SSet.const_comp]
      rfl
    change (MarkedSSet.markedCore _).toSSet.δ 1 (SSet.yonedaEquiv E) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, h, SSet.yonedaEquiv_const]
  have ht : (MarkedSSet.markedCore _).toSSet.δ 0 e = t.left.app (op ⦋0⦌) v := by
    have hFace : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫
        IntervalCorrespondence.intervalEdge v = (SSet.const v : (Δ[0] : SSet.{v}) ⟶ T) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [IntervalCorrespondence.intervalEdge, SSet.ι₁, SSet.comp_const, stdSimplex.δ_zero_eq_const]
    have h : stdSimplex.δ (0 : Fin 2) ≫ E = SSet.const (t.left.app (op ⦋0⦌) v) := by
      change stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge v ≫ H.h = _
      rw [← Category.assoc, hFace, Category.assoc, H.h₁, SSet.const_comp]
      rfl
    change (MarkedSSet.markedCore _).toSSet.δ 0 (SSet.yonedaEquiv E) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, h, SSet.yonedaEquiv_const]
  have hf := coefficientVertexFunctor_equivalent_of_vertical_edge hZ e ⟨_, hE⟩
  rwa [hs, ht] at hf



private abbrev lTopOppositeRepresentableSpaceCoefficientPredicate :
    lTopOppositeRepresentableSpaceCoefficient.{u}.left _⦋0⦌ → Prop :=
  let B := catInfinity.{u + 1}.op
  let q := lTopOppositeClassifier.{u}
  let w' := q.app (op ⦋0⦌) (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})
  let π' := simplicialOvercategoryProjection (SSet.const w' : (Δ[0] : SSet.{u + 2}) ⟶ B)
  fun h ↦ isInverseImageOpEdge (overVertexEdge w' ((pullback.fst π' q).app (op ⦋0⦌) h))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
private theorem exists_restriction_actualSliceOppositeRepresentableCoefficient
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (r : Over.mk (𝟙 sliceClassifierSpaces.{u}) ⟶
      classifierCoefficientOver (rawSliceCoefficientClassifier ψ) rawSpacesCoefficientObject.{u})
    (hr :
      let B := catInfinity.{u + 1}.op
      let w := categoricalClassifierVertex rawSpacesCoefficientObject.{u}
      let π := simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ B)
      ∀ x : sliceClassifierSpaces.{u} _⦋0⦌,
        SSet.yonedaEquiv (opEdgeMap (overVertexEdge w ((pullback.fst π
          (rawSliceCoefficientClassifier ψ)).app (op ⦋0⦌) (r.left.app (op ⦋0⦌) x))) ≫
            SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1}) ∈ LTop.{u}.obj (op ⦋1⦌)) :
    let Q := lTopOppositeRepresentableSpaceCoefficient.{u}
    let Pred := lTopOppositeRepresentableSpaceCoefficientPredicate.{u}
    let Q' := Over.mk ((vertexSubcomplex Q.left Pred).ι ≫ Q.hom)
    let b := actualSliceOppositeBase ψ
    ∃ t : Over.mk (𝟙 sliceClassifierSpaces.{u}) ⟶ (Over.pullback b).obj Q',
      t ≫ (Over.pullback b).map (vertexRestrictionInclusion Q Pred) =
        r ≫ actualSliceOppositeRepresentableCoefficientMap ψ := by
  intro Q Pred Q' b
  let T := sliceClassifierSpaces.{u}
  let B := catInfinity.{u + 1}.op
  let χ := rawSliceCoefficientClassifier ψ
  let q := lTopOppositeClassifier.{u}
  let σ := SSet.opFunctor.map catInfinityOpposite.{u + 1}
  let w := categoricalClassifierVertex rawSpacesCoefficientObject.{u}
  let w' := q.app (op ⦋0⦌) (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})
  let π := simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ B)
  let π' := simplicialOvercategoryProjection (SSet.const w' : (Δ[0] : SSet.{u + 2}) ⟶ B)
  let P := classifierCoefficientOver χ rawSpacesCoefficientObject.{u}
  let f := actualSliceOppositeRepresentableCoefficientToBase ψ
  let f₀ := r.left ≫ f
  have hFst : f ≫ pullback.fst π' q = pullback.fst π χ ≫ postOppositeRepresentableSpaceCoefficient.{u} := by
    unfold f actualSliceOppositeRepresentableCoefficientToBase
    exact pullback.lift_fst _ _ _
  have hSnd : f ≫ Q.hom = P.hom ≫ b := by
    unfold f actualSliceOppositeRepresentableCoefficientToBase
    exact pullback.lift_snd _ _ _
  have hMem : Subcomplex.range f₀ ≤ vertexSubcomplex Q.left Pred := by
    rintro ⟨d⟩ _ ⟨τ, rfl⟩ k
    rw [← NatTrans.naturality_apply f₀ k.op τ]
    let x : T _⦋0⦌ := T.map k.op τ
    let h := r.left.app (op ⦋0⦌) x
    let h' := (pullback.fst π χ).app (op ⦋0⦌) h
    let e := overVertexEdge w h'
    have h₂ : (pullback.fst π' q).app (op ⦋0⦌) (f₀.app (op ⦋0⦌) x) =
        postOppositeRepresentableSpaceCoefficient.{u}.app (op ⦋0⦌) h' := by
      have hF : f₀ ≫ pullback.fst π' q =
          r.left ≫ pullback.fst π χ ≫ postOppositeRepresentableSpaceCoefficient.{u} := by
        dsimp only [f₀]
        rw [Category.assoc, hFst]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋0⦌)) x
    change isInverseImageOpEdge (overVertexEdge w'
      ((pullback.fst π' q).app (op ⦋0⦌) (f₀.app (op ⦋0⦌) x)))
    rw [h₂, postOppositeRepresentableSpaceCoefficient_vertex]
    change isInverseImageOpEdge (e ≫ σ)
    have hSrc : edgeVertex e 0 = π.app (op ⦋0⦌) h' :=
      (edge_δ_one e).symm.trans (overVertexEdgeStruct w h').src_eq
    have hTgt : edgeVertex e 1 = w :=
      (edge_δ_zero e).symm.trans (overVertexEdgeStruct w h').tgt_eq
    have hπ : π.app (op ⦋0⦌) h' = χ.app (op ⦋0⦌) (P.hom.app (op ⦋0⦌) h) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := π) (g := χ)) (op ⦋0⦌)) h
    have h₀ : SSet.opObjEquiv (edgeVertex e 0) ∈ LTop.{u}.obj (op ⦋0⦌) := by
      rw [hSrc, hπ]
      exact (SSet.opObjEquiv (b.app (op ⦋0⦌) (P.hom.app (op ⦋0⦌) h))).property
    have h₁ : SSet.opObjEquiv (edgeVertex e 1) ∈ LTop.{u}.obj (op ⦋0⦌) := by
      rw [hTgt, mem_LTop_vertex_iff]
      simpa only [w, categoricalClassifierVertex, Equiv.apply_symm_apply, rawSpacesCoefficientObject]
        using isInfinityTopos_spaces.{u}
    exact (isInverseImageOpEdge_op_catInfinityOpposite_iff e h₀ h₁).2 (hr x)
  let f' : T ⟶ Q'.left := Subcomplex.lift f₀ hMem
  have hf' : f' ≫ Q'.hom = 𝟙 T ≫ b := by
    change f' ≫ (vertexSubcomplex Q.left Pred).ι ≫ Q.hom = _
    rw [Subcomplex.lift_ι_assoc]
    change (r.left ≫ f) ≫ Q.hom = _
    rw [Category.assoc, hSnd, ← Category.assoc, Over.w r]
    rfl
  let t : Over.mk (𝟙 T) ⟶ (Over.pullback b).obj Q' :=
    Over.homMk (pullback.lift f' (𝟙 T) hf') (pullback.lift_snd _ _ _)
  refine ⟨t, ?_⟩
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (pullback.lift f' (𝟙 T) hf' ≫ ((Over.pullback b).map
        (vertexRestrictionInclusion Q Pred)).left) ≫ pullback.fst Q.hom b =
      (r.left ≫ (actualSliceOppositeRepresentableCoefficientMap ψ).left) ≫ pullback.fst Q.hom b
    rw [Category.assoc, show ((Over.pullback b).map (vertexRestrictionInclusion Q Pred)).left ≫
        pullback.fst Q.hom b = pullback.fst Q'.hom b ≫ (vertexSubcomplex Q.left Pred).ι
      from pullback.lift_fst _ _ _, ← Category.assoc, pullback.lift_fst, Subcomplex.lift_ι,
      Category.assoc]
    have hmap : (actualSliceOppositeRepresentableCoefficientMap ψ).left ≫ pullback.fst Q.hom b = f := by
      unfold actualSliceOppositeRepresentableCoefficientMap
      exact pullback.lift_fst _ _ _
    rw [hmap]
  · change (pullback.lift f' (𝟙 T) hf' ≫ ((Over.pullback b).map
        (vertexRestrictionInclusion Q Pred)).left) ≫ pullback.snd Q.hom b =
      (r.left ≫ (actualSliceOppositeRepresentableCoefficientMap ψ).left) ≫ pullback.snd Q.hom b
    rw [Category.assoc, show ((Over.pullback b).map (vertexRestrictionInclusion Q Pred)).left ≫
        pullback.snd Q.hom b = pullback.snd Q'.hom b from pullback.lift_snd _ _ _,
      pullback.lift_snd, Category.assoc]
    have hmap : (actualSliceOppositeRepresentableCoefficientMap ψ).left ≫ pullback.snd Q.hom b =
        P.hom := Over.w (actualSliceOppositeRepresentableCoefficientMap ψ)
    rw [hmap, Over.w r]
    rfl


/-- The inclusion of the inverse-image coefficient section fibration into
the full marked coefficient fibration. -/
def lTopInverseImageCoefficientInclusion (X : SSet.{u + 1}) :
    Over.mk (lTopInverseImageCoeffProj X) ⟶
    Over.mk (MarkedSSet.coefficientProjection
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) lTopMarkedFibration.{u}) :=
  Over.homMk (lTopInverseImageCoeffSub X).ι rfl

/-- A whole-diagram transport of the specified raw marked section through
the matching opposite representable span. The right leg agrees exactly with
the inclusion of the restricted section. -/
@[expose] def HasActualSliceOppositeInverseImageCoefficientTransport
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (s : Over.mk (𝟙 sliceClassifierSpaces.{u}) ⟶
      Over.mk (MarkedSSet.coefficientProjection sliceClassifierSpaces.{u}
        (cartesianClassifierPullback (actualSliceOppositeBase ψ ≫ SSet.opFunctor.map LTop.{u}.ι))))
    : Prop :=
    let B := sliceClassifierSpaces.{u}
    let S := (LTop.{u} : SSet.{u + 2}).op
    let b := actualSliceOppositeBase ψ
    let χ := b ≫ SSet.opFunctor.map LTop.{u}.ι
    let D : SmallQuasicategory.{u + 1} := ⟨spaces.{u}, inferInstance⟩
    let Q := Over.mk (MarkedSSet.coefficientProjection
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op) lTopMarkedFibration.{u})
    let Q' := Over.mk (lTopInverseImageCoeffProj spaces.{u})
    ∃ (r : Over.mk (𝟙 B) ⟶ classifierCoefficientOver χ D),
      SimplicialHomotopicOver (r ≫ classifierCoefficientComparisonOver χ D) s ∧
      ∃ (M : Over S) (f : M ⟶ lTopOppositeRepresentableSpaceCoefficient.{u}) (g : M ⟶ Q)
        (z : Over.mk (𝟙 B) ⟶ (Over.pullback b).obj M) (t : Over.mk (𝟙 B) ⟶ (Over.pullback b).obj Q'),
        RightFibrationPointwiseEquivalence f ∧ RightFibrationPointwiseEquivalence g ∧
        SimplicialHomotopicOver (z ≫ (Over.pullback b).map f)
          (r ≫ actualSliceOppositeRepresentableCoefficientMap ψ) ∧
        z ≫ (Over.pullback b).map g =
          t ≫ (Over.pullback b).map (lTopInverseImageCoefficientInclusion spaces.{u})

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The inverse-image property on the raw marked section ensures that its
whole-diagram transport lies in the opposite inverse-image fibration. -/
theorem exists_actualSliceOppositeInverseImageCoefficient_transport
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (s : Over.mk (𝟙 sliceClassifierSpaces.{u}) ⟶
      Over.mk (MarkedSSet.coefficientProjection sliceClassifierSpaces.{u}
        (cartesianClassifierPullback (actualSliceOppositeBase ψ ≫ SSet.opFunctor.map LTop.{u}.ι))))
    (hs :
      let hZ := cartesianClassifierPullback_rlp (actualSliceOppositeBase ψ ≫ SSet.opFunctor.map LTop.{u}.ι)
      ∀ x : sliceClassifierSpaces.{u} _⦋0⦌,
        PresheafAmbient.PreservesSmallColimits.{u} (coefficientVertexFunctor hZ (s.left.app (op ⦋0⦌) x)) ∧
          IsLeftExact (coefficientVertexFunctor hZ (s.left.app (op ⦋0⦌) x))) :
    HasActualSliceOppositeInverseImageCoefficientTransport ψ s := by
  unfold HasActualSliceOppositeInverseImageCoefficientTransport
  intro B S b χ D Q Q'
  let P := classifierCoefficientOver χ D
  let Z := cartesianClassifierPullback χ
  let hZ := cartesianClassifierPullback_rlp χ
  let p := MarkedSSet.coefficientProjection B Z
  obtain ⟨r, H⟩ := exists_classifierCoefficientSection_homotopicOver χ D s
  let s' := r ≫ classifierCoefficientComparisonOver χ D
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : InnerFibration Z.hom.hom := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1.innerFibration
  have hFiber (x : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor B Z).left : SSet.{u + 2}) _⦋0⦌) :
      (pullback Z.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2})) (p.app (op ⦋0⦌) x))).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  have hr (x : B _⦋0⦌) :
      PresheafAmbient.PreservesSmallColimits.{u} (coefficientVertexFunctor hZ (s'.left.app (op ⦋0⦌) x)) ∧
        IsLeftExact (coefficientVertexFunctor hZ (s'.left.app (op ⦋0⦌) x)) := by
    let v := s'.left.app (op ⦋0⦌) x
    let w := s.left.app (op ⦋0⦌) x
    let := hFiber v
    let := hFiber w
    have hEq : AreEquivalentFunctors (coefficientVertexFunctor hZ v) (coefficientVertexFunctor hZ w) :=
      coefficientVertexFunctor_equivalent_of_homotopicOver hZ H x
    exact ⟨hEq.preservesSmallColimits_iff.2 (hs x).1, hEq.isLeftExact_iff.2 (hs x).2⟩
  obtain ⟨r', hr'⟩ := exists_restriction_actualSliceOppositeRepresentableCoefficient ψ r fun x ↦ by
    have hx := hr x
    exact (inverseImage_coefficient_iff_mem_LTop_overVertexEdge b D isInfinityTopos_spaces.{u}
      (r.left.app (op ⦋0⦌) x)).1 hx
  obtain ⟨R, _⟩ := (rightFibrationZigzag_overcategory_lTopInverseImageCoeff_with_span
    spaces.{u} isInfinityTopos_spaces.{u}).2.1
  obtain ⟨m, t, hL, hR, _⟩ := R.exists_map_transport b r'
  rw [hr'] at hL
  exact ⟨r, H, R.middle, R.left, R.right, m, t, R.leftEquivalence, R.rightEquivalence, hL, hR⟩


set_option backward.isDefEq.respectTransparency false in
private theorem exists_actualSliceOriginalMarkedCoefficientChart
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) :
    let C := spaces.{u}
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let Z := cartesianClassifierPullback (rawSliceCoefficientClassifier ψ)
    ∃ c : U.obj ((ihom (Δ[1] : SSet.{u + 1})).obj C) ⟶ Z.left.obj,
      c ≫ Z.hom.hom = U.map (targetEval C) ∧
        (∀ e : (Δ[1] : SSet.{u + 2}) ⟶ U.obj ((ihom (Δ[1] : SSet.{u + 1})).obj C),
          IsCartesianEdge (U.map (targetEval C)) e → IsCartesianEdge Z.hom.hom (e ≫ c)) ∧
        SimplicialMap.IsCategoricalEquivalence c := by
  intro C U Z
  let χ := rawSliceCoefficientClassifier ψ
  let χ' := oppositeOfClassifier (ψ ≫ LTop.{u}.ι)
  let p := ambientUniversalProjection.{u + 1}.hom
  have hχ : χ ≫ catInfinity.oppositeIso.hom = χ' := by
    simp only [χ, rawSliceCoefficientClassifier, actualSliceOppositeBase, χ', oppositeOfClassifier,
      Functor.map_comp, Category.assoc]
  let e : Z.left.obj ≅ pullback p χ' :=
    oppositeClassifierForgetIso χ ≪≫ pullback.congrHom rfl hχ
  have hsnd : (pullback.congrHom (rfl : p = p) hχ).hom ≫ pullback.snd p χ' =
      pullback.snd p (χ ≫ catInfinity.oppositeIso.hom) := by
    change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
    rw [pullback.lift_snd, Category.comp_id]
  have hE : e.hom ≫ pullback.snd p χ' = Z.hom.hom := by
    dsimp only [e, Iso.trans_hom]
    rw [Category.assoc, hsnd, oppositeClassifierForgetIso_hom_snd]
  have hPull : IsPullback e.hom Z.hom.hom (pullback.snd p χ') (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hE]⟩
  obtain ⟨_, f, hf, hfCart, hfEq⟩ := hψ
  refine ⟨f ≫ e.inv, ?_, ?_, hfEq.comp (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)⟩
  · rw [Category.assoc, ← hE, Iso.inv_hom_id_assoc, hf]
  · intro a ha
    apply isCartesianEdge_of_isPullback hPull
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hfCart _ ha

/-- The actual bivariate Cartesian pullback supplies one inverse-image
coefficient section over the entire marked opposite slice diagram, with the
comparison to its own raw representative. -/
theorem exists_actualSliceOppositeInverseImageCoefficientSection
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) :
    ∃ s, HasActualSliceOppositeInverseImageCoefficientTransport ψ s := by
  let χ := rawSliceCoefficientClassifier ψ
  let Z := cartesianClassifierPullback χ
  let hZ := cartesianClassifierPullback_rlp χ
  obtain ⟨c, hc, hcCart, hcEq⟩ := exists_actualSliceOriginalMarkedCoefficientChart hψ
  obtain ⟨j, l, _, hj₀, hj₁, hl₀, hlp, hl, hlCart, _, _, _⟩ :=
    exists_coherentActualSliceCoefficientSection.{u}
  let m := actualSliceRawCoefficientMarkedFamily hZ c hc hcCart j l hj₀ hlp hlCart
  let s := actualSliceRawCoefficientMarkedSection Z m
  refine ⟨s, exists_actualSliceOppositeInverseImageCoefficient_transport ψ s ?_⟩
  dsimp only
  rintro ⟨k⟩
  exact inverseImage_actualSliceRawCoefficientMarkedSection hZ c hc hcCart hcEq
    j l hj₀ hj₁ hl₀ hlp hl m
    (actualSliceRawCoefficientMarkedFamily_left_hom hZ c hc hcCart j l hj₀ hlp hlCart) k


end
end HigherToposTheory.ToposShape
