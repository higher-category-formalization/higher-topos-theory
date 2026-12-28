module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeCoefficients
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceLiteralCoefficientComparison
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeInverseImage
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeCoefficients
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceLiteralCoefficientComparison
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeInverseImage
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients
import all HigherToposTheory.Chapter5.PresheafOvercategoryEquivalence
import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeIdentityEvaluation
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCompatibleOppositeCoefficientEvaluation
import HigherToposTheory.Chapter7.ToposShape.ActualSliceStrictClassifierMap
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import HigherToposTheory.Chapter2.HFinalInvariance

/-!
# The actual represented source in the opposite inverse-image chart

Literal classifier arrows in the represented source land in the inverse-image
restriction. The same middle map compares their opposite with the associated
restricted marked coefficients over the full space diagram.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v
namespace HigherToposTheory.ToposShape

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem isInfinityTopos_actualSliceRawClassifierCoefficient
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) :
    IsInfinityTopos.{u, u + 1} (actualSliceRawClassifierCoefficient ψ K).1 :=
  let z := SSet.opObjEquiv ((actualSliceOppositeBase ψ).app (op ⦋0⦌)
    (ULift.up K : sliceClassifierSpaces.{u} _⦋0⦌))
  (mem_LTop_vertex_iff z.val).1 z.property

set_option backward.isDefEq.respectTransparency false in
private theorem lTopOpVertex_actualSliceRawClassifierCoefficient
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) :
    lTopOpVertex (actualSliceRawClassifierCoefficient ψ K).1
        (isInfinityTopos_actualSliceRawClassifierCoefficient ψ K) =
      (actualSliceOppositeBase ψ).app (op ⦋0⦌) (ULift.up K) := by
  let x := (actualSliceOppositeBase ψ).app (op ⦋0⦌) (ULift.up K)
  let z := SSet.opObjEquiv x
  let D := actualSliceRawClassifierCoefficient ψ K
  apply SSet.opObjEquiv.injective
  rw [lTopOpVertex, Equiv.apply_symm_apply]
  apply Subtype.ext
  change catInfinity.vertexEquiv.symm (⟨D.1, _⟩ : SmallQuasicategory.{u + 1}) = z.val
  exact Equiv.symm_apply_apply catInfinity.vertexEquiv z.val

/-- The pullback of the categorical coefficient represented by a geometric classifier point after taking opposites. -/
abbrev lTopOppositeRepresentedCoefficientAt
    (w : ((LTop.{u} : SSet.{u + 2}).op) _⦋0⦌) :
    Over (LTop.{u} : SSet.{u + 2}).op :=
  let q := lTopOppositeClassifier.{u}
  let p := simplicialOvercategoryProjection (SSet.const (q.app (op ⦋0⦌) w) :
    (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
  (Over.pullback q).obj (Over.mk p)

private abbrev lTopOppositeRepresentedCoefficientAtPredicate
    (w : ((LTop.{u} : SSet.{u + 2}).op) _⦋0⦌) :
    (lTopOppositeRepresentedCoefficientAt w).left _⦋0⦌ → Prop :=
  let q := lTopOppositeClassifier.{u}
  let c := q.app (op ⦋0⦌) w
  let p := simplicialOvercategoryProjection (SSet.const c :
    (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
  fun x ↦ isInverseImageOpEdge (overVertexEdge c ((pullback.fst p q).app (op ⦋0⦌) x))

set_option backward.isDefEq.respectTransparency false in
/-- The actual classifier point after taking opposites is the point of its opposite categorical coefficient. -/
theorem actualSliceOppositeClassifierPoint_eq
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌) :
    let b := actualSliceOppositeBase ψ
    let k : sliceClassifierSpaces.{u} _⦋0⦌ := ULift.up K
    let D := actualSliceRawClassifierCoefficient ψ K
    categoricalClassifierVertex (oppositeCoefficient D) =
      lTopOppositeClassifier.{u}.app (op ⦋0⦌) (b.app (op ⦋0⦌) k) := by
  intro b k D
  let B := sliceClassifierSpaces.{u}
  let d : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
  let χ := actualSliceRawClassifierDiagram ψ
  let q := lTopOppositeClassifier.{u}
  let σ := classifierOppositeMap.{u + 1}
  have hq : χ ≫ σ = b ≫ q := by
    simp only [χ, σ, actualSliceRawClassifierDiagram, b, q, classifierOppositeMap,
      Functor.map_comp, Category.assoc]
  have h : d ≫ χ ≫ σ = SSet.const (categoricalClassifierVertex (oppositeCoefficient D)) := by
    rw [← Category.assoc, actualSliceRawClassifierPoint_eq]
    exact classifierOppositeMap_coeffPoint D
  rw [hq, show d = SSet.const k from rfl, ← Category.assoc, SSet.const_comp, SSet.const_comp] at h
  have hVertex := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hVertex
  exact hVertex.symm

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem actualSliceRestrictedOppositeSpanWithIso
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌) :
    let w := (actualSliceOppositeBase ψ).app (op ⦋0⦌) (ULift.up K)
    let q := lTopOppositeClassifier.{u}
    let y := q.app (op ⦋0⦌) w
    let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    let Q := lTopOppositeRepresentedCoefficientAt w
    let Pred := lTopOppositeRepresentedCoefficientAtPredicate w
    let X := (actualSliceRawClassifierCoefficient ψ K).1
    ∃ R : RestrictedRightFibrationSpan (vertexRestrictionInclusion Q Pred)
      (lTopInverseImageCoefficientInclusion X),
      ∀ x : R.middle.left _⦋0⦌,
        IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (overVertexEdge y
          ((R.left.left ≫ pullback.fst π q).app (op ⦋0⦌) x))))) →
        categoricalEquivalences (coefficientVertexFunctor rlp_lTopMarkedFibration.{u}
          (R.right.left.app (op ⦋0⦌) x)) := by
  intro w q y π Q Pred X
  let hX := isInfinityTopos_actualSliceRawClassifierCoefficient ψ K
  let H (v : ((LTop.{u} : SSet.{u + 2}).op) _⦋0⦌) : Prop :=
    let a := q.app (op ⦋0⦌) v
    let p := simplicialOvercategoryProjection (SSet.const a : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    ∃ R : RestrictedRightFibrationSpan
      (vertexRestrictionInclusion (lTopOppositeRepresentedCoefficientAt v)
        (lTopOppositeRepresentedCoefficientAtPredicate v)) (lTopInverseImageCoefficientInclusion X),
      ∀ x : R.middle.left _⦋0⦌,
        IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (overVertexEdge a
          ((R.left.left ≫ pullback.fst p q).app (op ⦋0⦌) x))))) →
        categoricalEquivalences (coefficientVertexFunctor rlp_lTopMarkedFibration.{u}
          (R.right.left.app (op ⦋0⦌) x))
  have hH : H (lTopOpVertex X hX) :=
    (rightFibrationZigzag_overcategory_lTopInverseImageCoeff_with_span X hX).2.1
  change H w
  rw [show lTopOpVertex X hX = w from lTopOpVertex_actualSliceRawClassifierCoefficient ψ K] at hH
  exact hH

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialOvercategoryHomEquiv_postcomp_eqToHom
    {K A C D : SSet.{v}} {p : K ⟶ C} {f : C ⟶ D} {q : K ⟶ D}
    (h : p ≫ f = q) (s : A ⟶ simplicialOvercategory p) :
    (simplicialOvercategoryHomEquiv q A (s ≫ simplicialOvercategoryPostcomp p f ≫
      eqToHom (congrArg simplicialOvercategory h))).val =
      (simplicialOvercategoryHomEquiv p A s).val ≫ f := by
  rw [← Category.assoc, simplicialOvercategory_eqToHom_homEquiv h, simplicialOvercategoryHomEquiv_postcomp]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem actualSliceOpposite_raw_projection_eq
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌) :
    let B := sliceClassifierSpaces.{u}
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let d : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let p := simplicialOvercategoryProjection (d ≫ b)
    let q := lTopOppositeClassifier.{u}
    let w := b.app (op ⦋0⦌) k
    let χ := actualSliceRawClassifierDiagram ψ
    let D := actualSliceRawClassifierCoefficient ψ K
    let χ' := χ ≫ classifierOppositeMap
    let w' := categoricalClassifierVertex (oppositeCoefficient D)
    let p' := simplicialOvercategoryProjection (SSet.const w' : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    let m := actualSliceClassifierForgetToRawCoefficient ψ K ≫ classifierCoefficientOppositeMap χ D
    let h := actualSliceOppositeClassifierPoint_eq ψ K
    let t := eqToHom (congrArg (fun y : (catInfinity.{u + 1}.op) _⦋0⦌ ↦
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)) h)
    let e := congrArg (· ≫ q) (SSet.const_comp k b) |>.trans (SSet.const_comp w q)
    m.left ≫ pullback.fst p' χ' ≫ t = pullback.fst p b ≫
      simplicialOvercategoryPostcomp (d ≫ b) q ≫ eqToHom (congrArg simplicialOvercategory e) := by
  intro B b k d p q w χ D χ' w' p' m h t e
  let v := SSet.opFunctor.map LTop.{u}.ι
  let σ := classifierOppositeMap.{u + 1}
  let c := categoricalClassifierVertex D
  let p₀ := simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
  let g := actualSliceClassifierForgetToRawCoefficient ψ K
  let G := classifierCoefficientOppositeMap χ D
  let e₀ : (d ≫ b) ≫ v = SSet.const c :=
    (Category.assoc _ _ _).trans (actualSliceRawClassifierPoint_eq ψ K)
  let e₁ := classifierOppositeMap_coeffPoint D
  let f₀ := simplicialOvercategoryPostcomp (d ≫ b) v ≫ eqToHom (congrArg simplicialOvercategory e₀)
  let f₁ := simplicialOvercategoryPostcomp (SSet.const c) σ ≫ eqToHom (congrArg simplicialOvercategory e₁)
  have hq : v ≫ σ = q := by
    unfold v σ q classifierOppositeMap lTopOppositeClassifier
    exact (SSet.opFunctor.map_comp _ _).symm
  have h₀ : g.left ≫ pullback.fst p₀ χ = pullback.fst p b ≫ f₀ := pullback.lift_fst _ _ _
  have h₁ : G.left ≫ pullback.fst p' χ' = pullback.fst p₀ χ ≫ f₁ := pullback.lift_fst _ _ _
  have h₂ : m.left ≫ pullback.fst p' χ' ≫ t = ((pullback.fst p b ≫ f₀) ≫ f₁) ≫ t := by
    change (g.left ≫ G.left) ≫ pullback.fst p' χ' ≫ t = _
    simp only [Category.assoc, ← Category.assoc G.left, h₁, ← Category.assoc g.left, h₀]
  rw [h₂]
  apply (simplicialOvercategoryHomEquiv (SSet.const (q.app (op ⦋0⦌) w)) _).injective
  apply Subtype.ext
  have eh : (SSet.const w' : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op) =
      SSet.const (q.app (op ⦋0⦌) w) := congrArg SSet.const h
  change (simplicialOvercategoryHomEquiv _ _ (_ ≫ eqToHom (congrArg simplicialOvercategory eh))).val = _
  rw [simplicialOvercategory_eqToHom_homEquiv eh, simplicialOvercategoryHomEquiv_postcomp_eqToHom e,
    simplicialOvercategoryHomEquiv_postcomp_eqToHom e₁, simplicialOvercategoryHomEquiv_postcomp_eqToHom e₀,
    Category.assoc, hq]

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialOvercategoryPostcomp_source_eqToHom
    {K X Y : SSet.{v}} {x y : K ⟶ X} (h : x = y) (f : X ⟶ Y) :
    eqToHom (congrArg simplicialOvercategory h) ≫ simplicialOvercategoryPostcomp y f =
      simplicialOvercategoryPostcomp x f ≫
        eqToHom (congrArg simplicialOvercategory (congrArg (· ≫ f) h)) := by
  subst y
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem exists_literalRestrictedCoefficientPostcompAt
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌) :
    HasLTopRestrictedCoefficientPostcompAt ((actualSliceOppositeBase ψ).app (op ⦋0⦌) (ULift.up K)) := by
  rw [← lTopOpVertex_actualSliceRawClassifierCoefficient ψ K]
  exact (rightFibrationZigzag_overcategory_lTopInverseImageCoeff_with_span _
    (isInfinityTopos_actualSliceRawClassifierCoefficient ψ K)).2.2

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_actualSliceLiteralRestrictedLeg
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌) :
    let B := sliceClassifierSpaces.{u}
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let d : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let p := simplicialOvercategoryProjection (d ≫ b)
    let P := (Over.pullback b).obj (Over.mk p)
    let q := lTopOppositeClassifier.{u}
    let w := b.app (op ⦋0⦌) k
    let Q := lTopOppositeRepresentedCoefficientAt w
    let Pred := lTopOppositeRepresentedCoefficientAtPredicate w
    let Q' := Over.mk ((vertexSubcomplex Q.left Pred).ι ≫ Q.hom)
    let χ := actualSliceRawClassifierDiagram ψ
    let D := actualSliceRawClassifierCoefficient ψ K
    let χ' := χ ≫ classifierOppositeMap
    let w' := categoricalClassifierVertex (oppositeCoefficient D)
    let p' := simplicialOvercategoryProjection (SSet.const w' : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    let m := actualSliceClassifierForgetToRawCoefficient ψ K ≫ classifierCoefficientOppositeMap χ D
    let h := actualSliceOppositeClassifierPoint_eq ψ K
    let t := eqToHom (congrArg (fun y : (catInfinity.{u + 1}.op) _⦋0⦌ ↦
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)) h)
    let π := simplicialOvercategoryProjection (SSet.const (q.app (op ⦋0⦌) w) : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    ∃ F : P ⟶ (Over.pullback b).obj Q',
      RightFibrationPointwiseEquivalence F ∧
      (F ≫ (Over.pullback b).map (vertexRestrictionInclusion Q Pred)).left ≫
        pullback.fst Q.hom b ≫ pullback.fst π q = m.left ≫ pullback.fst p' χ' ≫ t := by
  intro B b k d p P q w Q Pred Q' χ D χ' w' p' m h t π
  let S := (LTop.{u} : SSet.{u + 2}).op
  let U := Over.pullback b
  let d₀ : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const w
  have hd : d ≫ b = d₀ := SSet.const_comp k b
  let p₀ := simplicialOvercategoryProjection d₀
  let E : Over.mk p ≅ Over.mk p₀ :=
    Over.isoMk (eqToIso (congrArg simplicialOvercategory hd))
      (simplicialOvercategory_eqToHom_projection hd)
  obtain ⟨f, hf, hfe⟩ := exists_literalRestrictedCoefficientPostcompAt ψ K
  let F : P ⟶ U.obj Q' := (U.mapIso E).hom ≫ U.map f
  let : S.Quasicategory := quasicategory_op (X := (LTop.{u} : SSet.{u + 2}))
  have h₀ : rightFibrations (Over.mk p).hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have h₁ : rightFibrations (Over.mk p₀).hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  obtain ⟨R, _⟩ := actualSliceRestrictedOppositeSpanWithIso ψ K
  have h₂ : rightFibrations Q'.hom := R.restrictedSourceRightFibration
  have hPull {A : Over S} (hA : rightFibrations A.hom) : rightFibrations (U.obj A).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hA
  have hpw : RightFibrationPointwiseEquivalence F :=
    rightFibrationPointwiseEquivalence_comp (hPull h₀) (hPull h₁) (hPull h₂)
      (rightFibrationPointwiseEquivalence_of_iso (U.mapIso E))
      (rightFibrationPointwiseEquivalence_baseChange b h₁ h₂ hf)
  refine ⟨F, hpw, ?_⟩
  let i := vertexRestrictionInclusion Q Pred
  have hpull {A C : Over S} (j : A ⟶ C) :
      (U.map j).left ≫ pullback.fst C.hom b = pullback.fst A.hom b ≫ j.left :=
    pullback.lift_fst _ _ _
  have hF : F ≫ U.map i = U.map (E.hom ≫ f ≫ i) := by
    simp only [F, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  have hE : E.hom.left = eqToHom (congrArg simplicialOvercategory hd) := rfl
  have hCast : (E.hom ≫ f ≫ i).left ≫ pullback.fst π q =
      simplicialOvercategoryPostcomp (d ≫ b) q ≫ eqToHom (congrArg simplicialOvercategory
        ((congrArg (· ≫ q) hd).trans (SSet.const_comp w q))) := by
    change (E.hom.left ≫ (f ≫ i).left) ≫ pullback.fst π q = _
    rw [Category.assoc, hfe, hE, ← Category.assoc, simplicialOvercategoryPostcomp_source_eqToHom hd q,
      Category.assoc, eqToHom_trans]
  rw [← Category.assoc, hF, hpull, Category.assoc, hCast]
  exact (actualSliceOpposite_raw_projection_eq ψ K).symm

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isIso_overVertexEdge_of_homotopicOver_representedBaseChange
    {S T : SSet.{u + 2}} (q : S ⟶ catInfinity.{u + 1}.op)
    (y : catInfinity.{u + 1}.op _⦋0⦌) (b : T ⟶ S)
    (P : Over T) :
    let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    let Q := (Over.pullback q).obj (Over.mk π)
    let W := (Over.pullback b).obj Q
    ∀ {f g : P ⟶ W}, SimplicialHomotopicOver f g → ∀ x : P.left _⦋0⦌,
      let J (h : P ⟶ W) :=
        IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (overVertexEdge y
          ((h.left ≫ pullback.fst Q.hom b ≫ pullback.fst π q).app (op ⦋0⦌) x)))))
      J f ↔ J g := by
  intro π Q W f g H x J
  obtain ⟨H, hH⟩ := H
  let A := (Δ[1] : SSet.{u + 2})
  let E := IntervalCorrespondence.intervalEdge x ≫ H.h
  let E' := E ≫ pullback.fst Q.hom b
  let e := SSet.yonedaEquiv E'
  let w := b.app (op ⦋0⦌) (P.hom.app (op ⦋0⦌) x)
  have hE : E' ≫ Q.hom = SSet.const w := by
    have hH' : H.h ≫ pullback.snd Q.hom b = fst P.left A ≫ P.hom := hH
    have hInt : IntervalCorrespondence.intervalEdge x ≫ fst P.left A = SSet.const x :=
      lift_fst _ _
    calc
      E' ≫ Q.hom = IntervalCorrespondence.intervalEdge x ≫
          (H.h ≫ pullback.snd Q.hom b) ≫ b := by
        simp only [E', E, Category.assoc, pullback.condition]
      _ = (IntervalCorrespondence.intervalEdge x ≫ fst P.left A) ≫ P.hom ≫ b := by
        rw [hH']
        simp only [Category.assoc]
      _ = SSet.const w := by rw [hInt, ← Category.assoc, SSet.const_comp, SSet.const_comp]
  have hs : Q.left.δ 1 e = (f.left ≫ pullback.fst Q.hom b).app (op ⦋0⦌) x := by
    have hFace : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 2}) ⟶ A) ≫
        IntervalCorrespondence.intervalEdge x = (SSet.const x : Δ[0] ⟶ P.left) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [IntervalCorrespondence.intervalEdge, SSet.ι₀, SSet.comp_const, stdSimplex.δ_one_eq_const]
    have h : stdSimplex.δ (1 : Fin 2) ≫ E' =
        SSet.const ((f.left ≫ pullback.fst Q.hom b).app (op ⦋0⦌) x) := by
      have h' : stdSimplex.δ (1 : Fin 2) ≫ E =
          SSet.const (f.left.app (op ⦋0⦌) x) := by
        change stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge x ≫ H.h = _
        rw [← Category.assoc, hFace, Category.assoc, H.h₀, SSet.const_comp]
      rw [show E' = E ≫ pullback.fst Q.hom b from rfl, ← Category.assoc, h', SSet.const_comp]
      rfl
    change Q.left.δ 1 (SSet.yonedaEquiv E') = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, h, SSet.yonedaEquiv_const]
  have ht : Q.left.δ 0 e = (g.left ≫ pullback.fst Q.hom b).app (op ⦋0⦌) x := by
    have hFace : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 2}) ⟶ A) ≫
        IntervalCorrespondence.intervalEdge x = (SSet.const x : Δ[0] ⟶ P.left) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [IntervalCorrespondence.intervalEdge, SSet.ι₁, SSet.comp_const, stdSimplex.δ_zero_eq_const]
    have h : stdSimplex.δ (0 : Fin 2) ≫ E' =
        SSet.const ((g.left ≫ pullback.fst Q.hom b).app (op ⦋0⦌) x) := by
      have h' : stdSimplex.δ (0 : Fin 2) ≫ E =
          SSet.const (g.left.app (op ⦋0⦌) x) := by
        change stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge x ≫ H.h = _
        rw [← Category.assoc, hFace, Category.assoc, H.h₁, SSet.const_comp]
      rw [show E' = E ≫ pullback.fst Q.hom b from rfl, ← Category.assoc, h', SSet.const_comp]
      rfl
    change Q.left.δ 0 (SSet.yonedaEquiv E') = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, h, SSet.yonedaEquiv_const]
  have hId : (Edge.id w).edge = SSet.yonedaEquiv (SSet.const w : A ⟶ S) := by
    rw [Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  have hEq : Q.hom.app (op ⦋1⦌) e = (Edge.id w).edge := by
    change Q.hom.app (op ⦋1⦌) (SSet.yonedaEquiv E') = _
    rw [← SSet.yonedaEquiv_comp, hE, hId]
  have hSrc : Q.hom.app (op ⦋0⦌) (Q.left.δ 1 e) = w := by
    have hn := NatTrans.naturality_apply Q.hom (SimplexCategory.δ (1 : Fin 2)).op e
    change Q.hom.app (op ⦋0⦌) (Q.left.δ 1 e) = S.δ 1 (Q.hom.app (op ⦋1⦌) e) at hn
    rw [hn, hEq]
    exact (Edge.id w).src_eq
  have hDeg : Q.hom.app (op ⦋1⦌) e = Q.hom.app (op ⦋1⦌) (Q.left.σ 0 (Q.left.δ 1 e)) := by
    have hn := NatTrans.naturality_apply Q.hom (SimplexCategory.σ (0 : Fin 1)).op (Q.left.δ 1 e)
    change Q.hom.app (op ⦋1⦌) (Q.left.σ 0 (Q.left.δ 1 e)) =
      S.σ 0 (Q.hom.app (op ⦋0⦌) (Q.left.δ 1 e)) at hn
    rw [hn, hSrc, hEq]
    rfl
  have hx := isIso_mapped_overVertexEdge_pullback_overcategory_fiber_edge q y e hDeg
  let J' (v : Q.left _⦋0⦌) := IsIso (HomotopyCategory.homMk
    (Edge.mk' (SSet.yonedaEquiv (overVertexEdge y ((pullback.fst π q).app (op ⦋0⦌) v)))))
  change (J' (Q.left.δ 1 e) ↔ J' (Q.left.δ 0 e)) at hx
  rw [hs, ht] at hx
  exact hx

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem literal_actualSliceOppositeTransport_identity
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌) :
    let B := sliceClassifierSpaces.{u}
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let d : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let p := simplicialOvercategoryProjection (d ≫ b)
    let P := (Over.pullback b).obj (Over.mk p)
    let q := lTopOppositeClassifier.{u}
    let w := b.app (op ⦋0⦌) k
    let y := q.app (op ⦋0⦌) w
    let Q := lTopOppositeRepresentedCoefficientAt w
    let χ := actualSliceRawClassifierDiagram ψ
    let D := actualSliceRawClassifierCoefficient ψ K
    let χ' := χ ≫ classifierOppositeMap
    let w' := categoricalClassifierVertex (oppositeCoefficient D)
    let p' := simplicialOvercategoryProjection (SSet.const w' : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    let m := actualSliceClassifierForgetToRawCoefficient ψ K ≫ classifierCoefficientOppositeMap χ D
    let h := actualSliceOppositeClassifierPoint_eq ψ K
    let t := eqToHom (congrArg (fun a : (catInfinity.{u + 1}.op) _⦋0⦌ ↦
      simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)) h)
    let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    let u := (actualSliceClassifierSliceMap ψ K).left.app (op ⦋0⦌) (overcategoryVertex (Edge.id k))
    ∀ (f : P ⟶ (Over.pullback b).obj Q),
      f.left ≫ pullback.fst Q.hom b ≫ pullback.fst π q = m.left ≫ pullback.fst p' χ' ≫ t →
      ((f.left ≫ pullback.fst Q.hom b ≫ pullback.fst π q).app (op ⦋0⦌) u) =
        overcategoryVertex (Edge.id y) := by
  intro B b k d p P q w y Q χ D χ' w' p' m h t π u f hf
  let A := (Δ[0] : SSet.{u + 2})
  let i := actualSliceClassifierSliceMap ψ K
  let w₀ := categoricalClassifierVertex D
  let p₀ := simplicialOvercategoryProjection (SSet.const w₀ : A ⟶ catInfinity.{u + 1}.op)
  let v := (i ≫ actualSliceClassifierForgetToRawCoefficient ψ K).left.app (op ⦋0⦌)
    (overcategoryVertex (Edge.id k))
  have hv : (pullback.fst p₀ χ).app (op ⦋0⦌) v = overcategoryVertex (Edge.id w₀) :=
    actualSliceClassifierSliceMap_comp_forget_identity_fst ψ K
  have hOpp := classifierCoefficientOppositeMap_identity χ D v hv
  have hOpp' : (pullback.fst p' χ').app (op ⦋0⦌) (m.left.app (op ⦋0⦌) u) =
      overcategoryVertex (Edge.id w') := hOpp
  have hCast {y₀ y₁ : (catInfinity.{u + 1}.op) _⦋0⦌} (h : y₀ = y₁) :
      (eqToHom (congrArg (fun a : (catInfinity.{u + 1}.op) _⦋0⦌ ↦
        simplicialOvercategory (SSet.const a : A ⟶ catInfinity.{u + 1}.op)) h)).app (op ⦋0⦌)
        (overcategoryVertex (Edge.id y₀)) = overcategoryVertex (Edge.id y₁) := by
    subst y₁
    simp
  have hh := congrArg (fun a : P.left ⟶ simplicialOvercategory (SSet.const y : A ⟶ catInfinity.{u + 1}.op) ↦
    a.app (op ⦋0⦌) u) hf
  refine hh.trans ?_
  change t.app (op ⦋0⦌) ((pullback.fst p' χ').app (op ⦋0⦌) (m.left.app (op ⦋0⦌) u)) = _
  rw [hOpp']
  exact hCast h

/-- A comparison of the full represented source with the opposite marked inverse-image
coefficient. The left comparison has the literal opposite classifier arrow coordinate,
and the right comparison is the inclusion of the restricted map. Both use one middle
map over the original space diagram. The map to the restricted marked coefficient
is a pointwise equivalence, and the marked functor at its literal identity is a
categorical equivalence. -/
@[expose] def HasActualSliceOppositeRepresentedClassifierTransport
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) : Prop :=
    let S := (LTop.{u} : SSet.{u + 2}).op
    let B := sliceClassifierSpaces.{u}
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let d : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let P := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (d ≫ b)))
    let q := lTopOppositeClassifier.{u}
    let w := b.app (op ⦋0⦌) k
    let y := q.app (op ⦋0⦌) w
    let Q := lTopOppositeRepresentedCoefficientAt w
    let χ := actualSliceRawClassifierDiagram ψ
    let D := actualSliceRawClassifierCoefficient ψ K
    let X := D.1
    let Q' := Over.mk (MarkedSSet.coefficientProjection
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) lTopMarkedFibration.{u})
    let χ' := χ ≫ classifierOppositeMap
    let w' := categoricalClassifierVertex (oppositeCoefficient D)
    let p' := simplicialOvercategoryProjection (SSet.const w' : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    let m := actualSliceClassifierForgetToRawCoefficient ψ K ≫ classifierCoefficientOppositeMap χ D
    let h := actualSliceOppositeClassifierPoint_eq ψ K
    let t := eqToHom (congrArg (fun y : (catInfinity.{u + 1}.op) _⦋0⦌ ↦
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)) h)
    let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    let u := (actualSliceClassifierSliceMap ψ K).left.app (op ⦋0⦌) (overcategoryVertex (Edge.id k))
    ∃ (f : P ⟶ (Over.pullback b).obj Q) (M : Over S) (g₀ : M ⟶ Q) (g₁ : M ⟶ Q')
      (z : P ⟶ (Over.pullback b).obj M)
      (s : P ⟶ (Over.pullback b).obj (Over.mk (lTopInverseImageCoeffProj X))),
      let v := ((s ≫ (Over.pullback b).map (lTopInverseImageCoefficientInclusion X)).left ≫
        pullback.fst Q'.hom b).app (op ⦋0⦌) u
      f.left ≫ pullback.fst Q.hom b ≫ pullback.fst π q = m.left ≫ pullback.fst p' χ' ≫ t ∧
      rightFibrations M.hom ∧ RightFibrationPointwiseEquivalence g₀ ∧ RightFibrationPointwiseEquivalence g₁ ∧
      SimplicialHomotopicOver (z ≫ (Over.pullback b).map g₀) f ∧
      z ≫ (Over.pullback b).map g₁ = s ≫ (Over.pullback b).map (lTopInverseImageCoefficientInclusion X) ∧
      RightFibrationPointwiseEquivalence s ∧
      categoricalEquivalences (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v)

set_option maxHeartbeats 1050000 in
set_option backward.isDefEq.respectTransparency false in
/-- The entire actual represented source transports through the inverse-image
restriction of the opposite coefficient comparison span. -/
theorem exists_actualSliceOppositeRepresentedClassifier_transport
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) :
    HasActualSliceOppositeRepresentedClassifierTransport ψ K := by
  unfold HasActualSliceOppositeRepresentedClassifierTransport
  intro S B b k d P q w y Q χ D X Q' χ' w' p' m h t π u
  obtain ⟨R, hMatch⟩ := actualSliceRestrictedOppositeSpanWithIso ψ K
  obtain ⟨F, hFpw, hF⟩ := exists_actualSliceLiteralRestrictedLeg ψ K
  obtain ⟨z, s, hL, hR, hs⟩ := R.exists_map_transport b F
  let f := F ≫ (Over.pullback b).map (vertexRestrictionInclusion Q
    (lTopOppositeRepresentedCoefficientAtPredicate w))
  let : S.Quasicategory := quasicategory_op (X := (LTop.{u} : SSet.{u + 2}))
  let : catInfinity.{u + 1}.op.Quasicategory := quasicategory_op
  have hP : rightFibrations P.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have hQ' : rightFibrations (lTopInverseImageCoeffProj X) :=
    rightFibrations_lTopInverseImageCoeffProj X (isInfinityTopos_actualSliceRawClassifierCoefficient ψ K)
  refine ⟨f, R.middle, R.left, R.right, z, s, hF, R.middleRightFibration, R.leftEquivalence,
    R.rightEquivalence, hL, hR, hs hP hQ' hFpw, ?_⟩
  have hι := literal_actualSliceOppositeTransport_identity ψ K f hF
  have hi : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (overVertexEdge y
      ((f.left ≫ pullback.fst Q.hom b ≫ pullback.fst π q).app (op ⦋0⦌) u))))) := by
    rw [hι]
    rw [overVertexEdge, simplicialOvercategoryVertexEquiv_overcategoryVertex, Iso.inv_hom_id_assoc,
      Equiv.apply_symm_apply]
    exact isIso_homMk_edgeMk'_id y
  have hj := (isIso_overVertexEdge_of_homotopicOver_representedBaseChange q y b P hL u).2 hi
  let U := Over.pullback b
  have hp {A C : Over S} (j : A ⟶ C) :
      (U.map j).left ≫ pullback.fst C.hom b = pullback.fst A.hom b ≫ j.left :=
    pullback.lift_fst _ _ _
  let x := (z.left ≫ pullback.fst R.middle.hom b).app (op ⦋0⦌) u
  have hLeftProj : (z ≫ U.map R.left).left ≫ pullback.fst Q.hom b ≫ pullback.fst π q =
      (z.left ≫ pullback.fst R.middle.hom b) ≫ R.left.left ≫ pullback.fst π q := by
    change (z.left ≫ (U.map R.left).left) ≫ _ = _
    rw [Category.assoc, ← Category.assoc (U.map R.left).left, hp, Category.assoc, Category.assoc]
  change IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (overVertexEdge y
    (((z ≫ U.map R.left).left ≫ pullback.fst Q.hom b ≫ pullback.fst π q).app (op ⦋0⦌) u))))) at hj
  rw [hLeftProj] at hj
  have hCat := hMatch x hj
  have hRightProj : (z ≫ U.map R.right).left ≫ pullback.fst Q'.hom b =
      (z.left ≫ pullback.fst R.middle.hom b) ≫ R.right.left := by
    change (z.left ≫ (U.map R.right).left) ≫ _ = _
    rw [Category.assoc, hp, Category.assoc]
  let j := lTopInverseImageCoefficientInclusion X
  let v := ((s ≫ U.map j).left ≫ pullback.fst Q'.hom b).app (op ⦋0⦌) u
  have hv : v = R.right.left.app (op ⦋0⦌) x := by
    have hImage := congrArg (fun a : P ⟶ U.obj Q' ↦
      (a.left ≫ pullback.fst Q'.hom b).app (op ⦋0⦌) u) hR
    rw [hRightProj] at hImage
    exact hImage.symm
  change categoricalEquivalences (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v)
  rwa [hv]

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Along a pointwise equivalence to the restricted marked inverse-image
coefficient, the literal classifier map is a pointwise equivalence exactly
when the image of its identity vertex is final. -/
theorem rightFibrationPointwiseEquivalence_actualSliceClassifierSliceMap_iff_isFinal_markedImage
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌) :
    let B := sliceClassifierSpaces.{u}
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let d : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let P := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (d ≫ b)))
    let X := (actualSliceRawClassifierCoefficient ψ K).1
    let Q := (Over.pullback b).obj (Over.mk (lTopInverseImageCoeffProj X))
    let f := actualSliceClassifierSliceMap ψ K
    ∀ s : P ⟶ Q, RightFibrationPointwiseEquivalence s →
      (RightFibrationPointwiseEquivalence f ↔
        IsFinal Q.left ((f ≫ s).left.app (op ⦋0⦌) (overcategoryVertex (Edge.id k)))) := by
  intro B b k d P X Q f s hs
  let v := overcategoryVertex (Edge.id k)
  let S₀ := Over.mk (simplicialOvercategoryProjection d)
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((LTop.{u} : SSet.{u + 2}).op).Quasicategory := quasicategory_op
  have h₀ : rightFibrations S₀.hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hP : rightFibrations P.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have hQ : rightFibrations Q.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    (rightFibrations_lTopInverseImageCoeffProj X (isInfinityTopos_actualSliceRawClassifierCoefficient ψ K))
  let : InnerFibration P.hom := ⟨rightFibrations_le_innerFibrations _ hP⟩
  let : InnerFibration Q.hom := ⟨rightFibrations_le_innerFibrations _ hQ⟩
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory d
  let : P.left.Quasicategory := quasicategory_of_innerFibration P.hom
  let : Q.left.Quasicategory := quasicategory_of_innerFibration Q.hom
  have hE := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence s hP hQ).1 hs
  have hFin : IsFinal P.left (f.left.app (op ⦋0⦌) v) ↔
      IsFinal Q.left ((f ≫ s).left.app (op ⦋0⦌) v) := by
    let w := f.left.app (op ⦋0⦌) v
    change IsFinal P.left w ↔ IsFinal Q.left (s.left.app (op ⦋0⦌) w)
    exact ((SimplicialMap.isHFinal_iff_isFinal w).symm.trans
      (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hE w).symm).trans
      (SimplicialMap.isHFinal_iff_isFinal _)
  refine ⟨fun hf ↦ hFin.1 ?_, fun h ↦
    rightFibrationPointwiseEquivalence_actualSliceClassifierSliceMap_of_isFinal_identity_image ψ K (hFin.2 h)⟩
  have hfE := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence f h₀ hP).1 hf
  exact (SimplicialMap.isHFinal_iff_isFinal _).1
    ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hfE v).2
      ((SimplicialMap.isHFinal_iff_isFinal v).2 (isFinal_overcategoryVertex_id k)))

set_option backward.isDefEq.respectTransparency false in
private theorem exists_identityChart_alignment
    {I D₀ D₁ D₂ W₀ W₁ W₂ : SSet.{u}}
    [D₀.Quasicategory] [W₁.Quasicategory] [W₂.Quasicategory]
    (e : I ⟶ D₀) (r : D₀ ⟶ D₁) (F : D₁ ⟶ W₁) (E : D₀ ⟶ D₂) (G : D₂ ⟶ W₂)
    (α : I ⟶ W₀) (J : W₀ ⟶ W₁)
    (hr : categoricalEquivalences r) (hF : categoricalEquivalences F)
    (hE : categoricalEquivalences E) (hG : categoricalEquivalences G) (hJ : categoricalEquivalences J)
    (H : AreHomotopic (e ≫ r ≫ F) (α ≫ J)) :
    ∃ J' : W₀ ⟶ W₂, categoricalEquivalences J' ∧ AreHomotopic (e ≫ E ≫ G) (α ≫ J') := by
  obtain ⟨a, ha, h⟩ := exists_categoricalEquivalence_compatible_with_two_charts (r ≫ F) (E ≫ G)
    (categoricalEquivalences.comp_mem _ _ hr hF) (categoricalEquivalences.comp_mem _ _ hE hG)
  refine ⟨J ≫ a, categoricalEquivalences.comp_mem _ _ hJ ha, ?_⟩
  have h₀ := h.symm.comp_left e
  have h₁ := H.comp_right a
  simp only [Category.assoc] at h₀ h₁
  exact h₀.trans h₁

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compare the same opposite coefficient arrow with the canonical slice
arrow in the chart supplied by the exact restricted marked transport. -/
theorem exists_actualSliceExactMarkedCanonicalChart
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌)
    {A W W' : SSet.{u + 2}} [W'.Quasicategory]
    (e : A ⟶ catInfinity.lift (actualSliceRawClassifierCoefficient ψ K))
    (F' : catInfinity.lift (oppositeCoefficient (actualSliceRawClassifierCoefficient ψ K)) ⟶ W')
    (α : A ⟶ W)
    (r : (catInfinity.lift (actualSliceRawClassifierCoefficient ψ K)).op ⟶
      catInfinity.lift (oppositeCoefficient (actualSliceRawClassifierCoefficient ψ K)))
    (J : W.op ⟶ W') (hF' : categoricalEquivalences F') (hr : categoricalEquivalences r)
    (hJ : categoricalEquivalences J)
    (h : AreHomotopic (SSet.opFunctor.map e ≫ r ≫ F') (SSet.opFunctor.map α ≫ J)) :
    let B := sliceClassifierSpaces.{u}
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let d : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let P := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (d ≫ b)))
    let D := actualSliceRawClassifierCoefficient ψ K
    let X := D.1
    let Z := lTopMarkedFibration.{u}
    let p := MarkedSSet.coefficientProjection ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) Z
    let Q := (Over.pullback b).obj (Over.mk (lTopInverseImageCoeffProj X))
    let j := lTopInverseImageCoefficientInclusion X
    let u := (actualSliceClassifierSliceMap ψ K).left.app (op ⦋0⦌) (overcategoryVertex (Edge.id k))
    ∀ s : P ⟶ Q,
      let v := ((s ≫ (Over.pullback b).map j).left ≫ pullback.fst p b).app (op ⦋0⦌) u
      let G := coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v
      let V := pullback Z.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2})) (p.app (op ⦋0⦌) v))
      categoricalEquivalences G →
      ∃ J' : W.op ⟶ V, categoricalEquivalences J' ∧
        AreHomotopic (SSet.opFunctor.map e ≫ (uliftOpIso X).inv ≫ G) (SSet.opFunctor.map α ≫ J') := by
  intro B b k d P D X Z p Q j u s v G V hG
  let : (catInfinity.lift D).Quasicategory := (quasicategory_ulift_iff _).2 D.2
  let : (catInfinity.lift D).op.Quasicategory := quasicategory_op
  let : InnerFibration Z.hom.hom := isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
  let : V.Quasicategory := quasicategory_of_innerFibration (pullback.snd Z.hom.hom _)
  exact exists_identityChart_alignment (SSet.opFunctor.map e) r F' (uliftOpIso X).inv G
    (SSet.opFunctor.map α) J hr hF' (categoricalEquivalences.of_isIso _) hG hJ h

end
end HigherToposTheory.ToposShape
