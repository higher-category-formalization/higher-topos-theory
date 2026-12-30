module

public import HigherToposTheory.Chapter5.ArrowMappingFamilies
import all HigherToposTheory.Chapter5.ArrowTriangleFamilies
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import HigherToposTheory.Chapter5.CompactDiagramShapes

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C T : SSet.{u}} (f g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C)

private abbrev longArrow :=
  arrowFamilyArrow (f ≫ arrowEndCotensor C 0) (g ≫ arrowEndCotensor C 1)

private theorem upperLongHorn_condition :
    longArrow f g ≫ arrowEndCotensor C 1 =
      ((mappingSquareLong f g).hom ≫ g) ≫ arrowEndCotensor C 1 :=
  (arrowFamilyArrow_target _ _).trans (Category.assoc _ _ _).symm

private def upperLongHorn :
    (mappingSquareLong f g).left ⟶ (ihom (horn.{u} 2 2 : SSet.{u})).obj C :=
  (isPullback_pre_of_isPushout horn₂₂.isPushout C).lift (longArrow f g)
    ((mappingSquareLong f g).hom ≫ g) (upperLongHorn_condition f g)

private theorem upperLongHorn_diagonal :
    upperLongHorn f g ≫ (pre horn₂₂.ι₀₂).app C = longArrow f g :=
  (isPullback_pre_of_isPushout horn₂₂.isPushout C).lift_fst _ _ _

private theorem upperLongHorn_row :
    upperLongHorn f g ≫ (pre horn₂₂.ι₁₂).app C = (mappingSquareLong f g).hom ≫ g :=
  (isPullback_pre_of_isPushout horn₂₂.isPushout C).lift_snd _ _ _

private theorem cotensorRestrict_outer_diag :
    (pre (horn.{u} 2 2).ι).app C ≫ (pre horn₂₂.ι₀₂).app C = (pre (stdSimplex.δ (1 : Fin 3))).app C :=
  (pre_triangle_comp _ _).trans
    (congrArg (fun k ↦ (pre k).app C) (horn.ι_ι _ _ _))

private theorem cotensorRestrict_outer_row :
    (pre (horn.{u} 2 2).ι).app C ≫ (pre horn₂₂.ι₁₂).app C = (pre (stdSimplex.δ (0 : Fin 3))).app C :=
  (pre_triangle_comp _ _).trans
    (congrArg (fun k ↦ (pre k).app C) (horn.ι_ι _ _ _))

private theorem triangleShortMiddle :
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
  apply yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases j
  rfl

private theorem isPullback_mappingSquareUpperToLong :
    IsPullback (mappingSquareUpperToLong f g).left (mappingSquareUpperTriangle f g)
      (upperLongHorn f g) ((pre (horn.{u} 2 2).ι).app C) := by
  let m := (mappingSquareUpperToLong f g).left
  let t := mappingSquareUpperTriangle f g
  let k := upperLongHorn f g
  let p := (pre (horn.{u} 2 2).ι).app C
  let D := mappingSquareLong f g
  let U := mappingSquareUpper f g
  let E := mappingSquareLeft f g
  let e := arrowFamilyArrow (f ≫ arrowEndCotensor C 0) (g ≫ arrowEndCotensor C 0)
  let s₀ := (pre (stdSimplex.δ (2 : Fin 3))).app C
  let s₁ := (pre (stdSimplex.δ (0 : Fin 3))).app C
  let z := (pre (stdSimplex.δ (1 : Fin 3))).app C
  have hm : m ≫ D.hom = U.hom ≫ E.hom := Over.w (mappingSquareUpperToLong f g)
  have ht₀ : t ≫ s₀ = U.hom ≫ e := triangleFillersTriangle_start _ _ _
  have ht₁ : t ≫ s₁ = U.hom ≫ E.hom ≫ g := triangleFillersTriangle_finish _ _ _
  have hMiddle : s₀ ≫ arrowEndCotensor C 1 = s₁ ≫ arrowEndCotensor C 0 :=
    (pre_triangle_comp _ _).trans
      ((congrArg (fun v ↦ (pre v).app C) triangleShortMiddle).trans
        (pre_triangle_comp _ _).symm)
  have hStart : s₀ ≫ arrowEndCotensor C 0 = z ≫ arrowEndCotensor C 0 :=
    (pre_triangle_comp _ _).trans
      ((congrArg (fun v ↦ (pre v).app C) triangleDiagonal_source.symm).trans
        (pre_triangle_comp _ _).symm)
  have hc : CommSq m t k p := by
    constructor
    apply (isPullback_pre_of_isPushout horn₂₂.isPushout C).hom_ext
    · calc
        _ = m ≫ longArrow f g := (Category.assoc _ _ _).trans (congrArg (m ≫ ·) (upperLongHorn_diagonal f g))
        _ = t ≫ z := mappingSquareUpperToLong_arrow f g
        _ = _ := (congrArg (t ≫ ·) (cotensorRestrict_outer_diag (C := C)).symm).trans
          (Category.assoc _ _ _).symm
    · calc
        _ = m ≫ D.hom ≫ g := (Category.assoc _ _ _).trans (congrArg (m ≫ ·) (upperLongHorn_row f g))
        _ = (m ≫ D.hom) ≫ g := (Category.assoc _ _ _).symm
        _ = (U.hom ≫ E.hom) ≫ g := congrArg (· ≫ g) hm
        _ = t ≫ s₁ := (Category.assoc _ _ _).trans ht₁.symm
        _ = _ := (congrArg (t ≫ ·) (cotensorRestrict_outer_row (C := C)).symm).trans
          (Category.assoc _ _ _).symm
  have hDL (v : PullbackCone k p) : v.snd ≫ z = v.fst ≫ longArrow f g := by
    calc
      _ = (v.snd ≫ p) ≫ (pre horn₂₂.ι₀₂).app C :=
        (congrArg (v.snd ≫ ·) (cotensorRestrict_outer_diag (C := C)).symm).trans
          (Category.assoc _ _ _).symm
      _ = (v.fst ≫ k) ≫ (pre horn₂₂.ι₀₂).app C := congrArg (· ≫ _) v.condition.symm
      _ = _ := (Category.assoc _ _ _).trans (congrArg (v.fst ≫ ·) (upperLongHorn_diagonal f g))
  have hUR (v : PullbackCone k p) : v.snd ≫ s₁ = v.fst ≫ D.hom ≫ g := by
    calc
      _ = (v.snd ≫ p) ≫ (pre horn₂₂.ι₁₂).app C :=
        (congrArg (v.snd ≫ ·) (cotensorRestrict_outer_row (C := C)).symm).trans
          (Category.assoc _ _ _).symm
      _ = (v.fst ≫ k) ≫ (pre horn₂₂.ι₁₂).app C := congrArg (· ≫ _) v.condition.symm
      _ = _ := (Category.assoc _ _ _).trans (congrArg (v.fst ≫ ·) (upperLongHorn_row f g))
  let col (v : PullbackCone k p) : v.pt ⟶ E.left :=
    arrowFamilyLift (v.fst ≫ D.hom) (v.snd ≫ s₀)
      (by
        calc
          _ = v.snd ≫ z ≫ arrowEndCotensor C 0 :=
            (Category.assoc _ _ _).trans (congrArg (v.snd ≫ ·) hStart)
          _ = (v.snd ≫ z) ≫ arrowEndCotensor C 0 := (Category.assoc _ _ _).symm
          _ = (v.fst ≫ longArrow f g) ≫ arrowEndCotensor C 0 := congrArg (· ≫ _) (hDL v)
          _ = _ := (Category.assoc _ _ _).trans
            ((congrArg (v.fst ≫ ·) (arrowFamilyArrow_source _ _)).trans (Category.assoc _ _ _).symm))
      (by
        calc
          _ = v.snd ≫ s₁ ≫ arrowEndCotensor C 0 :=
            (Category.assoc _ _ _).trans (congrArg (v.snd ≫ ·) hMiddle)
          _ = (v.snd ≫ s₁) ≫ arrowEndCotensor C 0 := (Category.assoc _ _ _).symm
          _ = _ := (congrArg (· ≫ _) (hUR v)).trans
            ((Category.assoc _ _ _).trans (Category.assoc _ _ _).symm))
  have hCol (v : PullbackCone k p) : col v ≫ e = v.snd ≫ s₀ := arrowFamilyLift_arrow _ _ _ _
  have hColBase (v : PullbackCone k p) : col v ≫ E.hom = v.fst ≫ D.hom := arrowFamilyLift_base _ _ _ _
  let fill (v : PullbackCone k p) := triangleFillersLift (h := mappingSquareUpper_match f g) (col v) v.snd
    (hCol v).symm ((hUR v).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g) (hColBase v).symm).trans (Category.assoc _ _ _))))
  have hFillTri (v : PullbackCone k p) : fill v ≫ t = v.snd := triangleFillersLift_triangle _ _ _ _
  have hFillCol (v : PullbackCone k p) : fill v ≫ U.hom = col v := triangleFillersLift_base _ _ _ _
  refine IsPullback.of_isLimit' hc (PullbackCone.IsLimit.mk hc.w fill ?_ hFillTri ?_)
  · intro v
    apply arrowFamily_hom_ext
    · exact (Category.assoc _ _ _).trans
        ((congrArg (fill v ≫ ·) (mappingSquareUpperToLong_arrow f g)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z) (hFillTri v)).trans (hDL v))))
    · exact (Category.assoc _ _ _).trans ((congrArg (fill v ≫ ·) hm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ E.hom) (hFillCol v)).trans (hColBase v))))
  · intro v q hq₀ hq₁
    apply triangleFillers_hom_ext (hq₁.trans (hFillTri v).symm)
    apply arrowFamily_hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) ht₀.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s₀) hq₁).trans
          ((hCol v).symm.trans (congrArg (· ≫ e) (hFillCol v).symm)))))
    · exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) hm.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D.hom) hq₀).trans
          ((hColBase v).symm.trans (congrArg (· ≫ E.hom) (hFillCol v).symm)))))

/-- The actual upper-triangle projection to the diagonal is a base change
of categorical fibration on the outer horn. -/
theorem categoricalFibrations_mappingSquareUpperToLong [C.Quasicategory] :
    categoricalFibrations (mappingSquareUpperToLong f g).left :=
  categoricalFibrations.of_isPullback (isPullback_mappingSquareUpperToLong f g).flip
    (categoricalFibrations_diagramRestriction (horn.{u} 2 2).ι)

end

end HigherToposTheory
