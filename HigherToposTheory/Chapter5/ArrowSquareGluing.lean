module

public import HigherToposTheory.Chapter5.ArrowSquareCylinder
public import HigherToposTheory.Chapter5.ArrowMappingFamilies
import all HigherToposTheory.Chapter5.ArrowTriangleFamilies
import Mathlib.CategoryTheory.Limits.Over

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem squareEndpoint_row_col (i j : Fin 2) :
    stdSimplex.δ (i.rev : Fin 2) ≫ mappingSquareRow.{u} j =
      stdSimplex.δ (j.rev : Fin 2) ≫ mappingSquareColumn.{u} i := by
  apply yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

variable {C T : SSet.{u}} (f g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C)

private theorem col_to_vertex (i j : Fin 2) :
    (pre (mappingSquareColumn i)).app C ≫ arrowEndCotensor C j =
      (pre (mappingSquareRow j)).app C ≫ arrowEndCotensor C i :=
  (pre_triangle_comp _ _).trans
    ((congrArg (fun k ↦ (pre k).app C) (squareEndpoint_row_col i j).symm).trans
      (pre_triangle_comp _ _).symm)

abbrev squareColumnArrow (i : Fin 2) :=
  mappingSquareFamilySquare f g ≫ (pre (mappingSquareColumn i)).app C

private theorem squareColumnArrow_low (i : Fin 2) :
    squareColumnArrow f g i ≫ arrowEndCotensor C 0 =
      (mappingSquareFamily f g).hom ≫ f ≫ arrowEndCotensor C i :=
  (Category.assoc _ _ _).trans ((congrArg (mappingSquareFamilySquare f g ≫ ·)
    (col_to_vertex (C := C) i 0)).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ arrowEndCotensor C i) (mappingSquareFamilySquare_lower f g)).trans
      (Category.assoc _ _ _))))

private theorem squareColumnArrow_high (i : Fin 2) :
    squareColumnArrow f g i ≫ arrowEndCotensor C 1 =
      (mappingSquareFamily f g).hom ≫ g ≫ arrowEndCotensor C i :=
  (Category.assoc _ _ _).trans ((congrArg (mappingSquareFamilySquare f g ≫ ·)
    (col_to_vertex (C := C) i 1)).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ arrowEndCotensor C i) (mappingSquareFamilySquare_upper f g)).trans
      (Category.assoc _ _ _))))

/-- The original vertical column restricts to its actual endpoints over
the common parameter. -/
def mappingSquareToColumn (i : Fin 2) :
    (mappingSquareFamily f g).left ⟶ (arrowEndpointFamily
      (f ≫ arrowEndCotensor C i) (g ≫ arrowEndCotensor C i)).left :=
  arrowFamilyLift (mappingSquareFamily f g).hom (squareColumnArrow f g i)
    (squareColumnArrow_low f g i) (squareColumnArrow_high f g i)

@[reassoc (attr := simp)]
theorem mappingSquareToColumn_arrow (i : Fin 2) :
    mappingSquareToColumn f g i ≫ arrowFamilyArrow _ _ = squareColumnArrow f g i :=
  arrowFamilyLift_arrow _ _ _ _

@[reassoc (attr := simp)]
theorem mappingSquareToColumn_base (i : Fin 2) :
    mappingSquareToColumn f g i ≫ (arrowEndpointFamily (f ≫ arrowEndCotensor C i) (g ≫ arrowEndCotensor C i)).hom =
      (mappingSquareFamily f g).hom :=
  arrowFamilyLift_base _ _ _ _

abbrev triArrow (i : Fin 2) :=
  mappingSquareFamilySquare f g ≫ (pre (prismSimplex (m := 1) i)).app C

private theorem triArrow_face (i : Fin 2) (j : Fin 3) :
    triArrow f g i ≫ (pre (stdSimplex.δ j)).app C =
      mappingSquareFamilySquare f g ≫ (pre (stdSimplex.δ j ≫ prismSimplex (m := 1) i)).app C :=
  (Category.assoc _ _ _).trans (congrArg (mappingSquareFamilySquare f g ≫ ·) (pre_triangle_comp _ _))

/-- Restrict the original square to its upper triangle and to its original
left column. -/
def mappingSquareToUpper :
    (mappingSquareFamily f g).left ⟶ (mappingSquareUpper f g).left := by
  let w := mappingSquareToColumn f g 0
  have h₀ : triArrow f g 0 ≫ (pre (stdSimplex.δ (2 : Fin 3))).app C =
      w ≫ arrowFamilyArrow _ _ :=
    (triArrow_face f g 0 2).trans
      ((congrArg (fun k ↦ mappingSquareFamilySquare f g ≫ (pre k).app C)
        mappingSquareTriangle_upper_start).trans (mappingSquareToColumn_arrow f g 0).symm)
  have h₁ : triArrow f g 0 ≫ (pre (stdSimplex.δ (0 : Fin 3))).app C =
      w ≫ (mappingSquareLeft f g).hom ≫ g :=
    (triArrow_face f g 0 0).trans
      ((congrArg (fun k ↦ mappingSquareFamilySquare f g ≫ (pre k).app C)
        mappingSquareTriangle_upper_finish).trans ((mappingSquareFamilySquare_upper f g).trans
          ((congrArg (· ≫ g) (mappingSquareToColumn_base f g 0)).symm.trans (Category.assoc _ _ _))))
  exact triangleFillersLift (h := mappingSquareUpper_match f g) w (triArrow f g 0) h₀ h₁

/-- Restrict the original square to its lower triangle and to its original
right column. -/
def mappingSquareToLower :
    (mappingSquareFamily f g).left ⟶ (mappingSquareLower f g).left := by
  let w := mappingSquareToColumn f g 1
  have h₀ : triArrow f g 1 ≫ (pre (stdSimplex.δ (2 : Fin 3))).app C =
      w ≫ (mappingSquareRight f g).hom ≫ f :=
    (triArrow_face f g 1 2).trans
      ((congrArg (fun k ↦ mappingSquareFamilySquare f g ≫ (pre k).app C)
        mappingSquareTriangle_lower_start).trans ((mappingSquareFamilySquare_lower f g).trans
          ((congrArg (· ≫ f) (mappingSquareToColumn_base f g 1)).symm.trans (Category.assoc _ _ _))))
  have h₁ : triArrow f g 1 ≫ (pre (stdSimplex.δ (0 : Fin 3))).app C =
      w ≫ arrowFamilyArrow _ _ :=
    (triArrow_face f g 1 0).trans
      ((congrArg (fun k ↦ mappingSquareFamilySquare f g ≫ (pre k).app C)
        mappingSquareTriangle_lower_finish).trans (mappingSquareToColumn_arrow f g 1).symm)
  exact triangleFillersLift (h := mappingSquareLower_match f g) w (triArrow f g 1) h₀ h₁

@[reassoc (attr := simp)]
theorem mappingSquareToUpper_triangle :
    mappingSquareToUpper f g ≫ mappingSquareUpperTriangle f g = triArrow f g 0 := by
  simp only [mappingSquareToUpper, triangleFillersLift_triangle]

@[reassoc (attr := simp)]
theorem mappingSquareToLower_triangle :
    mappingSquareToLower f g ≫ mappingSquareLowerTriangle f g = triArrow f g 1 := by
  simp only [mappingSquareToLower, triangleFillersLift_triangle]

@[reassoc (attr := simp)]
theorem mappingSquareToUpper_base :
    mappingSquareToUpper f g ≫ mappingSquareUpperBase f g = (mappingSquareFamily f g).hom := by
  simp only [mappingSquareToUpper, mappingSquareUpperBase, triangleFillersLift_base_assoc,
    mappingSquareToColumn_base]

@[reassoc (attr := simp)]
theorem mappingSquareToLower_base :
    mappingSquareToLower f g ≫ mappingSquareLowerBase f g = (mappingSquareFamily f g).hom := by
  simp only [mappingSquareToLower, mappingSquareLowerBase, triangleFillersLift_base_assoc,
    mappingSquareToColumn_base]

private def mappingSquareLift {U : SSet.{u}}
    (u : U ⟶ T) (q : U ⟶ (ihom (Δ[1] ⊗ (Δ[1] : SSet.{u}))).obj C)
    (h₀ : q ≫ (pre (mappingSquareRow 0)).app C = u ≫ f)
    (h₁ : q ≫ (pre (mappingSquareRow 1)).app C = u ≫ g) :
    U ⟶ (mappingSquareFamily f g).left :=
  pullback.lift q u (by
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, lift_fst] using h₀
    · simpa only [Category.assoc, lift_snd] using h₁)

private theorem mappingSquareLift_square {U : SSet.{u}}
    (u : U ⟶ T) (q : U ⟶ (ihom (Δ[1] ⊗ (Δ[1] : SSet.{u}))).obj C) (h₀ h₁) :
    mappingSquareLift f g u q h₀ h₁ ≫ mappingSquareFamilySquare f g = q :=
  pullback.lift_fst _ _ _

private theorem mappingSquareLift_base {U : SSet.{u}}
    (u : U ⟶ T) (q : U ⟶ (ihom (Δ[1] ⊗ (Δ[1] : SSet.{u}))).obj C) (h₀ h₁) :
    mappingSquareLift f g u q h₀ h₁ ≫ (mappingSquareFamily f g).hom = u :=
  pullback.lift_snd _ _ _

private theorem mappingSquareToUpper_column :
    mappingSquareToUpper f g ≫ (mappingSquareUpper f g).hom = mappingSquareToColumn f g 0 := by
  simp only [mappingSquareToUpper, triangleFillersLift_base]

private theorem mappingSquareToLower_column :
    mappingSquareToLower f g ≫ (mappingSquareLower f g).hom = mappingSquareToColumn f g 1 := by
  simp only [mappingSquareToLower, triangleFillersLift_base]

private theorem mappingSquareUpperToLong_base :
    (mappingSquareUpperToLong f g).left ≫ (mappingSquareLong f g).hom = mappingSquareUpperBase f g :=
  Over.w (mappingSquareUpperToLong f g)

private theorem mappingSquareLowerToLong_base :
    (mappingSquareLowerToLong f g).left ≫ (mappingSquareLong f g).hom = mappingSquareLowerBase f g :=
  Over.w (mappingSquareLowerToLong f g)

/-- The family of actual squares is precisely the pullback of the two
triangle families over their common long diagonal. -/
theorem isPullback_mappingSquareToTriangles :
    IsPullback (mappingSquareToUpper f g) (mappingSquareToLower f g)
      (mappingSquareUpperToLong f g).left (mappingSquareLowerToLong f g).left := by
  let U := mappingSquareUpper f g
  let L := mappingSquareLower f g
  let D := mappingSquareLong f g
  let ua := mappingSquareUpperToLong f g
  let la := mappingSquareLowerToLong f g
  let u₀ := mappingSquareUpperTriangle f g
  let l₀ := mappingSquareLowerTriangle f g
  let A := isPullback_mappingSquareRestriction C
  let e₀ := (pre (stdSimplex.δ (1 : Fin 3))).app C
  let r₀ := (pre (prismSimplex.{u} (m := 1) 0)).app C
  let r₁ := (pre (prismSimplex.{u} (m := 1) 1)).app C
  have hComm : CommSq (mappingSquareToUpper f g) (mappingSquareToLower f g) ua.left la.left := by
    constructor
    apply arrowFamily_hom_ext
    · calc
        _ = triArrow f g 0 ≫ e₀ := (Category.assoc _ _ _).trans
          ((congrArg (mappingSquareToUpper f g ≫ ·) (mappingSquareUpperToLong_arrow f g)).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e₀) (mappingSquareToUpper_triangle f g))))
        _ = triArrow f g 1 ≫ e₀ :=
          (triArrow_face f g 0 1).trans
            ((congrArg (fun k ↦ mappingSquareFamilySquare f g ≫ (pre k).app C)
              ((mappingSquareTriangle_diagonal 0).trans (mappingSquareTriangle_diagonal 1).symm)).trans
              (triArrow_face f g 1 1).symm)
        _ = _ := ((Category.assoc _ _ _).trans
          ((congrArg (mappingSquareToLower f g ≫ ·) (mappingSquareLowerToLong_arrow f g)).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e₀) (mappingSquareToLower_triangle f g))))).symm
    · simp only [Category.assoc, ua, la, mappingSquareUpperToLong_base, mappingSquareLowerToLong_base,
        mappingSquareToUpper_base, mappingSquareToLower_base]
  let rows (s : PullbackCone ua.left la.left) : s.pt ⟶ T := s.fst ≫ mappingSquareUpperBase f g
  have hBase (s : PullbackCone ua.left la.left) :
      rows s = s.snd ≫ mappingSquareLowerBase f g := by
    calc
      _ = (s.fst ≫ ua.left) ≫ D.hom :=
        (congrArg (s.fst ≫ ·) (mappingSquareUpperToLong_base f g).symm).trans (Category.assoc _ _ _).symm
      _ = (s.snd ≫ la.left) ≫ D.hom := congrArg (· ≫ D.hom) s.condition
      _ = _ := (Category.assoc _ _ _).trans (congrArg (s.snd ≫ ·) (mappingSquareLowerToLong_base f g))
  have hDiag (s : PullbackCone ua.left la.left) :
      (s.fst ≫ u₀) ≫ e₀ = (s.snd ≫ l₀) ≫ e₀ := by
    let j := arrowFamilyArrow (f ≫ arrowEndCotensor C 0) (g ≫ arrowEndCotensor C 1)
    calc
      _ = (s.fst ≫ ua.left) ≫ j :=
        (Category.assoc _ _ _).trans
          ((congrArg (s.fst ≫ ·) (mappingSquareUpperToLong_arrow f g).symm).trans
            (Category.assoc _ _ _).symm)
      _ = (s.snd ≫ la.left) ≫ j := congrArg (· ≫ j) s.condition
      _ = _ := (Category.assoc _ _ _).trans
        ((congrArg (s.snd ≫ ·) (mappingSquareLowerToLong_arrow f g)).trans (Category.assoc _ _ _).symm)
  let q (s : PullbackCone ua.left la.left) := A.lift (s.fst ≫ u₀) (s.snd ≫ l₀) (hDiag s)
  have hUp (s : PullbackCone ua.left la.left) : q s ≫ r₀ = s.fst ≫ u₀ := A.lift_fst _ _ _
  have hLow (s : PullbackCone ua.left la.left) : q s ≫ r₁ = s.snd ≫ l₀ := A.lift_snd _ _ _
  have hRow₀ (s : PullbackCone ua.left la.left) : q s ≫ (pre (mappingSquareRow 0)).app C =
      rows s ≫ f := by
    calc
      _ = (q s ≫ r₁) ≫ (pre (stdSimplex.δ (2 : Fin 3))).app C :=
        (congrArg (fun k ↦ q s ≫ (pre k).app C) mappingSquareTriangle_lower_start.symm).trans
          ((congrArg (q s ≫ ·) (pre_triangle_comp _ _).symm).trans (Category.assoc _ _ _).symm)
      _ = (s.snd ≫ l₀) ≫ (pre (stdSimplex.δ (2 : Fin 3))).app C :=
        congrArg (· ≫ _) (hLow s)
      _ = (s.snd ≫ mappingSquareLowerBase f g) ≫ f := by
        simp only [Category.assoc, l₀, mappingSquareLowerTriangle, triangleFillersTriangle_start,
          mappingSquareLowerBase]
      _ = _ := congrArg (· ≫ f) (hBase s).symm
  have hRow₁ (s : PullbackCone ua.left la.left) : q s ≫ (pre (mappingSquareRow 1)).app C =
      rows s ≫ g := by
    calc
      _ = (q s ≫ r₀) ≫ (pre (stdSimplex.δ (0 : Fin 3))).app C :=
        (congrArg (fun k ↦ q s ≫ (pre k).app C) mappingSquareTriangle_upper_finish.symm).trans
          ((congrArg (q s ≫ ·) (pre_triangle_comp _ _).symm).trans (Category.assoc _ _ _).symm)
      _ = (s.fst ≫ u₀) ≫ (pre (stdSimplex.δ (0 : Fin 3))).app C :=
        congrArg (· ≫ _) (hUp s)
      _ = _ := by
        simp only [Category.assoc, u₀, mappingSquareUpperTriangle, triangleFillersTriangle_finish,
          rows, mappingSquareUpperBase]
  let l (s : PullbackCone ua.left la.left) := mappingSquareLift f g (rows s) (q s) (hRow₀ s) (hRow₁ s)
  have hl₀ (s : PullbackCone ua.left la.left) : l s ≫ mappingSquareFamilySquare f g = q s :=
    mappingSquareLift_square _ _ _ _ _ _
  have hl₁ (s : PullbackCone ua.left la.left) : l s ≫ (mappingSquareFamily f g).hom = rows s :=
    mappingSquareLift_base _ _ _ _ _ _
  have f₀ (s : PullbackCone ua.left la.left) :
      (l s ≫ mappingSquareToUpper f g) ≫ u₀ = s.fst ≫ u₀ := by
    rw [Category.assoc, mappingSquareToUpper_triangle]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ r₀) (hl₀ s))).trans (hUp s)
  have f₁ (s : PullbackCone ua.left la.left) :
      (l s ≫ mappingSquareToLower f g) ≫ l₀ = s.snd ≫ l₀ := by
    rw [Category.assoc, mappingSquareToLower_triangle]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ r₁) (hl₀ s))).trans (hLow s)
  refine IsPullback.of_isLimit' hComm (PullbackCone.IsLimit.mk hComm.w l ?_ ?_ ?_)
  · intro s
    apply triangleFillers_hom_ext (f₀ s)
    apply arrowFamily_hom_ext
    · have hh := congrArg (· ≫ (pre (stdSimplex.δ (2 : Fin 3))).app C) (f₀ s)
      simpa only [Category.assoc, u₀, mappingSquareUpperTriangle, triangleFillersTriangle_start] using hh
    · simp only [Category.assoc, mappingSquareToUpper_column, mappingSquareToColumn_base, hl₁]
      rfl
  · intro s
    apply triangleFillers_hom_ext (f₁ s)
    apply arrowFamily_hom_ext
    · have hh := congrArg (· ≫ (pre (stdSimplex.δ (0 : Fin 3))).app C) (f₁ s)
      simpa only [Category.assoc, l₀, mappingSquareLowerTriangle, triangleFillersTriangle_finish] using hh
    · simp only [Category.assoc, mappingSquareToLower_column, mappingSquareToColumn_base, hl₁]
      exact hBase s
  · intro s k hk₀ hk₁
    apply pullback.hom_ext
    · apply A.hom_ext
      · change (k ≫ mappingSquareFamilySquare f g) ≫ r₀ = (l s ≫ mappingSquareFamilySquare f g) ≫ r₀
        exact (Category.assoc _ _ _).trans
          ((congrArg (k ≫ ·) (mappingSquareToUpper_triangle f g).symm).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u₀) hk₀).trans
              ((hUp s).symm.trans (congrArg (· ≫ r₀) (hl₀ s).symm)))))
      · change (k ≫ mappingSquareFamilySquare f g) ≫ r₁ = (l s ≫ mappingSquareFamilySquare f g) ≫ r₁
        exact (Category.assoc _ _ _).trans
          ((congrArg (k ≫ ·) (mappingSquareToLower_triangle f g).symm).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ l₀) hk₁).trans
              ((hLow s).symm.trans (congrArg (· ≫ r₁) (hl₀ s).symm)))))
    · change k ≫ (mappingSquareFamily f g).hom = l s ≫ (mappingSquareFamily f g).hom
      exact (congrArg (k ≫ ·) (mappingSquareToUpper_base f g).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mappingSquareUpperBase f g) hk₀).trans (hl₁ s).symm))


/-- Restriction to the upper triangle as a map over the original parameter. -/
def mappingSquareToUpperOver : mappingSquareFamily f g ⟶ Over.mk (mappingSquareUpperBase f g) :=
  Over.homMk (mappingSquareToUpper f g) (mappingSquareToUpper_base f g)

/-- Restriction to the lower triangle as a map over the original parameter. -/
def mappingSquareToLowerOver : mappingSquareFamily f g ⟶ Over.mk (mappingSquareLowerBase f g) :=
  Over.homMk (mappingSquareToLower f g) (mappingSquareToLower_base f g)

/-- The strict square of the original families over the same parameter. -/
theorem isPullback_mappingSquareToTrianglesOver :
    IsPullback (mappingSquareToUpperOver f g) (mappingSquareToLowerOver f g)
      (mappingSquareUpperToLong f g) (mappingSquareLowerToLong f g) :=
  IsPullback.of_map_of_faithful (Over.forget T) (isPullback_mappingSquareToTriangles f g)


end

end HigherToposTheory
