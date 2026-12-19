module

public import HigherToposTheory.Chapter4.ParametrizedFatUndercategory
public import HigherToposTheory.Chapter4.FatUndercategory

/-!
# Fibers of the parametrized fat undercategory

Over a terminal simplicial set, the parametrized fat undercategory is the
absolute fat undercategory, with its usual projection to the target. Pullback
along a vertex gives the fiber comparison of HTT §4.2.2.
-/

public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial

universe u

namespace HigherToposTheory.ParametrizedFatUndercategory

noncomputable section

variable {S : SSet.{u}} (hS : IsTerminal S) {K Y : Over S}

private abbrev unitOver (Z : SSet.{u}) : Over S := Over.mk (hS.from Z)

private def liftOver {A B : Over S} (f : A.left ⟶ B.left) : A ⟶ B :=
  Over.homMk f (hS.hom_ext _ _)

private def terminalHomEquiv {A B : Over S} : (A.left ⟶ B.left) ≃ (A ⟶ B) where
  toFun := liftOver hS
  invFun f := f.left
  left_inv _ := rfl
  right_inv _ := Over.OverMorphism.ext rfl

private def terminalExtensionEquiv (p : K ⟶ Y) (A : Over S) :
    { d : RelativeFatJoin.obj K A ⟶ Y // RelativeFatJoin.inlOver K A ≫ d = p } ≃
    { d : fatJoin K.left A.left ⟶ Y.left // fatJoinInl K.left A.left ≫ d = p.left } where
  toFun d := ⟨(RelativeFatJoin.terminalIso K A hS).inv ≫ d.val.left, by
    rw [← RelativeFatJoin.inl_terminalIso K A hS, Category.assoc, Iso.hom_inv_id_assoc]
    simpa only [Over.comp_left, RelativeFatJoin.inlOver_left] using congrArg (·.left) d.property⟩
  invFun d := ⟨liftOver hS ((RelativeFatJoin.terminalIso K A hS).hom ≫ d.val), by
    apply Over.OverMorphism.ext
    change RelativeFatJoin.inl K A ≫ (RelativeFatJoin.terminalIso K A hS).hom ≫ d.val = p.left
    rw [RelativeFatJoin.inl_terminalIso_assoc K A hS, d.property]⟩
  left_inv d := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    change (RelativeFatJoin.terminalIso K A hS).hom ≫ (RelativeFatJoin.terminalIso K A hS).inv ≫
      d.val.left = d.val.left
    simp
  right_inv d := by
    apply Subtype.ext
    change (RelativeFatJoin.terminalIso K A hS).inv ≫ (RelativeFatJoin.terminalIso K A hS).hom ≫
      d.val = d.val
    simp

private def terminalComparison (p : K ⟶ Y) (Z : SSet.{u}) :
    (Z ⟶ (obj p).left) ≃ (Z ⟶ fatUndercategory p.left) :=
  (terminalHomEquiv hS).trans ((homEquiv p (unitOver hS Z)).trans
    ((terminalExtensionEquiv hS p (unitOver hS Z)).trans (fatUndercategoryHomEquiv p.left Z).symm))

private theorem terminalComparison_spec (p : K ⟶ Y) {Z : SSet.{u}} (f : Z ⟶ (obj p).left) :
    (fatUndercategoryHomEquiv p.left Z (terminalComparison hS p Z f)).val =
      (RelativeFatJoin.terminalIso K (unitOver hS Z) hS).inv ≫
        (extend p (liftOver hS f : unitOver hS Z ⟶ obj p)).left := by
  unfold terminalComparison
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  unfold terminalExtensionEquiv terminalHomEquiv
  simp only [Equiv.coe_fn_mk, homEquiv_apply_val]
  rfl

/-- Over a terminal base, the comparison of fat joins is natural in the free variable. -/
@[reassoc]
theorem mapRight_terminalIso (K : Over S) {A B : Over S} (f : A ⟶ B) :
    (RelativeFatJoin.mapRight K A f).left ≫ (RelativeFatJoin.terminalIso K B hS).hom =
      (RelativeFatJoin.terminalIso K A hS).hom ≫ fatJoin.map (𝟙 K.left) f.left := by
  apply RelativeFatJoin.hom_ext
  · have hl := congrArg (·.left) (RelativeFatJoin.inlOver_mapRight K A f)
    simp only [Over.comp_left, RelativeFatJoin.inlOver_left] at hl
    rw [← Category.assoc, hl, RelativeFatJoin.inl_terminalIso, RelativeFatJoin.inl_terminalIso_assoc,
      fatJoin.inl_map, Category.id_comp]
  · have hc := congrArg (·.left) (RelativeFatJoin.middleOver_mapRight K A f)
    simp only [Over.comp_left, RelativeFatJoin.middleOver_left, RelativeFatJoin.cylinderMapRight_left] at hc
    have hp : RelativeFatJoin.pairsMapRight K A f ≫ RelativeFatJoin.pairsToProduct K B =
        RelativeFatJoin.pairsToProduct K A ≫ (𝟙 K.left ⊗ₘ f.left) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [RelativeFatJoin.pairsToProduct]
    rw [← Category.assoc, hc, Category.assoc, RelativeFatJoin.middle_terminalIso,
      RelativeFatJoin.middle_terminalIso_assoc, fatJoin.cylinder_map,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    change (_ ≫ RelativeFatJoin.pairsToProduct K B) ▷ Δ[1] ≫ _ =
      (RelativeFatJoin.pairsToProduct K A ≫ _) ▷ Δ[1] ≫ _
    rw [hp]
  · have hr := congrArg (·.left) (RelativeFatJoin.inrOver_mapRight K A f)
    simp only [Over.comp_left, RelativeFatJoin.inrOver_left] at hr
    rw [← Category.assoc, hr, Category.assoc, RelativeFatJoin.inr_terminalIso,
      RelativeFatJoin.inr_terminalIso_assoc, fatJoin.inr_map]

private theorem terminalComparison_naturality (p : K ⟶ Y) {Z Z' : SSet.{u}}
    (f : Z ⟶ Z') (a : Z' ⟶ (obj p).left) :
    terminalComparison hS p Z (f ≫ a) = f ≫ terminalComparison hS p Z' a := by
  apply (fatUndercategoryHomEquiv p.left Z).injective
  apply Subtype.ext
  rw [terminalComparison_spec, fatUndercategoryHomEquiv_naturality, terminalComparison_spec]
  let f' : unitOver hS Z ⟶ unitOver hS Z' := liftOver hS f
  have hcomp : liftOver hS (f ≫ a) = f' ≫ (liftOver hS a : unitOver hS Z' ⟶ obj p) :=
    Over.OverMorphism.ext rfl
  rw [hcomp, extend_naturality, Over.comp_left, ← Category.assoc, ← Category.assoc]
  congr 1
  have h := mapRight_terminalIso hS K f'
  have invEq := congrArg (fun α => (RelativeFatJoin.terminalIso K (unitOver hS Z) hS).inv ≫
    α ≫ (RelativeFatJoin.terminalIso K (unitOver hS Z') hS).inv) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id,
    f', liftOver, Over.homMk_left] using invEq

/-- Over a terminal base, the relative fat undercategory is the absolute fat slice. -/
def terminalIso (p : K ⟶ Y) : (obj p).left ≅ fatUndercategory p.left where
  hom := terminalComparison hS p _ (𝟙 _)
  inv := (terminalComparison hS p _).symm (𝟙 _)
  hom_inv_id := by
    apply (terminalComparison hS p _).injective
    rw [terminalComparison_naturality, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← terminalComparison_naturality, Category.comp_id, Equiv.apply_symm_apply]

@[reassoc]
theorem terminalIso_projection (p : K ⟶ Y) :
    (terminalIso hS p).hom ≫ fatUndercategoryProjection p.left = (projection p).left := by
  change terminalComparison hS p _ (𝟙 _) ≫ fatUndercategoryProjection p.left = _
  have hrIso : RelativeFatJoin.inr K (unitOver hS (obj p).left) ≫
      (RelativeFatJoin.terminalIso K (unitOver hS (obj p).left) hS).hom =
        fatJoinInr K.left (obj p).left :=
    RelativeFatJoin.inr_terminalIso K (unitOver hS (obj p).left) hS
  rw [fatUndercategoryProjection_homEquiv, terminalComparison_spec, ← hrIso,
    Category.assoc, Iso.hom_inv_id_assoc]
  have hr := congrArg (·.left) (inr_extend p (liftOver hS (𝟙 (obj p).left) : unitOver hS _ ⟶ obj p))
  rw [← Category.id_comp (projection p).left]
  exact hr

/-- The terminal comparison intertwines the universal bijections: a map into the relative fat
undercategory, followed by `terminalIso`, corresponds to the restriction of its relative fat join
extension along the comparison of fat joins over a terminal base. -/
theorem homEquiv_terminalIso (p : K ⟶ Y) {Z : SSet.{u}} (f : Z ⟶ (obj p).left) :
    (fatUndercategoryHomEquiv p.left Z (f ≫ (terminalIso hS p).hom)).val =
      (RelativeFatJoin.terminalIso K (Over.mk (hS.from Z)) hS).inv ≫
        (extend p (Over.homMk f (hS.hom_ext _ _) : Over.mk (hS.from Z) ⟶ obj p)).left := by
  change (fatUndercategoryHomEquiv p.left Z (f ≫ terminalComparison hS p _ (𝟙 _))).val = _
  rw [← terminalComparison_naturality, Category.comp_id, terminalComparison_spec]
  rfl

/-- The strict fiber over a vertex is the absolute fat slice of the pulled-back diagram. -/
def vertexIso (p : K ⟶ Y) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    ((Over.pullback s).obj (obj p)).left ≅ fatUndercategory ((Over.pullback s).map p).left :=
  (Over.forget _).mapIso (baseChangeIso s p) ≪≫
    terminalIso SSet.stdSimplex.isTerminalObj₀ ((Over.pullback s).map p)

@[reassoc]
theorem vertexIso_projection (p : K ⟶ Y) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    (vertexIso p s).hom ≫ fatUndercategoryProjection ((Over.pullback s).map p).left =
      ((Over.pullback s).map (projection p)).left := by
  rw [vertexIso, Iso.trans_hom, Category.assoc, terminalIso_projection]
  exact congrArg (·.left) (baseChangeIso_projection s p)

end

end HigherToposTheory.ParametrizedFatUndercategory
