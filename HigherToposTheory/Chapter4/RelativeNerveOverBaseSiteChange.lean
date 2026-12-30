module

public import HigherToposTheory.Chapter4.RelativeNerveOverBaseReindexing
import all HigherToposTheory.Chapter3.RelativeNerve
import all HigherToposTheory.Chapter5.CompactLeftFibrationLimits
import HigherToposTheory.Chapter3.RelativeNerveLeftAdjoint
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Connected

/-! The strict relative nerve preserves a change of the site in the product
with its original indexing nerve. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {D : Type u} [SmallCategory D]

private def relativeNerveConstantProjection (D : Type u) [SmallCategory D] (S : SSet.{u}) :
    relativeNerve ((Functor.const D).obj S) ⟶ S ⊗ nerve D :=
  lift (relativeNerveCoconeMap (𝟙 _)) (relativeNerveProjection _)

set_option backward.isDefEq.respectTransparency false in
private theorem relativeNerveConstantProjection_app {S : SSet.{u}} {n : ℕ}
    (x : RelativeNerve.Simplex ((Functor.const D).obj S) n) :
    (relativeNerveConstantProjection D S).app (op ⦋n⦌) x =
      (SSet.yonedaEquiv (x.value (Fin.last n)), x.base) := by
  change ((relativeNerveCoconeMap (𝟙 ((Functor.const D).obj S))).app (op ⦋n⦌) x, x.base) = _
  rw [relativeNerveCoconeMap_app]
  exact congrArg (fun a : (Δ[n] : SSet.{u}) ⟶ S ↦ (SSet.yonedaEquiv a, x.base))
    (Category.comp_id (x.value (Fin.last n) : (Δ[n] : SSet.{u}) ⟶ S))

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_relativeNerveConstantProjection (S : SSet.{u}) :
    IsIso (relativeNerveConstantProjection D S) := by
  have (d : SimplexCategoryᵒᵖ) : IsIso ((relativeNerveConstantProjection D S).app d) := by
    obtain ⟨⟨n⟩⟩ := d
    apply (CategoryTheory.isIso_iff_bijective _).2
    constructor
    · intro x y h
      rw [relativeNerveConstantProjection_app, relativeNerveConstantProjection_app] at h
      have hBase := congrArg Prod.snd h
      have hValue := SSet.yonedaEquiv.injective (congrArg Prod.fst h)
      apply RelativeNerve.Simplex.ext_value hBase
      intro j
      apply heq_of_eq
      have hx := x.compatible (Fin.le_last j)
      have hy := y.compatible (Fin.le_last j)
      change SSet.stdSimplex.map (prefixInclusion (Fin.le_last j)) ≫ x.value (Fin.last n) =
        x.value j ≫ 𝟙 S at hx
      change SSet.stdSimplex.map (prefixInclusion (Fin.le_last j)) ≫ y.value (Fin.last n) =
        y.value j ≫ 𝟙 S at hy
      let i := SSet.stdSimplex.{u}.map (prefixInclusion (Fin.le_last j))
      have hx' : i ≫ x.value (Fin.last n) = x.value j :=
        hx.trans (Category.comp_id (x.value j : (Δ[j.val] : SSet.{u}) ⟶ S))
      have hy' : i ≫ y.value (Fin.last n) = y.value j :=
        hy.trans (Category.comp_id (y.value j : (Δ[j.val] : SSet.{u}) ⟶ S))
      exact hx'.symm.trans ((congrArg (fun a : (Δ[n] : SSet.{u}) ⟶ S ↦ i ≫ a) hValue).trans hy')
    · rintro ⟨z, σ⟩
      let f : (Δ[n] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm z
      let a : RelativeNerve.Simplex ((Functor.const D).obj S) n := {
        base := σ
        value j := SSet.stdSimplex.map (prefixInclusion (Fin.le_last j)) ≫ f
        compatible := fun {i j} h ↦ by
          change SSet.stdSimplex.map (prefixInclusion h) ≫
            SSet.stdSimplex.map (prefixInclusion (Fin.le_last j)) ≫ f =
            (SSet.stdSimplex.map (prefixInclusion (Fin.le_last i)) ≫ f) ≫ 𝟙 S
          rw [Category.comp_id, ← Category.assoc, ← Functor.map_comp, prefixInclusion_comp] }
      refine ⟨a, ?_⟩
      rw [relativeNerveConstantProjection_app]
      apply Prod.ext
      · change SSet.yonedaEquiv (SSet.stdSimplex.map (prefixInclusion (Fin.le_last (Fin.last n))) ≫ f) = z
        rw [prefixInclusion_id]
        change SSet.yonedaEquiv (SSet.stdSimplex.{u}.map (𝟙 ⦋n⦌) ≫ f) = z
        rw [CategoryTheory.Functor.map_id SSet.stdSimplex ⦋n⦌, Category.id_comp]
        exact Equiv.apply_symm_apply _ _
      · rfl
  exact NatIso.isIso_of_isIso_app _

/-- The actual relative nerve of a constant diagram is the product of its value
with the same indexing nerve. The forward map is given by last-value projection
and the original indexing chain. -/
def relativeNerveConstantProductIso (D : Type u) [SmallCategory D] (S : SSet.{u}) :
    relativeNerve ((Functor.const D).obj S) ≅ S ⊗ nerve D :=
  letI := isIso_relativeNerveConstantProjection (D := D) S
  asIso (relativeNerveConstantProjection D S)

set_option backward.isDefEq.respectTransparency false in
private theorem relativeNerveMap_comp_constantProductIso
    {S : SSet.{u}} {F : D ⥤ SSet.{u}} (η : F ⟶ (Functor.const D).obj S) :
    relativeNerveMap η ≫ (relativeNerveConstantProductIso D S).hom =
      lift (relativeNerveCoconeMap η) (relativeNerveProjection F) := by
  change relativeNerveMap η ≫ relativeNerveConstantProjection D S = _
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, relativeNerveConstantProjection, lift_fst, lift_fst]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨⟨n⟩⟩ := d
    rw [NatTrans.comp_app_apply, relativeNerveCoconeMap_app]
    have hx : (relativeNerveCoconeMap η).app (op ⦋n⦌) x =
        SSet.yonedaEquiv (x.value (Fin.last n) ≫ η.app x.base.right) :=
      relativeNerveCoconeMap_app η x
    rw [hx]
    change SSet.yonedaEquiv ((x.value (Fin.last n) ≫ η.app x.base.right) ≫ 𝟙 S) = _
    exact congrArg SSet.yonedaEquiv
      (Category.comp_id (x.value (Fin.last n) ≫ η.app x.base.right : (Δ[n] : SSet.{u}) ⟶ S))
  · simp only [relativeNerveConstantProjection, Category.assoc, lift_snd, relativeNerveMap_projection]

set_option backward.isDefEq.respectTransparency false in
private theorem relativeNerveConstantProductIso_naturality {S T : SSet.{u}} (f : T ⟶ S) :
    relativeNerveMap ((Functor.const D).map f) ≫ (relativeNerveConstantProductIso D S).hom =
      (relativeNerveConstantProductIso D T).hom ≫ (f ▷ nerve D) := by
  rw [relativeNerveMap_comp_constantProductIso]
  change _ = relativeNerveConstantProjection D T ≫ (f ▷ nerve D)
  apply CartesianMonoidalCategory.hom_ext
  · simp only [relativeNerveConstantProjection, Category.assoc, whiskerRight_fst, lift_fst]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨⟨n⟩⟩ := d
    change (relativeNerveCoconeMap ((Functor.const D).map f)).app (op ⦋n⦌) x =
      f.app (op ⦋n⦌) ((relativeNerveCoconeMap (𝟙 ((Functor.const D).obj T))).app (op ⦋n⦌) x)
    calc
      _ = SSet.yonedaEquiv (x.value (Fin.last n) ≫ f) :=
        relativeNerveCoconeMap_app ((Functor.const D).map f) x
      _ = SSet.yonedaEquiv ((x.value (Fin.last n) ≫ 𝟙 T) ≫ f) :=
        congrArg (fun a : (Δ[n] : SSet.{u}) ⟶ T ↦ SSet.yonedaEquiv (a ≫ f))
          (Category.comp_id (x.value (Fin.last n) : (Δ[n] : SSet.{u}) ⟶ T)).symm
      _ = _ := by
        rw [SSet.yonedaEquiv_comp]
        exact congrArg (fun y ↦ f.app (op ⦋n⦌) y)
          (relativeNerveCoconeMap_app (𝟙 ((Functor.const D).obj T)) x).symm
  · simp only [relativeNerveConstantProjection, Category.assoc, whiskerRight_snd, lift_snd]

set_option backward.isDefEq.respectTransparency false in
private def relativeNerveSitePullbackProjection {S T : SSet.{u}} (f : T ⟶ S) (F : D ⥤ Over S) :
    (F ⋙ Over.pullback f) ⋙ Over.forget T ⟶ F ⋙ Over.forget S where
  app d := pullback.fst (F.obj d).hom f
  naturality d e a := by
    change ((Over.pullback f).map (F.map a)).left ≫ pullback.fst (F.obj e).hom f =
      pullback.fst (F.obj d).hom f ≫ (F.map a).left
    exact pullback.lift_fst _ _ _

/-- The map of actual relative nerves induced by pulling back the site in every diagram value. -/
def relativeNerveSitePullbackMap {S T : SSet.{u}} (f : T ⟶ S) (F : D ⥤ Over S) :
    relativeNerve ((F ⋙ Over.pullback f) ⋙ Over.forget T) ⟶ relativeNerve (F ⋙ Over.forget S) :=
  relativeNerveMap (relativeNerveSitePullbackProjection f F)

set_option backward.isDefEq.respectTransparency false in
/-- Changing the site in the actual relative nerve gives the strict pullback over
the product of the same index with the supplied site map. -/
theorem isPullback_relativeNerveSitePullbackMap {S T : SSet.{u}} (f : T ⟶ S) (F : D ⥤ Over S) :
    IsPullback (relativeNerveSitePullbackMap f F) (relativeNerveOverProjection (F ⋙ Over.pullback f))
      (relativeNerveOverProjection F) (f ▷ nerve D) := by
  have hs : IsPullback (relativeNerveSitePullbackProjection f F)
      (overStructureMap (F ⋙ Over.pullback f)) (overStructureMap F) ((Functor.const D).map f) := by
    apply IsPullback.of_forall_isPullback_app
    intro d
    exact IsPullback.of_hasPullback (F.obj d).hom f
  let V := relativeNerveFunctor (C := D)
  let : V.IsRightAdjoint := RelativeNerve.adjunction.isRightAdjoint
  let h := (hs.map V).map (Over.forget (nerve D))
  refine h.of_iso (Iso.refl _) (Iso.refl _) (relativeNerveConstantProductIso D T)
    (relativeNerveConstantProductIso D S) ?_ ?_ ?_ ?_
  · simp [V, relativeNerveSitePullbackMap, relativeNerveFunctor]
  · rw [Iso.refl_hom, Category.id_comp]
    exact relativeNerveMap_comp_constantProductIso (overStructureMap (F ⋙ Over.pullback f))
  · rw [Iso.refl_hom, Category.id_comp]
    exact relativeNerveMap_comp_constantProductIso (overStructureMap F)
  · exact relativeNerveConstantProductIso_naturality f

set_option backward.isDefEq.respectTransparency false in
/-- The same chosen classifier classifies the actual pulled-back relative nerve
after composition with the literal product site map. -/
theorem relativeNerveSitePullback_classifies
    {D : Type (u + 1)} [SmallCategory D] {S T : SSet.{u + 1}} (f : T ⟶ S)
    (F : D ⥤ Over S) (hF : leftFibrations (relativeNerveOverProjection F))
    (c : S ⊗ nerve D ⟶ spaces.{u})
    (hc : LeftFibrationCovariantZigzag (Over.mk (relativeNerveOverProjection F))
      (Over.mk (pullback.snd pointedSpacesProjection c))) :
    LeftFibrationCovariantZigzag (Over.mk (relativeNerveOverProjection (F ⋙ Over.pullback f)))
      (Over.mk (pullback.snd pointedSpacesProjection ((f ▷ nerve D) ≫ c))) := by
  let h := isPullback_relativeNerveSitePullbackMap f F
  let k := f ▷ nerve D
  let e : Over.mk (relativeNerveOverProjection (F ⋙ Over.pullback f)) ≅
      (Over.pullback k).obj (Over.mk (relativeNerveOverProjection F)) :=
    Over.isoMk h.isoPullback h.isoPullback_hom_snd
  let e' : Over.mk (pullback.snd pointedSpacesProjection (k ≫ c)) ≅
      (Over.pullback k).obj (Over.mk (pullback.snd pointedSpacesProjection c)) :=
    (Over.pullbackComp k c).app (Over.mk pointedSpacesProjection)
  exact Relation.EqvGen.trans _ _ _
    (LeftFibrationCovariantZigzag.of_iso e (leftFibrations_pullbackObject _ _ hF))
    (Relation.EqvGen.trans _ _ _ (compactPullbackZigzag hc k)
      (LeftFibrationCovariantZigzag.of_iso e'.symm
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
          leftFibrations_pointedSpacesProjection)))

end
end HigherToposTheory
