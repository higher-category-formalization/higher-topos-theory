module

public import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SpacesSliceHomotopyGroups
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.SliceConnectivity

/-!
# Pairs of parallel edges as cones

The two-point cone with legs `f,g` is defined by the actual pullback of
point slices. For a zero-type the identity pair is subterminal, by the
self-diagonal comparison in the proof of HTT 5.5.6.15.
-/

public section
open CategoryTheory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories (leftJoinExtensionsProjection pointOvercategoryIdentity)
universe u
namespace HigherToposTheory.RelativePairCone
noncomputable section

variable {D E : SSet.{u}} {a y : D _⦋0⦌}

/-- The category of pairs of arrows with common source and target `y`. -/
abbrev cones (y : D _⦋0⦌) := simplicialOvercategory (SSet.const y : (∂Δ[1] : SSet.{u}) ⟶ D)

private def leg (y : D _⦋0⦌) (i : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u})) : cones y ⟶
    simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) :=
  simplicialOvercategoryRestrict i (SSet.comp_const i y)

private theorem square (y : D _⦋0⦌) :
    IsPullback (leg y boundaryOneInl) (leg y boundaryOneInr)
      (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ D))
      (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ D)) := by
  let z := (Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u}))).to D
  have h := isPullback_simplicialOvercategoryRestrict_of_isPushout isPushout_boundaryOne
    (p := (SSet.const y : (∂Δ[1] : SSet.{u}) ⟶ D)) (pB := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D))
    (pD := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) (pA := z)
    (SSet.comp_const _ y) (SSet.comp_const _ y)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  have := isIso_simplicialOvercategoryProjection_of_isInitial Subcomplex.isInitialBot z
  exact h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (asIso (simplicialOvercategoryProjection z)) (by simp [leg]) (by simp [leg])
    (by simp [simplicialOvercategoryRestrict_projection])
    (by simp [simplicialOvercategoryRestrict_projection])

/-- The actual pair, glued along its common source. -/
def pair (f g : Edge a y) : (cones y) _⦋0⦌ :=
  SSet.yonedaEquiv ((square y).lift (SSet.const (overcategoryVertex f))
    (SSet.const (overcategoryVertex g)) (by
      rw [SSet.const_comp, SSet.const_comp, simplicialOvercategoryProjection_overcategoryVertex,
        simplicialOvercategoryProjection_overcategoryVertex]))

private theorem pair_left (f g : Edge a y) :
    (leg y boundaryOneInl).app (op ⦋0⦌) (pair f g) = overcategoryVertex f := by
  rw [pair, ← SSet.yonedaEquiv_comp, IsPullback.lift_fst, SSet.yonedaEquiv_const]

private theorem pair_right (f g : Edge a y) :
    (leg y boundaryOneInr).app (op ⦋0⦌) (pair f g) = overcategoryVertex g := by
  rw [pair, ← SSet.yonedaEquiv_comp, IsPullback.lift_snd, SSet.yonedaEquiv_const]

/-- Postcompose both legs including the change of the constant base. -/
def map (F : D ⟶ E) (y : D _⦋0⦌) : cones y ⟶ cones (F.app (op ⦋0⦌) y) :=
  simplicialOvercategoryChange (SSet.const y) (𝟙 (∂Δ[1] : SSet.{u})) F
    (by rw [Category.id_comp, SSet.const_comp])

private theorem map_leg (F : D ⟶ E) (y : D _⦋0⦌) (i : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u})) :
    map F y ≫ leg _ i = leg y i ≫ pointSliceMap F y := by
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  have h := simplicialOvercategoryHomEquiv_restrict i (SSet.comp_const i y) (𝟙 (cones y))
  rw [Category.id_comp] at h
  rw [leg, simplicialOvercategoryHomEquiv_restrict, pointSliceMap,
    simplicialOvercategoryHomEquiv_change, leg, h, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.assoc]
  have hm : (𝟙 (cones y)) ≫ map F y = map F y := Category.id_comp _
  rw [← hm, map, simplicialOvercategoryHomEquiv_change, ← prod_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

theorem map_pair (F : D ⟶ E) (f g : Edge a y) :
    (map F y).app (op ⦋0⦌) (pair f g) = pair (f.map F) (g.map F) := by
  apply SSet.yonedaEquiv.symm.injective
  apply (square _).hom_ext
  · rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, map_leg, ← Category.assoc,
      SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp,
      pair_left, pair_left, pointSliceMap_overcategoryVertex]
  · rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, map_leg, ← Category.assoc,
      SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp,
      pair_right, pair_right, pointSliceMap_overcategoryVertex]

private theorem shared_id (y : D _⦋0⦌) :
    (simplicialOvercategoryIsoShared (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)).hom.app (op ⦋0⦌)
      (overcategoryVertex (Edge.id y)) = pointOvercategoryIdentity y := by
  let e := simplicialOvercategoryIsoShared (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
  change (e.inv ≫ e.hom).app (op ⦋0⦌) (sharedOvercategoryVertex (Edge.id y)) = _
  rw [e.inv_hom_id]
  change sharedOvercategoryVertex (Edge.id y) = _
  apply (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv _ ⦋0⦌).injective
  apply Subtype.ext
  rw [sharedOvercategoryVertex_simplexEquiv_val, Edge.id_edge,
    ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const, SSet.comp_const]
  exact (LeanFormalizations.Quasicategories.pointOvercategoryIdentity_right y).symm

/-- The diagonal over the two-point boundary is subterminal for a zero-type. -/
theorem subterminal_pair_id [D.Quasicategory] (hy : IsTruncatedObject 0 y) :
    IsTruncatedObject (-1) (pair (Edge.id y) (Edge.id y)) := by
  let := quasicategory_simplicialOvercategory (SSet.const y : (∂Δ[1] : SSet.{u}) ⟶ D)
  let e := simplicialOvercategoryIsoShared (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
  let p := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
  have h : IsPullback (leg y boundaryOneInl ≫ e.hom) (leg y boundaryOneInr ≫ e.hom) p p :=
    (square y).of_iso (Iso.refl _) e e (Iso.refl _)
      (by simp) (by simp) (by simp [e, p, simplicialOvercategoryIsoShared_projection])
      (by simp [e, p, simplicialOvercategoryIsoShared_projection])
  let i := h.isoPullback
  let := quasicategory_of_iso i.symm
  rw [← isTruncatedObject_iff_of_categoricalEquivalence (categoricalEquivalences.of_isIso i.hom)]
  have hi : i.hom.app (op ⦋0⦌) (pair (Edge.id y) (Edge.id y)) =
      SSet.yonedaEquiv (pullback.lift (SSet.const (pointOvercategoryIdentity y))
        (SSet.const (pointOvercategoryIdentity y)) (show _ ≫ p = _ ≫ p from rfl)) := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, h.isoPullback_hom_fst,
        Equiv.symm_apply_apply, pullback.lift_fst, ← Category.assoc, SSet.yonedaEquiv_symm_comp,
        SSet.yonedaEquiv_symm_comp, pair_left, show e.hom.app _ _ = _ from shared_id y,
        SSet.yonedaEquiv_symm_zero]
    · rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, h.isoPullback_hom_snd,
        Equiv.symm_apply_apply, pullback.lift_snd, ← Category.assoc, SSet.yonedaEquiv_symm_comp,
        SSet.yonedaEquiv_symm_comp, pair_right, show e.hom.app _ _ = _ from shared_id y,
        SSet.yonedaEquiv_symm_zero]
  rw [hi]
  exact (isTruncatedObject_selfDiagonal_iff y (by decide : (-1 : ℤ) ≤ 0)).1 hy

end
end HigherToposTheory.RelativePairCone
