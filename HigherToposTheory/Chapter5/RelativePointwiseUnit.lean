module

public import HigherToposTheory.Chapter5.PointwiseUnitCriterion
import HigherToposTheory.Chapter5.RelativeAssociatedCylinder
import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.PointwiseUnitCriterion
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence

/-!
# Pointwise units with a prescribed restriction

A transformation on a simplicial subset containing all vertices, whose
components are pointwise units, extends to a global unit. The new left
adjoint agrees with the supplied functor on the entire subset.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open CartesianIntervalCorrespondence IntervalCorrespondence

variable {A C D : SSet.{u}}

private theorem prism_last (A : SSet.{u}) :
    (colored (prism A)).ι ≫ fst A Δ[1] ≫ intervalFace A 1 = (colored (prism A)).ι := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, intervalFace, lift_fst, Category.comp_id]
  · rw [Category.assoc, Category.assoc, intervalFace, lift_snd, SSet.comp_const, SSet.comp_const]
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro k
    have hx : x.val.2 ∈ (stdSimplex.face {1}).obj (op ⦋n⦌) := x.property
    exact (Finset.mem_singleton.mp ((stdSimplex.mem_face_iff {1} x.val.2).mp hx k)).symm

variable (R : D ⟶ C) (j : A ⟶ C) (g : A ⟶ D) (H : SSet.Homotopy j (g ≫ R))

private def unitProbe : prism A ⟶ totalOver R :=
  (probeEquiv R _).symm ⟨H.h, (colored (prism A)).ι ≫ fst A Δ[1] ≫ g, by
    have h : intervalFace A 1 ≫ H.h = g ≫ R := H.h₁
    conv_lhs => rw [← prism_last A, Category.assoc, Category.assoc, h]
    simp only [Category.assoc]⟩

private theorem unitProbe_base :
    (probeEquiv R _ (unitProbe R j g H)).base = H.h := by
  rw [unitProbe, Equiv.apply_symm_apply]

private theorem unitProbe_label :
    (probeEquiv R _ (unitProbe R j g H)).label = (colored (prism A)).ι ≫ fst A Δ[1] ≫ g := by
  rw [unitProbe, Equiv.apply_symm_apply]

private def unitCylinder :
    (correspondence R).Cylinder (j ≫ (correspondence R).sourceInclusion)
      (g ≫ (correspondence R).targetInclusion) where
  hom := (unitProbe R j g H).left
  over := Over.w _
  atSource := by
    suffices h : cylinderFace A 0 ≫ unitProbe R j g H = constantProbeMap j 0 ≫ sourceOver R
      from congrArg Over.Hom.left h
    apply probeEquiv_ext R
    · rw [probeEquiv_precomp_base, probeEquiv_precomp_base, unitProbe_base, probeEquiv_sourceOver]
      exact H.h₀.trans (Category.comp_id _).symm
    · exact ((colored_zero A).symm ▸ SSet.Subcomplex.isInitialBot (X := A)).hom_ext _ _
  atTarget := by
    suffices h : cylinderFace A 1 ≫ unitProbe R j g H = constantProbeMap g 1 ≫ targetOver R
      from congrArg Over.Hom.left h
    apply probeEquiv_ext R
    · rw [probeEquiv_precomp_base, probeEquiv_precomp_base, unitProbe_base, probeEquiv_targetOver]
      exact H.h₁.trans (congrArg (g ≫ ·) (Category.id_comp R).symm)
    · rw [probeEquiv_precomp_label, probeEquiv_precomp_label, unitProbe_label,
        probeEquiv_targetOver, coloredMap_ι_assoc]
      change (colored (constantProbe A 1)).ι ≫ intervalFace A 1 ≫ fst A Δ[1] ≫ g =
        coloredMap (constantProbeMap g 1) ≫ (colored (constantProbe D 1)).ι ≫ 𝟙 D
      rw [coloredMap_ι_assoc]
      rw [lift_fst_assoc]
      change _ ≫ 𝟙 A ≫ g = _ ≫ g ≫ 𝟙 D
      rw [Category.id_comp, Category.comp_id]

private theorem unitCylinder_edge (a : A _⦋0⦌)
    (e : Edge (j.app (op ⦋0⦌) a) (R.app (op ⦋0⦌) (g.app (op ⦋0⦌) a)))
    (he : SSet.yonedaEquiv.symm e.edge = intervalEdge a ≫ H.h) :
    intervalEdge a ≫ (unitCylinder R j g H).hom = unitEdge R e := by
  let u : Over.mk (𝟙 (Δ[1] : SSet.{u})) ⟶ prism A :=
    Over.homMk (intervalEdge a) (lift_snd _ _)
  suffices h : u ≫ unitProbe R j g H = unitEdgeOver R e from congrArg Over.Hom.left h
  apply probeEquiv_ext R
  · rw [probeEquiv_precomp_base, unitProbe_base, unitEdgeOver_base, he]
    rfl
  · rw [probeEquiv_precomp_label, unitProbe_label, coloredMap_ι_assoc, unitEdgeOver_label]
    change _ ≫ intervalEdge a ≫ fst A Δ[1] ≫ g = _
    rw [lift_fst_assoc, SSet.const_comp]

variable [C.Quasicategory] [D.Quasicategory]

omit [D.Quasicategory] in
private theorem unit_congr {x : C _⦋0⦌} {y z : D _⦋0⦌}
    (e : Edge x (R.app (op ⦋0⦌) y)) (d : Edge x (R.app (op ⦋0⦌) z))
    (hy : y = z) (hd : e.edge = d.edge) (hu : IsPointwiseUnit R e) : IsPointwiseUnit R d := by
  subst z
  rwa [← Edge.ext hd]

/-- Extend a partial unit with universal components. The left adjoint and
unit returned here restrict strictly to `g` and `H` along `j`. -/
theorem exists_relative_pointwiseUnit [Mono j] (hj : Function.Surjective (j.app (op ⦋0⦌)))
    (hu : ∀ a, ∃ e : Edge (j.app (op ⦋0⦌) a) (R.app (op ⦋0⦌) (g.app (op ⦋0⦌) a)),
      SSet.yonedaEquiv.symm e.edge = intervalEdge a ≫ H.h ∧ IsPointwiseUnit R e) :
    ∃ (G : C ⟶ D) (η : AdjunctionUnitTransformation G R),
      IsQuasicategoryLeftAdjoint G R ∧ η.IsUnit ∧ j ≫ G = g ∧ j ▷ Δ[1] ≫ η.h = H.h := by
  let M := correspondence R
  have hp : IsCocartesianFibration M.projection := by
    apply (M.isCocartesianFibration_iff_exists_leftAdjoint
      (isCartesianFibration_correspondence R) (isAssociatedRight R)).2
    apply exists_leftAdjoint_of_forall_exists_isPointwiseUnit
    intro x
    obtain ⟨a, rfl⟩ := hj x
    obtain ⟨e, _, he⟩ := hu a
    exact ⟨_, e, he⟩
  let K : M.Cylinder (j ≫ 𝟙 C ≫ M.sourceInclusion) (g ≫ M.targetInclusion) :=
    ⟨(unitCylinder R j g H).hom, (unitCylinder R j g H).over,
      by rw [Category.id_comp]; exact (unitCylinder R j g H).atSource,
      (unitCylinder R j g H).atTarget⟩
  have hk (a : A _⦋0⦌) : IsCocartesianEdge M.projection (intervalEdge a ≫ K.hom) := by
    obtain ⟨e, he, h⟩ := hu a
    change IsCocartesianEdge M.projection (intervalEdge a ≫ (unitCylinder R j g H).hom)
    rw [unitCylinder_edge R j g H a e he]
    exact isCocartesianEdge_unitEdge R e h
  obtain ⟨G, L, hG, hL, _⟩ := M.exists_relative_cocartesianCylinder hp j (𝟙 C) g K hk
  let η : AdjunctionUnitTransformation G R := {
    h := L.hom ≫ sourceCoordinate R
    h₀ := by
      change intervalFace C 0 ≫ L.hom ≫ sourceCoordinate R = _
      rw [← Category.assoc, L.atSource, Category.id_comp]
      exact sourceInclusion_sourceCoordinate R
    h₁ := by
      change intervalFace C 1 ≫ L.hom ≫ sourceCoordinate R = _
      rw [← Category.assoc, L.atTarget, Category.assoc, targetInclusion_sourceCoordinate]
      rfl
    rel := ((Subcomplex.isInitialBot (X := C)).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  have hr : j ▷ Δ[1] ≫ η.h = H.h := by
    change j ▷ Δ[1] ≫ L.hom ≫ sourceCoordinate R = _
    rw [← Category.assoc, hL]
    exact (probeEquiv_base_eq_comp_sourceCoordinate R (unitProbe R j g H)).symm.trans
      (unitProbe_base R j g H)
  have hη : η.IsUnit := by
    intro x
    obtain ⟨a, rfl⟩ := hj x
    obtain ⟨e, he, h⟩ := hu a
    refine unit_congr R e (η.component _) (ConcreteCategory.congr_hom
      (NatTrans.congr_app hG.symm _) a) ?_ h
    apply SSet.yonedaEquiv.symm.injective
    rw [he, ← hr, η.component_yoneda, ← Category.assoc]
    congr 1
    rw [intervalEdge, lift_whiskerRight, SSet.const_comp]
  exact ⟨G, η, (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation G R).2 ⟨η, hη⟩,
    hη, hG, hr⟩

end

end HigherToposTheory
