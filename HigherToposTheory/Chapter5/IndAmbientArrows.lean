module

public import HigherToposTheory.Chapter5.IndAmbientCones
public import HigherToposTheory.Chapter4.PointedMappingFiberComparison
public import HigherToposTheory.Chapter4.GeometricUniverseLift
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Fixed-source arrow families under universe lift

The exponential comparison on the standard edge identifies the two endpoint
maps, hence the actual fixed-source pullback and its target projection.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped MonoidalCategory Simplicial CategoryTheory.Prod

universe u w

namespace HigherToposTheory.IndAmbient

noncomputable section

/-- Compare the actual arrow simplicial sets across the universe lift. -/
def liftArrows (B : SSet.{u}) :
    lift.{u,w}.obj ((ihom (Δ[1] : SSet.{u})).obj B) ⟶
      (ihom (Δ[1] : SSet.{max u w})).obj (lift.{u,w}.obj B) :=
  simplicialULiftExpComparison.{u,w} Δ[1] B ≫
    (pre (uliftStdIso.{u,w} ⦋1⦌).inv).app (lift.{u,w}.obj B)

private theorem isIso_liftArrows (B : SSet.{u}) : IsIso (liftArrows.{u,w} B) := by
  let := isIso_simplicialULiftExpComparison.{u,w} Δ[1] B
  let G := MonoidalClosed.internalHom (C := SSet.{max u w})
  let : IsIso ((pre (uliftStdIso.{u,w} ⦋1⦌).inv).app (lift.{u,w}.obj B)) :=
    inferInstanceAs (IsIso ((G.map (uliftStdIso.{u,w} ⦋1⦌).inv.op).app (lift.{u,w}.obj B)))
  unfold liftArrows
  infer_instance

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem liftArrows_endpoint (B : SSet.{u}) (i : Fin 2) :
    liftArrows.{u,w} B ≫ arrowEndpoint (lift.{u,w}.obj B) i =
      lift.map (arrowEndpoint B i) := by
  unfold liftArrows
  rw [← curry_uncurry (simplicialULiftExpComparison.{u,w} Δ[1] B ≫ _), curry_arrowEndpoint]
  rw [uncurry_pre_app, simplicialULiftExpComparison, uncurry_curry, arrowEndpoint,
    Functor.map_comp]
  rw [← Category.assoc, ← Category.assoc]
  apply congrArg (fun f ↦ f ≫ lift.{u,w}.map ((ihom.ev Δ[1]).app B))
  let F := lift.{u,w}
  let T := (ihom (Δ[1] : SSet.{u})).obj B
  let e := uliftStdIso.{u,w} ⦋1⦌
  let μ := asIso (Functor.LaxMonoidal.μ F (Δ[1] : SSet.{u}) T)
  apply (cancel_mono μ.inv).1
  change ((leftCylinderEndpoint i (F.obj T) ≫ e.inv ▷ F.obj T) ≫ μ.hom) ≫ μ.inv =
    F.map (leftCylinderEndpoint i T) ≫ μ.inv
  rw [Category.assoc, μ.hom_inv_id, Category.comp_id]
  have h₀ : μ.inv ≫ CartesianMonoidalCategory.fst _ _ = F.map (CartesianMonoidalCategory.fst _ _) := by
    rw [← Functor.Monoidal.μ_fst F (Δ[1] : SSet.{u}) T]
    exact μ.inv_hom_id_assoc _
  have h₁ : μ.inv ≫ CartesianMonoidalCategory.snd _ _ = F.map (CartesianMonoidalCategory.snd _ _) := by
    rw [← Functor.Monoidal.μ_snd F (Δ[1] : SSet.{u}) T]
    exact μ.inv_hom_id_assoc _
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, h₀, CartesianMonoidalCategory.whiskerRight_fst,
      ← Category.assoc, ← Functor.map_comp]
    simp only [leftCylinderEndpoint, CartesianMonoidalCategory.lift_fst]
    rw [SSet.const_comp]
    rfl
  · rw [Category.assoc, Category.assoc, h₁, CartesianMonoidalCategory.whiskerRight_snd, ← Functor.map_comp]
    simp only [leftCylinderEndpoint, CartesianMonoidalCategory.lift_snd]
    exact (F.map_id T).symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual fixed-source arrow simplicial set is preserved by the universe lift. -/
def liftFixedSourceIso {B : SSet.{u}} (x : B _⦋0⦌) :
    lift.{u,w}.obj (fixedSourceArrows x) ≅ fixedSourceArrows (X := lift.{u,w}.obj B) (ULift.up x) := by
  let F := lift.{u,w}
  let : PreservesLimitsOfShape WalkingCospan F := by
    unfold F lift SSet.uliftFunctor
    infer_instance
  letI := isIso_liftArrows.{u,w} B
  have h : IsPullback
      (F.map (fixedSourceArrowsInclusion x) ≫ liftArrows.{u,w} B)
      (F.map (pullback.snd (arrowEndpoint B 0) (SSet.const x : Δ[0] ⟶ B)) ≫
        (uliftStdIso.{u,w} ⦋0⦌).hom)
      (arrowEndpoint (F.obj B) 0) (SSet.const (ULift.up x)) :=
    ((IsPullback.of_hasPullback (arrowEndpoint B 0) (SSet.const x : Δ[0] ⟶ B)).map F).of_iso
    (Iso.refl _) (asIso (liftArrows.{u,w} B)) (uliftStdIso.{u,w} ⦋0⦌) (Iso.refl (F.obj B))
    (Category.id_comp _).symm (Category.id_comp _).symm
    ((Category.comp_id _).trans (liftArrows_endpoint B 0).symm)
    (by
      change F.map (SSet.const x : Δ[0] ⟶ B) ≫ 𝟙 _ =
        (uliftStdIso.{u,w} ⦋0⦌).hom ≫ _
      rw [Category.comp_id, ← lift_const x, Iso.hom_inv_id_assoc])
  exact h.isoPullback

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem liftFixedSourceIso_target {B : SSet.{u}} (x : B _⦋0⦌) :
    (liftFixedSourceIso.{u,w} x).hom ≫ fixedSourceArrowsTarget (X := lift.{u,w}.obj B) (ULift.up x) =
      lift.{u,w}.map (fixedSourceArrowsTarget x) := by
  unfold fixedSourceArrowsTarget fixedSourceArrowsInclusion
  rw [← Category.assoc, liftFixedSourceIso, IsPullback.isoPullback_hom_fst,
    Category.assoc, liftArrows_endpoint, Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The geometric weak equivalence test on a cone pullback transports along
the lifted projection and the actual join isomorphism. -/
theorem geometric_pullback_liftCone {K B E : SSet.{u}} (p : E ⟶ B)
    (c : simplicialRightCone K ⟶ B) {E' : SSet.{max u w}}
    (p' : E' ⟶ lift.{u,w}.obj B) (e : lift.{u,w}.obj E ≅ E')
    (he : e.hom ≫ p' = lift.{u,w}.map p)
    (h : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd p c) (simplicialRightConeDiagram.app K))) :
    simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd p' (liftCone.{u,w} c))
      (simplicialRightConeDiagram.app (lift.{u,w}.obj K))) := by
  let F := lift.{u,w}
  let j := simplicialRightConeDiagram.app K
  let j' := simplicialRightConeDiagram.app (F.obj K)
  let a := uliftJoinStdIso.{u,w} K ⦋0⦌
  let q := liftCone.{u,w} c
  let : PreservesLimitsOfShape WalkingCospan F := by
    unfold F lift SSet.uliftFunctor
    infer_instance
  have hq : F.map c ≫ 𝟙 _ = a.hom ≫ q := by
    unfold q liftCone
    change F.map c ≫ 𝟙 _ = a.hom ≫ a.inv ≫ F.map c
    simp only [Iso.hom_inv_id_assoc, Category.comp_id]
  let h₀ := ((IsPullback.of_hasPullback p c).map F).of_iso
    (Iso.refl _) e a (Iso.refl (F.obj B)) (Category.id_comp _).symm (Category.id_comp _).symm
    ((Category.comp_id _).trans he.symm) hq
  have hs : F.map (pullback.snd p c) ≫ a.hom = h₀.isoPullback.hom ≫ pullback.snd p' q :=
    h₀.isoPullback_hom_snd.symm
  have hj : F.map j ≫ a.hom = (Iso.refl (F.obj K)).hom ≫ j' :=
    (uliftJoinStdIso_inl K ⦋0⦌).trans (Category.id_comp j').symm
  let h₁ := ((IsPullback.of_hasPullback (pullback.snd p c) j).map F).of_iso
    (Iso.refl _) h₀.isoPullback (Iso.refl (F.obj K)) a (Category.id_comp _).symm
    (Category.id_comp _).symm hs hj
  have hh : simplicialGeometricWeakEquivalences
      (h₁.isoPullback.hom ≫ pullback.fst (pullback.snd p' q) j') := by
    rw [h₁.isoPullback_hom_fst]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2 h)
      (simplicialGeometricWeakEquivalences.of_isIso _)
  exact (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso _ _).1 hh


end

end HigherToposTheory.IndAmbient
