module

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOneStrict
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter4.FatOvercategory

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe v

namespace HigherToposTheory.presheaves

noncomputable section

private abbrev P := (Δ[0] : SSet.{v})
private abbrev I := (Δ[1] : SSet.{v})
private abbrev J := (Δ[2] : SSet.{v})
private abbrev atValue (i : Fin 2) : P ⟶ I :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

private def squareToTriangleOrder : Fin 2 × Fin 2 →o Fin 3 where
  toFun z := if z.1 = 0 then z.2.castLE (by decide) else 2
  monotone' := by decide

private def squareToTriangle : I ⊗ I ⟶ J := HornPrism.retraction squareToTriangleOrder

private theorem square_faces_left :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 I) ≫ squareToTriangle.{v} = stdSimplex.δ (2 : Fin 3) := by
  ext j p
  apply stdSimplex.ext
  intro i
  change (if (0 : Fin 2) = 0 then (stdSimplex.asOrderHom p i).castLE (by decide) else 2) =
    (SimplexCategory.δ (2 : Fin 3)).toOrderHom (stdSimplex.asOrderHom p i)
  generalize stdSimplex.asOrderHom p i = j'
  fin_cases j' <;> rfl

private theorem square_faces_right :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 I) ≫ squareToTriangle.{v} = SSet.const (stdSimplex.obj₀Equiv.symm 2) := by
  ext j p
  apply stdSimplex.ext
  intro i
  rfl

private theorem square_faces_bottom :
    lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ squareToTriangle.{v} =
      stdSimplex.δ (1 : Fin 3) := by
  ext j p
  apply stdSimplex.ext
  intro i
  change (if stdSimplex.asOrderHom p i = 0 then (0 : Fin 2).castLE (by decide) else 2) =
    (SimplexCategory.δ (1 : Fin 3)).toOrderHom (stdSimplex.asOrderHom p i)
  generalize stdSimplex.asOrderHom p i = j'
  fin_cases j' <;> rfl

private theorem square_faces_top :
    lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ squareToTriangle.{v} =
      stdSimplex.δ (0 : Fin 3) := by
  ext j p
  apply stdSimplex.ext
  intro i
  change (if stdSimplex.asOrderHom p i = 0 then (1 : Fin 2).castLE (by decide) else 2) =
    (SimplexCategory.δ (0 : Fin 3)).toOrderHom (stdSimplex.asOrderHom p i)
  generalize stdSimplex.asOrderHom p i = j'
  fin_cases j' <;> rfl

variable {K C : SSet.{v}} (a : K ⟶ C) (q : P ⟶ C)

private abbrev trianglePrism :
    ((K ⊗ I) ⊗ P) ⊗ I ⟶ K ⊗ J :=
  let B := (K ⊗ I) ⊗ P
  lift (fst B I ≫ fst (K ⊗ I) P ≫ fst K I)
    (lift (snd B I) (fst B I ≫ fst (K ⊗ I) P ≫ snd K I) ≫ squareToTriangle)

private abbrev facePrism (i : Fin 3) :
    (K ⊗ P) ⊗ I ⟶ K ⊗ J :=
  (fst K P ▷ I) ≫ (K ◁ stdSimplex.δ i)

set_option backward.isDefEq.respectTransparency false in
private theorem trianglePrism_zero :
    SSet.ι₀ ≫ trianglePrism (K := K) =
      fst (K ⊗ I) P ≫ (K ◁ stdSimplex.δ (2 : Fin 3)) := by
  unfold trianglePrism
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · have e := congrArg ((fst (K ⊗ I) P ≫ snd K I) ≫ ·) square_faces_left.{v}
    simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerLeft_snd]
    rw [← Category.assoc SSet.ι₀, CartesianMonoidalCategory.comp_lift, SSet.ι₀_snd, SSet.ι₀_fst_assoc]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id] at e
    exact e

set_option backward.isDefEq.respectTransparency false in
private theorem trianglePrism_one :
    SSet.ι₁ ≫ trianglePrism (K := K) =
      lift (fst (K ⊗ I) P ≫ fst K I) (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3))) := by
  unfold trianglePrism
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · have e := congrArg ((fst (K ⊗ I) P ≫ snd K I) ≫ ·) square_faces_right.{v}
    simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
    rw [← Category.assoc SSet.ι₁, CartesianMonoidalCategory.comp_lift, SSet.ι₁_snd, SSet.ι₁_fst_assoc]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id,
      SSet.comp_const] at e
    exact e

set_option backward.isDefEq.respectTransparency false in
private theorem trianglePrism_endpoint (j : Fin 2) :
    ((lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ⊗ₘ 𝟙 P) ▷ I) ≫
      trianglePrism (K := K) =
      facePrism (K := K) (if j = 0 then 1 else 0) := by
  let A := K ⊗ P
  let B := (K ⊗ I) ⊗ P
  let i : K ⟶ K ⊗ I := lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j))
  change ((i ⊗ₘ 𝟙 P) ▷ I) ≫ trianglePrism (K := K) = _
  let e : A ⊗ I ⟶ B ⊗ I := (i ⊗ₘ 𝟙 P) ▷ I
  have he : e ≫ fst B I ≫ fst (K ⊗ I) P = fst A I ≫ fst K P ≫ i := by
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, CartesianMonoidalCategory.tensorHom_fst]
  have hfirst : e ≫ fst B I ≫ fst (K ⊗ I) P ≫ fst K I = fst A I ≫ fst K P := by
    rw [reassoc_of% he]
    simp [i]
  have hparam : e ≫ fst B I ≫ fst (K ⊗ I) P ≫ snd K I =
      SSet.const (stdSimplex.obj₀Equiv.symm j) := by
    rw [reassoc_of% he]
    simp [i, SSet.comp_const]
  have hinterval : e ≫ snd B I = snd A I := CartesianMonoidalCategory.whiskerRight_snd ..
  change e ≫ trianglePrism (K := K) = _
  unfold trianglePrism facePrism
  rw [CartesianMonoidalCategory.comp_lift, hfirst, ← Category.assoc e,
    CartesianMonoidalCategory.comp_lift, hinterval, hparam]
  apply CartesianMonoidalCategory.hom_ext
  · rw [CartesianMonoidalCategory.lift_fst, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
      CartesianMonoidalCategory.whiskerRight_fst]
  · rw [CartesianMonoidalCategory.lift_snd, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.whiskerRight_snd_assoc]
    fin_cases j
    · have e := congrArg (snd A I ≫ ·) square_faces_bottom.{v}
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const] at e
      exact e
    · have e := congrArg (snd A I ≫ ·) square_faces_top.{v}
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const] at e
      exact e

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- When the first short edge is constant, the fat probes of the long edge
and the second short edge are homotopic over the given base. -/
theorem fatProbe_homotopy_of_triangle
    (T : K ⊗ J ⟶ C)
    (h₂ : (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ T = fst K I ≫ a)
    (h₀ : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3))) ≫ T =
      stdSimplex.isTerminalObj₀.from K ≫ q)
    (v₀ v₁ : Over.mk a ⟶ fatOver q)
    (c₀ : fatJoinCylinder K P ≫ (fatOvercategoryHomEquiv q K v₀.left).val =
      facePrism (K := K) 1 ≫ T)
    (c₁ : fatJoinCylinder K P ≫ (fatOvercategoryHomEquiv q K v₁.left).val =
      facePrism (K := K) 0 ≫ T) :
    SimplicialHomotopicOver v₀ v₁ := by
  let e := fatOvercategoryHomEquiv q (K ⊗ I)
  let k := fatJoin.desc (fst K I ≫ a) (trianglePrism (K := K) ≫ T) q (by
    rw [← Category.assoc, trianglePrism_zero, Category.assoc, h₂]) (by
    rw [← Category.assoc, trianglePrism_one]
    let pi : (K ⊗ I) ⊗ P ⟶ K := fst (K ⊗ I) P ≫ fst K I
    have hp : lift pi (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3))) =
        pi ≫ lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3))) := by
      rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
    rw [hp, Category.assoc, h₀, ← Category.assoc]
    exact congrArg (· ≫ q) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  let h := e.symm ⟨k, fatJoin.inr_desc ..⟩
  have hh : (fatOvercategoryHomEquiv q (K ⊗ I) h).val = k :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have hv (w : Over.mk a ⟶ fatOver q) :
      fatJoinInl K P ≫ (fatOvercategoryHomEquiv q K w.left).val = a :=
    (fatOvercategoryProjection_homEquiv q w.left).symm.trans (Over.w w)
  have step (i : Fin 2) (w : Over.mk a ⟶ fatOver q)
      (hw : fatJoinCylinder K P ≫ (fatOvercategoryHomEquiv q K w.left).val =
        facePrism (K := K) (if i = 0 then 1 else 0) ≫ T) :
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h = w.left := by
    let j := lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i))
    apply (fatOvercategoryHomEquiv q K).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_naturality, hh]
    apply fatJoin.hom_ext
    · rw [← Category.assoc, fatJoin.inl_map, Category.assoc, hv]
      dsimp only [k]
      rw [fatJoin.inl_desc, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    · rw [← Category.assoc, fatJoin.cylinder_map, Category.assoc, hw]
      dsimp only [k]
      rw [fatJoin.cylinder_desc, ← Category.assoc, trianglePrism_endpoint]
    · rw [← Category.assoc, fatJoin.inr_map, Category.id_comp]
      exact (fatJoin.inr_desc ..).trans (fatOvercategoryHomEquiv q K w.left).property.symm
  refine ⟨simplicialHomotopyOfCylinder h (step 0 v₀ (by simpa using c₀))
    (step 1 v₁ (by simpa using c₁)), ?_⟩
  change h ≫ fatOvercategoryProjection q = _
  rw [fatOvercategoryProjection_homEquiv, hh]
  exact fatJoin.inl_desc ..

end
end HigherToposTheory.presheaves
