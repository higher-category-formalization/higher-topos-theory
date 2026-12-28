module

import all HigherToposTheory.Chapter7.CoherentHypercoverRefinement
import LeanFormalizations.Quasicategories.SimplicialLeftAdjointMonomorphisms
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment

/-! The finite completed square retains its top and bottom probes after an
acyclic refinement of the original hypercover. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open LocalModelStructure
open CoherentHypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private theorem exists_common_stage_eq {K X : SSet.{u}} [K.Finite] {i j : ℕ}
    (f : K ⟶ (exIterate i).obj X) (g : K ⟶ (exIterate j).obj X)
    (h : f ≫ (exInfinityι i).app X = g ≫ (exInfinityι j).app X) :
    ∃ (k : ℕ) (hi : i ≤ k) (hj : j ≤ k),
      f ≫ (exSequence.map (homOfLE hi)).app X =
        g ≫ (exSequence.map (homOfLE hj)).app X := by
  let : PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op K)) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  let : IsFinitelyPresentable.{0} K :=
    isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr inferInstance
  obtain ⟨k, p, q, hpq⟩ :=
    IsFinitelyPresentable.exists_eq_of_isColimit (exInfinityIsColimit X) f g h
  exact ⟨k, leOfHom p, leOfHom q, hpq⟩

section DiagramStageMate

variable {C : Type u} [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment

private def diagramStageMate (n : ℕ) (P F : C ⥤ SSet.{u}) (K : SSet.{u}) :
    (K ⟶ (exIterate n).obj (simplicialPresheafMappingSpace P F)) ≃
      (presheafTensor P ((sdIterate n).obj K) ⟶ F) :=
  (stageMate n K (simplicialPresheafMappingSpace P F)).trans
    ((diagramTensorHom C).homEquiv (X₁ := P) (X₂ := (sdIterate n).obj K) (X₃ := F)).symm

private theorem diagramStageMate_parameter (n : ℕ) {P F : C ⥤ SSet.{u}}
    {K L : SSet.{u}} (a : K ⟶ L)
    (g : L ⟶ (exIterate n).obj (simplicialPresheafMappingSpace P F)) :
    diagramStageMate n P F K (a ≫ g) =
      presheafTensorMapRight P ((sdIterate n).map a) ≫ diagramStageMate n P F L g := by
  unfold diagramStageMate
  rw [Equiv.trans_apply, stageMate_naturality_source]
  exact (diagramTensorHom C).homEquiv_symm_naturality_two (X₁ := P) (X₃ := F)
    ((sdIterate n).map a) (stageMate n L (simplicialPresheafMappingSpace P F) g)

private theorem diagramStageMate_precomp (n : ℕ) {P Q F : C ⥤ SSet.{u}}
    (r : P ⟶ Q) {K : SSet.{u}}
    (g : K ⟶ (exIterate n).obj (simplicialPresheafMappingSpace Q F)) :
    diagramStageMate n P F K
        (g ≫ (exIterate n).map (simplicialPresheafMappingPrecomp F r)) =
      presheafTensorMapLeft r ((sdIterate n).obj K) ≫ diagramStageMate n Q F K g := by
  have hr : ((eHomFunctor SSet.{u} (C ⥤ SSet.{u})).map r.op).app F =
      simplicialPresheafMappingPrecomp F r := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    apply NatTrans.ext
    funext T
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    rintro ⟨x, t⟩
    rfl
  unfold diagramStageMate
  rw [Equiv.trans_apply, stageMate_naturality_target, ← hr]
  exact (diagramTensorHom C).homEquiv_symm_naturality_one (X₂ := (sdIterate n).obj K)
    (X₃ := F) r (stageMate n K (simplicialPresheafMappingSpace Q F) g)

private theorem diagramStageMate_postcomp (n : ℕ) {P F G : C ⥤ SSet.{u}}
    (f : F ⟶ G) {K : SSet.{u}}
    (g : K ⟶ (exIterate n).obj (simplicialPresheafMappingSpace P F)) :
    diagramStageMate n P G K
        (g ≫ (exIterate n).map (simplicialPresheafMappingPostcomp P f)) =
      diagramStageMate n P F K g ≫ f := by
  have hf : ((eHomFunctor SSet.{u} (C ⥤ SSet.{u})).obj (Opposite.op P)).map f =
      simplicialPresheafMappingPostcomp P f := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    apply NatTrans.ext
    funext T
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    rintro ⟨x, t⟩
    rfl
  unfold diagramStageMate
  rw [Equiv.trans_apply, stageMate_naturality_target, ← hf]
  exact (diagramTensorHom C).homEquiv_symm_naturality_three (X₁ := P)
    (X₂ := (sdIterate n).obj K) f (stageMate n K (simplicialPresheafMappingSpace P F) g)

end DiagramStageMate

variable {C : Type u} [SmallCategory C] {B : Cᵒᵖ ⥤ SSet.{u}}
  {A : ObjectProperty (Over B)} {a : A.FullSubcategory}
  (accepted : ∀ w : A.FullSubcategory, (w ⟶ a) → Prop)
  {F G : Cᵒᵖ ⥤ SSet.{u}} {f : F ⟶ G}

private abbrev precomp {P Q : Cᵒᵖ ⥤ SSet.{u}} (r : P ⟶ Q) (H : Cᵒᵖ ⥤ SSet.{u}) :=
  simplicialPresheafMappingPrecomp H r

private abbrev postcomp (P : Cᵒᵖ ⥤ SSet.{u}) :=
  simplicialPresheafMappingPostcomp P f

/-- Transfer a specified strict finite lifting interface through Ex∞,
retaining the same admissible strict refinement and both prescribed maps. -/
theorem exists_completed_lift_of_finite
    (hRaw : ∀ {P Q : SSet.{u}} (j : P ⟶ Q) [Mono j] [Q.Finite]
      (u : presheafTensor a.obj.left P ⟶ F) (v : presheafTensor a.obj.left Q ⟶ G),
      u ≫ f = presheafTensorMapRight a.obj.left j ≫ v →
      ∃ (w : A.FullSubcategory) (r : w ⟶ a) (h : presheafTensor w.obj.left Q ⟶ F),
        accepted w r ∧
        presheafTensorMapRight w.obj.left j ≫ h = presheafTensorMapLeft r.hom.left P ≫ u ∧
        h ≫ f = presheafTensorMapLeft r.hom.left Q ≫ v) {K L : SSet.{u}} (i : K ⟶ L) [Mono i] [L.Finite]
    (top : K ⟶ exInfinity.obj (simplicialPresheafMappingSpace a.obj.left F))
    (bot : L ⟶ exInfinity.obj (simplicialPresheafMappingSpace a.obj.left G))
    (sq : top ≫ exInfinity.map (postcomp (f := f) a.obj.left) = i ≫ bot) :
    ∃ (w : A.FullSubcategory) (r : w ⟶ a)
      (h : L ⟶ exInfinity.obj (simplicialPresheafMappingSpace w.obj.left F)),
      accepted w r ∧
      i ≫ h = top ≫ exInfinity.map (precomp r.hom.left F) ∧
      h ≫ exInfinity.map (postcomp (f := f) w.obj.left) =
        bot ≫ exInfinity.map (precomp r.hom.left G) := by
  let : K.Finite := SSet.finite_of_mono i
  let M := simplicialPresheafMappingSpace a.obj.left F
  let N := simplicialPresheafMappingSpace a.obj.left G
  let p : M ⟶ N := postcomp (f := f) a.obj.left
  obtain ⟨j, u, hu⟩ := exists_factorization top
  obtain ⟨k, v, hv⟩ := exists_factorization bot
  obtain ⟨l, hj, hk, hl⟩ :=
    exists_common_stage_eq (u ≫ (exIterate j).map p) (i ≫ v) (by
      rw [Category.assoc u, (exInfinityι j).naturality, ← Category.assoc, hu,
        Category.assoc i, hv]
      exact sq)
  let s : exIterate.{u} j ⟶ exIterate.{u} l := exSequence.map (homOfLE hj)
  let t : exIterate.{u} k ⟶ exIterate.{u} l := exSequence.map (homOfLE hk)
  let u' : K ⟶ (exIterate l).obj M := u ≫ s.app M
  let v' : L ⟶ (exIterate l).obj N := v ≫ t.app N
  have hu' : u' ≫ (exInfinityι l).app M = top := by
    change (u ≫ s.app M) ≫ _ = _
    rw [Category.assoc]
    exact (congrArg (u ≫ ·) ((exInfinityCocone M).w (homOfLE hj))).trans hu
  have hv' : v' ≫ (exInfinityι l).app N = bot := by
    change (v ≫ t.app N) ≫ _ = _
    rw [Category.assoc]
    exact (congrArg (v ≫ ·) ((exInfinityCocone N).w (homOfLE hk))).trans hv
  have hsq : u' ≫ (exIterate l).map p = i ≫ v' := by
    change (u ≫ s.app M) ≫ (exIterate l).map p = i ≫ v ≫ t.app N
    rw [Category.assoc, ← s.naturality p]
    simpa only [Category.assoc] using hl
  let i' := (sdIterate l).map i
  let : Mono i' := mono_subdivisionMap l i
  let : ((sdIterate l).obj L).Finite := finite_sdIterate l L
  let U := diagramStageMate l a.obj.left F K u'
  let V := diagramStageMate l a.obj.left G L v'
  have hUV : U ≫ f = presheafTensorMapRight a.obj.left i' ≫ V := by
    change diagramStageMate l a.obj.left F K u' ≫ f =
      presheafTensorMapRight a.obj.left ((sdIterate l).map i) ≫ diagramStageMate l a.obj.left G L v'
    rw [← diagramStageMate_postcomp, ← diagramStageMate_parameter]
    exact congrArg (diagramStageMate l a.obj.left G K) hsq
  obtain ⟨w, r, H, hr, hK, hL⟩ := hRaw i' U V hUV
  let M' := simplicialPresheafMappingSpace w.obj.left F
  let h' := (diagramStageMate l w.obj.left F L).symm H
  have hhK : i ≫ h' = u' ≫ (exIterate l).map (precomp r.hom.left F) := by
    apply (diagramStageMate l w.obj.left F K).injective
    rw [diagramStageMate_parameter, diagramStageMate_precomp]
    simpa only [h', Equiv.apply_symm_apply] using hK
  have hhL : h' ≫ (exIterate l).map (postcomp (f := f) w.obj.left) =
      v' ≫ (exIterate l).map (precomp r.hom.left G) := by
    apply (diagramStageMate l w.obj.left G L).injective
    rw [diagramStageMate_postcomp, diagramStageMate_precomp]
    simpa only [h', Equiv.apply_symm_apply] using hL
  refine ⟨w, r, h' ≫ (exInfinityι l).app M', hr, ?_, ?_⟩
  · rw [← Category.assoc, hhK, Category.assoc, (exInfinityι l).naturality, ← Category.assoc, hu']
  · rw [Category.assoc, ← (exInfinityι l).naturality, ← Category.assoc, hhL, Category.assoc,
      (exInfinityι l).naturality, ← Category.assoc, hv']

end
end HigherToposTheory.HoyoisEquivalenceRecognition
