module

import all HigherToposTheory.Chapter4.GeometricUniverseLift
public import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import LeanFormalizations.Quasicategories.FilteredUniverse

/-! The universe-reflection block is replayed verbatim from the exact
#3205 checkpoint, with only its imports and enclosing namespace supplied. -/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

section ClassifierUniverseTransfer

open CartesianMonoidalCategory (snd)
open LeanFormalizations.Quasicategories
open scoped MonoidalCategory

private abbrev U := SSet.uliftFunctor.{v,u}

private instance : PreservesFiniteLimits U.{u,v} := by
  unfold U SSet.uliftFunctor SimplicialObject.whiskering
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem lift_coherentCylinder_endpoint (X : SSet.{u})
    (a : coherentIso.{u} _⦋0⦌) (b : coherentIso.{max u v} _⦋0⦌)
    (ha : (liftCoherentIso.{u,v}).hom.app (op ⦋0⦌) (ULift.up a) = b) :
    U.{u,v}.map (lift (𝟙 X) (SSet.const a)) ≫
      ((Functor.Monoidal.μIso U.{u,v} X coherentIso.{u}).inv ≫ (𝟙 _ ⊗ₘ (liftCoherentIso.{u,v}).hom)) =
      lift (𝟙 _) (SSet.const b) := by
  let T := liftCoherentIso.{u,v}
  change U.{u,v}.map (lift (𝟙 X) (SSet.const a)) ≫ Functor.OplaxMonoidal.δ U X coherentIso.{u} ≫
    (𝟙 _ ⊗ₘ T.hom) = _
  rw [← Category.assoc, Functor.OplaxMonoidal.lift_δ]
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
      CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    change T.hom.app d (ULift.up ((SSet.const a).app d x.down)) = _
    let k : op ⦋0⦌ ⟶ d := (d.unop.const ⦋0⦌ 0).op
    let a' : (U.{u,v}.obj coherentIso.{u}).obj (op ⦋0⦌) := ULift.up a
    have h := ConcreteCategory.congr_hom (T.hom.naturality k) a'
    change T.hom.app d (ULift.up ((SSet.const a).app d x.down)) =
      (coherentIso.{max u v}.map k) (T.hom.app (op ⦋0⦌) a') at h
    exact h.trans (congrArg (fun y ↦ (coherentIso.{max u v}.map k) y) ha)

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_ulift_iff {X Y : SSet.{u}} [Y.Quasicategory] (f g : X ⟶ Y) :
    AreHomotopic (U.{u,v}.map f) (U.{u,v}.map g) ↔ AreHomotopic f g := by
  rw [areHomotopic_iff_functionSpaceIsoClass_eq, areHomotopic_iff_functionSpaceIsoClass_eq]
  refine ⟨?_, fun h ↦ functionSpaceIsoClass_ulift_eq h⟩
  intro h
  let : (U.{u,v}.obj Y).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
  let T := (Functor.Monoidal.μIso U.{u,v} X coherentIso.{u}).symm ≪≫ (Iso.refl _ ⊗ᵢ liftCoherentIso.{u,v})
  let ff := fullyFaithfulSSetULift.{u,v}
  let R : X ⊗ coherentIso.{u} ⟶ Y := ff.preimage (T.hom ≫ H)
  have hR : U.{u,v}.map R = T.hom ≫ H := ff.map_preimage _
  have hT₀ : U.{u,v}.map (lift (𝟙 X) (SSet.const coherentIso.x₀)) ≫ T.hom =
    lift (𝟙 _) (SSet.const coherentIso.x₀) := lift_coherentCylinder_endpoint X coherentIso.x₀ coherentIso.x₀ rfl
  have hT₁ : U.{u,v}.map (lift (𝟙 X) (SSet.const coherentIso.x₁)) ≫ T.hom =
    lift (𝟙 _) (SSet.const coherentIso.x₁) := lift_coherentCylinder_endpoint X coherentIso.x₁ coherentIso.x₁ rfl
  apply functionSpaceIsoClass_eq_of_coherentCylinder R
  · apply ff.map_injective
    rw [U.map_comp, hR, ← Category.assoc, hT₀, h₀]
  · apply ff.map_injective
    rw [U.map_comp, hR, ← Category.assoc, hT₁, h₁]

private theorem categoricalEquivalences_ulift_iff {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) : categoricalEquivalences (U.{u,v}.map f) ↔ categoricalEquivalences f := by
  refine ⟨?_, categoricalEquivalences_uliftFunctor_map⟩
  intro hf
  let : (U.{u,v}.obj X).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (U.{u,v}.obj Y).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let ff := fullyFaithfulSSetULift.{u,v}
  obtain ⟨g', h₀, h₁⟩ := (categoricalEquivalences_iff_exists_inverse (U.{u,v}.map f)).1 hf
  let g := ff.preimage g'
  refine (categoricalEquivalences_iff_exists_inverse f).2 ⟨g, ?_, ?_⟩
  · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
    apply (areHomotopic_ulift_iff.{u,v} _ _).1
    rw [U.map_comp, U.map_id, ff.map_preimage]
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₀
  · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
    apply (areHomotopic_ulift_iff.{u,v} _ _).1
    rw [U.map_comp, U.map_id, ff.map_preimage]
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁

end ClassifierUniverseTransfer
end

public section

/-- Reflect coherent homotopy along the degreewise universe lift. -/
theorem areHomotopic_of_ulift {X Y : SSet.{u}} [Y.Quasicategory] {f g : X ⟶ Y}
    (h : AreHomotopic ((SSet.uliftFunctor.{v,u}).map f) ((SSet.uliftFunctor.{v,u}).map g)) :
    AreHomotopic f g :=
  (areHomotopic_ulift_iff.{u,v} f g).1 h

theorem original_classifier_reflection {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) (hf : categoricalEquivalences ((SSet.uliftFunctor.{v,u}).map f)) :
    categoricalEquivalences f :=
  (categoricalEquivalences_ulift_iff.{u,v} f).1 hf

end
end HigherToposTheory
