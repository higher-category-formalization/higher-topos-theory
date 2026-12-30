module

public import HigherToposTheory.Chapter7.VerdierRelativeLifting
public import HigherToposTheory.Chapter7.VerdierMarkedIndex

/-! Relative lifting with the original acyclic mark retained. -/

public section

open CategoryTheory Opposite SSet

universe u

namespace HigherToposTheory.VerdierClasses

open HypercoverIndex LocalModelStructure StrictLocalLifting VerdierRelativeLifting

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {A : ObjectClass J X} {a : Index A} {F G : Cᵒᵖ ⥤ SSet.{u}} {f : F ⟶ G}
  {K L : SSet.{u}}

/-- A strict local acyclic mapping-path target supplies a relative lift after an
acyclic refinement of the original stage. -/
theorem exists_acyclic_relativeLift_of_strictPathTarget
    (hf : StrictLocalAcyclic J (pathTarget f)) (i : K ⟶ L) [Mono i] [L.Finite]
    (top : presheafTensor a.obj.left K ⟶ F) (bot : presheafTensor a.obj.left L ⟶ G)
    (w : top ≫ f = presheafTensorMapRight a.obj.left i ≫ bot) :
    ∃ (b : Index A) (r : b ⟶ a) (ℓ : presheafTensor b.obj.left L ⟶ F)
      (H : presheafTensor b.obj.left (relativeCylinder i) ⟶ G),
      StrictLocalAcyclic J r.hom.left ∧
      presheafTensorMapRight b.obj.left i ≫ ℓ = presheafTensorMapLeft r.hom.left K ≫ top ∧
      presheafTensorMapRight b.obj.left (initialEnd i) ≫ H = ℓ ≫ f ∧
      presheafTensorMapRight b.obj.left (terminalEnd i) ≫ H = presheafTensorMapLeft r.hom.left L ≫ bot ∧
      presheafTensorMapRight b.obj.left (fixedSide i) ≫ H =
        presheafTensorMapLeft r.hom.left K ≫ top ≫ f := by
  have sq : (top ≫ pathInclusion f) ≫ pathTarget f =
      presheafTensorMapRight a.obj.left i ≫ bot := by
    rw [Category.assoc, pathInclusion_target, w]
  obtain ⟨b, r, t, hr, htop, hbot⟩ := exists_acyclic_refinement i
    hf (top ≫ pathInclusion f) bot sq
  obtain ⟨ℓ, H, hℓ, h₀, h₁, hK⟩ := exists_relativeLift_of_path i
    (presheafTensorMapLeft r.hom.left K ≫ top) (presheafTensorMapLeft r.hom.left L ≫ bot)
    t (by simpa only [Category.assoc] using htop) hbot
  exact ⟨b, r, ℓ, H, hr, hℓ, h₀, h₁, by simpa only [Category.assoc] using hK⟩

/-- DHI 5.6 for pointwise Kan coefficients, retaining an acyclic refinement of
the original stage. -/
theorem exists_acyclic_relativeLift
    (hf : IsLocalEquivalence J f) (hF : ∀ T, (F.obj T).KanComplex)
    (hG : ∀ T, (G.obj T).KanComplex) (i : K ⟶ L) [Mono i] [L.Finite]
    (top : presheafTensor a.obj.left K ⟶ F) (bot : presheafTensor a.obj.left L ⟶ G)
    (w : top ≫ f = presheafTensorMapRight a.obj.left i ≫ bot) :
    ∃ (b : Index A) (r : b ⟶ a) (ℓ : presheafTensor b.obj.left L ⟶ F)
      (H : presheafTensor b.obj.left (relativeCylinder i) ⟶ G),
      StrictLocalAcyclic J r.hom.left ∧
      presheafTensorMapRight b.obj.left i ≫ ℓ = presheafTensorMapLeft r.hom.left K ≫ top ∧
      presheafTensorMapRight b.obj.left (initialEnd i) ≫ H = ℓ ≫ f ∧
      presheafTensorMapRight b.obj.left (terminalEnd i) ≫ H = presheafTensorMapLeft r.hom.left L ≫ bot ∧
      presheafTensorMapRight b.obj.left (fixedSide i) ≫ H =
        presheafTensorMapLeft r.hom.left K ≫ top ≫ f :=
  exists_acyclic_relativeLift_of_strictPathTarget (strictLocalAcyclic_pathTarget J f hF hG hf) i top bot w

end

end HigherToposTheory.VerdierClasses
