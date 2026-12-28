module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.CompletedMarkedTransfer
import HigherToposTheory.Chapter7.VerdierMarkedIndex
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment

/-! The finite completed square retains its top and bottom probes after an
acyclic refinement of the original hypercover. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex LocalModelStructure StrictLocalLifting

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {A : ObjectClass J X} {a : Index A}
  {F G : Cᵒᵖ ⥤ SSet.{u}} {f : F ⟶ G}

private abbrev precomp {P Q : Cᵒᵖ ⥤ SSet.{u}} (r : P ⟶ Q) (H : Cᵒᵖ ⥤ SSet.{u}) :=
  simplicialPresheafMappingPrecomp H r

private abbrev postcomp (P : Cᵒᵖ ⥤ SSet.{u}) :=
  simplicialPresheafMappingPostcomp P f

/-- Lift an entire completed finite probe, retaining the specified boundary,
over the original acyclic mark after a further acyclic split refinement. -/
theorem exists_marked_completed_lift
    (hf : StrictLocalAcyclic J f) {K L : SSet.{u}} (i : K ⟶ L) [Mono i] [L.Finite]
    (top : K ⟶ exInfinity.obj (simplicialPresheafMappingSpace a.obj.left F))
    (bot : L ⟶ exInfinity.obj (simplicialPresheafMappingSpace a.obj.left G))
    (sq : top ≫ exInfinity.map (postcomp (f := f) a.obj.left) = i ≫ bot) :
    ∃ (w : Index A) (r : w ⟶ a)
      (h : L ⟶ exInfinity.obj (simplicialPresheafMappingSpace w.obj.left F)),
      StrictLocalAcyclic J r.hom.left ∧
      i ≫ h = top ≫ exInfinity.map (precomp r.hom.left F) ∧
      h ≫ exInfinity.map (postcomp (f := f) w.obj.left) =
        bot ≫ exInfinity.map (precomp r.hom.left G) :=
  exists_completed_lift_of_finite (fun _ r => StrictLocalAcyclic J r.hom.left)
    (fun j _ _ u v sq => VerdierClasses.exists_acyclic_refinement j hf u v sq) i top bot sq

private theorem exists_raw_completed_vertex {T : SSet.{u}}
    (x : (Δ[0] : SSet.{u}) ⟶ exInfinity.obj T) :
    ∃ y : (Δ[0] : SSet.{u}) ⟶ T, y ≫ exInfinityUnit.app T = x := by
  have h := (isIso_iff_bijective _).1 (isIso_exInfinityUnit_app_zero T)
  obtain ⟨v, hv⟩ := h.surjective (SSet.yonedaEquiv x)
  refine ⟨SSet.yonedaEquiv.symm v, SSet.yonedaEquiv.injective ?_⟩
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact hv

/-- A lift of the specified completed interval has a literal raw endpoint.
Projection of that endpoint is the original raw bottom vertex restricted
along the same acyclic refinement. -/
theorem exists_marked_completed_interval_lift
    (hf : StrictLocalAcyclic J f)
    (x : (Δ[0] : SSet.{u}) ⟶ simplicialPresheafMappingSpace a.obj.left F)
    (y : (Δ[0] : SSet.{u}) ⟶ simplicialPresheafMappingSpace a.obj.left G)
    (bot : (Δ[1] : SSet.{u}) ⟶ exInfinity.obj (simplicialPresheafMappingSpace a.obj.left G))
    (h₀ : stdSimplex.δ (1 : Fin 2) ≫ bot =
      x ≫ postcomp (f := f) a.obj.left ≫
        exInfinityUnit.app (simplicialPresheafMappingSpace a.obj.left G))
    (h₁ : stdSimplex.δ (0 : Fin 2) ≫ bot =
      y ≫ exInfinityUnit.app (simplicialPresheafMappingSpace a.obj.left G)) :
    ∃ (w : Index A) (r : w ⟶ a)
      (v : (Δ[0] : SSet.{u}) ⟶ simplicialPresheafMappingSpace w.obj.left F)
      (h : (Δ[1] : SSet.{u}) ⟶ exInfinity.obj (simplicialPresheafMappingSpace w.obj.left F)),
      StrictLocalAcyclic J r.hom.left ∧
      stdSimplex.δ (1 : Fin 2) ≫ h = x ≫ precomp r.hom.left F ≫
        exInfinityUnit.app (simplicialPresheafMappingSpace w.obj.left F) ∧
      stdSimplex.δ (0 : Fin 2) ≫ h =
        v ≫ exInfinityUnit.app (simplicialPresheafMappingSpace w.obj.left F) ∧
      v ≫ postcomp (f := f) w.obj.left = y ≫ precomp r.hom.left G ∧
      h ≫ exInfinity.map (postcomp (f := f) w.obj.left) =
        bot ≫ exInfinity.map (precomp r.hom.left G) := by
  let M := simplicialPresheafMappingSpace a.obj.left F
  have transport {P Q : SSet.{u}} (m : P ⟶ Q) :
      exInfinityUnit.app P ≫ exInfinity.map m = m ≫ exInfinityUnit.app Q :=
    (exInfinityUnit.naturality m).symm
  obtain ⟨w, r, h, hr, hx, hp⟩ := exists_marked_completed_lift hf (stdSimplex.δ (1 : Fin 2))
    (x ≫ exInfinityUnit.app M) bot (by rw [Category.assoc, transport, h₀])
  obtain ⟨v, hv⟩ := exists_raw_completed_vertex (stdSimplex.δ (0 : Fin 2) ≫ h)
  let p := postcomp (f := f) w.obj.left
  refine ⟨w, r, v, h, hr, ?_, hv.symm, ?_, hp⟩
  · rw [hx, Category.assoc, transport]
  · let M' := simplicialPresheafMappingSpace w.obj.left F
    let N' := simplicialPresheafMappingSpace w.obj.left G
    let N := simplicialPresheafMappingSpace a.obj.left G
    let q : N ⟶ N' := precomp r.hom.left G
    let := mono_exInfinityUnit_app N'
    apply (cancel_mono (exInfinityUnit.app N')).1
    change (v ≫ p) ≫ exInfinityUnit.app N' = (y ≫ q) ≫ exInfinityUnit.app N'
    calc
      _ = (v ≫ exInfinityUnit.app M') ≫ exInfinity.map p := by
        rw [Category.assoc, Category.assoc, transport]
      _ = (stdSimplex.δ (0 : Fin 2) ≫ h) ≫ exInfinity.map p :=
        congrArg (· ≫ exInfinity.map p) hv
      _ = (stdSimplex.δ (0 : Fin 2) ≫ bot) ≫ exInfinity.map q := by
        rw [Category.assoc, Category.assoc, hp]
      _ = _ := by rw [h₁, Category.assoc, transport, ← Category.assoc]

end
end HigherToposTheory.HoyoisEquivalenceRecognition
