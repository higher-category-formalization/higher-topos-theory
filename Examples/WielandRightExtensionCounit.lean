module

import HigherToposTheory.Chapter7.WielandRightExtensionCounit

open CategoryTheory Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
open HigherToposTheory HigherToposTheory.WielandProfiniteSite SieveComponents

namespace HigherToposTheoryExamples.WielandRightExtensionCounit

noncomputable section

private abbrev U : WielandObj 2 := ⟨1⟩
private abbrev i := orbitInclusion 2
private abbrev τ : U ⟶ U := translate 1 1
private abbrev a : orbitRightKanComma (i.obj U) := StructuredArrow.mk (i.map τ).op

private theorem translate_ne_id : τ ≠ 𝟙 U := by
  intro h
  have h₀ := congrArg (fun f : U ⟶ U ↦ f.toFun 0) h
  rw [translate_zero_apply] at h₀
  exact (by decide : (1 : ZMod (2 ^ 1)) ≠ 0) h₀

/-- The arrow from the initial probe to the translated probe projects to the actual
translation on the level-one orbit. -/
example : ((orbitRightKanIdentityIsInitial U).to a).right = τ.op ∧ τ ≠ 𝟙 U := by
  refine ⟨(i.op).map_injective ?_, translate_ne_id⟩
  have h := StructuredArrow.w ((orbitRightKanIdentityIsInitial U).to a)
  change 𝟙 _ ≫ i.op.map ((orbitRightKanIdentityIsInitial U).to a).right = i.op.map τ.op at h
  rwa [Category.id_comp] at h

/-- The translated probe gives a different vertex of the actual simplicial comma. -/
example : (liftedOrbitRightKanIndexIso 2 (i.obj U)).hom.app (op ⦋0⦌)
    (ULift.up (nerveVertex a)) ≠ orbitRightKanIdentityVertex U := by
  intro h
  let e := (liftedOrbitRightKanIndexIso 2 (i.obj U)).app (op ⦋0⦌)
  have h' : ULift.up.{1} (nerveVertex a) = ULift.up.{1} (nerveVertex (orbitRightKanIdentity U)) :=
    e.toEquiv.injective h
  let label (s : orbitRightKanComma (i.obj U)) :
      Σ V : (WielandObj 2)ᵒᵖ, op (i.obj U) ⟶ i.op.obj V :=
    ⟨s.right, s.hom⟩
  have h₀ := (Sigma.mk.inj_iff.1 (congrArg
    (fun s : (nerve (orbitRightKanComma (i.obj U))) _⦋0⦌ ↦ label (s.obj 0))
    (ULift.up.inj h'))).2
  have h₁ : (i.map τ).op = 𝟙 (op (i.obj U)) := eq_of_heq h₀
  have h₂ : i.map τ = 𝟙 (i.obj U) :=
    congrArg (fun k : op (i.obj U) ⟶ op (i.obj U) ↦ k.unop) h₁
  exact translate_ne_id (i.map_injective (h₂.trans (i.map_id U).symm))

/-- For the mounted extension of the level-one orbit representable, the counit
evaluated at the original orbit is an equivalence. -/
example :
    let F := printedYonedaVertex (nerveVertex U)
    ∃ (R : presheaves (nerve (WielandObj 2)) ⟶ presheaves (nerve (FiniteSite 2)))
      (hR : IsQuasicategoryLeftAdjoint (orbitRestriction 2) R),
      RightExtensionPreservesSheaves 2 R ∧
      IsIso (homMk ((SliceClassification.homEdge (orbitRightExtensionCounit hR) F).map
        (evalAtVertex (OrdinaryPresheafDensity.siteVertex U) spaces.{0}))) := by
  dsimp only
  obtain ⟨R, adj, pointwise, hSheaves⟩ := exists_orbitRightExtensionPreservingSheaves 2
  refine ⟨R, adj, hSheaves, ?_⟩
  let e := SliceClassification.homEdge (orbitRightExtensionCounit adj)
    (printedYonedaVertex (nerveVertex U))
  let ev : presheaves (nerve (WielandObj 2)) ⟶ spaces.{0} :=
    evalAtVertex (OrdinaryPresheafDensity.siteVertex U) spaces.{0}
  have : IsIso (homMk e) := isIso_orbitRightExtensionCounit adj pointwise _
  change IsIso (homMk (e.map ev))
  rw [← mapHomotopyCategory_map_homMk]
  exact (mapHomotopyCategory ev).map_isIso (homMk e)

/-- The mounted extension is fully faithful on the actual space sheaves and its
round-trip counit is a pointwise equivalence in the original orbit sheaves. -/
example :
    ∃ (R : presheaves (nerve (WielandObj 2)) ⟶ presheaves (nerve (FiniteSite 2)))
      (adj : IsQuasicategoryLeftAdjoint (orbitRestriction 2) R)
      (pointwise : CoveringSievePlus.IsPointwiseRightExtensionFunctor
        ((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (nerveMap i))) R)
      (hSheaves : RightExtensionPreservesSheaves 2 R),
      SimplicialMap.IsFullyFaithful (orbitSheafRightExtension hSheaves) ∧
      ∃ ε : SSet.Homotopy (orbitSheafRoundTrip adj pointwise) (𝟙 (wielandInfinitySheaves 2 : SSet)),
        ε.h ≫ (wielandInfinitySheaves 2).ι =
          ((wielandInfinitySheaves 2).ι ▷ (Δ[1] : SSet.{1})) ≫ (orbitRightExtensionCounit adj).h ∧
        ∀ F, IsIso (homMk (SliceClassification.homEdge ε F)) := by
  obtain ⟨R, adj, pointwise, hSheaves⟩ := exists_orbitRightExtensionPreservingSheaves 2
  exact ⟨R, adj, pointwise, hSheaves, isFullyFaithful_orbitSheafRightExtension adj pointwise hSheaves,
    exists_orbitSheafRightExtensionCounit adj pointwise⟩

end

end HigherToposTheoryExamples.WielandRightExtensionCounit
