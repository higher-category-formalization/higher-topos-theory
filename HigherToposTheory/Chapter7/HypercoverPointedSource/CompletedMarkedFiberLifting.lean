module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.CompletedMarkedRelativeLifting
import all HigherToposTheory.Chapter7.CoherentHypercoverIndex
import all HigherToposTheory.Chapter7.HypercoverIndex
import all HigherToposTheory.Chapter7.RelativeSheafificationMappingSpace

/-! Lift the original finite marked square in the completed augmentation
fiber. The lift and its fixed side are over the original representable. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories.EnrichedOver
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex CoherentHypercoverIndex LocalModelStructure StrictLocalLifting
open HypercoverExInfinity

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment

private abbrev fiber (a b : Index (ObjectClass.split J X)) := complete a ⟶[SSet.{u}] complete b

private abbrev restrictFiber {w a : Index (ObjectClass.split J X)} (r : w ⟶ a) (b : Index (ObjectClass.split J X)) :
    fiber a b ⟶ fiber w b :=
  eHomWhiskerRight SSet.{u} (C := KanIndex (ObjectClass.split J X)) (X := complete w) (X' := complete a) r (complete b)

private abbrev restrictRaw {w a : Index (ObjectClass.split J X)} (r : w ⟶ a) (b : Index (ObjectClass.split J X)) :=
  exInfinity.map (simplicialPresheafMappingPrecomp b.obj.left r.hom.left)

private abbrev completeMark (a : Index (ObjectClass.split J X)) {b c : Index (ObjectClass.split J X)} (m : b ⟶ c) :=
  exInfinity.map (simplicialPresheafMappingPostcomp a.obj.left m.hom.left)

private abbrev completeAugmentation (a b : Index (ObjectClass.split J X)) :=
  exInfinity.map (simplicialPresheafMappingPostcomp a.obj.left b.obj.hom)

private theorem completeMark_augmentation (a : Index (ObjectClass.split J X)) {b c : Index (ObjectClass.split J X)} (m : b ⟶ c) :
    completeMark a m ≫ completeAugmentation a c = completeAugmentation a b := by
  change exInfinity.map _ ≫ exInfinity.map _ = exInfinity.map _
  rw [← Functor.map_comp, ← simplicialPresheafMappingPostcomp_comp a.obj.left, Over.w m.hom]

private abbrev markFiber (a : Index (ObjectClass.split J X)) {b c : Index (ObjectClass.split J X)} (m : b ⟶ c) :
    fiber a b ⟶ fiber a c :=
  eHomWhiskerLeft SSet.{u} (C := KanIndex (ObjectClass.split J X)) (complete a) (Y := complete b) (Y' := complete c) m

private theorem postcomp_inclusion_original (a : Index (ObjectClass.split J X)) {b c : Index (ObjectClass.split J X)} (m : b ⟶ c) :
    eHomWhiskerLeft SSet.{u} a m ≫ HypercoverIndex.inclusion a c =
      HypercoverIndex.inclusion a b ≫ simplicialPresheafMappingPostcomp a.obj.left m.hom.left := by
  rw [← whiskerLeft_eq_postcomp]
  simp only [eHomWhiskerLeft, Category.assoc, comp_inclusion, whiskerLeft_comp_tensorHom_assoc]
  change _ ≫ (HypercoverIndex.inclusion a b ⊗ₘ ((fibers X).point m.hom ≫ HypercoverIndex.inclusion b c)) ≫ _ = _
  rw [Fibers.point_ι, tensorHom_def]
  simp only [Category.assoc]
  rw [← rightUnitor_inv_naturality_assoc (HypercoverIndex.inclusion a b)]
  rfl

private theorem postcomp_completed (a : Index (ObjectClass.split J X)) {b c : Index (ObjectClass.split J X)} (m : b ⟶ c) :
    markFiber a m = exInfinity.map (eHomWhiskerLeft SSet.{u} a m) := by
  let B := a ⟶[SSet.{u}] b
  let p := eHomEquiv SSet.{u} (C := Index (ObjectClass.split J X)) m
  have hp : eHomEquiv SSet.{u} (C := KanIndex (ObjectClass.split J X)) (X := complete b) (Y := complete c) m =
      Functor.LaxMonoidal.ε exInfinity ≫ exInfinity.map p := by
    rw [completedPoint, ← unitAtTerminal]
    exact exInfinityUnit.naturality p
  simp only [markFiber, eHomWhiskerLeft, hp, whiskerLeft_comp, Category.assoc, Functor.map_comp]
  change (ρ_ (exInfinity.obj B)).inv ≫ exInfinity.obj B ◁ Functor.LaxMonoidal.ε exInfinity ≫
      exInfinity.obj B ◁ exInfinity.map p ≫ Functor.LaxMonoidal.μ exInfinity _ _ ≫
        exInfinity.map (eComp SSet.{u} a b c) =
    exInfinity.map (ρ_ B).inv ≫ exInfinity.map (B ◁ p) ≫ exInfinity.map (eComp SSet.{u} a b c)
  rw [Functor.LaxMonoidal.μ_natural_right_assoc, Functor.LaxMonoidal.right_unitality_inv_assoc]

private theorem postcomp_project_mark (a : Index (ObjectClass.split J X)) {b c : Index (ObjectClass.split J X)} (m : b ⟶ c) :
    markFiber a m ≫ project a c = project a b ≫ completeMark a m := by
  rw [postcomp_completed]
  change exInfinity.map _ ≫ exInfinity.map _ = exInfinity.map _ ≫ exInfinity.map _
  rw [← Functor.map_comp, ← Functor.map_comp, postcomp_inclusion_original]

/-- The resulting finite lift lies in the same augmentation fiber as the
specified family. Its full projection and its fixed side retain the
original marked map and strict refinement. -/
private theorem exists_completedMarkedFiber_lift_projected {a b c : Index (ObjectClass.split J X)} (m : b ⟶ c)
    (hm : StrictLocalAcyclic J m.hom.left)
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] [L.Finite]
    (top : K ⟶ fiber a b) (bot : L ⟶ fiber a c)
    (sq : (top ≫ project a b) ≫ completeMark a m = i ≫ bot ≫ project a c) :
    ∃ (w : Index (ObjectClass.split J X)) (r : w ⟶ a) (h : L ⟶ fiber w b),
      StrictLocalAcyclic J r.hom.left ∧
      i ≫ h = top ≫ restrictFiber r b ∧
      (h ≫ project w b) ≫ completeMark w m = (bot ≫ restrictFiber r c) ≫ project w c := by
  obtain ⟨w, r, u, hr, hu₀, hu₁⟩ := exists_marked_completed_lift
    (A := HypercoverIndex.ObjectClass.split J X) (a := a) hm i (top ≫ project a b) (bot ≫ project a c) (by
      simpa only [Category.assoc] using sq)
  let w' : Index (ObjectClass.split J X) := w
  let r' : w' ⟶ a := r
  let v : L ⟶ fiber w' c := bot ≫ restrictFiber r' c
  have hu : u ≫ completeMark w' m = v ≫ project w' c := by
    change _ = (bot ≫ restrictFiber r' c) ≫ project w' c
    rw [Category.assoc bot, refinement_project]
    simpa only [Category.assoc] using hu₁
  let P := project_isPullback w' b
  let Q := project_isPullback w' c
  have huOver := calc
    u ≫ completeAugmentation w' b = (u ≫ completeMark w' m) ≫ completeAugmentation w' c := by
      rw [Category.assoc, completeMark_augmentation]
    _ = v ≫ (project w' c ≫ completeAugmentation w' c) := by rw [hu, Category.assoc]
    _ = toUnit L ≫ (eHomEquiv SSet.{u} w'.obj.hom ≫ exInfinityUnit.app _) := by
      rw [Q.w, ← Category.assoc]
      exact congrArg (· ≫ _) (comp_toUnit v)
  let h := P.lift u (toUnit L) huOver
  have hh : h ≫ project w' b = u := P.lift_fst _ _ _
  refine ⟨w', r', h, hr, ?_, (congrArg (· ≫ completeMark w' m) hh).trans hu⟩
  apply P.hom_ext
  · calc
      (i ≫ h) ≫ project w' b = i ≫ u := by rw [Category.assoc, hh]
      _ = (top ≫ restrictFiber r' b) ≫ project w' b := by
        rw [Category.assoc top, refinement_project]
        simpa only [Category.assoc] using hu₀
  · exact isTerminalTensorUnit.hom_ext _ _

/-- A specified finite boundary extension lifts along the actual enriched
mark after an acyclic original refinement. Both commutative triangles
are equations in the completed augmentation fibers. -/
theorem exists_completedMarkedFiber_lift {a b c : Index (ObjectClass.split J X)} (m : b ⟶ c)
    (hm : StrictLocalAcyclic J m.hom.left)
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] [L.Finite]
    (top : K ⟶ fiber a b) (bot : L ⟶ fiber a c)
    (sq : top ≫ markFiber a m = i ≫ bot) :
    ∃ (w : Index (ObjectClass.split J X)) (r : w ⟶ a) (h : L ⟶ fiber w b),
      StrictLocalAcyclic J r.hom.left ∧
      i ≫ h = top ≫ restrictFiber r b ∧
      h ≫ markFiber w m = bot ≫ restrictFiber r c := by
  have hp : (top ≫ project a b) ≫ completeMark a m = i ≫ bot ≫ project a c := by
    rw [Category.assoc, ← postcomp_project_mark, ← Category.assoc, sq, Category.assoc]
  obtain ⟨w, r, h, hr, ht, hb⟩ := exists_completedMarkedFiber_lift_projected m hm i top bot hp
  refine ⟨w, r, h, hr, ht, (project_isPullback w c).hom_ext ?_ (isTerminalTensorUnit.hom_ext _ _)⟩
  rw [Category.assoc h, postcomp_project_mark, ← Category.assoc h]
  exact hb


end
end HigherToposTheory.HoyoisEquivalenceRecognition
