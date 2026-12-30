module

public import HigherToposTheory.Chapter3.MarkedPresheafProjectiveTargetChange
import all HigherToposTheory.Chapter3.MarkedPresheafProjectiveTargetChange
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedEvaluationFree
import all HigherToposTheory.Chapter3.MarkedPresheafFullyFaithfulExtension
import all HigherToposTheory.Chapter3.MarkedPresheafBarEndEqualizer

public section

open CategoryTheory EnrichedCategory MonoidalCategory SSet
open scoped MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)

/-- The marked evaluation map of the original extension unit at a new
label, transported along the exact restriction and evaluation comparison. -/
def extensionUnitEvaluation (G : MarkedSimplicialPresheafDiagram B) (b : B) :
    (evaluate b).obj G ⟶ (evaluate (i.obj b)).obj ((extend i).obj G) :=
  (evaluate b).map ((extendAdjunction i).unit.app G) ≫
    (restrictionValueNatIso i b).hom.app ((extend i).obj G)

/-- Extension sends a map from an original free marked diagram to the
new free map determined by the original extension unit on its coefficient. -/
theorem extend_freeMap {b : B} {M : MarkedSSet.{u}} {G : MarkedSimplicialPresheafDiagram B}
    (g : M ⟶ (evaluate b).obj G) :
    (extend i).map (((freeMarkedEvaluationAdjunction b).homEquiv M G).symm g) =
      (extendFreeMarkedEvaluationIso i b).hom.app M ≫
        ((freeMarkedEvaluationAdjunction (i.obj b)).homEquiv M ((extend i).obj G)).symm
          (g ≫ extensionUnitEvaluation i G b) := by
  let a := freeMarkedEvaluationAdjunction b
  let d := freeMarkedEvaluationAdjunction (i.obj b)
  let L := extendAdjunction i
  let c := a.comp L
  let α := extendFreeMarkedEvaluationIso i b
  let e := restrictionValueNatIso i b
  let T := (extend i).obj G
  let t := (d.homEquiv M T).symm (g ≫ extensionUnitEvaluation i G b)
  change (extend i).map ((a.homEquiv M G).symm g) = α.hom.app M ≫ t
  apply (c.homEquiv M T).injective
  have hu : c.unit.app M ≫ (restrict i ⋙ evaluate b).map (α.hom.app M) =
      d.unit.app M ≫ e.inv.app ((freeMarkedEvaluation (i.obj b)).obj M) :=
    (unit_conjugateEquiv_symm d c e.inv M).symm
  have hl := Adjunction.comp_unit_app a L M
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    hu, Category.assoc]
  have hn := e.inv.naturality t
  change (evaluate (i.obj b)).map t ≫ e.inv.app T =
    e.inv.app ((freeMarkedEvaluation (i.obj b)).obj M) ≫ (restrict i ⋙ evaluate b).map t at hn
  rw [← hn, ← Category.assoc, ← Adjunction.homEquiv_unit d, Equiv.apply_symm_apply]
  change c.unit.app M ≫ (restrict i ⋙ evaluate b).map ((extend i).map ((a.homEquiv M G).symm g)) =
    (g ≫ (evaluate b).map (L.unit.app G) ≫ e.hom.app T) ≫ e.inv.app T
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_app]
  change _ = g ≫ (evaluate b).map (L.unit.app G) ≫ 𝟙 ((evaluate b).obj ((restrict i).obj T))
  have hh := congrArg (g ≫ ·) (Category.comp_id ((evaluate b).map (L.unit.app G)))
  refine Eq.trans ?_ hh.symm
  change c.unit.app M = a.unit.app M ≫
    (evaluate b).map (L.unit.app ((freeMarkedEvaluation b).obj M)) at hl
  let j := (a.homEquiv M G).symm g
  let E := evaluate b
  have hNat := L.unit.naturality j
  change j ≫ L.unit.app G =
    L.unit.app ((freeMarkedEvaluation b).obj M) ≫ (restrict i).map ((extend i).map j) at hNat
  rw [hl, Category.assoc]
  change a.unit.app M ≫ E.map (L.unit.app ((freeMarkedEvaluation b).obj M)) ≫
    E.map ((restrict i).map ((extend i).map j)) = g ≫ E.map (L.unit.app G)
  rw [← E.map_comp, ← hNat, E.map_comp, ← Category.assoc]
  have w : a.unit.app M ≫ E.map j = g :=
    (Adjunction.homEquiv_unit a _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  rw [w]

/-- The original free value isomorphism on the literal evaluation functor. -/
def freeMarkedEvaluationFunctorValueIso (b c : B) (N : MarkedSSet.{u}) :
    (evaluate b).obj ((freeMarkedEvaluation c).obj N) ≅ MarkedSSet.sharp.obj (b ⟶[SSet.{u}] c) ⊗ N := by
  exact freeMarkedEvaluationValueIso c b N

/-- On free values the original extension unit transports the original
label Hom and retains the marked coefficient. -/
theorem extensionUnitEvaluation_free {b c : B} (N : MarkedSSet.{u}) :
    extensionUnitEvaluation i ((freeMarkedEvaluation c).obj N) b ≫
      (evaluate (i.obj b)).map ((extendFreeMarkedEvaluationIso i c).hom.app N) ≫
        (freeMarkedEvaluationFunctorValueIso (i.obj b) (i.obj c) N).hom =
    (freeMarkedEvaluationFunctorValueIso b c N).hom ≫
      MarkedSSet.sharp.map (i.map b c) ▷ N := by
  let L := extendAdjunction i
  let G := (freeMarkedEvaluation c).obj N
  let R := (freeMarkedEvaluation (i.obj c)).obj N
  let a := (extendFreeMarkedEvaluationIso i c).hom.app N
  let e := restrictionValueNatIso i b
  let U := evaluate b
  let V := evaluate (i.obj b)
  have h := e.hom.naturality a
  change U.map ((restrict i).map a) ≫ e.hom.app R =
    e.hom.app ((extend i).obj G) ≫ V.map a at h
  have hu := extendFreeUnit_component i (b := c) N b
  change U.map (L.unit.app G ≫ (restrict i).map a) = MarkedSSet.sharp.map (i.map b c) ▷ N at hu
  change (U.map (L.unit.app G) ≫ e.hom.app ((extend i).obj G)) ≫ V.map a ≫
      (freeMarkedEvaluationFunctorValueIso (i.obj b) (i.obj c) N).hom =
    (freeMarkedEvaluationFunctorValueIso b c N).hom ≫ _
  rw [Category.assoc, ← Category.assoc (e.hom.app ((extend i).obj G)), ← h,
    ← Category.assoc, ← Category.assoc, ← U.map_comp, hu]
  change (MarkedSSet.sharp.map (i.map b c) ▷ N) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ _
  simp

/-- Extension of a free-to-free map takes its original adjoint
coefficient to exactly the relabeled sharp Hom and the same value. -/
theorem extend_freeToFree_homEquiv {b c : B} {M N : MarkedSSet.{u}}
    (g : M ⟶ (evaluate b).obj ((freeMarkedEvaluation c).obj N)) :
    (freeMarkedEvaluationAdjunction (i.obj b)).homEquiv M ((freeMarkedEvaluation (i.obj c)).obj N)
      ((extendFreeMarkedEvaluationIso i b).inv.app M ≫
        (extend i).map (((freeMarkedEvaluationAdjunction b).homEquiv M ((freeMarkedEvaluation c).obj N)).symm g) ≫
          (extendFreeMarkedEvaluationIso i c).hom.app N) ≫
            (freeMarkedEvaluationFunctorValueIso (i.obj b) (i.obj c) N).hom =
    g ≫ (freeMarkedEvaluationFunctorValueIso b c N).hom ≫ MarkedSSet.sharp.map (i.map b c) ▷ N := by
  let G := (freeMarkedEvaluation c).obj N
  let a := extendFreeMarkedEvaluationIso i b
  let v := (extendFreeMarkedEvaluationIso i c).hom.app N
  let r := freeMarkedEvaluationAdjunction (i.obj b)
  let t := (r.homEquiv M ((extend i).obj G)).symm (g ≫ extensionUnitEvaluation i G b)
  rw [extend_freeMap]
  change r.homEquiv M ((freeMarkedEvaluation (i.obj c)).obj N)
    (a.inv.app M ≫ (a.hom.app M ≫ t) ≫ v) ≫ _ = _
  have h : a.inv.app M ≫ (a.hom.app M ≫ t) ≫ v = t ≫ v := by
    rw [← Category.assoc (a.inv.app M), Iso.inv_hom_id_app_assoc]
  rw [h, Adjunction.homEquiv_naturality_right r]
  change ((r.homEquiv M ((extend i).obj G))
    ((r.homEquiv M ((extend i).obj G)).symm (g ≫ extensionUnitEvaluation i G b)) ≫
      (evaluate (i.obj b)).map v) ≫ _ = _
  rw [Equiv.apply_symm_apply, Category.assoc, Category.assoc]
  exact congrArg (g ≫ ·) (extensionUnitEvaluation_free i (b := b) (c := c) N)

/-- Composition of the actual sharply marked enriched Homs. -/
def markedSharpComposition (x y z : D) :
    MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗ MarkedSSet.sharp.obj (y ⟶[SSet.{u}] z) ⟶
      MarkedSSet.sharp.obj (x ⟶[SSet.{u}] z) := by
  exact sharpComp x y z

/-- A map of original free diagrams evaluated after extension is the
relabeled coefficient followed by composition of the full sharp Hom. -/
theorem extend_freeToFree_evaluate {b c : B} (x : D) {M N : MarkedSSet.{u}}
    (g : M ⟶ (evaluate b).obj ((freeMarkedEvaluation c).obj N)) :
    (freeMarkedEvaluationFunctorValueIso x (i.obj b) M).inv ≫
      (evaluate x).map ((extendFreeMarkedEvaluationIso i b).inv.app M ≫
        (extend i).map (((freeMarkedEvaluationAdjunction b).homEquiv M ((freeMarkedEvaluation c).obj N)).symm g) ≫
          (extendFreeMarkedEvaluationIso i c).hom.app N) ≫
      (freeMarkedEvaluationFunctorValueIso x (i.obj c) N).hom =
    MarkedSSet.sharp.obj (x ⟶[SSet.{u}] i.obj b) ◁
      (g ≫ (freeMarkedEvaluationFunctorValueIso b c N).hom ≫ MarkedSSet.sharp.map (i.map b c) ▷ N) ≫
        (α_ _ _ _).inv ≫
          markedSharpComposition x (i.obj b) (i.obj c) ▷ N := by
  let Q := (freeMarkedEvaluation c).obj N
  let R := (freeMarkedEvaluation (i.obj c)).obj N
  let E := evaluate x
  let f := (extendFreeMarkedEvaluationIso i b).inv.app M ≫
    (extend i).map (((freeMarkedEvaluationAdjunction b).homEquiv M Q).symm g) ≫
      (extendFreeMarkedEvaluationIso i c).hom.app N
  let a := (freeMarkedEvaluationAdjunction (i.obj b)).homEquiv M R
  let v := a f
  let s := freeMarkedEvaluationFunctorValueIso (i.obj b) (i.obj c) N
  let e := freeMarkedEvaluationFunctorValueIso x (i.obj b) M
  let r := freeMarkedEvaluationFunctorValueIso x (i.obj c) N
  let X := MarkedSSet.sharp.obj (x ⟶[SSet.{u}] i.obj b)
  let w := g ≫ (freeMarkedEvaluationFunctorValueIso b c N).hom ≫ MarkedSSet.sharp.map (i.map b c) ▷ N
  have hv : v ≫ s.hom = w := extend_freeToFree_homEquiv i g
  have h := freeMarkedEvaluation_homEquiv_symm_component (G := R) (i.obj b) x v
  change e.inv ≫ E.map (a.symm (a f)) = X ◁ v ≫ R.action x (i.obj b) at h
  rw [Equiv.symm_apply_apply] at h
  have ha := freeMarkedDiagram_action (i.obj c) x (i.obj b) N
  change R.action x (i.obj b) = _ at ha
  have h0 : r.hom = 𝟙 _ := rfl
  have h1 : s.hom = 𝟙 _ := rfl
  change e.inv ≫ E.map f ≫ r.hom = X ◁ w ≫ _
  rw [← Category.assoc, h, ha, h0, Category.comp_id]
  rw [h1, Category.comp_id] at hv
  rw [hv]
  rfl

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
