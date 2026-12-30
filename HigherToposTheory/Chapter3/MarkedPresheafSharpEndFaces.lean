module

public import HigherToposTheory.Chapter3.MarkedPresheafBarEndDegrees
import all HigherToposTheory.Chapter3.MarkedPresheafBarEndDegrees
import all HigherToposTheory.Chapter3.MarkedDiagramHomLiftingObject

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F G : MarkedSimplicialPresheafDiagram B)

private abbrev swapParameter (A H X : MarkedSSet.{u}) :
    A ⊗ (H ⊗ X) ⟶ H ⊗ (A ⊗ X) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

private theorem swapParameter_naturality {A A' : MarkedSSet.{u}} (f : A ⟶ A') (H X : MarkedSSet.{u}) :
    f ▷ (H ⊗ X) ≫ swapParameter A' H X =
      swapParameter A H X ≫ H ◁ (f ▷ X) := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, h, x⟩
  rfl

/-- The operation on a sharp family obtained by first acting on the
source marked diagram along the indicated original Hom. -/
def sharpEndActOnSource {K : SSet.{u}} (x y : B)
    (a : MarkedSSet.sharp.obj K ⊗ F.value x ⟶ G.value x) :
    MarkedSSet.sharp.obj K ⊗ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗ F.value y) ⟶ G.value x :=
  MarkedSSet.sharp.obj K ◁ F.action x y ≫ a

/-- The operation on a sharp family obtained by acting on the target
diagram along the original Hom, after applying the family at its other value. -/
def sharpEndActOnTarget {K : SSet.{u}} (x y : B)
    (a : MarkedSSet.sharp.obj K ⊗ F.value y ⟶ G.value y) :
    MarkedSSet.sharp.obj K ⊗ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗ F.value y) ⟶ G.value x :=
  swapParameter _ _ _ ≫ MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ a ≫ G.action x y

private theorem sharpEndActOnSource_parameter {K L : SSet.{u}} (f : K ⟶ L)
    (x y : B) (a : MarkedSSet.sharp.obj L ⊗ F.value x ⟶ G.value x) :
    sharpEndActOnSource F G x y (MarkedSSet.sharp.map f ▷ F.value x ≫ a) =
      MarkedSSet.sharp.map f ▷ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗ F.value y) ≫
        sharpEndActOnSource F G x y a := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨k, l, v⟩
  rfl

private theorem sharpEndActOnTarget_parameter {K L : SSet.{u}} (f : K ⟶ L)
    (x y : B) (a : MarkedSSet.sharp.obj L ⊗ F.value y ⟶ G.value y) :
    sharpEndActOnTarget F G x y (MarkedSSet.sharp.map f ▷ F.value y ≫ a) =
      MarkedSSet.sharp.map f ▷ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗ F.value y) ≫
        sharpEndActOnTarget F G x y a := by
  unfold sharpEndActOnTarget
  rw [whiskerLeft_comp, ← Category.assoc, ← Category.assoc, ← swapParameter_naturality]
  simp only [Category.assoc]

private abbrev zeroFamily (K : SSet.{u}) (p : K ⟶ markedBarEndDegree F G 0) (b : B) :
    MarkedSSet.sharp.obj K ⊗ F.value b ⟶ G.value b :=
  markedBarEndDegreeFamilies F G 0 K p (fun _ ↦ b)

private theorem zeroFamily_parameter {K L : SSet.{u}} (f : K ⟶ L) (p : L ⟶ markedBarEndDegree F G 0) (b : B) :
    zeroFamily F G K (f ≫ p) b = MarkedSSet.sharp.map f ▷ F.value b ≫ zeroFamily F G L p b := by
  let X (c : Fin 1 → B) : SSet.{u} := (markedBarChain F 0 c).sharpMap (G.value (c 0))
  let π := Pi.π X (fun _ ↦ b)
  change sharpFamily K (F.value b) (G.value b) ((f ≫ p) ≫ π) =
    MarkedSSet.sharp.map f ▷ F.value b ≫ sharpFamily L (F.value b) (G.value b) (p ≫ π)
  rw [Category.assoc, sharpFamily_parameter]

/-- The coface that acts on the source, on the actual sharp mapping objects. -/
def markedSharpEndSourceFace : markedBarEndDegree F G 0 ⟶ markedBarEndDegree F G 1 :=
  (markedBarEndDegreeFamilies F G 1 (markedBarEndDegree F G 0)).symm (fun b ↦
    sharpEndActOnSource F G (b 0) (b 1) (zeroFamily F G _ (𝟙 _) (b 0)))

/-- The coface that acts on the target, on the actual sharp mapping objects. -/
def markedSharpEndTargetFace : markedBarEndDegree F G 0 ⟶ markedBarEndDegree F G 1 :=
  (markedBarEndDegreeFamilies F G 1 (markedBarEndDegree F G 0)).symm (fun b ↦
    sharpEndActOnTarget F G (b 0) (b 1) (zeroFamily F G _ (𝟙 _) (b 1)))

private theorem endFamily_parameter (n : ℕ) {K L : SSet.{u}} (f : K ⟶ L)
    (p : L ⟶ markedBarEndDegree F G n) (b : Fin (n + 1) → B) :
    markedBarEndDegreeFamilies F G n K (f ≫ p) b =
      MarkedSSet.sharp.map f ▷ markedBarChain F n b ≫ markedBarEndDegreeFamilies F G n L p b := by
  let X (c : Fin (n + 1) → B) : SSet.{u} := (markedBarChain F n c).sharpMap (G.value (c 0))
  let π := Pi.π X b
  change sharpFamily K (markedBarChain F n b) (G.value (b 0)) ((f ≫ p) ≫ π) =
    MarkedSSet.sharp.map f ▷ markedBarChain F n b ≫
      sharpFamily L (markedBarChain F n b) (G.value (b 0)) (p ≫ π)
  rw [Category.assoc, sharpFamily_parameter]

/-- The source coface sends every sharp family to the original value
equation given by acting on its source. -/
theorem markedSharpEndSourceFace_families {K : SSet.{u}} (a : K ⟶ markedBarEndDegree F G 0)
    (b : Fin 2 → B) :
    markedBarEndDegreeFamilies F G 1 K (a ≫ markedSharpEndSourceFace F G) b =
      sharpEndActOnSource F G (b 0) (b 1)
        (markedBarEndDegreeFamilies F G 0 K a (fun _ ↦ b 0)) := by
  let L := markedBarEndDegree F G 0
  let p := markedBarEndDegreeFamilies F G 1 L
  let k := zeroFamily F G L (𝟙 L) (b 0)
  let m := MarkedSSet.sharp.map a ▷ markedBarChain F 1 b
  have e : p (markedSharpEndSourceFace F G) b = sharpEndActOnSource F G (b 0) (b 1) k :=
    congrFun (p.apply_symm_apply (fun c ↦
      sharpEndActOnSource F G (c 0) (c 1) (zeroFamily F G L (𝟙 L) (c 0)))) b
  have h : zeroFamily F G K a (b 0) = MarkedSSet.sharp.map a ▷ F.value (b 0) ≫ k :=
    (congrArg (fun z ↦ zeroFamily F G K z (b 0)) (Category.comp_id a)).symm.trans
      (zeroFamily_parameter F G a (𝟙 L) (b 0))
  calc
    _ = m ≫ p (markedSharpEndSourceFace F G) b :=
      endFamily_parameter F G 1 a (markedSharpEndSourceFace F G) b
    _ = m ≫ sharpEndActOnSource F G (b 0) (b 1) k := congrArg (m ≫ ·) e
    _ = sharpEndActOnSource F G (b 0) (b 1) (MarkedSSet.sharp.map a ▷ F.value (b 0) ≫ k) :=
      (sharpEndActOnSource_parameter F G a (b 0) (b 1) k).symm
    _ = _ := congrArg (sharpEndActOnSource F G (b 0) (b 1)) h.symm

/-- The target coface sends every sharp family to the original value
equation given by acting on its target. -/
theorem markedSharpEndTargetFace_families {K : SSet.{u}} (a : K ⟶ markedBarEndDegree F G 0)
    (b : Fin 2 → B) :
    markedBarEndDegreeFamilies F G 1 K (a ≫ markedSharpEndTargetFace F G) b =
      sharpEndActOnTarget F G (b 0) (b 1)
        (markedBarEndDegreeFamilies F G 0 K a (fun _ ↦ b 1)) := by
  let L := markedBarEndDegree F G 0
  let p := markedBarEndDegreeFamilies F G 1 L
  rw [endFamily_parameter, markedSharpEndTargetFace]
  have e := congrFun (p.apply_symm_apply (fun b ↦
    sharpEndActOnTarget F G (b 0) (b 1) (zeroFamily F G L (𝟙 L) (b 1)))) b
  change MarkedSSet.sharp.map a ▷ markedBarChain F 1 b ≫
    p (p.symm _) b = sharpEndActOnTarget F G _ _ (zeroFamily F G K a _)
  rw [e]
  have k := zeroFamily_parameter F G a (𝟙 L) (b 1)
  rw [Category.comp_id] at k
  rw [k]
  exact (sharpEndActOnTarget_parameter F G a (b 0) (b 1) (zeroFamily F G L (𝟙 L) (b 1))).symm

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
