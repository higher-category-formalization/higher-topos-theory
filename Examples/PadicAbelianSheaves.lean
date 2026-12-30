module

import HigherToposTheory.Chapter7.PadicAbelianStalk

/-! A nontrivial finite-quotient action and its actual integral abelian sheaf. -/

noncomputable section

open CategoryTheory Limits Opposite TopRep ContRepresentation HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.PadicAbelianSheaves

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance : TopologicalSpace (ZMod 2) := ⊥
local instance : DiscreteTopology (ZMod 2) := ⟨rfl⟩

local notation "M" => ZMod 2 → ℤ
local notation "G" => Multiplicative ℤ_[2]

/-- Translation on the integral functions on the actual two-element quotient. -/
private def translationRepresentation : ContRepresentation ℤ G M :=
  ⟨{
    toFun g := {
      toLinearMap := {
        toFun x i := x (i + PadicInt.toZModPow (p := 2) 1 g.toAdd)
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
      cont := continuous_of_discreteTopology }
    map_one' := by ext x i; change x (i + PadicInt.toZModPow (p := 2) 1 0) = x i; simp
    map_mul' g h := by
      ext x i
      change x (i + PadicInt.toZModPow (p := 2) 1 (g.toAdd + h.toAdd)) =
        x ((i + PadicInt.toZModPow (p := 2) 1 g.toAdd) + PadicInt.toZModPow (p := 2) 1 h.toAdd)
      rw [map_add, add_assoc] }⟩

private def coefficient : DiscreteIntegralRep 2 :=
  ⟨TopRep.of translationRepresentation, inferInstance, fun x => by
    change Continuous (fun g : ℤ_[2] => fun i : ZMod 2 => x (i + PadicInt.toZModPow (p := 2) 1 g))
    exact (continuous_of_discreteTopology (f := fun a : ZMod 2 => fun i : ZMod 2 => x (i + a))).comp
      (continuous_padicReduction (p := 2) 1)⟩

private def x : coefficient.obj := fun i => if i = 0 then 1 else 0

/-- The action is genuinely nontrivial. -/
private theorem translation_nontrivial : coefficient.obj.ρ (Multiplicative.ofAdd (1 : ℤ_[2])) x ≠ x := by
  intro h
  have he := congrFun h 0
  change (if (0 : ZMod 2) + PadicInt.toZModPow (p := 2) 1 1 = 0 then (1 : ℤ) else 0) =
      (if (0 : ZMod 2) = 0 then 1 else 0) at he
  simp at he

/-- Every element is fixed by the level-one kernel, so the actual abelian
sheaf has all integral functions on the two-element quotient there. -/
private theorem x_fixed : x ∈ kernelFixedSubmodule coefficient.obj 1 := by
  apply (mem_kernelFixedSubmodule_iff coefficient.obj 1 x).2
  intro g hg
  funext i
  change x (i + PadicInt.toZModPow (p := 2) 1 g) = x i
  rw [hg, add_zero]

/-- Every actual abelian sheaf map between these coefficient sheaves uniquely
comes from an actual continuous integral coefficient morphism. -/
example (f : (discreteIntegralToAbelianSheaf 2).obj coefficient ⟶
    (discreteIntegralToAbelianSheaf 2).obj coefficient) :
    ∃! t : coefficient ⟶ coefficient, (discreteIntegralToAbelianSheaf 2).map t = f := by
  obtain ⟨t, ht⟩ := (discreteIntegralToAbelianSheaf 2).map_surjective f
  exact ⟨t, ht, fun y hy => (discreteIntegralToAbelianSheaf 2).map_injective (hy.trans ht.symm)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual abelian stalk of this abelian sheaf retains the nontrivial
translation action, witnessed by the class of the finite-level section. -/
example : let F := (discreteIntegralToAbelianSheaf 2).obj coefficient
    ∃ y : abelianStalk F, abelianStalkTranslation F 1 y ≠ y := by
  dsimp only
  let F := (discreteIntegralToAbelianSheaf 2).obj coefficient
  let s : F.obj.obj (op ⟨1⟩) := ⟨x, x_fixed⟩
  refine ⟨colimit.ι (abelianStalkDiagram F) 1 s, ?_⟩
  intro h
  have ha := ConcreteCategory.congr_hom (abelianStalkTranslation_ι F 1 1) s
  change abelianStalkTranslation F 1 (colimit.ι (abelianStalkDiagram F) 1 s) =
    colimit.ι (abelianStalkDiagram F) 1
      (F.obj.map (translate (p := 2) 1 (PadicInt.toZModPow 1 1)).op s) at ha
  rw [h] at ha
  have he := congrArg (abelianStalkSetIso F).hom ha
  change (abelianStalkSetIso F).hom (colimit.ι (abelianStalkDiagram F) 1 s) =
    (abelianStalkSetIso F).hom (colimit.ι (abelianStalkDiagram F) 1
      (F.obj.map (translate (p := 2) 1 (PadicInt.toZModPow 1 1)).op s)) at he
  rw [abelianStalkSetIso_hom_ι, abelianStalkSetIso_hom_ι] at he
  have hs := stalkMk_injective 2 (underlyingSetSheaf F) 1 he
  have hv := congrArg Subtype.val hs
  change x = ((discreteIntegralAbelianPresheaf coefficient).map
    (translate (p := 2) 1 (PadicInt.toZModPow 1 1)).op s).val at hv
  rw [discreteIntegralAbelianPresheaf_map_val] at hv
  change x = coefficient.obj.ρ (Multiplicative.ofAdd
    (((translate (p := 2) 1 (PadicInt.toZModPow 1 1)).toFun 0).val : ℤ_[2])) x at hv
  rw [translate_zero_apply, map_one] at hv
  change x = coefficient.obj.ρ (Multiplicative.ofAdd (((1 : ZMod 2).val : ℤ_[2]))) x at hv
  let : Fact (1 < 2) := ⟨by decide⟩
  rw [ZMod.val_one] at hv
  exact translation_nontrivial (by simpa using hv.symm)

/-- The actual equivalence has precisely this abelian stalk as its inverse
on objects, and its unit and counit are actual isomorphisms. -/
example : ((discreteIntegralRepEquivAbelianSheaf 2).inverse.obj
    ((discreteIntegralToAbelianSheaf 2).obj coefficient)).obj =
      abelianStalkTopRep ((discreteIntegralToAbelianSheaf 2).obj coefficient) := rfl

end HigherToposTheory.Examples.PadicAbelianSheaves
