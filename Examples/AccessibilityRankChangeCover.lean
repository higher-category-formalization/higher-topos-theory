module

import HigherToposTheory.Chapter5.AccessibilityRankChangeCover
import HigherToposTheory.Chapter4.OrdinaryNerveCocones

/-!
The full sharp-rank cover of a three-element chain has a transition from the
stage ending at 1 to the stage ending at 2. This checks the coherent transition,
the restriction along the proper inclusion, and the preserved original apex.
The ordinary cocone comparison follows the checked Hub #2799 witness.
-/

open CategoryTheory Limits Opposite
open HigherToposTheory HigherToposTheory.DiagramDecomposition HigherToposTheory.DirectedPosetCover
open scoped Simplicial Cardinal CategoryTheory.Prod

namespace AccessibilityRankChangeCoverExample

noncomputable section

private abbrev P := Fin 3
private abbrev κ := Cardinal.aleph0.{0}
private abbrev τ : Cardinal.{0} := ℵ₁
local instance : Fact κ.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
local instance : Fact τ.IsRegular := ⟨Cardinal.isRegular_aleph_one⟩

private theorem sharp : HasSharpCardinalBound κ τ := fun _ ha _ hb ↦
  Cardinal.lt_aleph_one_iff.mpr (Cardinal.power_le_aleph0 (Cardinal.lt_aleph_one_iff.mp ha) hb)

local instance : IsCardinalFiltered P κ :=
  isCardinalFiltered_preorder P κ (fun _ _ _ ↦ ⟨2, fun _ ↦ Fin.le_last _⟩)

private abbrev I := SmallFilteredSubposet P κ τ
private abbrev U : I →o Set P := sharpRankCover P κ τ

local instance : IsCardinalFiltered I τ := isCardinalFiltered_smallFilteredSubposet sharp
local instance : IsFiltered I := isFiltered_of_isCardinalFiltered I τ
local instance : IsDirectedOrder I := ⟨fun i j ↦ ⟨IsFiltered.max i j,
  leOfHom (IsFiltered.leftToMax i j), leOfHom (IsFiltered.rightToMax i j)⟩⟩

private abbrev initialSegment (b : P) : I :=
  ⟨Set.Iic b, isCardinalFiltered_preorder _ κ (fun _ t _ ↦ ⟨⟨b, Set.mem_Iic.mpr le_rfl⟩, fun x ↦ (t x).property⟩),
    hasCardinalLT_of_finite _ _ Cardinal.isRegular_aleph_one.aleph0_le⟩

private abbrev a := initialSegment 1
private abbrev b := initialSegment 2
private def ab : a ⟶ b :=
  homOfLE (fun _ hx ↦ Set.mem_Iic.mpr ((Set.mem_Iic.mp hx).trans (by decide : (1 : P) ≤ 2)))

private theorem proper : ¬ Function.Surjective (transition U ab).obj := by
  intro h
  obtain ⟨x, hx⟩ := h ⟨2, Set.mem_Iic.mpr le_rfl⟩
  have hx' : x.val = (2 : P) := congrArg Subtype.val hx
  exact (by decide : ¬ (2 : P) ≤ 1) (hx' ▸ Set.mem_Iic.mp x.property)

private theorem cover (x : P) : ∃ j, x ∈ U j := ⟨initialSegment x, Set.mem_Iic.mpr le_rfl⟩

private def stageTop (j : I) : U j :=
  let : IsCardinalFiltered (U j) κ := j.property.1
  IsCardinalFiltered.max (id : U j → U j)
    (hasCardinalLT_of_finite _ _ Cardinal.isRegular_aleph0.aleph0_le)

private theorem le_stageTop (j : I) (x : U j) : x ≤ stageTop j := by
  let : IsCardinalFiltered (U j) κ := j.property.1
  exact leOfHom (IsCardinalFiltered.toMax (id : U j → U j)
    (hasCardinalLT_of_finite _ _ Cardinal.isRegular_aleph0.aleph0_le) x)

private theorem stageTop_initialSegment (x : P) : (stageTop (initialSegment x)).val = x :=
  le_antisymm (Set.mem_Iic.mp (stageTop (initialSegment x)).property)
    (le_stageTop (initialSegment x) ⟨x, Set.mem_Iic.mpr le_rfl⟩)

private def stageCocone (j : I) : Cocone (inclusion U j) where
  pt := (stageTop j).val
  ι.app x := homOfLE (le_stageTop j x)

private def stageCoconeIsColimit (j : I) : IsColimit (stageCocone j) where
  desc s := s.ι.app (stageTop j)
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

private def originalCocone : Cocone (𝟭 P) where
  pt := 2
  ι.app x := homOfLE (Fin.le_last x)

private def originalCoconeIsColimit : IsColimit originalCocone where
  desc s := s.ι.app 2
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

private abbrev p := nerveMap (𝟭 P)
private abbrev originalVertex : (simplicialUndercategory p) _⦋0⦌ :=
  (nerveCoconeIso (𝟭 P)).hom.app (op ⦋0⦌) (nerveEquiv.symm originalCocone)

private theorem originalVertex_isColimit : IsInfinityColimit p originalVertex := by
  rw [isInfinityColimit_iff_isColimitDiagram, ← nerveCoconeDiagram_eq_vertexEquiv]
  exact (isColimitDiagram_nerveCoconeDiagram_iff originalCocone).2 ⟨originalCoconeIsColimit⟩

private theorem originalVertex_apex :
    (simplicialUndercategoryProjection p).app (op ⦋0⦌) originalVertex = ComposableArrows.mk₀ 2 := by
  change ((nerveCoconeIso (𝟭 P)).hom ≫ simplicialUndercategoryProjection p).app (op ⦋0⦌)
    (nerveEquiv.symm originalCocone) = _
  rw [nerveCoconeIso_hom, nerveCoconeComparison_projection]
  exact nerveMap_app_mk₀ (Cocone.forget (𝟭 P)) originalCocone

private theorem stageCone_apex (j : I) :
    (nerveCoconeDiagram (stageCocone j)).app (op ⦋0⦌) (simplicialRightConeVertex (nerve (U j))) =
      ComposableArrows.mk₀ (stageTop j).val := by
  change (nerveCoconeDiagram (stageCocone j)).app (op ⦋0⦌)
    (SSet.yonedaEquiv (simplicialJoinInr (nerve (U j)) Δ[0])) = _
  rw [← SSet.yonedaEquiv_comp]
  exact (congrArg SSet.yonedaEquiv (nerveCoconeDiagram_inr (stageCocone j))).trans
    (Equiv.apply_symm_apply _ _)

example :
    ¬ Function.Surjective (transition U ab).obj ∧
    ∃ (q : decompositionSSet (nerveStages U) ⟶ nerve P)
      (hp : prefixInclusion (nerveStages U) ≫ q = p)
      (d : (simplicialUndercategory q) _⦋0⦌),
      (prefixUndercategoryRestriction (nerveStages U) p q hp).app (op ⦋0⦌) d = originalVertex ∧
      IsInfinityColimit (coherentStageDiagram U q)
        ((nerveUndercategoryRestriction (nerveStages U) q).app (op ⦋0⦌) d) ∧
      (simplicialUndercategoryProjection (coherentStageDiagram U q)).app (op ⦋0⦌)
        ((nerveUndercategoryRestriction (nerveStages U) q).app (op ⦋0⦌) d) =
          ComposableArrows.mk₀ 2 ∧
      (coherentStageDiagram U q).app (op ⦋1⦌) (ComposableArrows.mk₁ ab) =
        ComposableArrows.mk₁ (homOfLE (by decide : (1 : P) ≤ 2)) ∧
      simplicialJoinBifunctor.map (𝟙 (nerve (U a)) ×ₘ
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ≫ stageTransitionCell U q ab =
          simplicialRightConeFunctor.map (nerveMap (transition U ab)) ≫
            nerveCoconeDiagram (stageCocone b) := by
  obtain ⟨q, hp, hq, _, _, hπ, d, hd, _, hd'⟩ :=
    exists_coherentStageColimitComparison U cover p (fun j ↦ nerveCoconeDiagram (stageCocone j))
      (fun j ↦ (nerveCoconeDiagram_inl (stageCocone j)).trans (Category.comp_id _).symm)
      (fun j ↦ (isColimitDiagram_nerveCoconeDiagram_iff (stageCocone j)).2 ⟨stageCoconeIsColimit j⟩)
      originalVertex originalVertex_isColimit
  refine ⟨proper, q, hp, d, hd, hd', ?_, ?_, ?_⟩
  · have h := congrArg (fun g ↦ g.app (op ⦋0⦌) d) hπ.symm
    exact h.trans ((congrArg (fun x ↦ (simplicialUndercategoryProjection p).app (op ⦋0⦌) x)
      hd).trans originalVertex_apex)
  · let s := coherentStageDiagram U q
    have hv (j : I) : s.app (op ⦋0⦌) (ComposableArrows.mk₀ j) =
        ComposableArrows.mk₀ (stageTop j).val := by
      rw [coherentStageDiagram_vertex, hq j]
      exact stageCone_apex j
    let t : (nerve I) _⦋1⦌ := ComposableArrows.mk₁ ab
    apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
    intro k
    let v := (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op
    have h := (s.naturality_apply v t).symm.trans (hv (t.obj k))
    have hk := congrArg CategoryTheory.nerveEquiv h
    fin_cases k
    · exact hk.trans (stageTop_initialSegment 1)
    · exact hk.trans (stageTop_initialSegment 2)
  · rw [stageTransitionCell_target, hq b]

end

end AccessibilityRankChangeCoverExample
