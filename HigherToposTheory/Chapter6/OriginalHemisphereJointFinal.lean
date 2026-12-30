module

import all HigherToposTheory.Chapter6.OriginalHemisphereJointDescent

/-!
# Finality of the transported joint cone

HTT Remark 6.5.1.5, p. 660. A degenerate prism gives a double cone
whose restrictions are the identity at the apex and the given cone.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K D : SSet.{u}}

private abbrev conePt := (Δ[0] : SSet.{u})

private theorem fold_zero (L : SSet.{u}) :
    (L ◁ stdSimplex.δ (2 : Fin 3)) ≫ (L ◁ stdSimplex.σ (0 : Fin 2)) =
      fst _ _ ≫ SSet.ι₀ := by
  have h : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) :=
    stdSimplex.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)
  rw [← MonoidalCategory.whiskerLeft_comp, h, stdSimplex.δ_one_eq_const]
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerLeft_fst]; simp
  · rw [whiskerLeft_snd, SSet.comp_const, SSet.comp_const]
    rfl

/-- Repeating the apex gives the same cone on both nonconstant faces. -/
private theorem exists_foldedCone (k : K _⦋0⦌) (p : fatJoin conePt K ⟶ D) (a : D _⦋0⦌)
    (ha : fatJoinInl _ _ ≫ p = SSet.const a) :
    ∃ F : fatJoin conePt (fatJoin conePt K) ⟶ D,
      fatJoinInr _ _ ≫ F = p ∧
      fatJoin.map (𝟙 _) (fatJoinInl _ _) ≫ F = SSet.const a ∧
      fatJoin.map (𝟙 _) (fatJoinInr _ _) ≫ F = p := by
  let π := snd conePt (conePt ⊗ K)
  let P := ((conePt ⊗ (conePt ⊗ K)) ◁ stdSimplex.σ (0 : Fin 2)) ≫
    (π ▷ Δ[1]) ≫ fatJoinCylinder _ _ ≫ p
  have he : conePt ◁ snd conePt K = π := by
    apply CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rfl
  suffices ∃ F : fatJoin conePt (fatJoin conePt K) ⟶ D,
      fatJoinInl _ _ ≫ F = SSet.const a ∧ fatJoinInr _ _ ≫ F = p ∧
      fatJoin.map (𝟙 _) (fatJoinInl _ _) ≫ F = SSet.const a ∧
      fatJoin.map (𝟙 _) (fatJoinInr _ _) ≫ F = p by
    obtain ⟨F, _, h⟩ := this
    exact ⟨F, h⟩
  refine exists_doubleCone_of_prism (M := conePt) (stdSimplex.obj₀Equiv.symm 0) k
    (SSet.const a) (SSet.const a) p p (SSet.comp_const _ _) ha
    ((SSet.comp_const _ _).trans ha.symm) rfl P ?_ ?_ ?_
  · rw [show P = _ from rfl, ← Category.assoc, fold_zero, Category.assoc,
      SSet.ι₀_comp_assoc, ι₀_fatJoinCylinder_assoc, ha]
    simp only [SSet.comp_const]
  · have h : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
      stdSimplex.δ_comp_σ_succ (i := (0 : Fin 2))
    rw [show P = _ from rfl, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      h, MonoidalCategory.whiskerLeft_id, Category.id_comp, he]
  · have h : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
      stdSimplex.δ_comp_σ_self (i := (0 : Fin 2))
    rw [show P = _ from rfl, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      h, MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable [D.Quasicategory]

private theorem coneApex_trivial (p : fatJoin conePt K ⟶ D) (a : D _⦋0⦌)
    (ha : fatJoinInl _ _ ≫ p = SSet.const a) :
    trivialKanFibrations (fatRestrict (fatJoinInl _ _) ha) := by
  have : Mono (fatJoinInl conePt K) := ⟨fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine fatRestriction_descent (𝟙 D) (categoricalEquivalences.id_mem _) p _ _ ha fun b => ?_
  let j := fatJoinInl conePt K
  have h : trivialKanFibrations (fatOvercategoryFiberRestrictTo p j _ ha (pointClass b)) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact rlp_fatOvercategoryFiberRestrict_of_leftAnodyne _
      (leftAnodyneExtensions_fatLeftConeApex _) _ _ _ _
  have := kanComplex_fatOvercategoryFiber p (pointClass b)
  have := kanComplex_fatOvercategoryFiber (pointClass a) (pointClass b)
  change IsIso (toKanHomotopyCategory.map (fatOvercategoryFiberRestrictTo p j _ ha (pointClass b)))
  exact Chapter5.ArrowLimits.isIso_toKanHomotopyCategory_of_trivialKan _ h

private theorem constantCone_final (a : D _⦋0⦌)
    (f : conePt ⟶ fatOvercategory (pointClass a))
    (h : (fatOvercategoryHomEquiv _ _ f).val = SSet.const a) :
    SimplicialMap.IsHFinal (SSet.yonedaEquiv f) := by
  have hf : f = actualPointOvercategoryIdentity a ≫ fatOvercategoryComparison (pointClass a) := by
    apply (fatOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [h, fatOvercategoryHomEquiv_comparison,
      actualPointOvercategoryIdentity_evaluation, SSet.comp_const]
  rw [hf, SSet.yonedaEquiv_comp, isHFinal_fatOvercategoryComparison_iff]
  let : (simplicialOvercategory (pointClass a)).Quasicategory := quasicategory_simplicialOvercategory _
  apply (SimplicialMap.isHFinal_iff_isFinal _).2
  let i := simplicialOvercategoryIsoShared (pointClass a)
  have hk : actualPointOvercategoryIdentity a = SSet.const (pointOvercategoryIdentity a) ≫ i.inv := by
    rw [i.eq_comp_inv]
    exact actualPointOvercategoryIdentity_shared a
  rw [hk, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  exact (isFinal_pointOvercategoryIdentity a).map_iso i.symm

private theorem finalAlong {X Y : SSet.{u}} (f : X ⟶ Y) (hf : trivialKanFibrations f)
    (v : conePt ⟶ X) :
    SimplicialMap.IsHFinal (SSet.yonedaEquiv (v ≫ f)) ↔ SimplicialMap.IsHFinal (SSet.yonedaEquiv v) := by
  rw [SSet.yonedaEquiv_comp]
  exact SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
    (.of_categoricalEquivalences _ (categoricalEquivalences_of_trivialKanFibrations hf)) _

/-- A finality test for an actual cone, not just some vertex over the
same apex. Both restrictions use the *same* folded double cone. -/
theorem final_of_coneRestriction (k : K _⦋0⦌) (p : fatJoin conePt K ⟶ D)
    (d : K ⟶ D) (w : fatJoinInr _ _ ≫ p = d)
    (h : trivialKanFibrations (fatRestrict (fatJoinInr _ _) w)) :
    SimplicialMap.IsHFinal (SSet.yonedaEquiv ((fatOvercategoryHomEquiv d conePt).symm ⟨p, w⟩)) := by
  let a := SSet.yonedaEquiv (fatJoinInl _ _ ≫ p)
  have ha : fatJoinInl _ _ ≫ p = pointClass a := by
    rw [pointClass, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  obtain ⟨F, hb, hl, hr⟩ := exists_foldedCone k p a ha
  let t := (fatOvercategoryHomEquiv p conePt).symm ⟨F, hb⟩
  have ht : t ≫ fatRestrict (fatJoinInr _ _) w = (fatOvercategoryHomEquiv _ _).symm ⟨p, w⟩ := by
    apply (fatOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [fatRestrict_probe, show t = _ from rfl, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hr
  rw [← ht, finalAlong _ h, ← finalAlong _ (coneApex_trivial p a ha)]
  apply constantCone_final
  rw [fatRestrict_probe, show t = _ from rfl, Equiv.apply_symm_apply]
  exact hl

/-- The transported pair itself is final in the evaluated source. -/
theorem jointEnd_final {x y : D _⦋0⦌} (e : Edge x y) (i : ℕ)
    (a : (boundarySlice e) _⦋0⦌) (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i)
    (h : trivialKanFibrations (fatOvercategoryChange (r := jointDiagram e i)
      (jointGlue e i (jointEnd e i a s)) (fatJoinInr _ _) (𝟙 D)
        (by rw [Category.comp_id, jointGlue_base]))) :
    SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd e i a s)) := by
  let m := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1)
  have ht := final_of_coneRestriction ((sphereLast i ≫ jointLeft i).app _ m)
    _ _ (jointGlue_base e i (jointEnd e i a s)) h
  rw [← jointGlue_split e i (jointEnd e i a s), SSet.yonedaEquiv_comp]
  exact (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
    (.of_categoricalEquivalences _ (categoricalEquivalences.of_isIso (jointConeIso e i).hom)) _).2 ht

end

end HigherToposTheory.RelativeHomotopyBoundary
