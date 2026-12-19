module

import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryCartesian
import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.PointUndercategoryLeftFibration
import LeanFormalizations.Quasicategories.PointUndercategoryYoneda

open CategoryTheory Limits MorphismProperty SSet MonoidalCategory
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace ParametrizedFatUndercategoryExamples
noncomputable section

private abbrev I := (Δ[1] : SSet.{u})
private abbrev T := (Δ[2] : SSet.{u})
private abbrev H := horn.{u} 2 (Fin.last 2)
private abbrev q := terminal.from I.{u}
private abbrev e₀ := SSet.const (X := T.{u}) (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
private abbrev e₁ := SSet.const (X := T.{u}) (stdSimplex.obj₀Equiv.symm (1 : Fin 2))

private theorem qCartesian : IsCartesianFibration q.{u} := by
  let : InnerFibration q.{u} := (quasicategory_iff_innerFibration I.{u}).1 inferInstance
  let : (⊤_ SSet.{u}).Quasicategory := by
    constructor
    intro n i f _ _
    exact ⟨terminal.from _, terminal.hom_ext _ _⟩
  refine ⟨inferInstance, fun f y _ ↦ ?_⟩
  let x := SSet.yonedaEquiv y
  refine ⟨SSet.const x, ?_, terminal.hom_ext _ _, isPCartesianEdge_const q.{u} x⟩
  rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

private abbrev D : Fin 3 ⥤ SSet.{u} := (Functor.const _).obj (𝟙_ SSet.{u})
private abbrev b := covariantMappingSimplexProjection D.{u}

private instance : IsIso b.{u} := by
  let h (d : SimplexCategoryᵒᵖ) : IsIso (b.{u}.app d) := by
    apply (CategoryTheory.isIso_iff_bijective _).2
    constructor
    · rintro ⟨v, x⟩ ⟨w, y⟩ hv
      change stdSimplex.objEquiv.symm v = stdSimplex.objEquiv.symm w at hv
      have h := stdSimplex.objEquiv.symm.injective hv
      subst w
      apply congrArg (Sigma.mk v)
      exact (Subsingleton.elim (α := PUnit) x y)
    · intro x
      exact ⟨⟨stdSimplex.objEquiv x, PUnit.unit⟩, Equiv.symm_apply_apply _ _⟩
  exact NatIso.isIso_of_isIso_app b.{u}

-- The prescribed side is the genuine interval on the last horn of a
-- triangle. Its two endpoints remain distinct after lifting.
example : ∃ f : T.{u} ⊗ I.{u} ⟶ I.{u},
    (H.{u}.ι ▷ I.{u}) ≫ f = CartesianMonoidalCategory.snd _ _ ∧
    f ≫ q.{u} = terminal.from _ ∧ SSet.ι₀ ≫ f = e₀.{u} ∧ SSet.ι₁ ≫ f = e₁.{u} ∧
      SSet.ι₀ ≫ f ≠ SSet.ι₁ ≫ f := by
  let g := terminal.from (T.{u} ⊗ I.{u})
  let side := CartesianMonoidalCategory.snd (H.{u} : SSet.{u}) I.{u}
  let a := pullback.snd b.{u} H.{u}.ι
  have ha : categoricalEquivalences a := categoricalEquivalences.of_isIso a
  have hb : categoricalEquivalences b.{u} := categoricalEquivalences.of_isIso _
  let : (T.{u} ⊗ I.{u}).Quasicategory :=
    quasicategory_of_innerFibration (CartesianMonoidalCategory.snd T.{u} I.{u})
  have hw : a ≫ H.{u}.ι = pullback.fst _ _ ≫ b.{u} := pullback.condition.symm
  have h₀ : SSet.ι₀ ≫ side = H.{u}.ι ≫ e₀.{u} := by
    change SSet.ι₀ ≫ CartesianMonoidalCategory.snd _ _ = _
    simp [e₀, SSet.ι₀_snd]
  have h₁ : SSet.ι₁ ≫ side = H.{u}.ι ≫ (𝟙 T.{u}) ≫ e₁.{u} := by
    change SSet.ι₁ ≫ CartesianMonoidalCategory.snd _ _ = _
    simp [e₁, SSet.ι₁_snd]
  have hf : HigherToposTheory.IsCartesianEdge q.{u} (MarkedSSet.finalEdge 1 ≫ e₁.{u}) := by
    change HigherToposTheory.IsCartesianEdge q.{u} (MarkedSSet.finalEdge 1 ≫ SSet.const _)
    rw [SSet.comp_const]
    exact qCartesian.isCartesianEdge_const _
  obtain ⟨f, fs, fq, f₀, f₁⟩ :=
    RelativeFatJoin.exists_cylinderLift_lastHorn_of_covariantMappingSimplexComparison D.{u}
      (𝟙 T.{u}) b.{u} a (Category.comp_id _) hw ha hb qCartesian side e₀.{u} e₁.{u} g
      (terminal.hom_ext _ _) h₀ h₁ (terminal.hom_ext _ _) (terminal.hom_ext _ _) hf
  simp only [Category.id_comp] at f₁
  refine ⟨f, fs, fq, f₀, f₁, ?_⟩
  rw [f₀, f₁]
  intro h
  let t := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 3)
  have hEq := ConcreteCategory.congr_hom (NatTrans.congr_app h _) t
  exact (show (0 : Fin 2) ≠ 1 by decide) (stdSimplex.obj₀Equiv.symm.injective hEq)

open ParametrizedFatUndercategory

private abbrev pointShape := Over.mk (terminal.from (Δ[0] : SSet.{u}))
private abbrev interval := Over.mk q.{u}
private abbrev point := Over.mk (𝟙 (⊤_ SSet.{u}))

private abbrev sourceDiagram : pointShape.{u} ⟶ interval.{u} :=
  Over.homMk (stdSimplex.δ (1 : Fin 2)) (terminal.hom_ext _ _)

private abbrev collapse : interval.{u} ⟶ point.{u} :=
  Over.homMk q.{u} (Category.comp_id _)

-- The relative undercategory of the source of the walking arrow has a
-- non-Cartesian edge whose free edge is the walking arrow itself.
example :
    ∃ e : I.{u} ⟶ (obj sourceDiagram.{u}).left,
      e ≫ (projection sourceDiagram.{u}).left = 𝟙 I.{u} ∧
        ¬ HigherToposTheory.IsCartesianEdge (postcomp sourceDiagram.{u} collapse.{u}).left e := by
  let d : RelativeFatJoin.obj pointShape.{u} interval.{u} ⟶ interval.{u} :=
    Over.homMk ((RelativeFatJoin.terminalIso pointShape.{u} interval.{u} terminalIsTerminal).hom ≫
      fatJoinComparison _ _ ≫ (HigherToposTheory.simplicialJoinStdIso 0 1).hom ≫
      stdSimplex.σ (0 : Fin 2))
      (terminal.hom_ext _ _)
  have hd : RelativeFatJoin.inlOver pointShape.{u} interval.{u} ≫ d = sourceDiagram.{u} := by
    apply Over.OverMorphism.ext
    change RelativeFatJoin.inl pointShape.{u} interval.{u} ≫
      (RelativeFatJoin.terminalIso _ _ terminalIsTerminal).hom ≫
      fatJoinComparison _ _ ≫ (HigherToposTheory.simplicialJoinStdIso 0 1).hom ≫ stdSimplex.σ 0 = _
    rw [RelativeFatJoin.inl_terminalIso_assoc, fatJoinInl_comparison_assoc, ← Category.assoc]
    change (HigherToposTheory.simplicialJoinInl (Δ[0] : SSet.{u}) I.{u} ≫
      (HigherToposTheory.simplicialJoinStdIso 0 1).hom) ≫ stdSimplex.σ 0 = stdSimplex.δ 1
    rw [HigherToposTheory.simplicialJoinStdIso_inl]
    change stdSimplex.map _ ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
      stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
    rw [← Functor.map_comp]
    exact congrArg stdSimplex.map (by decide)
  let e := (homEquiv sourceDiagram.{u} interval.{u}).symm ⟨d, hd⟩
  have he : extend sourceDiagram.{u} e = d := by
    rw [← homEquiv_apply_val, show e = (homEquiv sourceDiagram.{u} interval.{u}).symm ⟨d, hd⟩
      from rfl, Equiv.apply_symm_apply]
  have hFree : e.left ≫ (projection sourceDiagram.{u}).left = 𝟙 I.{u} := by
    change (e ≫ projection sourceDiagram.{u}).left = _
    rw [← inr_extend, he]
    change RelativeFatJoin.inr pointShape.{u} interval.{u} ≫
      (RelativeFatJoin.terminalIso _ _ terminalIsTerminal).hom ≫
      fatJoinComparison _ _ ≫ (HigherToposTheory.simplicialJoinStdIso 0 1).hom ≫ stdSimplex.σ 0 = _
    rw [RelativeFatJoin.inr_terminalIso_assoc, fatJoinInr_comparison_assoc, ← Category.assoc]
    change (HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{u}) I.{u} ≫
      (HigherToposTheory.simplicialJoinStdIso 0 1).hom) ≫ stdSimplex.σ 0 = 𝟙 I.{u}
    rw [HigherToposTheory.simplicialJoinStdIso_inr]
    change stdSimplex.map _ ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
      𝟙 (stdSimplex.obj ⦋1⦌)
    rw [← Functor.map_comp]
    exact (congrArg stdSimplex.map (by decide :
      AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ ≫ SimplexCategory.σ 0 = 𝟙 ⦋1⦌)).trans
      (stdSimplex.map_id _)
  let : pointShape.{u}.left.Quasicategory := inferInstanceAs ((Δ[0] : SSet.{u}).Quasicategory)
  have hK : IsCocartesianFibration pointShape.{u}.hom :=
    (isCocartesianFibration_iff_shared _).2 (cocartesianFibrations_of_isTerminal _ terminalIsTerminal)
  refine ⟨e.left, hFree, fun h ↦ ?_⟩
  have h' := ((isCartesianFibration_postcomp hK
    sourceDiagram.{u} collapse.{u} qCartesian).2 e.left).1 h
  rw [hFree] at h'
  let f := Edge.mk' (SSet.yonedaEquiv (𝟙 I.{u}))
  have hf : SSet.yonedaEquiv.symm f.edge = 𝟙 I.{u} := Equiv.symm_apply_apply _ _
  let : interval.{u}.left.Quasicategory := inferInstanceAs (I.{u}.Quasicategory)
  rw [← hf, isCartesianEdge_iff_isIso_homMk_of_isTerminal _ terminalIsTerminal] at h'
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct f).1 h'
  have hs : inv.inv.edge 0 = 1 := congrArg (fun z : I.{u} _⦋0⦌ ↦ z 0) inv.inv.src_eq
  have ht : inv.inv.edge 1 = 0 := congrArg (fun z : I.{u} _⦋0⦌ ↦ z 0) inv.inv.tgt_eq
  have hOrder : inv.inv.edge 0 ≤ inv.inv.edge 1 :=
    stdSimplex.monotone_apply inv.inv.edge (by decide : (0 : Fin 2) ≤ 1)
  rw [hs, ht] at hOrder
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hOrder

open CartesianMonoidalCategory (fst snd lift tensorProductIsBinaryProduct)

private abbrev finalVertex : I.{u} _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2))

private abbrev finalParameter :=
  Over.mk (joinExtensionsProjection (SSet.const finalVertex.{u} : (Δ[0] : SSet.{u}) ⟶ I.{u}))

private theorem finalParameter_no_initial_fiber (x : finalParameter.{u}.left _⦋0⦌) :
    finalParameter.{u}.hom.app (Opposite.op ⦋0⦌) x ≠
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)) := by
  intro hx
  let a := (joinExtensionsSimplexEquiv (SSet.const finalVertex.{u}) ⦋0⦌) x
  let j := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  let e := j.inv ≫ a.val
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ e = stdSimplex.δ (0 : Fin 2) := by
    rw [← simplicialJoinStdIso_zero_zero_inl, Category.assoc, Iso.hom_inv_id_assoc, a.property]
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2) := by
    rw [← simplicialJoinStdIso_zero_zero_inr, Category.assoc, Iso.hom_inv_id_assoc]
    exact SSet.yonedaEquiv.injective hx
  let g := stdSimplex.preimage e
  have hg := stdSimplex.map_preimage e
  have g₀ : SimplexCategory.δ (1 : Fin 2) ≫ g = SimplexCategory.δ (0 : Fin 2) :=
    stdSimplex.{u}.map_injective (by rw [Functor.map_comp, hg]; exact h₀)
  have g₁ : SimplexCategory.δ (0 : Fin 2) ≫ g = SimplexCategory.δ (1 : Fin 2) :=
    stdSimplex.{u}.map_injective (by rw [Functor.map_comp, hg]; exact h₁)
  have h := g.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [show g.toOrderHom 0 = 1 from congrArg (fun k : ⦋0⦌ ⟶ ⦋1⦌ ↦ k.toOrderHom 0) g₀,
    show g.toOrderHom 1 = 0 from congrArg (fun k : ⦋0⦌ ⟶ ⦋1⦌ ↦ k.toOrderHom 0) g₁] at h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h

private abbrev walkingArrowBase := Over.mk (𝟙 I.{u})
private abbrev walkingArrowProduct := Over.mk (fst I.{u} I.{u})

private abbrev walkingArrowProductProjection : walkingArrowProduct.{u} ⟶ walkingArrowBase.{u} :=
  Over.homMk (fst _ _) (Category.comp_id _)

private abbrev finalParameterDiagram : finalParameter.{u} ⟶ walkingArrowProduct.{u} :=
  Over.homMk (lift finalParameter.{u}.hom (SSet.const finalVertex.{u})) (by simp)

-- The coCartesian parameter has an empty initial fiber and an inhabited final
-- fiber. The relative undercategory contains a Cartesian edge over the
-- walking arrow itself, with second product coordinate held fixed.
example :
    (∀ x : finalParameter.{u}.left _⦋0⦌,
      finalParameter.{u}.hom.app (Opposite.op ⦋0⦌) x ≠
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2))) ∧
    (∃ x : finalParameter.{u}.left _⦋0⦌,
      finalParameter.{u}.hom.app (Opposite.op ⦋0⦌) x = finalVertex.{u}) ∧
    IsCartesianFibration (postcomp finalParameterDiagram.{u} walkingArrowProductProjection.{u}).left ∧
    ∃ e : I.{u} ⟶ (obj finalParameterDiagram.{u}).left,
      e ≫ (projection finalParameterDiagram.{u}).left ≫ walkingArrowProductProjection.{u}.left =
        𝟙 I.{u} ∧
      HigherToposTheory.IsCartesianEdge
        (postcomp finalParameterDiagram.{u} walkingArrowProductProjection.{u}).left e := by
  let K := finalParameter.{u}
  let Y := walkingArrowBase.{u}
  let X := walkingArrowProduct.{u}
  let q := walkingArrowProductProjection.{u}
  let f := finalParameterDiagram.{u}
  have hK : IsCocartesianFibration K.hom := (isCocartesianFibration_iff_shared _).2
    (cocartesianFibrations_of_leftFibrations _ (leftFibrations_joinExtensionsProjection_point _))
  have pb : IsPullback (snd I.{u} I.{u}) (fst I.{u} I.{u})
      (terminal.from I.{u}) (terminal.from I.{u}) :=
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (tensorProductIsBinaryProduct I.{u} I.{u}) terminalIsTerminal).flip
  have hq : IsCartesianFibration q.left := isCartesianFibration_of_isPullback pb qCartesian
  let d : RelativeFatJoin.obj K Y ⟶ X :=
    Over.homMk (lift ((RelativeFatJoin.obj K Y).hom) (SSet.const finalVertex.{u}))
      (CartesianMonoidalCategory.lift_fst _ _)
  have hd : RelativeFatJoin.inlOver K Y ≫ d = f := by
    apply Over.OverMorphism.ext
    change RelativeFatJoin.inl K Y ≫
      lift (RelativeFatJoin.projection K Y) (SSet.const finalVertex.{u}) = _
    simp [K, f, finalParameterDiagram, CartesianMonoidalCategory.comp_lift, SSet.comp_const]
  let e := (homEquiv f Y).symm ⟨d, hd⟩
  have he : extend f e = d := by
    rw [← homEquiv_apply_val, show e = (homEquiv f Y).symm ⟨d, hd⟩ from rfl, Equiv.apply_symm_apply]
  have hFree : e.left ≫ (projection f).left = lift (𝟙 I.{u}) (SSet.const finalVertex.{u}) := by
    change (e ≫ projection f).left = _
    rw [← inr_extend, he]
    change RelativeFatJoin.inr K Y ≫
      lift (RelativeFatJoin.projection K Y) (SSet.const finalVertex.{u}) = _
    simp [Y, walkingArrowBase, CartesianMonoidalCategory.comp_lift, SSet.comp_const]
  have h := isCartesianFibration_postcomp hK f q hq
  refine ⟨finalParameter_no_initial_fiber, ⟨pointUndercategoryIdentity finalVertex.{u},
    joinExtensionsProjection_app_identity finalVertex.{u}⟩, h.1, e.left, ?_, (h.2 _).2 ?_⟩
  · rw [← Category.assoc, hFree]
    exact CartesianMonoidalCategory.lift_fst _ _
  · rw [hFree]
    apply isCartesianEdge_of_isPullback pb
    rw [CartesianMonoidalCategory.lift_snd]
    exact qCartesian.isCartesianEdge_const _

end
end ParametrizedFatUndercategoryExamples
