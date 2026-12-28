module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter5.AccessibleLocalizations
import all HigherToposTheory.Chapter6.GeneratedSieveImage

/-! Read the literal marked arrow of each vertex of the strict marked nerve. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HoyoisLocalizedComparison HypercoverIndex CoherentHypercoverIndex
attribute [local instance] CategoryTheory.uliftCategory

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private theorem nerveJoin_mixedEdge {A B : Type u} [Category.{v} A] [Category.{v} B]
    (a : A) (b : B) :
    (simplicialJoinStdIso.{max u v} 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const (nerveVertex a) ×ₘ SSet.const (nerveVertex b)) ≫
        (nerveJoinIso A B).inv =
      SSet.yonedaEquiv.symm (nerve.edgeMk (Join.edge a b)).edge := by
  let l : (Δ[0] : SSet.{max u v}) ⟶ nerve A := SSet.const (nerveVertex a)
  let r : (Δ[0] : SSet.{max u v}) ⟶ nerve B := SSet.const (nerveVertex b)
  let j := simplicialJoinBifunctor.{max u v}
  let e := nerveJoinIso A B
  let m := (simplicialJoinStdIso.{max u v} 0 0).inv ≫ j.map (l ×ₘ r) ≫ e.inv
  let n := SSet.yonedaEquiv.symm (nerve.edgeMk (Join.edge a b)).edge
  have hL : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by decide
  have hR : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by decide
  obtain ⟨t, ht, hu⟩ := uniqueMixedSimplices_nerveJoin A B l r
  have hm :
      SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫ m =
        l ≫ nerveMap (Join.inclLeft A B) ∧
      SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫ m =
        r ≫ nerveMap (Join.inclRight A B) := by
    constructor
    · change _ ≫ (simplicialJoinStdIso.{max u v} 0 0).inv ≫ j.map (l ×ₘ r) ≫ e.inv = _
      have h := simplicialJoinStdIso_inl.{max u v} 0 0
      rw [← Iso.eq_comp_inv] at h
      rw [← Category.assoc, ← h]
      change simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map (l ×ₘ r) ≫
        (nerveJoinIso A B).inv = _
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      exact congrArg (l ≫ ·) (LeanFormalizations.Quasicategories.nerveJoinIso_inl A B)
    · change _ ≫ (simplicialJoinStdIso.{max u v} 0 0).inv ≫ j.map (l ×ₘ r) ≫ e.inv = _
      have h := simplicialJoinStdIso_inr.{max u v} 0 0
      rw [← Iso.eq_comp_inv] at h
      rw [← Category.assoc, ← h]
      change simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map (l ×ₘ r) ≫
        (nerveJoinIso A B).inv = _
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
      exact congrArg (r ≫ ·) (LeanFormalizations.Quasicategories.nerveJoinIso_inr A B)
  have hn :
      SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫ n =
        l ≫ nerveMap (Join.inclLeft A B) ∧
      SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫ n =
        r ≫ nerveMap (Join.inclRight A B) := by
    constructor
    · rw [hL]
      refine (nerve.edgeMk (Join.edge a b)).δ_one_yonedaEquiv_symm.trans ?_
      change SSet.yonedaEquiv.symm (nerveVertex (Join.left a)) =
        SSet.const (nerveVertex a) ≫ nerveMap (Join.inclLeft A B)
      rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
      rfl
    · rw [hR]
      refine (nerve.edgeMk (Join.edge a b)).δ_zero_yonedaEquiv_symm.trans ?_
      change SSet.yonedaEquiv.symm (nerveVertex (Join.right b)) =
        SSet.const (nerveVertex b) ≫ nerveMap (Join.inclRight A B)
      rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
      rfl
  exact (hu m hm).trans (hu n hn).symm

private theorem lift_pointJoin_hom {A B : SSet.{u}} (f : A ⟶ B) :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (SSet.uliftFunctor.{u + 1, u}).map f) ≫
      (uliftStdJoinIso.{u, u + 1} ⦋0⦌ B).inv =
    (uliftStdJoinIso.{u, u + 1} ⦋0⦌ A).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map
        (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f)) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let J := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u + 1}
  let e := uliftStdIso.{u, u + 1} ⦋0⦌
  let a := uliftJoinIso.{u, u + 1} (Δ[0] : SSet.{u}) A
  let b := uliftJoinIso.{u, u + 1} (Δ[0] : SSet.{u}) B
  let f₀ := (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}).map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f)
  let f₁ := J.map (𝟙 (L.obj (Δ[0] : SSet.{u})) ×ₘ L.map f)
  have h : L.map f₀ ≫ b.hom = a.hom ≫ f₁ := by
    simpa only [CategoryTheory.Functor.map_id] using
      uliftJoinIso_naturality.{u, u + 1} (𝟙 (Δ[0] : SSet.{u})) f
  have hi : f₁ ≫ b.inv = a.inv ≫ L.map f₀ := by
    apply (cancel_mono b.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h, Iso.inv_hom_id_assoc]
  have he : J.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ L.map f) ≫
      J.map (e.inv ×ₘ 𝟙 (L.obj B)) =
      J.map (e.inv ×ₘ 𝟙 (L.obj A)) ≫ f₁ := by
    change _ = J.map (e.inv ×ₘ 𝟙 (L.obj A)) ≫
      J.map (𝟙 (L.obj (Δ[0] : SSet.{u})) ×ₘ L.map f)
    rw [← J.map_comp, ← J.map_comp, prod_comp, prod_comp, Category.id_comp, Category.id_comp,
      Category.comp_id, Category.comp_id]
  change J.map (𝟙 _ ×ₘ L.map f) ≫ (J.map (e.inv ×ₘ 𝟙 (L.obj B)) ≫ b.inv) =
    (J.map (e.inv ×ₘ 𝟙 (L.obj A)) ≫ a.inv) ≫ L.map f₀
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ b.inv) he).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hi).trans (Category.assoc _ _ _).symm)))

private theorem lift_pointJoin_simplex {A B : SSet.{u}}
    (z : A _⦋0⦌) (q : simplicialJoin (Δ[0] : SSet.{u}) A ⟶ B) :
    SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 1} 0 0).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const (ULift.up.{u + 1} z)) ≫
      (uliftStdJoinIso.{u, u + 1} ⦋0⦌ A).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map q) =
    ULift.up (SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const z) ≫ q)) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let j := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u + 1}
  let S := simplicialJoinStdIso.{u} 0 0
  let T := simplicialJoinStdIso.{u + 1} 0 0
  let e := uliftStdIso.{u, u + 1} ⦋0⦌
  let E := uliftStdIso.{u, u + 1} ⦋1⦌
  let f : (Δ[0] : SSet.{u}) ⟶ A := SSet.const z
  have hf : (SSet.const (ULift.up.{u + 1} z) : (Δ[0] : SSet.{u + 1}) ⟶ L.obj A) =
      e.inv ≫ L.map f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    change ULift.up z = ULift.up (SSet.yonedaEquiv f)
    exact congrArg ULift.up (SSet.yonedaEquiv_const z).symm
  let I := T.symm ≪≫ j.mapIso ((Iso.refl (Δ[0] : SSet.{u + 1})).prod e.symm) ≪≫
    (uliftStdJoinIso.{u, u + 1} ⦋0⦌ (Δ[0] : SSet.{u})).symm ≪≫ L.mapIso S ≪≫ E
  have hI : I.hom = 𝟙 _ := GeneratedSieveImage.stdEdgeIso_unique I
  have hS : T.inv ≫ j.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ e.inv) ≫
      (uliftStdJoinIso.{u, u + 1} ⦋0⦌ (Δ[0] : SSet.{u})).inv =
      E.inv ≫ L.map S.inv := by
    apply (cancel_mono (L.map S.hom ≫ E.hom)).1
    exact hI.trans (by simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp])
  change SSet.yonedaEquiv (T.inv ≫ j.map (𝟙 _ ×ₘ _) ≫
    (uliftStdJoinIso.{u, u + 1} ⦋0⦌ A).inv ≫ L.map q) = _
  rw [hf]
  have hg : j.map (𝟙 _ ×ₘ (e.inv ≫ L.map f)) =
      j.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ e.inv) ≫
        j.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ L.map f) := by
    rw [← j.map_comp, prod_comp, Category.id_comp]
  have ht : T.inv ≫ j.map (𝟙 _ ×ₘ (e.inv ≫ L.map f)) ≫
      (uliftStdJoinIso.{u, u + 1} ⦋0⦌ A).inv ≫ L.map q =
      E.inv ≫ L.map (S.inv ≫ (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}).map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ f) ≫ q) := by
    rw [hg, Category.assoc]
    have h := congrArg (T.inv ≫ j.map (𝟙 _ ×ₘ e.inv) ≫ ·) (lift_pointJoin_hom f)
    have h' := congrArg (· ≫ L.map q) h
    have h'' := congrArg (· ≫ L.map ((LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}).map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ f)) ≫ L.map q) hS
    let m := L.map ((LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}).map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ f))
    calc
      _ = T.inv ≫ j.map (𝟙 _ ×ₘ e.inv) ≫
          (uliftStdJoinIso.{u, u + 1} ⦋0⦌ (Δ[0] : SSet.{u})).inv ≫ m ≫ L.map q := by
        simpa only [Category.assoc] using h'
      _ = _ := by simpa only [Category.assoc, Functor.map_comp] using h''
  rw [ht]
  rfl

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (a : Index (ObjectClass.split J X)) (j : MarkedSource a)

private theorem strictMarkJoin_mark :
    (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const (nerveVertex (op j))) ≫
      strictMarkJoin a =
    SSet.yonedaEquiv.symm (completedRefinementSimplex j.obj.hom) := by
  let F := strictMarkConeFunctor a
  let N := ordinaryIndexMap (J := J) (X := X)
  let e := simplicialJoinStdIso.{u + 1} 0 0
  let m := simplicialJoinBifunctor.{u + 1}
  let l : (Δ[0] : SSet.{u + 1}) ⟶ nerve Pt.{u} := SSet.const (nerveVertex pt.{u})
  let v : (Δ[0] : SSet.{u + 1}) ⟶ nerve (MarkedSource a)ᵒᵖ := SSet.const (nerveVertex (op j))
  let h := (nerveJoinIso Pt.{u} (MarkedSource a)ᵒᵖ).inv
  change e.inv ≫ m.map (𝟙 _ ×ₘ v) ≫ m.map (l ×ₘ 𝟙 _) ≫ h ≫ nerveMap F ≫ N = _
  have hb : m.map (𝟙 _ ×ₘ v) ≫ m.map (l ×ₘ 𝟙 _) = m.map (l ×ₘ v) := by
    rw [← m.map_comp, prod_comp, Category.id_comp, Category.comp_id]
  rw [← Category.assoc (m.map _), hb, ← Category.assoc, ← Category.assoc]
  have hm : (e.inv ≫ m.map (l ×ₘ v)) ≫ h =
      SSet.yonedaEquiv.symm (nerve.edgeMk (Join.edge pt.{u} (op j))).edge :=
    nerveJoin_mixedEdge pt.{u} (op j)
  rw [hm]
  apply SSet.yonedaEquiv.injective
  rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    nerve.edgeMk_edge, nerveMap_app_mk₁, Equiv.apply_symm_apply]
  rfl

/-- Each strict nerve vertex is sent to the literal original coherent mark. -/
theorem strictMarkedSourceSlice_vertex :
    (strictMarkedSourceSlice a).app (op ⦋0⦌) (ULift.up (nerveVertex (op j))) =
      HigherToposTheory.underVertexOfEdge (sourceRefinement j.obj.hom) := by
  let z := originalLiftedStage a
  let d : (Δ[0] : SSet.{u + 2}) ⟶ largeComparisonIndex J X := SSet.const z
  let f : (Δ[0] : SSet.{u + 2}) ⟶ MarkedSourceNerve a :=
    SSet.const (ULift.up (nerveVertex (op j)))
  apply (SSet.yonedaEquiv (X := coherentMarkedSlice a)).symm.injective
  change SSet.yonedaEquiv.symm ((strictMarkedSourceSlice a).app (op ⦋0⦌) (SSet.yonedaEquiv f)) = _
  rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, HigherToposTheory.underVertexOfEdge,
    Equiv.symm_apply_apply]
  apply (simplicialUndercategoryHomEquiv d _).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_naturality, strictMarkedSourceSlice, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  apply (cancel_epi (simplicialJoinStdIso.{u + 2} 0 0).inv).1
  rw [Iso.inv_hom_id_assoc]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 0 0).inv ≫ _ ≫
    (uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ _).inv ≫ LiftIndex.map (strictMarkJoin a)) = _
  calc
    _ = ULift.up (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 1} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          SSet.const (nerveVertex (op j))) ≫ strictMarkJoin a)) :=
      lift_pointJoin_simplex (nerveVertex (op j)) (strictMarkJoin a)
    _ = ULift.up (completedRefinementSimplex j.obj.hom) :=
      congrArg (fun f => ULift.up (SSet.yonedaEquiv f)) (strictMarkJoin_mark a j) |>.trans
        (congrArg ULift.up (Equiv.apply_symm_apply SSet.yonedaEquiv _))
    _ = _ := rfl

end
end HigherToposTheory.HoyoisEquivalenceRecognition
