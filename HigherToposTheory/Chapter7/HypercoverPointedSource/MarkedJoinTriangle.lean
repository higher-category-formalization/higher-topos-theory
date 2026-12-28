module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedVertexReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import HigherToposTheory.Chapter2.NerveSimplices
import all LeanFormalizations.Quasicategories.PrefixPointJoinHorn
import all LeanFormalizations.Quasicategories.NerveJoin
import all HigherToposTheory.Chapter6.BifibrantSliceNerve

/-! A literal strict marked arrow, together with the original marking
vertex, is the ordinary triangle in the exact join chart. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000

private theorem nerveJoin_mixedTriangle {A B : Type u} [Category.{v} A] [Category.{v} B]
    (a : A) {b c : B} (f : b ⟶ c) :
    (simplicialJoinStdIso.{max u v} 0 1).inv ≫
        simplicialJoinBifunctor.map (SSet.const (nerveVertex a) ×ₘ NerveSimplices.edge f) ≫
        (nerveJoinIso A B).inv =
      NerveSimplices.triangle (Join.edge a b) ((Join.inclRight A B).map f) := by
  let l : (Δ[0] : SSet.{max u v}) ⟶ nerve A := SSet.const (nerveVertex a)
  let r : (Δ[1] : SSet.{max u v}) ⟶ nerve B := NerveSimplices.edge f
  let j := simplicialJoinBifunctor.{max u v}
  let e := nerveJoinIso A B
  let S := simplicialJoinStdIso.{max u v} 0 1
  let m := S.inv ≫ j.map (l ×ₘ r) ≫ e.inv
  let n := NerveSimplices.triangle (Join.edge a b) ((Join.inclRight A B).map f)
  have hL : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
    rw [show (stdSimplex.δ (1 : Fin 2)) = SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) from rfl,
      show (stdSimplex.δ (2 : Fin 3)) = SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) from rfl,
      ← Functor.map_comp]
    congr 1
    decide
  have hR : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) =
      stdSimplex.δ (0 : Fin 3) := by congr 1; decide
  obtain ⟨t, ht, hu⟩ := uniqueMixedSimplices_nerveJoin A B l r
  have hM :
      SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫ m =
        l ≫ nerveMap (Join.inclLeft A B) ∧
      SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫ m =
        r ≫ nerveMap (Join.inclRight A B) := by
    constructor
    · change _ ≫ S.inv ≫ j.map (l ×ₘ r) ≫ e.inv = _
      have h := simplicialJoinStdIso_inl.{max u v} 0 1
      rw [← Iso.eq_comp_inv] at h
      rw [← Category.assoc, ← h]
      change simplicialJoinInl _ _ ≫ j.map (l ×ₘ r) ≫ e.inv = _
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      exact congrArg (l ≫ ·) (LeanFormalizations.Quasicategories.nerveJoinIso_inl A B)
    · change _ ≫ S.inv ≫ j.map (l ×ₘ r) ≫ e.inv = _
      have h := simplicialJoinStdIso_inr.{max u v} 0 1
      rw [← Iso.eq_comp_inv] at h
      rw [← Category.assoc, ← h]
      change simplicialJoinInr _ _ ≫ j.map (l ×ₘ r) ≫ e.inv = _
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
      exact congrArg (r ≫ ·) (LeanFormalizations.Quasicategories.nerveJoinIso_inr A B)
  have hN :
      SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫ n =
        l ≫ nerveMap (Join.inclLeft A B) ∧
      SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫ n =
        r ≫ nerveMap (Join.inclRight A B) := by
    constructor
    · rw [hL, Category.assoc, show n = NerveSimplices.triangle (Join.edge a b)
          ((Join.inclRight A B).map f) from rfl, NerveSimplices.triangle_face01, NerveSimplices.edge_source]
      change SSet.yonedaEquiv.symm (nerveVertex (Join.left a)) =
        SSet.const (nerveVertex a) ≫ nerveMap (Join.inclLeft A B)
      rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
      rfl
    · rw [hR]
      exact (NerveSimplices.triangle_face12 _ _).trans (NerveSimplices.edge_map (Join.inclRight A B) f).symm
  exact (hu m hM).trans (hu n hN).symm

private theorem lift_markTriangle_pointJoin {A B : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ A) (q : simplicialJoin (Δ[0] : SSet.{u}) A ⟶ B) :
    SSet.yonedaEquiv ((prefixPointJoinStdIso.{u + 1} 1).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.yonedaEquiv.symm (ULift.up.{u + 1} (SSet.yonedaEquiv f))) ≫
      (uliftStdJoinIso.{u, u + 1} ⦋0⦌ A).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map q) =
    ULift.up (SSet.yonedaEquiv ((prefixPointJoinStdIso.{u} 1).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f) ≫ q)) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let j := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u + 1}
  let S := prefixPointJoinStdIso.{u} 1
  let T := prefixPointJoinStdIso.{u + 1} 1
  let e := uliftStdIso.{u, u + 1} ⦋1⦌
  let E := uliftStdIso.{u, u + 1} ⦋2⦌
  have hf : (SSet.yonedaEquiv.symm (ULift.up.{u + 1} (SSet.yonedaEquiv f)) :
      (Δ[1] : SSet.{u + 1}) ⟶ L.obj A) = e.inv ≫ L.map f := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  let I := T.symm ≪≫ j.mapIso ((Iso.refl (Δ[0] : SSet.{u + 1})).prod e.symm) ≪≫
    (uliftStdJoinIso.{u, u + 1} ⦋0⦌ (Δ[1] : SSet.{u})).symm ≪≫ L.mapIso S ≪≫ E
  have hI : I.hom = 𝟙 _ := BifibrantSliceNerve.stdSimplex_iso_unique I.hom
  have hS : T.inv ≫ j.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ e.inv) ≫
      (uliftStdJoinIso.{u, u + 1} ⦋0⦌ (Δ[1] : SSet.{u})).inv =
      E.inv ≫ L.map S.inv := by
    apply (cancel_mono (L.map S.hom ≫ E.hom)).1
    exact hI.trans (by simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp])
  rw [hf]
  have hg : j.map (𝟙 _ ×ₘ (e.inv ≫ L.map f)) =
      j.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ e.inv) ≫
        j.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ L.map f) := by
    rw [← j.map_comp, prod_comp, Category.id_comp]
  let m := L.map ((LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}).map
    (𝟙 (Δ[0] : SSet.{u}) ×ₘ f))
  have ht : T.inv ≫ j.map (𝟙 _ ×ₘ (e.inv ≫ L.map f)) ≫
      (uliftStdJoinIso.{u, u + 1} ⦋0⦌ A).inv ≫ L.map q =
      E.inv ≫ L.map (S.inv ≫ (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}).map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ f) ≫ q) := by
    rw [hg, Category.assoc]
    have h := congrArg (T.inv ≫ j.map (𝟙 _ ×ₘ e.inv) ≫ ·) (lift_pointJoin_hom f)
    have h' := congrArg (· ≫ L.map q) h
    calc
      _ = T.inv ≫ j.map (𝟙 _ ×ₘ e.inv) ≫
          (uliftStdJoinIso.{u, u + 1} ⦋0⦌ (Δ[1] : SSet.{u})).inv ≫ m ≫ L.map q := by
        simpa only [Category.assoc] using h'
      _ = _ := by
        have h'' := congrArg (· ≫ m ≫ L.map q) hS
        simpa only [Category.assoc, Functor.map_comp] using h''
  rw [ht]
  rfl

end
end HigherToposTheory.HoyoisEquivalenceRecognition
