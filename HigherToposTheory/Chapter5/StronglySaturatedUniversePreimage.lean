module

public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
public import HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.PrintedYonedaLimits
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse

/-!
# Strongly saturated classes under a change of universe

The preimage of a strongly saturated class of edges (HTT Definition 5.5.4.5) under the degreewise
universe lift `SSet.uliftFunctor.{w, u}` is again strongly saturated. The arrow quasicategory,
its coherent pushout squares and cones in it are compared with those of the lifted simplicial
set, generalizing the comparisons for `SSet.uliftFunctor.{u + 1, u}` used in
`StronglySaturatedLocalEquivalences`.

Main (Book #1534 and #1683) has `LocalEquivalences.IsStronglySaturated.of_uliftFunctor`, the
special case of `IsStronglySaturated.ulift_preimage` in which `C` is a quasicategory. The only use
of this module, in `ColimitCompletion.LocalizationLift`, is on presheaves, which form a
quasicategory, so this module can be dropped in favour of main's lemma once main is merged into
this stack.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u w t

local notation "LJB" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor
local notation "LJ" => LeanFormalizations.Quasicategories.simplicialJoin

namespace HigherToposTheory.StronglySaturatedUniversePreimage

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev Lift := SSet.uliftFunctor.{w, u}

private abbrev interval := (Δ[1] : SSet.{u})

private theorem liftProduct_apply {X Y : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (a : (Lift.{u, w}.obj X).obj d) (b : (Lift.{u, w}.obj Y).obj d) :
    (Functor.LaxMonoidal.μ Lift.{u, w} X Y).app d ⟨a, b⟩ = ULift.up (a.down, b.down) := by
  apply ULift.ext
  apply Prod.ext
  · exact congrArg ULift.down (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Functor.Monoidal.μ_fst Lift.{u, w} X Y) d) ⟨a, b⟩)
  · exact congrArg ULift.down (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Functor.Monoidal.μ_snd Lift.{u, w} X Y) d) ⟨a, b⟩)

private def liftedIntervalProduct :
    (interval.{max u w} ⊗ interval.{max u w}) ⟶ Lift.obj (interval.{u} ⊗ interval.{u}) :=
  ((uliftStdIso.{u, w} ⦋1⦌).inv ⊗ₘ (uliftStdIso.{u, w} ⦋1⦌).inv) ≫
    Functor.LaxMonoidal.μ Lift interval.{u} interval.{u}

private theorem liftedStandardJoin_triangle :
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{max u w} 0 1).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ (uliftStdIso.{u, w} ⦋1⦌).inv) ≫
      (uliftStdJoinIso.{u, w} ⦋0⦌ interval.{u}).inv =
        uliftStdMapEquiv.{u, w} ⦋2⦌ _ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv := by
  let e : (Δ[2] : SSet.{max u w}) ≅ Lift.obj (simplicialLeftCone interval.{u}) :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).symm ≪≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{max u w})).prod
        (uliftStdIso.{u, w} ⦋1⦌).symm) ≪≫ (uliftStdJoinIso.{u, w} ⦋0⦌ interval.{u}).symm
  let e' : Lift.obj (simplicialLeftCone interval.{u}) ≅ (Δ[2] : SSet.{max u w}) :=
    Lift.mapIso (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1) ≪≫ uliftStdIso.{u, w} ⦋2⦌
  let a := (e ≪≫ e').hom
  let ff := SSet.stdSimplex.fullyFaithful.{max u w}
  let f := ff.preimage a
  have hf : SSet.stdSimplex.map f = a := ff.map_preimage _
  let : IsIso (SSet.stdSimplex.map f) := hf.symm ▸ (e ≪≫ e').isIso_hom
  let : IsIso f := isIso_of_reflects_iso f SSet.stdSimplex
  have h : e.hom ≫ e'.hom = 𝟙 _ := hf.symm.trans
    ((congrArg SSet.stdSimplex.map (SimplexCategory.eq_id_of_isIso f)).trans
      (SSet.stdSimplex.map_id ⦋2⦌))
  rw [uliftStdMapEquiv_apply]
  change e.hom = e'.inv
  exact (cancel_mono e'.hom).1 (h.trans e'.inv_hom_id.symm)

private theorem liftedConeIso_natural {K K' : SSet.{u}} (f : K ⟶ K') :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ Lift.map f) ≫
      (uliftStdJoinIso.{u, w} ⦋0⦌ K').inv =
      (uliftStdJoinIso.{u, w} ⦋0⦌ K).inv ≫
        Lift.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f)) := by
  let e := uliftStdJoinIso.{u, w} ⦋0⦌ K
  let e' := uliftStdJoinIso.{u, w} ⦋0⦌ K'
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ Lift.map f) ≫ e'.inv =
    e.inv ≫ Lift.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f))
  apply (cancel_mono e'.hom).1
  apply (cancel_epi e.hom).1
  simp [Category.assoc]
  dsimp only [e, e']
  simp only [uliftStdJoinIso, Iso.trans_hom, Functor.mapIso_hom]
  have hn := uliftJoinIso_naturality.{u, w} (𝟙 (Δ[0] : SSet.{u})) f
  rw [CategoryTheory.Functor.map_id (SSet.uliftFunctor.{w, u}) (Δ[0] : SSet.{u})] at hn
  rw [← Category.assoc (Lift.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (𝟙 (Δ[0] : SSet.{u}) ×ₘ f))), hn, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  simp

private def liftedCospanCone :
    simplicialLeftCone (Λ[2, 2] : SSet.{max u w}) ≅ Lift.obj (simplicialLeftCone (Λ[2, 2] : SSet.{u})) :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{max u w})).prod
    (uliftHornIso.{u, w} 2 2).symm) ≪≫
    (uliftStdJoinIso.{u, w} ⦋0⦌ (Λ[2, 2] : SSet.{u})).symm

private theorem liftedCospanTriangle
    (f : interval.{u} ⟶ Λ[2, 2]) (g : interval.{max u w} ⟶ Λ[2, 2])
    (h : g ≫ (uliftHornIso.{u, w} 2 2).inv =
      (uliftStdIso.{u, w} ⦋1⦌).inv ≫ Lift.map f) :
    cospanConeTriangle g ≫ liftedCospanCone.{u, w}.hom =
      uliftStdMapEquiv.{u, w} ⦋2⦌ _ (cospanConeTriangle f) := by
  have hL : cospanConeTriangle g = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{max u w} 0 1).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ g) := rfl
  rw [hL]
  simp only [liftedCospanCone, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
    Iso.symm_hom, Category.assoc]
  have h₁ : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ g) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (uliftHornIso.{u, w} 2 2).inv) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (g ≫ (uliftHornIso.{u, w} 2 2).inv)) := by
    rw [← Functor.map_comp]
    simp
  have h₂ : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ
      ((uliftStdIso.{u, w} ⦋1⦌).inv ≫ Lift.map f)) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (uliftStdIso.{u, w} ⦋1⦌).inv) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ Lift.map f) := by
    rw [← Functor.map_comp]
    simp
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (_ ×ₘ g)),
    h₁, h, h₂, Category.assoc, liftedConeIso_natural, ← Category.assoc]
  have hTri := congrArg (· ≫ Lift.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (𝟙 (Δ[0] : SSet.{u}) ×ₘ f))) liftedStandardJoin_triangle.{u}
  calc
    _ = (uliftStdIso.{u, w} ⦋2⦌).inv ≫
        Lift.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv ≫
        Lift.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f)) := by
      simpa only [uliftStdMapEquiv_apply, Category.assoc] using hTri
    _ = _ := by
      rw [← CategoryTheory.Functor.map_comp, uliftStdMapEquiv_apply]
      rfl

private theorem liftedHornLeg
    (f : interval.{u} ⟶ Λ[2, 2]) (g : interval.{max u w} ⟶ Λ[2, 2]) (i : Fin 3)
    (hf : f ≫ (horn.{u} 2 2).ι = stdSimplex.δ i)
    (hg : g ≫ (horn.{max u w} 2 2).ι = stdSimplex.δ i) :
    g ≫ (uliftHornIso.{u, w} 2 2).inv =
      (uliftStdIso.{u, w} ⦋1⦌).inv ≫ Lift.map f := by
  let e := uliftHornIso.{u, w} 2 2
  apply (cancel_mono (e.hom ≫ (horn.{max u w} 2 2).ι)).1
  change (g ≫ e.inv) ≫ (e.hom ≫ (horn.{max u w} 2 2).ι) =
    ((uliftStdIso.{u, w} ⦋1⦌).inv ≫ Lift.map f) ≫ (e.hom ≫ (horn.{max u w} 2 2).ι)
  rw [Category.assoc, Iso.inv_hom_id_assoc, hg]
  rw [show e.hom ≫ (horn.{max u w} 2 2).ι = Lift.map (horn.{u} 2 2).ι ≫
      (uliftStdIso.{u, w} ⦋2⦌).hom from uliftHornIso_ι 2 2]
  rw [Category.assoc, ← Category.assoc (Lift.map f), ← Functor.map_comp, hf, ← Category.assoc]
  have hh := uliftStdIso_inv_natural.{u, w} (SimplexCategory.δ i)
  change (stdSimplex.δ i : (Δ[1] : SSet.{max u w}) ⟶ Δ[2]) ≫
    (uliftStdIso.{u, w} ⦋2⦌).inv =
    (uliftStdIso.{u, w} ⦋1⦌).inv ≫ Lift.map (stdSimplex.δ i) at hh
  rw [← hh, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem liftedSquareTriangle (i : Fin 2) :
    prismSimplex.{max u w} (m := 1) i ≫ liftedIntervalProduct.{u, w} =
      uliftStdMapEquiv.{u, w} ⦋2⦌ _ (prismSimplex.{u} (m := 1) i) := by
  rw [uliftStdMapEquiv_apply]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  unfold liftedIntervalProduct
  change (Functor.LaxMonoidal.μ Lift interval.{u} interval.{u}).app (op ⦋2⦌)
    ⟨(uliftStdIso.{u, w} ⦋1⦌).inv.app (op ⦋2⦌)
        (SSet.yonedaEquiv (prismSimplex.{max u w} (m := 1) i)).1,
      (uliftStdIso.{u, w} ⦋1⦌).inv.app (op ⦋2⦌)
        (SSet.yonedaEquiv (prismSimplex.{max u w} (m := 1) i)).2⟩ = _
  rw [liftProduct_apply]
  fin_cases i <;> rfl

private theorem liftedCospanSquare :
    cospanConeProductIso.{max u w}.hom ≫ liftedIntervalProduct.{u, w} =
      liftedCospanCone.{u, w}.hom ≫ Lift.map cospanConeProductIso.{u}.hom := by
  apply LeanFormalizations.Quasicategories.isPushout_cospanCone.hom_ext
  · rw [← Category.assoc, cospanConeProductIso_triangleZero, liftedSquareTriangle,
      ← Category.assoc, liftedCospanTriangle _ _ (liftedHornLeg SSet.horn₂₂.ι₀₂ SSet.horn₂₂.ι₀₂ 1
        (horn.ι_ι _ _ _) (horn.ι_ι _ _ _)),
      uliftStdMapEquiv_apply]
    change (uliftStdIso.{u, w} ⦋2⦌).inv ≫ Lift.map (prismSimplex.{u} (m := 1) 0) =
      ((uliftStdIso.{u, w} ⦋2⦌).inv ≫ Lift.map (cospanConeTriangle SSet.horn₂₂.ι₀₂)) ≫
        Lift.map cospanConeProductIso.{u}.hom
    rw [Category.assoc, ← Functor.map_comp, cospanConeProductIso_triangleZero]
  · rw [← Category.assoc, cospanConeProductIso_triangleOne, liftedSquareTriangle,
      ← Category.assoc, liftedCospanTriangle _ _ (liftedHornLeg SSet.horn₂₂.ι₁₂ SSet.horn₂₂.ι₁₂ 0
        (horn.ι_ι _ _ _) (horn.ι_ι _ _ _)),
      uliftStdMapEquiv_apply]
    change (uliftStdIso.{u, w} ⦋2⦌).inv ≫ Lift.map (prismSimplex.{u} (m := 1) 1) =
      ((uliftStdIso.{u, w} ⦋2⦌).inv ≫ Lift.map (cospanConeTriangle SSet.horn₂₂.ι₁₂)) ≫
        Lift.map cospanConeProductIso.{u}.hom
    rw [Category.assoc, ← Functor.map_comp, cospanConeProductIso_triangleOne]

private theorem liftedArrow_square {C : SSet.{u}} (F : interval.{u} ⟶ (ihom interval.{u}).obj C) :
    arrowCoherentSquare (uliftStdMapEquiv.{u, w} ⦋1⦌ _ F ≫ liftedStdExp.{u, w} ⦋1⦌ C) =
      liftedCospanCone.{u, w}.hom ≫ Lift.map (arrowCoherentSquare F) := by
  have hF : uncurry (uliftStdMapEquiv.{u, w} ⦋1⦌ _ F ≫ liftedStdExp.{u, w} ⦋1⦌ C) =
      liftedIntervalProduct.{u, w} ≫ Lift.map (uncurry F) := by
    simp only [uliftStdMapEquiv_apply, liftedStdExp, ← Category.assoc]
    rw [uncurry_pre_app, Category.assoc (uliftStdIso.{u, w} ⦋1⦌).inv, uncurry_natural_left,
      uncurry_map_simplicialULiftExpComparison]
    simp only [liftedIntervalProduct, tensorHom_def, Category.assoc]
  rw [arrowCoherentSquare_eq, arrowCoherentSquare_eq, hF]
  change _ = liftedCospanCone.{u, w}.hom ≫ Lift.map
    (cospanConeProductIso.{u}.hom ≫ (β_ interval.{u} interval.{u}).hom ≫ uncurry F)
  simp only [Functor.map_comp]
  have h : (β_ interval.{max u w} interval.{max u w}).hom ≫ liftedIntervalProduct.{u, w} =
      liftedIntervalProduct.{u, w} ≫ Lift.map (β_ interval.{u} interval.{u}).hom := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rcases x with ⟨a, b⟩
    change (Functor.LaxMonoidal.μ Lift interval.{u} interval.{u}).app d
      ⟨(uliftStdIso.{u, w} ⦋1⦌).inv.app d b,
        (uliftStdIso.{u, w} ⦋1⦌).inv.app d a⟩ =
      (Lift.map (β_ interval.{u} interval.{u}).hom).app d
        ((Functor.LaxMonoidal.μ Lift interval.{u} interval.{u}).app d
          ⟨(uliftStdIso.{u, w} ⦋1⦌).inv.app d a,
            (uliftStdIso.{u, w} ⦋1⦌).inv.app d b⟩)
    rw [liftProduct_apply, liftProduct_apply]
    rfl
  calc
    _ = cospanConeProductIso.{max u w}.hom ≫ liftedIntervalProduct.{u, w} ≫
        Lift.map (β_ interval.{u} interval.{u}).hom ≫ Lift.map (uncurry F) := by
      rw [← Category.assoc (β_ interval.{max u w} interval.{max u w}).hom, h, Category.assoc]
    _ = _ := by rw [← Category.assoc, liftedCospanSquare, Category.assoc]


/-! ### The span cocone shape -/

private theorem liftedStandardJoin_triangle_right :
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{max u w} 1 0).inv ≫
      (LJB).map ((uliftStdIso.{u, w} ⦋1⦌).inv ×ₘ 𝟙 (Δ[0] : SSet.{max u w})) ≫
      (uliftJoinStdIso.{u, w} interval.{u} ⦋0⦌).inv =
        uliftStdMapEquiv.{u, w} ⦋2⦌ _
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).inv := by
  let e : (Δ[2] : SSet.{max u w}) ≅ Lift.obj (LJ interval.{u} (Δ[0] : SSet.{u})) :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).symm ≪≫
      (LJB).mapIso ((uliftStdIso.{u, w} ⦋1⦌).symm.prod (Iso.refl (Δ[0] : SSet.{max u w}))) ≪≫
        (uliftJoinStdIso.{u, w} interval.{u} ⦋0⦌).symm
  let e' : Lift.obj (LJ interval.{u} (Δ[0] : SSet.{u})) ≅ (Δ[2] : SSet.{max u w}) :=
    Lift.mapIso (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0) ≪≫
      uliftStdIso.{u, w} ⦋2⦌
  let a := (e ≪≫ e').hom
  let ff := SSet.stdSimplex.fullyFaithful.{max u w}
  let f := ff.preimage a
  have hf : SSet.stdSimplex.map f = a := ff.map_preimage _
  let : IsIso (SSet.stdSimplex.map f) := hf.symm ▸ (e ≪≫ e').isIso_hom
  let : IsIso f := isIso_of_reflects_iso f SSet.stdSimplex
  have h : e.hom ≫ e'.hom = 𝟙 _ := hf.symm.trans
    ((congrArg SSet.stdSimplex.map (SimplexCategory.eq_id_of_isIso f)).trans
      (SSet.stdSimplex.map_id ⦋2⦌))
  rw [uliftStdMapEquiv_apply]
  change e.hom = e'.inv
  exact (cancel_mono e'.hom).1 (h.trans e'.inv_hom_id.symm)

private theorem liftedRightConeIso_natural {K K' : SSet.{u}} (f : K ⟶ K') :
    (LJB).map (Lift.map f ×ₘ 𝟙 (Δ[0] : SSet.{max u w})) ≫ (uliftJoinStdIso.{u, w} K' ⦋0⦌).inv =
      (uliftJoinStdIso.{u, w} K ⦋0⦌).inv ≫ Lift.map ((LJB).map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) := by
  apply (cancel_mono (uliftJoinStdIso.{u, w} K' ⦋0⦌).hom).1
  apply (cancel_epi (uliftJoinStdIso.{u, w} K ⦋0⦌).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
  simp only [uliftJoinStdIso, Iso.trans_hom, Functor.mapIso_hom]
  have hn := uliftJoinIso_naturality.{u, w} f (𝟙 (Δ[0] : SSet.{u}))
  rw [CategoryTheory.Functor.map_id (SSet.uliftFunctor.{w, u}) (Δ[0] : SSet.{u})] at hn
  rw [← Category.assoc (Lift.map ((LJB).map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})))), hn, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  simp

/-- The lift of the right cone on `Λ²₀`, compared with the right cone on the lifted horn. -/
private def liftedSpanCocone :
    LJ (Λ[2, 0] : SSet.{max u w}) (Δ[0] : SSet.{max u w}) ≅
      Lift.obj (LJ (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})) :=
  (LJB).mapIso ((uliftHornIso.{u, w} 2 0).symm.prod (Iso.refl (Δ[0] : SSet.{max u w}))) ≪≫
    (uliftJoinStdIso.{u, w} (Λ[2, 0] : SSet.{u}) ⦋0⦌).symm

private theorem liftedSpanTriangle
    (f : interval.{u} ⟶ Λ[2, 0]) (g : interval.{max u w} ⟶ Λ[2, 0])
    (h : g ≫ (uliftHornIso.{u, w} 2 0).inv =
      (uliftStdIso.{u, w} ⦋1⦌).inv ≫ Lift.map f) :
    spanCoconeTriangle g ≫ liftedSpanCocone.{u, w}.hom =
      uliftStdMapEquiv.{u, w} ⦋2⦌ _ (spanCoconeTriangle f) := by
  have hL : spanCoconeTriangle g =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{max u w} 1 0).inv ≫
        (LJB).map (g ×ₘ 𝟙 (Δ[0] : SSet.{max u w})) := rfl
  have hR : spanCoconeTriangle f =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).inv ≫
        (LJB).map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) := rfl
  rw [hL, hR]
  simp only [liftedSpanCocone, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
    Iso.symm_hom, Category.assoc]
  have h₁ : (LJB).map (g ×ₘ 𝟙 (Δ[0] : SSet.{max u w})) ≫
      (LJB).map ((uliftHornIso.{u, w} 2 0).inv ×ₘ 𝟙 _) =
      (LJB).map ((g ≫ (uliftHornIso.{u, w} 2 0).inv) ×ₘ 𝟙 _) := by
    rw [← Functor.map_comp]
    simp
  have h₂ : (LJB).map (((uliftStdIso.{u, w} ⦋1⦌).inv ≫ Lift.map f) ×ₘ
      𝟙 (Δ[0] : SSet.{max u w})) =
      (LJB).map ((uliftStdIso.{u, w} ⦋1⦌).inv ×ₘ 𝟙 _) ≫ (LJB).map (Lift.map f ×ₘ 𝟙 _) := by
    rw [← Functor.map_comp]
    simp
  have key := liftedStandardJoin_triangle_right.{u, w}
  rw [uliftStdMapEquiv_apply] at key
  rw [← Category.assoc ((LJB).map (g ×ₘ _)), h₁, h, h₂, Category.assoc,
    liftedRightConeIso_natural, uliftStdMapEquiv_apply, Functor.map_comp]
  rw [← Category.assoc (uliftStdIso.{u, w} ⦋2⦌).inv, ← key]
  simp only [Category.assoc]

private theorem liftedHornLeg₀
    (f : interval.{u} ⟶ Λ[2, 0]) (g : interval.{max u w} ⟶ Λ[2, 0]) (i : Fin 3)
    (hf : f ≫ (horn.{u} 2 0).ι = stdSimplex.δ i)
    (hg : g ≫ (horn.{max u w} 2 0).ι = stdSimplex.δ i) :
    g ≫ (uliftHornIso.{u, w} 2 0).inv =
      (uliftStdIso.{u, w} ⦋1⦌).inv ≫ Lift.map f := by
  let e := uliftHornIso.{u, w} 2 0
  apply (cancel_mono (e.hom ≫ (horn.{max u w} 2 0).ι)).1
  change (g ≫ e.inv) ≫ (e.hom ≫ (horn.{max u w} 2 0).ι) =
    ((uliftStdIso.{u, w} ⦋1⦌).inv ≫ Lift.map f) ≫ (e.hom ≫ (horn.{max u w} 2 0).ι)
  rw [Category.assoc, Iso.inv_hom_id_assoc, hg]
  rw [show e.hom ≫ (horn.{max u w} 2 0).ι = Lift.map (horn.{u} 2 0).ι ≫
      (uliftStdIso.{u, w} ⦋2⦌).hom from uliftHornIso_ι 2 0]
  rw [Category.assoc, ← Category.assoc (Lift.map f), ← Functor.map_comp, hf, ← Category.assoc]
  have hh := uliftStdIso_inv_natural.{u, w} (SimplexCategory.δ i)
  change (stdSimplex.δ i : (Δ[1] : SSet.{max u w}) ⟶ Δ[2]) ≫
    (uliftStdIso.{u, w} ⦋2⦌).inv =
    (uliftStdIso.{u, w} ⦋1⦌).inv ≫ Lift.map (stdSimplex.δ i) at hh
  rw [← hh, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem liftedSquareShapes :
    fiberCofiberSquareShapeIso.{max u w}.hom ≫ liftedSpanCocone.{u, w}.hom =
      liftedCospanCone.{u, w}.hom ≫ Lift.map fiberCofiberSquareShapeIso.{u}.hom := by
  apply LeanFormalizations.Quasicategories.isPushout_cospanCone.hom_ext
  · rw [← Category.assoc, fiberCofiberSquareShapeIso_first_triangle,
      liftedSpanTriangle _ _ (liftedHornLeg₀ SSet.horn₂₀.ι₀₁ SSet.horn₂₀.ι₀₁ 2
        (horn.ι_ι _ _ _) (horn.ι_ι _ _ _)),
      ← Category.assoc, liftedCospanTriangle _ _ (liftedHornLeg SSet.horn₂₂.ι₀₂ SSet.horn₂₂.ι₀₂ 1
        (horn.ι_ι _ _ _) (horn.ι_ι _ _ _)),
      uliftStdMapEquiv_apply, uliftStdMapEquiv_apply, Category.assoc, ← Functor.map_comp,
      fiberCofiberSquareShapeIso_first_triangle]
  · rw [← Category.assoc, fiberCofiberSquareShapeIso_second_triangle,
      liftedSpanTriangle _ _ (liftedHornLeg₀ SSet.horn₂₀.ι₀₂ SSet.horn₂₀.ι₀₂ 1
        (horn.ι_ι _ _ _) (horn.ι_ι _ _ _)),
      ← Category.assoc, liftedCospanTriangle _ _ (liftedHornLeg SSet.horn₂₂.ι₁₂ SSet.horn₂₂.ι₁₂ 0
        (horn.ι_ι _ _ _) (horn.ι_ι _ _ _)),
      uliftStdMapEquiv_apply, uliftStdMapEquiv_apply, Category.assoc, ← Functor.map_comp,
      fiberCofiberSquareShapeIso_second_triangle]

private theorem liftedArrow_pushoutSquare {C : SSet.{u}}
    (F : interval.{u} ⟶ (ihom interval.{u}).obj C) :
    arrowCoherentPushoutSquare (uliftStdMapEquiv.{u, w} ⦋1⦌ _ F ≫ liftedStdExp.{u, w} ⦋1⦌ C) =
      liftedSpanCocone.{u, w}.hom ≫ Lift.map (arrowCoherentPushoutSquare F) := by
  have h := liftedSquareShapes.{u, w}
  have h' : fiberCofiberSquareShapeIso.{max u w}.inv ≫ liftedCospanCone.{u, w}.hom =
      liftedSpanCocone.{u, w}.hom ≫ Lift.map fiberCofiberSquareShapeIso.{u}.inv := by
    calc _ = fiberCofiberSquareShapeIso.{max u w}.inv ≫ (liftedCospanCone.{u, w}.hom ≫
          Lift.map fiberCofiberSquareShapeIso.{u}.hom) ≫ Lift.map fiberCofiberSquareShapeIso.{u}.inv := by
          rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id]
          erw [CategoryTheory.Functor.map_id]
          rw [Category.comp_id]
      _ = _ := by rw [← h, Category.assoc, Iso.inv_hom_id_assoc]
  simp only [arrowCoherentPushoutSquare]
  rw [liftedArrow_square, ← Category.assoc, h', Category.assoc, ← Functor.map_comp]

private theorem liftedSpanCocone_hom_comp {X : SSet.{u}}
    (c : LJ (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ X) :
    liftedSpanCocone.{u, w}.hom ≫ Lift.map c =
      HigherToposTheory.simplicialJoinBifunctor.map
        ((uliftHornIso.{u, w} 2 0).symm.hom ×ₘ 𝟙 (Δ[0] : SSet.{max u w})) ≫
        IndAmbient.liftCone.{u, w} c := by
  simp only [liftedSpanCocone, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom,
    Iso.refl_hom, Iso.symm_hom, Category.assoc, IndAmbient.liftCone]
  rfl

private theorem isColimitDiagram_liftedSpanCocone {X : SSet.{u}}
    (c : LJ (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ X) (hc : IsColimitDiagram c) :
    IsColimitDiagram (liftedSpanCocone.{u, w}.hom ≫ Lift.map c) := by
  have h₁ : IsColimitDiagram (IndAmbient.liftCone.{u, w} c) :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u, w} c).2 hc
  have h₂ := (isColimitDiagram_iff_of_iso (uliftHornIso.{u, w} 2 0).symm
    (IndAmbient.liftCone.{u, w} c)).1 h₁
  rw [liftedSpanCocone_hom_comp]
  exact h₂

/-! ### Vertices -/

private theorem edgeOfArrowVertex_liftedStdExp {C : SSet.{u}}
    (y : ((ihom interval.{u}).obj C) _⦋0⦌) :
    edgeOfArrowVertex ((liftedStdExp.{u, w} ⦋1⦌ C).app (op ⦋0⦌) (ULift.up y)) =
      uliftStdMapEquiv.{u, w} ⦋1⦌ C (edgeOfArrowVertex y) := by
  conv_lhs => rw [← arrowVertex_edgeOfArrowVertex y]
  rw [liftedStdExp_arrowVertex, edgeOfArrowVertex_arrowVertex]

private theorem liftedRightCone_apex (K : SSet.{u}) :
    (uliftJoinStdIso.{u, w} K ⦋0⦌).inv.app (op ⦋0⦌) (simplicialRightConeVertex (Lift.obj K)) =
      ULift.up (simplicialRightConeVertex K) := by
  have h : simplicialRightConePoint.app (Lift.obj K) ≫ (uliftJoinStdIso.{u, w} K ⦋0⦌).inv =
      (uliftStdIso.{u, w} ⦋0⦌).inv ≫ Lift.map (simplicialRightConePoint.app K) := by
    apply (Iso.comp_inv_eq _).2
    rw [Category.assoc]
    change LeanFormalizations.Quasicategories.simplicialJoinInr (Lift.obj K) Δ[0] =
      (uliftStdIso.{u, w} ⦋0⦌).inv ≫
        Lift.map (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0]) ≫
        (uliftJoinIso.{u, w} K Δ[0]).hom ≫
          (LJB).map (𝟙 _ ×ₘ (uliftStdIso.{u, w} ⦋0⦌).hom)
    rw [← Category.assoc (Lift.map _), uliftJoinIso_inr,
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Iso.inv_hom_id_assoc]
  have ha := congrArg (SSet.yonedaEquiv :
    ((Δ[0] : SSet.{max u w}) ⟶ Lift.obj (simplicialRightCone K)) →
      (Lift.obj (simplicialRightCone K)) _⦋0⦌) h
  rw [SSet.yonedaEquiv_comp] at ha
  have hc : simplicialRightConePoint.app K = SSet.const (simplicialRightConeVertex K) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  rw [hc, lift_const_zero, SSet.yonedaEquiv_const] at ha
  exact ha

private theorem liftedDiagram {K : SSet.{u}} :
    simplicialRightConeDiagram.app (Lift.obj K) ≫ (uliftJoinStdIso.{u, w} K ⦋0⦌).inv =
      Lift.map (simplicialRightConeDiagram.app K) := by
  apply (Iso.comp_inv_eq _).2
  exact (uliftJoinStdIso_inl.{u, w} K ⦋0⦌).symm

end

end HigherToposTheory.StronglySaturatedUniversePreimage

namespace HigherToposTheory.LocalEquivalences

open StronglySaturatedUniversePreimage

/-- The preimage of a strongly saturated class (HTT Definition 5.5.4.5) under the universe lift
`f ↦ ulift f` of edges is strongly saturated. No quasicategory hypothesis on `C` is needed; main's
`IsStronglySaturated.of_uliftFunctor` (Book #1534 and #1683) is the special case of a
quasicategory `C`. -/
theorem IsStronglySaturated.ulift_preimage {C : SSet.{u}}
    {W : Set ((Δ[1] : SSet.{max u w}) ⟶ (SSet.uliftFunctor.{w, u}).obj C)}
    (hW : IsStronglySaturated.{max u w, t} W) :
    IsStronglySaturated.{u, t} {f | uliftStdMapEquiv.{u, w} ⦋1⦌ C f ∈ W} := by
  let A := liftedStdExp.{u, w} ⦋1⦌ C
  let : IsIso A := isIso_liftedStdExp.{u, w} ⦋1⦌ C
  refine ⟨fun {s} hs h0 ↦ ?_, fun {K q} hK hq hdiag ↦ ?_, fun s ↦ ?_⟩
  · let s' := uliftStdMapEquiv.{u, w} ⦋1⦌ _ s ≫ A
    have hs' : IsColimitDiagram (arrowCoherentPushoutSquare s') := by
      rw [liftedArrow_pushoutSquare]
      exact isColimitDiagram_liftedSpanCocone _ hs
    have hv (i : Fin 2) : edgeOfArrowVertex (s'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
        uliftStdMapEquiv.{u, w} ⦋1⦌ C
          (edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) := by
      rw [← edgeOfArrowVertex_liftedStdExp]
      rfl
    have h0' : edgeOfArrowVertex (s'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∈ W := by
      rw [hv 0]
      exact h0
    have := hW.pushout hs' h0'
    rw [hv 1] at this
    exact this
  · let q' := IndAmbient.liftCone.{u, w} q ≫ A
    let : FunctorToTypes.Small.{t} (Lift.{u, w}.obj K) := fun d ↦ by
      have := hK d
      exact small_of_injective (f := ULift.down) ULift.down_injective
    have hq' : IsColimitDiagram q' :=
      (isColimitDiagram_iff_of_iso_right (asIso A) _).2
        ((IndAmbient.isColimitDiagram_liftCone_iff.{u, w} q).2 hq)
    have hd (x : (Lift.{u, w}.obj K) _⦋0⦌) :
        edgeOfArrowVertex ((simplicialRightConeDiagram.app (Lift.obj K) ≫ q').app (op ⦋0⦌) x) =
          uliftStdMapEquiv.{u, w} ⦋1⦌ C (edgeOfArrowVertex
            ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x.down)) := by
      rw [← edgeOfArrowVertex_liftedStdExp]
      have hcomp : simplicialRightConeDiagram.app (Lift.obj K) ≫ q' =
          Lift.map (simplicialRightConeDiagram.app K ≫ q) ≫ A := by
        dsimp only [q', IndAmbient.liftCone]
        refine (congrArg (fun f ↦ f ≫ IndAmbient.lift.{u, w}.map q ≫ A)
          liftedDiagram.{u, w}).trans ?_
        simp only [Functor.map_comp, Category.assoc]
        rfl
      rw [hcomp]
      rfl
    have hc := hW.colimit inferInstance hq' fun x ↦ by
      rw [hd x]
      exact hdiag x.down
    have happ : edgeOfArrowVertex (q'.app (op ⦋0⦌) (simplicialRightConeVertex (Lift.obj K))) =
        uliftStdMapEquiv.{u, w} ⦋1⦌ C
          (edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
      rw [← edgeOfArrowVertex_liftedStdExp]
      dsimp only [q', IndAmbient.liftCone]
      change edgeOfArrowVertex (A.app _ ((Lift.map q).app _
        ((uliftJoinStdIso.{u, w} K ⦋0⦌).inv.app (op ⦋0⦌)
          (simplicialRightConeVertex (Lift.obj K))))) = _
      rw [liftedRightCone_apex]
      rfl
    rw [happ] at hc
    exact hc
  · let s' := uliftStdMapEquiv.{u, w} ⦋2⦌ C s
    have hδ (i : Fin 3) : stdSimplex.δ i ≫ s' =
        uliftStdMapEquiv.{u, w} ⦋1⦌ C (stdSimplex.δ i ≫ s) := by
      simp only [s', uliftStdMapEquiv_apply, Functor.map_comp, ← Category.assoc]
      rfl
    obtain ⟨h₁, h₂, h₃⟩ := hW.twoOfThree s'
    simp only [hδ] at h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩

end HigherToposTheory.LocalEquivalences
