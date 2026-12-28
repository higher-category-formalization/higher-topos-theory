module

public import HigherToposTheory.Chapter7.HypercoverFixedColimitMate
import all HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import all HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import all HigherToposTheory.Chapter7.HypercoverSplitDisplayedComparison
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter6.AdjunctionUniverseLift
import all HigherToposTheory.Chapter7.HypercoverFixedColimitMate
import all LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Universe lift of the fixed split hypercover cocone

The lifted colimit carries the original displayed cocone and its factorization
through the original strict coefficient cylinder.
-/

section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisFullDHI

open IndAmbient AdjunctionUniverseLift

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

noncomputable section

private abbrev Up := SSet.uliftFunctor.{v, u}

private theorem liftInterval_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    (Up.{u,v}.map f ⊗ₘ 𝟙 (Δ[1] : SSet.{max u v})) ≫ (AdjunctionUniverseLift.uliftIntervalProdIso.{u,v} B).hom =
      (AdjunctionUniverseLift.uliftIntervalProdIso.{u,v} A).hom ≫ Up.{u,v}.map (f ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, t⟩
  let w := (uliftStdIso.{u,v} ⦋1⦌).inv.app n t
  change (Functor.LaxMonoidal.μ Up.{u,v} B (Δ[1] : SSet.{u})).app n ((Up.{u,v}.map f).app n x, w) =
    (Up.{u,v}.map (f ⊗ₘ 𝟙 _)).app n ((Functor.LaxMonoidal.μ Up.{u,v} A _).app n (x, w))
  rw [uliftTensor_app, uliftTensor_app]
  rfl

private theorem joinLift_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    Up.{u,v}.map (simplicialRightConeFunctor.map f) ≫ (uliftJoinStdIso.{u,v} B ⦋0⦌).hom =
      (uliftJoinStdIso.{u,v} A ⦋0⦌).hom ≫ simplicialRightConeFunctor.map (Up.{u,v}.map f) := by
  simp only [uliftJoinStdIso, Iso.trans_hom, Functor.mapIso_hom]
  change Up.{u,v}.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ _ = _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (Up.{u,v}.map f ×ₘ 𝟙 (Δ[0] : SSet.{max u v}))
  rw [← Category.assoc, uliftJoinIso_naturality, Category.assoc, Category.assoc,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  rfl

private abbrev raisedConeEdgeShape (A : SSet.{u}) :
    Up.{u,v}.obj A ⊗ (Δ[1] : SSet.{max u v}) ⟶ simplicialRightCone (Up.{u,v}.obj A) :=
  (AdjunctionUniverseLift.uliftIntervalProdIso.{u,v} A).hom ≫ Up.{u,v}.map (coneEdgeShape A) ≫
    (uliftJoinStdIso.{u,v} A ⦋0⦌).hom

private theorem raisedConeEdgeShape_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    (Up.{u,v}.map f ⊗ₘ 𝟙 (Δ[1] : SSet.{max u v})) ≫ raisedConeEdgeShape B =
      raisedConeEdgeShape A ≫ simplicialRightConeFunctor.map (Up.{u,v}.map f) := by
  dsimp only [raisedConeEdgeShape]
  rw [← Category.assoc, liftInterval_naturality, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
    MonoidalCategory.tensorHom_id, HypercoverDisplayedColimit.coneEdgeShape_naturality, CategoryTheory.Functor.map_comp_assoc, joinLift_naturality]
  simp only [Category.assoc]

private theorem raisedConeEdgeShape_zero (A : SSet.{u}) :
    SSet.ι₀ ≫ raisedConeEdgeShape.{u,v} A = SSet.ι₀ ≫ coneEdgeShape (Up.{u,v}.obj A) := by
  dsimp only [raisedConeEdgeShape]
  rw [← Category.assoc]
  erw [AdjunctionUniverseLift.uliftIntervalProdIso_ι₀.{u,v}]
  rw [← CategoryTheory.Functor.map_comp_assoc]
  change Up.{u,v}.map (pointInProduct A 0 ≫ coneEdgeShape A) ≫ _ =
    pointInProduct (Up.{u,v}.obj A) 0 ≫ coneEdgeShape (Up.{u,v}.obj A)
  rw [pointInProduct_zero_coneEdgeShape, pointInProduct_zero_coneEdgeShape]
  exact uliftJoinStdIso_inl.{u,v} A ⦋0⦌

private theorem raisedConeEdgeShape_one (A : SSet.{u}) :
    SSet.ι₁ ≫ raisedConeEdgeShape.{u,v} A = SSet.ι₁ ≫ coneEdgeShape (Up.{u,v}.obj A) := by
  dsimp only [raisedConeEdgeShape]
  rw [← Category.assoc]
  erw [AdjunctionUniverseLift.uliftIntervalProdIso_ι₁.{u,v}]
  rw [← CategoryTheory.Functor.map_comp_assoc]
  change Up.{u,v}.map (pointInProduct A 1 ≫ coneEdgeShape A) ≫ _ =
    pointInProduct (Up.{u,v}.obj A) 1 ≫ coneEdgeShape (Up.{u,v}.obj A)
  rw [pointInProduct_one_coneEdgeShape, pointInProduct_one_coneEdgeShape, CategoryTheory.Functor.map_comp_assoc]
  rw [liftJoinStdIso_inr, ← Category.assoc]
  congr 1

private theorem raisedConeEdgeShape_standard (n : ℕ) :
    raisedConeEdgeShape.{u,v} (Δ[n] : SSet.{u}) =
      coneEdgeShape (Up.{u,v}.obj (Δ[n] : SSet.{u})) := by
  let A := (Δ[n] : SSet.{u})
  let e : simplicialRightCone (Up.{u,v}.obj A) ≅ (Δ[n + 1] : SSet.{max u v}) :=
    simplicialRightConeFunctor.mapIso (uliftStdIso.{u,v} ⦋n⦌) ≪≫ simplicialJoinStdIso n 0
  apply (cancel_mono e.hom).1
  apply stdSimplex_hom_ext_on_vertices
  rintro ⟨x, t⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  have hEnd (i : Fin 2) :
      (pointInProduct (Up.{u,v}.obj A) i) ≫ raisedConeEdgeShape A ≫ e.hom =
      (pointInProduct (Up.{u,v}.obj A) i) ≫ coneEdgeShape (Up.{u,v}.obj A) ≫ e.hom := by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · change SSet.ι₀ ≫ raisedConeEdgeShape A ≫ e.hom = SSet.ι₀ ≫ coneEdgeShape (Up.{u,v}.obj A) ≫ e.hom
      rw [← Category.assoc, raisedConeEdgeShape_zero, Category.assoc]
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change SSet.ι₁ ≫ raisedConeEdgeShape A ≫ e.hom = SSet.ι₁ ≫ coneEdgeShape (Up.{u,v}.obj A) ≫ e.hom
      rw [← Category.assoc, raisedConeEdgeShape_one, Category.assoc]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hEnd i) (op ⦋0⦌)) x
  exact h

/-- Lifting the indexing shape and the interval preserves the original cone cylinder. -/
theorem raisedConeEdgeShape_eq (A : SSet.{u}) :
    raisedConeEdgeShape.{u,v} A = coneEdgeShape (Up.{u,v}.obj A) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨x⟩, t⟩
  let f : (Δ[n] : SSet.{u}) ⟶ A := yonedaEquiv.symm x
  have h :=
    (raisedConeEdgeShape_naturality.{u,v} f).trans
      ((congrArg (· ≫ simplicialRightConeFunctor.map (Up.{u,v}.map f))
        (raisedConeEdgeShape_standard.{u,v} n)).trans
        (HypercoverDisplayedColimit.coneEdgeShape_naturality (Up.{u,v}.map f)).symm)
  let top : (Up.{u,v}.obj (Δ[n] : SSet.{u})) _⦋n⦌ :=
    ULift.up (yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
  let z : (Up.{u,v}.obj (Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{max u v})) _⦋n⦌ := (top, t)
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n⦌)) z
  change (raisedConeEdgeShape.{u,v} A).app (op ⦋n⦌) (ULift.up (f.app _ top.down), t) =
    (coneEdgeShape (Up.{u,v}.obj A)).app (op ⦋n⦌) (ULift.up (f.app _ top.down), t) at h'
  rw [show f.app (op ⦋n⦌) top.down = x from yonedaEquiv_symm_app_id _] at h'
  exact h'

end
end HigherToposTheory.HoyoisFullDHI

end

section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (snd)
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisFullDHI

open IndAmbient AdjunctionUniverseLift FilteredDiagonalBaseChange HoyoisLocalizedComparison HypercoverDisplayedColimit

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev U := SSet.uliftFunctor.{v, u}

private abbrev liftDiagrams (I B : SSet.{u}) {C : SSet.{max u v}} (V : U.{u,v}.obj B ⟶ C) :
    U.{u,v}.obj ((ihom I).obj B) ⟶ (ihom (U.{u,v}.obj I)).obj C :=
  simplicialULiftExpComparison.{u,v} I B ≫ (ihom (U.{u,v}.obj I)).map V

private theorem uncurry_liftDiagrams {I A B : SSet.{u}} {C : SSet.{max u v}}
    (V : U.{u,v}.obj B ⟶ C) (a : A ⟶ (ihom I).obj B) :
    uncurry (U.{u,v}.map a ≫ liftDiagrams I B V) =
      Functor.LaxMonoidal.μ U.{u,v} I A ≫ U.{u,v}.map (uncurry a) ≫ V := by
  rw [liftDiagrams, ← Category.assoc, uncurry_natural_right, uncurry_natural_left,
    simplicialULiftExpComparison, uncurry_curry, Functor.LaxMonoidal.μ_natural_right_assoc,
    ← CategoryTheory.Functor.map_comp, ← uncurry_eq, Category.assoc]

private theorem liftDiagrams_diagonal (I B : SSet.{u}) {C : SSet.{max u v}}
    (V : U.{u,v}.obj B ⟶ C) :
    U.{u,v}.map (diagonalFunctor I B) ≫ liftDiagrams I B V =
      V ≫ diagonalFunctor (U.{u,v}.obj I) C := by
  apply uncurry_injective
  unfold diagonalFunctor
  rw [uncurry_liftDiagrams, uncurry_natural_left, uncurry_curry, uncurry_curry,
    Functor.Monoidal.μ_snd_assoc, CartesianMonoidalCategory.whiskerLeft_snd]

private theorem liftDiagrams_curry {I B : SSet.{u}} {C : SSet.{max u v}}
    (V : U.{u,v}.obj B ⟶ C) (a : I ⊗ (Δ[1] : SSet.{u}) ⟶ B) :
    (uliftStdIso.{u,v} ⦋1⦌).inv ≫ U.{u,v}.map (curry a) ≫ liftDiagrams I B V =
      curry ((AdjunctionUniverseLift.uliftIntervalProdIso.{u,v} I).hom ≫ U.{u,v}.map a ≫ V) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_liftDiagrams, uncurry_curry, uncurry_curry,
    AdjunctionUniverseLift.uliftIntervalProdIso, Iso.trans_hom, asIso_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom]
  rfl

/-- The displayed transformation of the lifted cone is the lift of the original transformation. -/
theorem liftDiagrams_cone {I B : SSet.{u}} {C : SSet.{max u v}}
    (V : U.{u,v}.obj B ⟶ C) (r : simplicialRightCone I ⟶ B) :
    (uliftStdIso.{u,v} ⦋1⦌).inv ≫ U.{u,v}.map (colimitConeNaturalTransformation r) ≫ liftDiagrams I B V =
      colimitConeNaturalTransformation (liftCone.{u,v} r ≫ V) := by
  change (uliftStdIso.{u,v} ⦋1⦌).inv ≫ U.{u,v}.map (curry (coneEdgeShape I ≫ r)) ≫
    liftDiagrams I B V = curry (coneEdgeShape (U.{u,v}.obj I) ≫ liftCone.{u,v} r ≫ V)
  rw [liftDiagrams_curry V (coneEdgeShape I ≫ r), CategoryTheory.Functor.map_comp]
  congr 1
  have h := raisedConeEdgeShape_eq.{u,v} I
  change (AdjunctionUniverseLift.uliftIntervalProdIso.{u,v} I).hom ≫ U.{u,v}.map (coneEdgeShape I) ≫
    (uliftJoinStdIso.{u,v} I ⦋0⦌).hom = coneEdgeShape (U.{u,v}.obj I) at h
  rw [← h]
  simp only [liftCone, Category.assoc, Iso.hom_inv_id_assoc]

end
end HigherToposTheory.HoyoisFullDHI

end

section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisFullDHI

open IndAmbient AdjunctionUniverseLift FilteredDiagonalBaseChange HoyoisLocalizedComparison HypercoverDisplayedColimit

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem liftedConeApex {I B : SSet.{u}} {C : SSet.{max u v}}
    (V : Up.{u,v}.obj B ⟶ C) (r : simplicialRightCone I ⟶ B) :
    colimitConeApex (liftCone.{u,v} r ≫ V) = V.app (op ⦋0⦌) (ULift.up (colimitConeApex r)) := by
  have h := liftCone_point.{u,v} r
  rw [show simplicialJoinInr I Δ[0] ≫ r = SSet.const (colimitConeApex r) from
    (colimitConeApex_const r).symm, lift_const] at h
  apply SSet.yonedaEquiv.symm.injective
  rw [SSet.yonedaEquiv_symm_zero, colimitConeApex_const, ← Category.assoc]
  change (simplicialJoinInr (Up.{u,v}.obj I) Δ[0] ≫ liftCone r) ≫ V = _
  rw [h, SSet.const_comp, ← SSet.yonedaEquiv_symm_zero]

private theorem yoneda_edgeULiftUp {B : SSet.{u}} {x y : B _⦋0⦌} (e : Edge x y) :
    SSet.yonedaEquiv.symm (edgeULiftUp.{v} e).edge =
      (uliftStdIso.{u,v} ⦋1⦌).inv ≫ Up.{u,v}.map (SSet.yonedaEquiv.symm e.edge) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv.apply_symm_apply]
  change ULift.up e.edge = ULift.up ((SSet.yonedaEquiv.symm e.edge).app (op ⦋1⦌)
    (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))
  rw [SSet.yonedaEquiv_symm_app_id]

private theorem yoneda_homotopy_edge {I B : SSet.{u}} {F G : I ⟶ B}
    (H : SSet.Homotopy F G) :
    SSet.yonedaEquiv.symm ((functorSimplicialSetEdgeEquiv F G).symm H).edge = curry H.h := by
  rw [functorSimplicialSetEdgeEquiv_symm_apply_edge]
  rfl

/-- The same actual cone factorization survives the universe lift and postcomposition. -/
theorem liftedDisplayedCoconeFactor {I B : SSet.{u}} {C : SSet.{max u v}} [B.Quasicategory]
    [C.Quasicategory] (V : Up.{u,v}.obj B ⟶ C)
    {r : simplicialRightCone I ⟶ B} {F : I ⟶ B} (hr : colimitConeDiagram r = F)
    {x : B _⦋0⦌} (H : SSet.Homotopy F (SSet.const x)) (e : Edge (colimitConeApex r) x)
    (he : homMk (displayedCocone r hr) ≫ homMk (e.map (diagonalFunctor I B)) =
      homMk ((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm H) ≫
        eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I B x).symm))
    (h : colimitConeDiagram (liftCone.{u,v} r ≫ V) = Up.{u,v}.map F ≫ V)
    (H' : SSet.Homotopy (Up.{u,v}.map F ≫ V) (SSet.const (V.app (op ⦋0⦌) (ULift.up x))))
    (hH : H'.h = (AdjunctionUniverseLift.uliftIntervalProdIso.{u,v} I).hom ≫ Up.{u,v}.map H.h ≫ V) :
    let I' := Up.{u,v}.obj I
    let x' := V.app (op ⦋0⦌) (ULift.up x)
    let e' := ((edgeULiftUp.{v} e).map V).ofEq (liftedConeApex V r).symm rfl
    homMk (displayedCocone (liftCone.{u,v} r ≫ V) h) ≫ homMk (e'.map (diagonalFunctor I' C)) =
      homMk ((functorSimplicialSetEdgeEquiv _ _).symm H') ≫
        eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I' C x').symm) := by
  dsimp only
  let I' := Up.{u,v}.obj I
  let x' := V.app (op ⦋0⦌) (ULift.up x)
  let c := displayedCocone r hr
  let d := (functorSimplicialSetEdgeEquiv F (SSet.const x)).symm H
  let d₀ := d.ofEq rfl (coconeDiagonal_eq_constVertex I B x).symm
  have hd₀ : homMk d₀ = homMk d ≫
      eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I B x).symm) := by
    simpa only [eqToHom_refl, Category.id_comp] using
      HypercoverDisplayedColimit.homMk_transport d₀ d rfl
  let : (functorSimplicialSet I B).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq (he.trans hd₀.symm)
  let t' := (compStructULiftUp.{v} t).map (liftDiagrams I B V)
  let c' := displayedCocone (liftCone.{u,v} r ≫ V) h
  let e' := ((edgeULiftUp.{v} e).map V).ofEq (liftedConeApex V r).symm rfl
  let d' := (functorSimplicialSetEdgeEquiv _ _).symm H'
  let d₀' := d'.ofEq rfl (coconeDiagonal_eq_constVertex I' C x').symm
  have hc : ((edgeULiftUp.{v} c).map (liftDiagrams I B V)).edge = c'.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, yoneda_edgeULiftUp, Category.assoc,
      show SSet.yonedaEquiv.symm c.edge = colimitConeNaturalTransformation r from
        (congrArg SSet.yonedaEquiv.symm (displayedCocone_edge r hr)).trans
          (SSet.yonedaEquiv.symm_apply_apply _)]
    rw [liftDiagrams_cone]
    exact ((congrArg SSet.yonedaEquiv.symm (displayedCocone_edge (liftCone.{u,v} r ≫ V) h)).trans
      (SSet.yonedaEquiv.symm_apply_apply _)).symm
  have he' : ((edgeULiftUp.{v} (e.map (diagonalFunctor I B))).map (liftDiagrams I B V)).edge =
      (e'.map (diagonalFunctor I' C)).edge := by
    change ((Up.{u,v}.map (diagonalFunctor I B) ≫ liftDiagrams I B V).app (op ⦋1⦌)
      (ULift.up e.edge)) = ((V ≫ diagonalFunctor I' C).app (op ⦋1⦌) (ULift.up e.edge))
    rw [liftDiagrams_diagonal]
  have hd' : ((edgeULiftUp.{v} d₀).map (liftDiagrams I B V)).edge = d₀'.edge := by
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm ((edgeULiftUp.{v} d).map (liftDiagrams I B V)).edge =
      SSet.yonedaEquiv.symm d'.edge
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, yoneda_edgeULiftUp, Category.assoc,
      show SSet.yonedaEquiv.symm d.edge = curry H.h from yoneda_homotopy_edge H,
      liftDiagrams_curry, show SSet.yonedaEquiv.symm d'.edge = curry H'.h from yoneda_homotopy_edge H', hH]
  have t₀' : Edge.CompStruct c' (e'.map (diagonalFunctor I' C)) d₀' :=
    Edge.CompStruct.mk t'.simplex (t'.d₂.trans hc) (t'.d₀.trans he') (t'.d₁.trans hd')
  have hd₀' : homMk d₀' = homMk d' ≫
      eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I' C x').symm) := by
    simpa only [eqToHom_refl, Category.id_comp] using
      HypercoverDisplayedColimit.homMk_transport d₀' d' rfl
  exact (HomotopyCategory.homMk_comp_homMk t₀').trans hd₀'

end
end HigherToposTheory.HoyoisFullDHI

end

section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisFullDHI

open HoyoisLocalizedComparison IndAmbient FilteredDiagonalBaseChange
open DerivedHypercoverColimit HypercoverDisplayedColimit

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

private abbrev SplitUp := SSet.uliftFunctor.{u + 2, u + 1}

private abbrev liftedSplitCone
    (r : simplicialRightCone (comparisonIndex J X) ⟶ spaces.{u}) :
    simplicialRightCone (largeComparisonIndex J X) ⟶ spaces.{u + 1} :=
  liftCone.{u + 1, u + 2} r ≫ spacesValueUniverseLift.{u}

/-- The universe lift preserves the original split colimit through its
small cofinal restriction. -/
theorem isColimitDiagram_liftedSplitCone
    (r : simplicialRightCone (comparisonIndex J X) ⟶ spaces.{u})
    (hr : IsColimitDiagram r) : IsColimitDiagram (liftedSplitCone r) := by
  let i : BoundedCoefficientIndex J X ⟶ comparisonIndex J X := boundedSplitProjection J X
  have hi : IsCofinal i := boundedSplitProjection_cofinal J X
  have hu : IsCofinal (SplitUp.map i) := (isCofinal_cofinalLift_iff i).2 hi
  apply (isColimitDiagram_restrict_iff hu (liftedSplitCone r)).2
  change IsColimitDiagram
    ((simplicialJoinBifunctor.map (SplitUp.map i ×ₘ 𝟙 Δ[0]) ≫ liftCone r) ≫ spacesValueUniverseLift)
  rw [liftCone_naturality]
  have : FunctorToTypes.Small.{u} (SplitUp.obj (BoundedCoefficientIndex J X)) :=
    small_lift.{u + 1, u + 2, u} _
  apply preservesSmallColimits_spacesValueUniverseLift
  exact (isColimitDiagram_liftCone_iff _).2 ((isColimitDiagram_restrict_iff hi r).1 hr)

private theorem displayedColimitIso {I Y : SSet.{u}} [Y.Quasicategory]
    (R Q : simplicialRightCone I ⟶ Y) (hR : IsColimitDiagram R) (hQ : IsColimitDiagram Q)
    {F : I ⟶ Y} (hr : colimitConeDiagram R = F) (hq : colimitConeDiagram Q = F) :
    ∃ j : HomotopyCategory.mk (colimitConeApex R) ≅ HomotopyCategory.mk (colimitConeApex Q),
      homMk (displayedCocone R hr) ≫ (mapHomotopyCategory (diagonalFunctor I Y)).map j.hom =
        homMk (displayedCocone Q hq) := by
  let δ := mapHomotopyCategory (diagonalFunctor I Y)
  obtain ⟨f, hf⟩ := (displayedCocone_bijective R hR hr (colimitConeApex Q)).surjective
    (homMk (displayedCocone Q hq))
  obtain ⟨g, hg⟩ := (displayedCocone_bijective Q hQ hq (colimitConeApex R)).surjective
    (homMk (displayedCocone R hr))
  change homMk (displayedCocone R hr) ≫ δ.map f = homMk (displayedCocone Q hq) at hf
  change homMk (displayedCocone Q hq) ≫ δ.map g = homMk (displayedCocone R hr) at hg
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · apply (displayedCocone_bijective R hR hr (colimitConeApex R)).injective
    change homMk (displayedCocone R hr) ≫ δ.map (f ≫ g) =
      homMk (displayedCocone R hr) ≫ δ.map (𝟙 (HomotopyCategory.mk (colimitConeApex R)))
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hf, hg, CategoryTheory.Functor.map_id]
    exact (Category.comp_id (homMk (displayedCocone R hr))).symm
  · apply (displayedCocone_bijective Q hQ hq (colimitConeApex Q)).injective
    change homMk (displayedCocone Q hq) ≫ δ.map (g ≫ f) =
      homMk (displayedCocone Q hq) ≫ δ.map (𝟙 (HomotopyCategory.mk (colimitConeApex Q)))
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hg, hf, CategoryTheory.Functor.map_id]
    exact (Category.comp_id (homMk (displayedCocone Q hq))).symm

/-- The actual lifted cone and the chosen large split cone have an apex
isomorphism intertwining their displayed cocones. -/
theorem exists_liftedSplitColimitIso (K : KanCat.{u})
    (r : simplicialRightCone (comparisonIndex J X) ⟶ spaces.{u})
    (hr : colimitConeDiagram r = strictDiagram K) (hc : IsColimitDiagram r) :
    let I := largeComparisonIndex J X
    let F := largeStrictDiagram (J := J) (X := X) K
    let q := spaceColimitCone I ≫ evalAtVertex (coconeDiagramVertex F) spaces.{u + 1}
    ∃ (h : colimitConeDiagram (liftedSplitCone r) = F) (h' : colimitConeDiagram q = F)
      (j : HomotopyCategory.mk (colimitConeApex (liftedSplitCone r)) ≅
        HomotopyCategory.mk (colimitConeApex q)),
      homMk (displayedCocone (liftedSplitCone r) h) ≫
        (mapHomotopyCategory (diagonalFunctor I spaces.{u + 1})).map j.hom =
        homMk (displayedCocone q h') := by
  dsimp only
  obtain ⟨hq, hqColim, _⟩ := fullColimitComparison_source_isColimit (J := J) (X := X) K
  have h : colimitConeDiagram (liftedSplitCone r) = largeStrictDiagram (J := J) (X := X) K := by
    change (simplicialRightConeDiagram.app _ ≫ liftCone r) ≫ spacesValueUniverseLift = _
    rw [liftCone_diagram, show simplicialRightConeDiagram.app _ ≫ r = strictDiagram K from hr]
  obtain ⟨j, hj⟩ := displayedColimitIso _ _ (isColimitDiagram_liftedSplitCone r hc) hqColim h hq
  exact ⟨h, hq, j, hj⟩

end

end HigherToposTheory.HoyoisFullDHI

end
