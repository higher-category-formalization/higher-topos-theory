module

public import HigherToposTheory.Chapter6.OriginalHemisphereUniverseLiftCore
import all HigherToposTheory.Chapter6.OriginalHemisphereUniverseLiftCore

/-!
# Universe-lift transport of Čech nerves, kernel squares, and exact pointed pairs

Continues `OriginalHemisphereUniverseLiftCore` by proving that `SSet.uliftFunctor.{w, u}`
preserves and reflects Čech nerves (`isCechNerve_liftAugmented_iff`), effective epimorphisms
(`isEffectiveEpimorphism_liftEdge_iff`), kernel squares (`liftKernelSquare`, `descendKernelSquare`),
and exact pointed pairs (`isExactPointedPair_lift_iff`), yielding pointwise exactness detection in
`PresheafAmbient.presheaves.{u, w} A` via evaluation in `spaces.{u}`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

section UniverseLift

open IndAmbient (lift liftCone isColimitDiagram_liftCone_iff)

/-- `liftLeftCone` commutes with `simplicialLeftConeDiagram` (`simplicialJoinInr Δ⁰ K`). -/
theorem liftLeftCone_diagram {K B : SSet.{u}} (c : simplicialLeftCone K ⟶ B) :
    simplicialJoinInr (Δ[0] : SSet.{max u w}) (lift.{u, w}.obj K) ≫ liftLeftCone.{u, w} c =
      lift.{u, w}.map (simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c) := by
  apply SSet.opEquivalence.{max u w}.functor.map_injective
  change SSet.opFunctor.map (simplicialLeftConeDiagram.app (lift.{u, w}.obj K) ≫
    liftLeftCone.{u, w} c) =
    SSet.opFunctor.map (lift.{u, w}.map (simplicialLeftConeDiagram.app K ≫ c))
  rw [SSet.opFunctor.map_comp, ← simplicialLeftConeOpIso_inv_diagram]
  have hL : (simplicialLeftConeOpIso (lift.{u, w}.obj K)).inv ≫
      SSet.opFunctor.map (liftLeftCone.{u, w} c) =
      oppositeLimitConeDiagram (liftLeftCone.{u, w} c) := rfl
  rw [Category.assoc, hL, oppositeLimitConeDiagram_liftLeftCone]
  have hNatD : simplicialRightConeDiagram.app (lift.{u, w}.obj K).op ≫
      simplicialRightConeFunctor.map (uliftOpIso.{u, w} K).hom =
      (uliftOpIso.{u, w} K).hom ≫ simplicialRightConeDiagram.app (lift.{u, w}.obj K.op) :=
    (simplicialRightConeDiagram.naturality (uliftOpIso.{u, w} K).hom).symm
  rw [← Category.assoc, hNatD, Category.assoc,
    ← Category.assoc (simplicialRightConeDiagram.app _), IndAmbient.liftCone_diagram]
  apply (cancel_mono (uliftOpIso.{u, w} B).hom).1
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    uliftOpIso_naturality, oppositeLimitConeDiagram, ← Category.assoc (simplicialRightConeDiagram.app _),
    simplicialLeftConeOpIso_inv_diagram, ← SSet.opFunctor.map_comp]
  dsimp only [Functor.id_obj]

private theorem simplicialJoinInr_leftConeOpIso_inv (K : SSet.{u}) :
    simplicialJoinInr K.op (Δ[0] : SSet.{u}) ≫ (simplicialLeftConeOpIso K).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) K) := by
  rw [Iso.comp_inv_eq]
  have h1 : (stdSimplex.opIso ⦋0⦌).hom ≫ simplicialJoinInr K.op (Δ[0] : SSet.{u}) =
      simplicialJoinInr K.op (Δ[0] : SSet.{u}).op ≫
        simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom) :=
    (simplicialJoinInr_naturality (𝟙 K.op) (stdSimplex.opIso ⦋0⦌).hom).symm
  have h2 : SSet.opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) K) ≫
      (simplicialJoinOpIso (Δ[0] : SSet.{u}) K).hom =
      simplicialJoinInr K.op (Δ[0] : SSet.{u}).op :=
    LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl (Δ[0] : SSet.{u}) K
  have h3 : (simplicialLeftConeOpIso K).hom =
      (simplicialJoinOpIso (Δ[0] : SSet.{u}) K).hom ≫
        simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom) := rfl
  rw [h3, ← Iso.inv_hom_id_assoc (stdSimplex.opIso ⦋0⦌) (simplicialJoinInr K.op Δ[0]), h1]
  rw [Category.assoc, ← Category.assoc (SSet.opFunctor.map _)]
  exact congrArg (fun m ↦ (stdSimplex.opIso ⦋0⦌).inv ≫ m ≫
    simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)) h2.symm

/-- `liftLeftCone` at the apex `simplicialJoinInl Δ⁰ K`. -/
theorem liftLeftCone_point {K B : SSet.{u}} (c : simplicialLeftCone K ⟶ B) :
    simplicialJoinInl (Δ[0] : SSet.{max u w}) (lift.{u, w}.obj K) ≫ liftLeftCone.{u, w} c =
      (uliftStdIso.{u, w} ⦋0⦌).inv ≫
        lift.{u, w}.map (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ c) := by
  apply SSet.opEquivalence.{max u w}.functor.map_injective
  change SSet.opFunctor.map _ = SSet.opFunctor.map _
  apply (cancel_epi (stdSimplex.opIso.{max u w} ⦋0⦌).inv).1
  apply (cancel_mono (uliftOpIso.{u, w} B).hom).1
  rw [Category.assoc, Category.assoc]
  let f : (Δ[0] : SSet.{u}) ⟶ B := simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ c
  have hInr := simplicialJoinInr_leftConeOpIso_inv (lift.{u, w}.obj K)
  have hInrK := simplicialJoinInr_leftConeOpIso_inv K
  have hInrOpp : simplicialJoinInr K.op (Δ[0] : SSet.{u}) ≫ oppositeLimitConeDiagram c =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map f := by
    rw [oppositeLimitConeDiagram, ← Category.assoc, hInrK, Category.assoc, ← SSet.opFunctor.map_comp]
  have hNatR : simplicialJoinInr (lift.{u, w}.obj K).op (Δ[0] : SSet.{max u w}) ≫
      simplicialRightConeFunctor.map (uliftOpIso.{u, w} K).hom =
      simplicialJoinInr (lift.{u, w}.obj K.op) (Δ[0] : SSet.{max u w}) := by
    change simplicialJoinInr _ _ ≫
      simplicialJoinBifunctor.map ((uliftOpIso.{u, w} K).hom ×ₘ 𝟙 _) = _
    rw [simplicialJoinInr_naturality, Category.id_comp]
  have hLHS : (stdSimplex.opIso ⦋0⦌).inv ≫
      SSet.opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{max u w}) (lift.{u, w}.obj K) ≫
        liftLeftCone.{u, w} c) ≫ (uliftOpIso.{u, w} B).hom =
      (uliftStdIso.{u, w} ⦋0⦌).inv ≫ lift.{u, w}.map ((stdSimplex.opIso ⦋0⦌).inv ≫
        SSet.opFunctor.map f) := by
    rw [SSet.opFunctor.map_comp, ← Category.assoc, ← Category.assoc, ← hInr,
      Category.assoc (simplicialJoinInr _ _), Category.assoc (simplicialJoinInr _ _)]
    have hOpp : (simplicialLeftConeOpIso (lift.{u, w}.obj K)).inv ≫
        SSet.opFunctor.map (liftLeftCone.{u, w} c) =
        oppositeLimitConeDiagram (liftLeftCone.{u, w} c) := rfl
    rw [hOpp, oppositeLimitConeDiagram_liftLeftCone]
    have hStep : (simplicialJoinInr (lift.{u, w}.obj K).op (Δ[0] : SSet.{max u w}) ≫
        simplicialRightConeFunctor.map (uliftOpIso.{u, w} K).hom ≫
        liftCone.{u, w} (oppositeLimitConeDiagram c) ≫ (uliftOpIso.{u, w} B).inv) =
        simplicialJoinInr (lift.{u, w}.obj K.op) (Δ[0] : SSet.{max u w}) ≫
        liftCone.{u, w} (oppositeLimitConeDiagram c) ≫ (uliftOpIso.{u, w} B).inv := by
      rw [← Category.assoc, hNatR]
    rw [← Category.assoc (simplicialJoinInr _ _), hStep, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, IndAmbient.liftCone_point, hInrOpp]
  have hPt : (uliftStdIso.{u, w} ⦋0⦌).inv ≫ lift.{u, w}.map (stdSimplex.opIso ⦋0⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (uliftStdIso.{u, w} ⦋0⦌).inv ≫
        (uliftOpIso.{u, w} (Δ[0] : SSet.{u})).hom := by
    apply (cancel_mono (lift.{u, w}.map (stdSimplex.opIso ⦋0⦌).hom ≫
      (uliftStdIso.{u, w} ⦋0⦌).hom)).1
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hRHS : (stdSimplex.opIso ⦋0⦌).inv ≫
      SSet.opFunctor.map ((uliftStdIso.{u, w} ⦋0⦌).inv ≫ lift.{u, w}.map f) ≫
        (uliftOpIso.{u, w} B).hom =
      (uliftStdIso.{u, w} ⦋0⦌).inv ≫ lift.{u, w}.map ((stdSimplex.opIso ⦋0⦌).inv ≫
        SSet.opFunctor.map f) := by
    rw [SSet.opFunctor.map_comp, Category.assoc, uliftOpIso_naturality f,
      ← Category.assoc (SSet.opFunctor.map (uliftStdIso.{u, w} ⦋0⦌).inv),
      ← Category.assoc (stdSimplex.opIso ⦋0⦌).inv, ← hPt, Category.assoc, ← lift.{u, w}.map_comp]
  exact hLHS.trans hRHS.symm

/-- `liftLeftCone` commutes with postcomposition by `lift.map g`. -/
theorem liftLeftCone_postcomp {K B D : SSet.{u}}
    (c : simplicialLeftCone K ⟶ B) (g : B ⟶ D) :
    liftLeftCone.{u, w} (c ≫ g) = liftLeftCone.{u, w} c ≫ lift.{u, w}.map g := by
  apply SSet.opEquivalence.{max u w}.functor.map_injective
  change SSet.opFunctor.map (liftLeftCone.{u, w} (c ≫ g)) =
    SSet.opFunctor.map (liftLeftCone.{u, w} c ≫ lift.{u, w}.map g)
  apply (cancel_epi (simplicialLeftConeOpIso (lift.{u, w}.obj K)).inv).1
  have hL : (simplicialLeftConeOpIso (lift.{u, w}.obj K)).inv ≫
      SSet.opFunctor.map (liftLeftCone.{u, w} (c ≫ g)) =
      oppositeLimitConeDiagram (liftLeftCone.{u, w} (c ≫ g)) := rfl
  have hR : (simplicialLeftConeOpIso (lift.{u, w}.obj K)).inv ≫
      SSet.opFunctor.map (liftLeftCone.{u, w} c ≫ lift.{u, w}.map g) =
      oppositeLimitConeDiagram (liftLeftCone.{u, w} c) ≫
        SSet.opFunctor.map (lift.{u, w}.map g) := by
    rw [SSet.opFunctor.map_comp, ← Category.assoc]; rfl
  rw [hL, hR, oppositeLimitConeDiagram_liftLeftCone, oppositeLimitConeDiagram_liftLeftCone]
  have hNat : (uliftOpIso.{u, w} B).inv ≫ SSet.opFunctor.map (lift.{u, w}.map g) =
      lift.{u, w}.map (SSet.opFunctor.map g) ≫ (uliftOpIso.{u, w} D).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← uliftOpIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hInner : liftCone.{u, w} (oppositeLimitConeDiagram (c ≫ g)) =
      liftCone.{u, w} (oppositeLimitConeDiagram c) ≫ lift.{u, w}.map (SSet.opFunctor.map g) := by
    rw [← liftCone_postcomp]
    congr 1
  rw [hInner, Category.assoc, Category.assoc, Category.assoc, hNat]

private theorem ulift_nerve_hom_ext_of_isThin {D : Type u} [Category.{u} D] [Quiver.IsThin D]
    {X : SSet.{max u w}} {f g : X ⟶ lift.{u, w}.obj (nerve D)}
    (h : ∀ x : X _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    apply ConcreteCategory.hom_ext
    intro x
    apply ULift.ext
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    have hf := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) x
    have hg := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) x
    exact congrArg (fun (y : (lift.{u, w}.obj (nerve D)) _⦋0⦌) ↦ y.down.obj 0)
      (hf.symm.trans ((h _).trans hg))

private theorem ulift_nerve_join_hom_ext_of_isThin {D : Type u} [Category.{u} D] [Quiver.IsThin D]
    {K' : SSet.{max u w}} {g₁ g₂ : simplicialLeftCone K' ⟶ lift.{u, w}.obj (nerve D)}
    (hInl : ∀ a : (Δ[0] : SSet.{max u w}) _⦋0⦌,
      (simplicialJoinInl (Δ[0] : SSet.{max u w}) K' ≫ g₁).app (op ⦋0⦌) a =
        (simplicialJoinInl (Δ[0] : SSet.{max u w}) K' ≫ g₂).app (op ⦋0⦌) a)
    (hInr : ∀ b : K' _⦋0⦌,
      (simplicialJoinInr (Δ[0] : SSet.{max u w}) K' ≫ g₁).app (op ⦋0⦌) b =
        (simplicialJoinInr (Δ[0] : SSet.{max u w}) K' ≫ g₂).app (op ⦋0⦌) b) :
    g₁ = g₂ := by
  apply ulift_nerve_hom_ext_of_isThin
  intro v
  rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{max u w}) K' v with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact hInl a
  · exact hInr b

/-- Helper: `liftLeftCone` of a diagram `Δ⁰ ★ K ⟶ nerve D` (where `D` is thin)
agrees with any other cone having the same vertex maps on `Δ⁰` and `K`. -/
private theorem liftLeftCone_nerve_eq_of_isThin {D : Type u} [Category.{u} D] [Quiver.IsThin D]
    {K : SSet.{u}} {K' : SSet.{max u w}} (eK : lift.{u, w}.obj K ≅ K')
    (f : simplicialLeftCone K ⟶ nerve D) (g : simplicialLeftCone K' ⟶ lift.{u, w}.obj (nerve D))
    (hInl : ∀ a : (Δ[0] : SSet.{max u w}) _⦋0⦌,
      (simplicialJoinInl (Δ[0] : SSet.{max u w}) K' ≫ g).app (op ⦋0⦌) a =
        ((uliftStdIso.{u, w} ⦋0⦌).inv ≫
          lift.{u, w}.map (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ f)).app (op ⦋0⦌) a)
    (hInr : ∀ b : K' _⦋0⦌,
      (simplicialJoinInr (Δ[0] : SSet.{max u w}) K' ≫ g).app (op ⦋0⦌) b =
        (eK.inv ≫
          lift.{u, w}.map (simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f)).app (op ⦋0⦌) b) :
    g = simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ eK.inv) ≫
      liftLeftCone.{u, w} f := by
  have hL : simplicialJoinInl (Δ[0] : SSet.{max u w}) K' ≫
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ eK.inv) ≫
        liftLeftCone.{u, w} f) =
      (uliftStdIso.{u, w} ⦋0⦌).inv ≫
        lift.{u, w}.map (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ f) := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, liftLeftCone_point]
  have hR : simplicialJoinInr (Δ[0] : SSet.{max u w}) K' ≫
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ eK.inv) ≫
        liftLeftCone.{u, w} f) =
      eK.inv ≫
        lift.{u, w}.map (simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f) := by
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, liftLeftCone_diagram]
  exact ulift_nerve_join_hom_ext_of_isThin
    (fun a ↦ (hInl a).trans (congrArg (fun m ↦ m.app (op ⦋0⦌) a) hL.symm))
    (fun b ↦ (hInr b).trans (congrArg (fun m ↦ m.app (op ⦋0⦌) b) hR.symm))

private theorem simplicialJoinInl_leftConeNerveIso' (J : Type u) [SmallCategory J] :
    simplicialJoinInl (Δ[0] : SSet.{u}) (nerve J) ≫ (leftConeNerveIso J).hom =
      (stdSimplex.isoNerve.{u} 0).hom ≫ nerveMap (Join.inclLeft PointCat.{u} J) := by
  change simplicialJoinInl _ _ ≫
    simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 _) ≫
    (nerveJoinIso.{u, u} PointCat.{u} J).inv = _
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  exact congrArg ((stdSimplex.isoNerve.{u} 0).hom ≫ ·)
    (LeanFormalizations.Quasicategories.nerveJoinIso_inl PointCat.{u} J)

private theorem simplicialJoinInr_leftConeNerveIso' (J : Type u) [SmallCategory J] :
    simplicialJoinInr (Δ[0] : SSet.{u}) (nerve J) ≫ (leftConeNerveIso J).hom =
      nerveMap (Join.inclRight PointCat.{u} J) := by
  change simplicialJoinInr _ _ ≫
    simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 _) ≫
    (nerveJoinIso.{u, u} PointCat.{u} J).inv = _
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  exact LeanFormalizations.Quasicategories.nerveJoinIso_inr PointCat.{u} J

/-- Functorial transport on `Join PointCat FaceCospan` between universes `u` and `max u w`. -/
private def joinPointFaceUp :
    Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u} ⥤
      Join PointCat.{max u w} SimplicialObjectRestriction.FaceCospan.{max u w} :=
  Join.mapPair ((Functor.const _).obj (ULift.up (0 : Fin 1))) (AsSmall.down ⋙ AsSmall.up)

private def joinPointFaceDown :
    Join PointCat.{max u w} SimplicialObjectRestriction.FaceCospan.{max u w} ⥤
      Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u} :=
  Join.mapPair ((Functor.const _).obj (ULift.up (0 : Fin 1))) (AsSmall.down ⋙ AsSmall.up)

theorem isLimitDiagram_liftLeftCone_comp_iso_iff {K : SSet.{u}} {K' : SSet.{max u w}}
    {B : SSet.{u}} [B.Quasicategory] (e : lift.{u, w}.obj K ≅ K')
    (c : simplicialLeftCone K ⟶ B) :
    IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ e.inv) ≫
      liftLeftCone.{u, w} c) ↔ IsLimitDiagram c := by
  let : (lift.{u, w}.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  have h1 : IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ e.symm.hom) ≫
      liftLeftCone.{u, w} c) ↔ IsLimitDiagram (liftLeftCone.{u, w} c) :=
    (isLimitDiagram_iff_of_iso e.symm (liftLeftCone.{u, w} c)).symm
  exact h1.trans (isLimitDiagram_liftLeftCone_iff c)

private theorem cechLiftConeEq {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C)
    (F : Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u} ⥤
      (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ)
    (F' : Join PointCat.{max u w} SimplicialObjectRestriction.FaceCospan.{max u w} ⥤
      (AsSmall.{max u w} AugmentedSimplexCategory)ᵒᵖ)
    (hF : ∀ x, F'.obj (joinPointFaceUp.{u, w}.obj x) = (AsSmall.down ⋙ AsSmall.up).op.obj (F.obj x))
    (hFMap : ∀ x y (m : x ⟶ y),
      F'.map (joinPointFaceUp.{u, w}.map m) =
        eqToHom (hF x) ≫ (AsSmall.down ⋙ AsSmall.up).op.map (F.map m) ≫ eqToHom (hF y).symm) :
    (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{max u w}).hom ≫
        nerveMap F' ≫ liftAugmented.{u, w} V =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ uliftFaceCospanIso.{u, w}.inv) ≫
        liftLeftCone.{u, w} ((leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u}).hom ≫
          nerveMap F ≫ V) := by
  let J := Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}
  let J' := Join PointCat.{max u w} SimplicialObjectRestriction.FaceCospan.{max u w}
  let upJ : J ⥤ J' := joinPointFaceUp.{u, w}
  let downJ : J' ⥤ J := joinPointFaceDown.{u, w}
  let g : simplicialLeftCone (nerve SimplicialObjectRestriction.FaceCospan.{max u w}) ⟶
      lift.{u, w}.obj (nerve J) :=
    (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{max u w}).hom ≫
      NatTrans.mk (fun _ ↦ ↾fun (x : ComposableArrows J' _) ↦ ULift.up (x ⋙ downJ)) (by
        intro _ _ _; apply ConcreteCategory.hom_ext; intro _
        apply ULift.ext
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))
  have : Quiver.IsThin J := inferInstance
  have hBase : g = simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ uliftFaceCospanIso.{u, w}.inv) ≫
      liftLeftCone.{u, w} (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u}).hom := by
    apply liftLeftCone_nerve_eq_of_isThin uliftFaceCospanIso.{u, w}
    · intro a
      dsimp only [g]
      rw [← Category.assoc, simplicialJoinInl_leftConeNerveIso',
        simplicialJoinInl_leftConeNerveIso']
      apply ULift.ext; apply ComposableArrows.ext₀
      change Join.left (ULift.up (0 : Fin 1)) = Join.left _
      congr 1; apply ULift.ext; exact (Fin.eq_zero _).symm
    · intro b
      dsimp only [g]
      rw [← Category.assoc, simplicialJoinInr_leftConeNerveIso',
        simplicialJoinInr_leftConeNerveIso']
      apply ULift.ext; apply ComposableArrows.ext₀
      rfl
  have hPost : g ≫ lift.{u, w}.map (nerveMap F ≫ V) =
      (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{max u w}).hom ≫
        nerveMap F' ≫ liftAugmented.{u, w} V := by
    dsimp only [g, liftAugmented]
    rw [Category.assoc, Functor.map_comp, ← Category.assoc _ (lift.map (nerveMap F))]
    congr 1
    rw [← Category.assoc]
    congr 1
    apply SSet.hom_ext; rintro ⟨d⟩; induction d using SimplexCategory.rec with | _ n =>
    apply ConcreteCategory.hom_ext; intro x
    apply ULift.ext
    have hUpDownObj (k : Fin (n + 1)) : upJ.obj (downJ.obj (x.obj k)) = x.obj k := by
      cases hxk : x.obj k with
      | left a =>
        rcases a with ⟨a⟩
        change Join.left (ULift.up (0 : Fin 1)) = Join.left (ULift.up a)
        congr 1; apply ULift.ext; exact (Fin.eq_zero a).symm
      | right _ => rfl
    have hObjEq (k : Fin (n + 1)) :
        (AsSmall.down ⋙ AsSmall.up).op.obj (F'.obj (x.obj k)) = F.obj (downJ.obj (x.obj k)) := by
      have hk := hF (downJ.obj (x.obj k))
      have hk3 : F'.obj (x.obj k) = (AsSmall.down ⋙ AsSmall.up).op.obj (F.obj (downJ.obj (x.obj k))) := by
        simpa [upJ, hUpDownObj k] using hk
      rw [hk3]; rfl
    refine ComposableArrows.ext (fun i ↦ (hObjEq i).symm) (fun i hi ↦ ?_)
    have hi' : i < n := hi
    let i0 : Fin (n + 1) := ⟨i, Nat.lt_succ_of_lt hi'⟩
    let i1 : Fin (n + 1) := ⟨i + 1, Nat.succ_lt_succ hi'⟩
    have h1 := hFMap (downJ.obj (x.obj i0)) (downJ.obj (x.obj i1))
      (downJ.map (x.map' i (i + 1)))
    have hUpDown : upJ.map (downJ.map (x.map' i (i + 1))) =
        eqToHom (hUpDownObj i0) ≫ x.map' i (i + 1) ≫
          eqToHom (hUpDownObj i1).symm := Subsingleton.elim _ _
    have hXMap : x.map' i (i + 1) =
        eqToHom (hUpDownObj i0).symm ≫
          upJ.map (downJ.map (x.map' i (i + 1))) ≫
          eqToHom (hUpDownObj i1) := by
      rw [hUpDown]; simp
    have hSimp : (AsSmall.down ⋙ AsSmall.up).op.map (F'.map (x.map' i (i + 1))) =
        eqToHom (hObjEq i0) ≫ F.map (downJ.map (x.map' i (i + 1))) ≫
          eqToHom (hObjEq i1).symm := by
      conv_lhs => rw [hXMap]
      simp only [Functor.map_comp, eqToHom_map]
      rw [h1]
      simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      rfl
    change F.map (downJ.map (x.map' i (i + 1))) =
      eqToHom (hObjEq i0).symm ≫ (AsSmall.down ⋙ AsSmall.up).op.map (F'.map (x.map' i (i + 1))) ≫
        eqToHom (hObjEq i1)
    rw [hSimp]; simp
  rw [← hPost, hBase, Category.assoc, ← liftLeftCone_postcomp]

private theorem augmentationPullbackSquare_liftAugmented {C : SSet.{u}}
    (V : AugmentedSimplicialObjectIn C) :
    augmentationPullbackSquare (liftAugmented.{u, w} V) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ uliftFaceCospanIso.{u, w}.inv) ≫
        liftLeftCone.{u, w} (augmentationPullbackSquare V) := by
  simp only [augmentationPullbackSquare, augmentationPullbackSquareIndex, Category.assoc]
  exact cechLiftConeEq V faceCospanConeToAug.{u} faceCospanConeToAug.{max u w}
    (fun x ↦ by
      cases x with
      | left _ => rfl
      | right y =>
        rcases y with ⟨y⟩
        cases y with
        | none => rfl
        | some v => cases v <;> rfl)
    (fun x y m ↦ by
      cases x with
      | left _ =>
        cases y with
        | left _ => simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
        | right y =>
          rcases y with ⟨y⟩
          cases y with
          | none => simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
          | some v => cases v <;> (simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
      | right x =>
        cases y with
        | left _ => exact (m : PEmpty).elim
        | right y =>
          rcases x with ⟨x⟩; rcases y with ⟨y⟩
          rcases m with ⟨m⟩
          let m' : WidePullbackShape.Hom x y := m.down
          cases m' with
          | id _ =>
            cases x with
            | none => simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
            | some v => cases v <;> (simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
          | term v =>
            cases v <;> (simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl))

private theorem faceSquare_liftAugmented {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C)
    (n : ℕ) (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (hI : S ∩ T = {s})
    (hS : s ∈ S := (Finset.mem_inter.1 (hI.symm ▸ Finset.mem_singleton_self s)).1)
    (hT : s ∈ T := (Finset.mem_inter.1 (hI.symm ▸ Finset.mem_singleton_self s)).2) :
    mySquareIndexMap.{max u w} S T s hS hT ≫
        SimplicialObjectRestriction.diagram (liftAugmented.{u, w} V).forget Δ[n] =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ uliftFaceCospanIso.{u, w}.inv) ≫
        liftLeftCone.{u, w} (mySquareIndexMap.{u} S T s hS hT ≫
          SimplicialObjectRestriction.diagram V.forget Δ[n]) := by
  let J := Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}
  let J' := Join PointCat.{max u w} SimplicialObjectRestriction.FaceCospan.{max u w}
  let F₀u : J ⥤ (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
    (opOpEquivalence J).inverse ⋙
      (mySquareData.{u} S T s hS hT ⋙
        SimplicialObjectRestriction.ordinalProjection (Δ[n] : SSet.{u}) ⋙
        AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op
  let F₀uw : J' ⥤ (AsSmall.{max u w} AugmentedSimplexCategory)ᵒᵖ :=
    (opOpEquivalence J').inverse ⋙
      (mySquareData.{max u w} S T s hS hT ⋙
        SimplicialObjectRestriction.ordinalProjection (Δ[n] : SSet.{max u w}) ⋙
        AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op
  have hNatInv {A B : Type (max u w)} [SmallCategory A] [SmallCategory B] (Q : A ⥤ B) :
      SSet.opFunctor.map (nerveMap Q) ≫ (nerveOpIso B).inv =
        (nerveOpIso A).inv ≫ nerveMap Q.op := by
    rw [Iso.comp_inv_eq, Category.assoc, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
  have hNatInvU {A B : Type u} [SmallCategory A] [SmallCategory B] (Q : A ⥤ B) :
      SSet.opFunctor.map (nerveMap Q) ≫ (nerveOpIso B).inv =
        (nerveOpIso A).inv ≫ nerveMap Q.op := by
    rw [Iso.comp_inv_eq, Category.assoc, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
  have hL : mySquareIndexMap.{max u w} S T s hS hT ≫
        SimplicialObjectRestriction.diagram (liftAugmented.{u, w} V).forget Δ[n] =
      (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{max u w}).hom ≫
        nerveMap F₀uw ≫ liftAugmented.{u, w} V := by
    simp only [SimplicialObjectRestriction.diagram, SimplicialObjectRestriction.projection,
      mySquareIndexMap, Category.assoc]
    rw [AugmentedSimplicialObjectIn.forget_eq, simplicialObjectAugmentationInclusion_eq]
    simp only [Category.assoc]
    congr 1
    have hN : nerveMap (mySquareData.{max u w} S T s hS hT) ≫
        nerveMap (SimplicialObjectRestriction.ordinalProjection (Δ[n] : SSet.{max u w})) =
        nerveMap (mySquareData.{max u w} S T s hS hT ⋙
          SimplicialObjectRestriction.ordinalProjection (Δ[n] : SSet.{max u w})) :=
      nerveMap_comp _ _
    rw [← SSet.opFunctor.map_comp_assoc, hN]
    have hNI := hNatInv (mySquareData.{max u w} S T s hS hT ⋙
      SimplicialObjectRestriction.ordinalProjection (Δ[n] : SSet.{max u w}))
    rw [← Category.assoc (SSet.opFunctor.map _), hNI,
      ← Category.assoc ((nerveOpIso _).hom), Iso.hom_inv_id_assoc,
      ← Category.assoc, nerveMap_comp, ← Category.assoc, nerveMap_comp]
    rfl
  have hR : mySquareIndexMap.{u} S T s hS hT ≫
        SimplicialObjectRestriction.diagram V.forget Δ[n] =
      (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u}).hom ≫
        nerveMap F₀u ≫ V := by
    simp only [SimplicialObjectRestriction.diagram, SimplicialObjectRestriction.projection,
      mySquareIndexMap, Category.assoc]
    rw [AugmentedSimplicialObjectIn.forget_eq, simplicialObjectAugmentationInclusion_eq]
    simp only [Category.assoc]
    congr 1
    have hN : nerveMap (mySquareData.{u} S T s hS hT) ≫
        nerveMap (SimplicialObjectRestriction.ordinalProjection (Δ[n] : SSet.{u})) =
        nerveMap (mySquareData.{u} S T s hS hT ⋙
          SimplicialObjectRestriction.ordinalProjection (Δ[n] : SSet.{u})) :=
      nerveMap_comp _ _
    rw [← SSet.opFunctor.map_comp_assoc, hN]
    have hNI := hNatInvU (mySquareData.{u} S T s hS hT ⋙
      SimplicialObjectRestriction.ordinalProjection (Δ[n] : SSet.{u}))
    rw [← Category.assoc (SSet.opFunctor.map _), hNI,
      ← Category.assoc ((nerveOpIso _).hom), Iso.hom_inv_id_assoc,
      ← Category.assoc, nerveMap_comp, ← Category.assoc, nerveMap_comp]
    rfl
  rw [hL, hR]
  exact cechLiftConeEq V F₀u F₀uw
    (fun x ↦ by
      cases x with
      | left _ => rfl
      | right y =>
        rcases y with ⟨y⟩
        cases y with
        | none => rfl
        | some v => cases v <;> rfl)
    (fun x y m ↦ by
      cases x with
      | left _ =>
        cases y with
        | left _ => simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
        | right y =>
          rcases y with ⟨y⟩
          cases y with
          | none => simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
          | some v => cases v <;> (simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
      | right x =>
        cases y with
        | left _ => exact (m : PEmpty).elim
        | right y =>
          rcases x with ⟨x⟩; rcases y with ⟨y⟩
          rcases m with ⟨m⟩
          let m' : WidePullbackShape.Hom x y := m.down
          cases m' with
          | id _ =>
            cases x with
            | none => simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
            | some v => cases v <;> (simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
          | term v =>
            cases v <;> (simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl))

/-- Lifting an augmented simplicial object preserves and reflects `IsCechNerve`. -/
theorem isCechNerve_liftAugmented_iff {C : SSet.{u}} [C.Quasicategory]
    (V : AugmentedSimplicialObjectIn C) :
    IsCechNerve (liftAugmented.{u, w} V) ↔ IsCechNerve V := by
  let : (lift.{u, w}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  rw [isCechNerve_iff, isCechNerve_iff]
  refine and_congr ?_ ?_
  · constructor
    · intro hGpd n S T s hU hI
      have h1 := (isLimitDiagram_mySquare_iff_faceSquareDiagram (liftAugmented.{u, w} V).forget S T s hI).2
        (hGpd n S T s hU hI)
      rw [faceSquare_liftAugmented V n S T s hI] at h1
      exact (isLimitDiagram_mySquare_iff_faceSquareDiagram V.forget S T s hI).1
        ((isLimitDiagram_liftLeftCone_comp_iso_iff uliftFaceCospanIso.{u, w} _).1 h1)
    · intro hGpd n S T s hU hI
      rw [← isLimitDiagram_mySquare_iff_faceSquareDiagram (liftAugmented.{u, w} V).forget S T s hI,
        faceSquare_liftAugmented V n S T s hI]
      exact (isLimitDiagram_liftLeftCone_comp_iso_iff uliftFaceCospanIso.{u, w} _).2
        ((isLimitDiagram_mySquare_iff_faceSquareDiagram V.forget S T s hI).2
          (hGpd n S T s hU hI))
  · rw [augmentationPullbackSquare_liftAugmented V]
    exact isLimitDiagram_liftLeftCone_comp_iso_iff uliftFaceCospanIso.{u, w} _

/-- `liftAugmented V` is a Čech nerve of `liftEdge f` iff `V` is a Čech nerve of `f`. -/
theorem isCechNerveOf_liftAugmented_iff {C : SSet.{u}} [C.Quasicategory]
    (V : AugmentedSimplicialObjectIn C) {a b : C _⦋0⦌} (f : Edge a b) :
    IsCechNerveOf (liftAugmented.{u, w} V) (liftEdge.{u, w} f) ↔ IsCechNerveOf V f := by
  have hAugEdge : (uliftAugmentedIndexIso.{u, w}.inv.app (op ⦋1⦌) augmentationEdge).down =
      augmentationEdge := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
  refine and_congr (isCechNerve_liftAugmented_iff V) ?_
  change ULift.up (V.app (op ⦋1⦌) (uliftAugmentedIndexIso.{u, w}.inv.app (op ⦋1⦌) augmentationEdge).down) =
      ULift.up f.edge ↔ V.app (op ⦋1⦌) augmentationEdge = f.edge
  rw [hAugEdge]
  exact ⟨fun h ↦ ULift.up.inj h, fun h ↦ congrArg ULift.up h⟩

/-- `SSet.uliftFunctor.{w, u}` preserves and reflects `IsEffectiveEpimorphism`. -/
theorem isEffectiveEpimorphism_liftEdge_iff {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (f : Edge a b) :
    IsEffectiveEpimorphism (liftEdge.{u, w} f) ↔ IsEffectiveEpimorphism f := by
  let : (lift.{u, w}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  constructor
  · rintro ⟨V, hV, hRes⟩
    refine ⟨descendAugmented V, ?_, ?_⟩
    · rw [← isCechNerveOf_liftAugmented_iff, liftAugmented_descendAugmented]
      exact hV
    · rw [← isSimplicialResolution_liftAugmented_iff, liftAugmented_descendAugmented]
      exact hRes
  · rintro ⟨V, hV, hRes⟩
    exact ⟨liftAugmented.{u, w} V, (isCechNerveOf_liftAugmented_iff V f).2 hV,
      (isSimplicialResolution_liftAugmented_iff V).2 hRes⟩

private theorem simplicialJoinInl_horn22LeftConeIsoSquare' :
    simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
        horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom =
      stdZeroIsoNerveDiscretePUnit.hom ≫
        nerveMap (Join.inclLeft (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
        joinCospanNerveIsoSquare.hom := by
  dsimp only [horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
    Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInl _ _)]
  exact congrArg (fun m ↦ stdZeroIsoNerveDiscretePUnit.hom ≫ m ≫ joinCospanNerveIsoSquare.hom)
    (LeanFormalizations.Quasicategories.nerveJoinIso_inl (Discrete PUnit.{u + 1}) CospanPoset.{u})

private theorem simplicialJoinInr_horn22LeftConeIsoSquare' :
    simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
        horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom =
      horn22IsoNerveCospan.hom ≫
        nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
        joinCospanNerveIsoSquare.hom := by
  dsimp only [horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality,
    Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInr _ _)]
  exact congrArg (fun m ↦ horn22IsoNerveCospan.hom ≫ m ≫ joinCospanNerveIsoSquare.hom)
    (LeanFormalizations.Quasicategories.nerveJoinIso_inr (Discrete PUnit.{u + 1}) CospanPoset.{u})

/-- `horn22LeftConeIsoSquare.hom ≫ uliftSquareIso.hom` agrees with the universe lift of
`horn22LeftConeIsoSquare.hom` (both land in the nerve of the thin poset `SquarePoset`). -/
theorem horn22LeftConeIsoSquare_ulift :
    horn22LeftConeIsoSquare.hom ≫ uliftSquareIso.{u, w}.hom =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ uliftHorn22Iso.{u, w}.inv) ≫
        liftLeftCone.{u, w} horn22LeftConeIsoSquare.hom := by
  have : Quiver.IsThin SquarePoset.{u} := inferInstance
  let downSq : SquarePoset.{max u w} ⥤ SquarePoset.{u} :=
    { obj := fun x ↦ ⟨x.down⟩
      map := fun {x y} h ↦ homOfLE (show (⟨x.down⟩ : SquarePoset.{u}) ≤ ⟨y.down⟩ from
        leOfHom (X := SquarePoset.{max u w}) h) }
  let sqDown : nerve SquarePoset.{max u w} ⟶ lift.{u, w}.obj (nerve SquarePoset.{u}) :=
    NatTrans.mk (fun _ ↦ ↾fun F ↦ ULift.up (F ⋙ downSq)) (by
      intro _ _ _; apply ConcreteCategory.hom_ext; intro _; apply ULift.ext
      exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))
  have hSqComm : uliftSquareIso.{u, w}.hom ≫ lift.{u, w}.map squareIsoNerve.{u}.hom =
      squareIsoNerve.{max u w}.hom ≫ sqDown := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
    apply ULift.ext
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  apply (cancel_mono (lift.{u, w}.map squareIsoNerve.{u}.hom)).1
  rw [Category.assoc, Category.assoc, hSqComm, ← liftLeftCone_postcomp]
  apply liftLeftCone_nerve_eq_of_isThin uliftHorn22Iso.{u, w}
  · intro a
    rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinInl _ _),
      simplicialJoinInl_horn22LeftConeIsoSquare',
      simplicialJoinInl_horn22LeftConeIsoSquare']
    apply ULift.ext; apply ComposableArrows.ext₀
    rfl
  · intro b
    rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinInr _ _),
      simplicialJoinInr_horn22LeftConeIsoSquare',
      simplicialJoinInr_horn22LeftConeIsoSquare']
    rcases b with ⟨b, hb⟩
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    apply ULift.ext; apply ComposableArrows.ext₀
    fin_cases k <;> rfl

theorem yonedaEquiv_uliftSquareIso_app {C : SSet.{u}}
    (u : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (f : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1])
    (f' : (Δ[1] : SSet.{max u w}) ⟶ (Δ[1] : SSet.{max u w}) ⊗ Δ[1])
    (hf : f' ≫ uliftSquareIso.{u, w}.hom = (uliftStdIso.{u, w} ⦋1⦌).inv ≫ lift.{u, w}.map f) :
    SSet.yonedaEquiv (f' ≫ uliftSquareIso.{u, w}.hom ≫ lift.{u, w}.map u) =
      ULift.up (SSet.yonedaEquiv (f ≫ u)) := by
  rw [← Category.assoc, hf, Category.assoc, ← Functor.map_comp]
  rfl

private theorem uliftSquareIso_edge_horiz (k : Fin 2) :
    lift (SSet.const (MonomorphismCriteria.iv.{max u w} k)) (𝟙 (Δ[1] : SSet.{max u w})) ≫
        uliftSquareIso.{u, w}.hom =
      (uliftStdIso.{u, w} ⦋1⦌).inv ≫
        lift.{u, w}.map (lift (SSet.const (MonomorphismCriteria.iv.{u} k)) (𝟙 (Δ[1] : SSet.{u}))) := by
  apply SSet.yonedaEquiv.injective
  apply ULift.ext
  apply Prod.ext <;> (apply stdSimplex.ext; intro i; fin_cases i <;> fin_cases k <;> rfl)

theorem uliftSquareIso_edge_vert (k : Fin 2) :
    lift (𝟙 (Δ[1] : SSet.{max u w}))
        (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ k) ≫
        uliftSquareIso.{u, w}.hom =
      (uliftStdIso.{u, w} ⦋1⦌).inv ≫
        lift.{u, w}.map (lift (𝟙 (Δ[1] : SSet.{u}))
          (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ k)) := by
  apply SSet.yonedaEquiv.injective
  apply ULift.ext
  apply Prod.ext <;> (apply stdSimplex.ext; intro i; fin_cases i <;> fin_cases k <;> rfl)

/-- Lift a `KernelSquare` along `SSet.uliftFunctor.{w, u}`. -/
def liftKernelSquare {C : SSet.{u}} [C.Quasicategory] {t : C _⦋0⦌}
    {B C' : PointedVertex C t} {β : PointedMorphism B C'}
    (K : KernelSquare β) : KernelSquare (liftPointedMorphism.{u, w} β) := by
  let : (lift.{u, w}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let sq : (Δ[1] : SSet.{max u w}) ⟶ (ihom (Δ[1] : SSet.{max u w})).obj (lift.{u, w}.obj C) :=
    curry (uliftSquareIso.{u, w}.hom ≫ lift.{u, w}.map (uncurry K.square))
  have hUnc : uncurry sq = uliftSquareIso.{u, w}.hom ≫ lift.{u, w}.map (uncurry K.square) :=
    uncurry_curry _
  have hArrow : arrowCoherentSquare sq =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ uliftHorn22Iso.{u, w}.inv) ≫
        liftLeftCone.{u, w} (arrowCoherentSquare K.square) := by
    rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare,
      arrowCoherentSquare_eq_horn22LeftConeIsoSquare, hUnc, ← Category.assoc,
      horn22LeftConeIsoSquare_ulift, Category.assoc, ← liftLeftCone_postcomp]
  have hCart : IsCartesianEdge (arrowEndpoint (lift.{u, w}.obj C) 1) sq := by
    rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram, hArrow]
    exact (isLimitDiagram_liftLeftCone_comp_iso_iff uliftHorn22Iso.{u, w} _).2
      ((isCartesianEdge_arrowTarget_iff_isLimitDiagram K.square).1 K.isCartesian)
  refine
    { obj := ULift.up K.obj
      inclusion := liftEdge.{u, w} K.inclusion
      toTerminal := liftEdge.{u, w} K.toTerminal
      square := sq
      isCartesian := hCart
      bottom_eq := ?_
      top_eq := ?_
      left_eq := ?_
      right_eq := ?_ }
  · apply SSet.yonedaEquiv.injective
    have h0 := congrArg SSet.yonedaEquiv K.bottom_eq
    rw [Equiv.apply_symm_apply, MonomorphismCriteria.curry_arrowEndpoint_eq K.square 1] at h0
    rw [Equiv.apply_symm_apply, MonomorphismCriteria.curry_arrowEndpoint_eq sq 1, hUnc,
      yonedaEquiv_uliftSquareIso_app (uncurry K.square) _ _ (uliftSquareIso_edge_horiz 1), h0]
    rfl
  · apply SSet.yonedaEquiv.injective
    have h0 := congrArg SSet.yonedaEquiv K.top_eq
    rw [Equiv.apply_symm_apply, MonomorphismCriteria.curry_arrowEndpoint_eq K.square 0] at h0
    rw [Equiv.apply_symm_apply, MonomorphismCriteria.curry_arrowEndpoint_eq sq 0, hUnc,
      yonedaEquiv_uliftSquareIso_app (uncurry K.square) _ _ (uliftSquareIso_edge_horiz 0), h0]
    rfl
  · apply SSet.yonedaEquiv.injective
    have h0 := congrArg SSet.yonedaEquiv K.left_eq
    rw [Equiv.apply_symm_apply, arrowVertexEquiv_δ_comp K.square 1] at h0
    rw [Equiv.apply_symm_apply, arrowVertexEquiv_δ_comp sq 1, hUnc,
      yonedaEquiv_uliftSquareIso_app (uncurry K.square) _ _ (uliftSquareIso_edge_vert 1), h0]
    rfl
  · apply SSet.yonedaEquiv.injective
    have h0 := congrArg SSet.yonedaEquiv K.right_eq
    rw [Equiv.apply_symm_apply, arrowVertexEquiv_δ_comp K.square 0] at h0
    rw [Equiv.apply_symm_apply, arrowVertexEquiv_δ_comp sq 0, hUnc,
      yonedaEquiv_uliftSquareIso_app (uncurry K.square) _ _ (uliftSquareIso_edge_vert 0), h0]
    rfl

/-- Descend a `KernelSquare` from `lift.{u, w}.obj C` to `C`. -/
def descendKernelSquare {C : SSet.{u}} [C.Quasicategory]
    {t : (lift.{u, w}.obj C) _⦋0⦌} {B C' : PointedVertex (lift.{u, w}.obj C) t}
    {β : PointedMorphism B C'} (K : KernelSquare β) :
    KernelSquare (descendPointedMorphism β) := by
  let : (lift.{u, w}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let uSq : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    (fullyFaithfulSSetULift.{u, w}).preimage (uliftSquareIso.{u, w}.inv ≫ uncurry K.square)
  let sq : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := curry uSq
  have huSq : uliftSquareIso.{u, w}.hom ≫ lift.{u, w}.map (uncurry sq) = uncurry K.square := by
    dsimp only [sq, uSq]
    rw [uncurry_curry, (fullyFaithfulSSetULift.{u, w}).map_preimage, Iso.hom_inv_id_assoc]
  have hArrow : arrowCoherentSquare K.square =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ uliftHorn22Iso.{u, w}.inv) ≫
        liftLeftCone.{u, w} (arrowCoherentSquare sq) := by
    rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare,
      arrowCoherentSquare_eq_horn22LeftConeIsoSquare, ← huSq, ← Category.assoc,
      horn22LeftConeIsoSquare_ulift, Category.assoc, ← liftLeftCone_postcomp]
  have hCart : IsCartesianEdge (arrowEndpoint C 1) sq := by
    rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram]
    have hK := (isCartesianEdge_arrowTarget_iff_isLimitDiagram K.square).1 K.isCartesian
    rw [hArrow] at hK
    exact (isLimitDiagram_liftLeftCone_comp_iso_iff uliftHorn22Iso.{u, w} _).1 hK
  refine
    { obj := K.obj.down
      inclusion := descendEdge K.inclusion
      toTerminal := descendEdge K.toTerminal
      square := sq
      isCartesian := hCart
      bottom_eq := ?_
      top_eq := ?_
      left_eq := ?_
      right_eq := ?_ }
  · apply SSet.yonedaEquiv.injective
    have h0 := congrArg SSet.yonedaEquiv K.bottom_eq
    rw [Equiv.apply_symm_apply, MonomorphismCriteria.curry_arrowEndpoint_eq K.square 1, ← huSq,
      yonedaEquiv_uliftSquareIso_app (uncurry sq) _ _ (uliftSquareIso_edge_horiz 1)] at h0
    rw [Equiv.apply_symm_apply, MonomorphismCriteria.curry_arrowEndpoint_eq sq 1]
    exact congrArg ULift.down h0
  · apply SSet.yonedaEquiv.injective
    have h0 := congrArg SSet.yonedaEquiv K.top_eq
    rw [Equiv.apply_symm_apply, MonomorphismCriteria.curry_arrowEndpoint_eq K.square 0, ← huSq,
      yonedaEquiv_uliftSquareIso_app (uncurry sq) _ _ (uliftSquareIso_edge_horiz 0)] at h0
    rw [Equiv.apply_symm_apply, MonomorphismCriteria.curry_arrowEndpoint_eq sq 0]
    exact congrArg ULift.down h0
  · apply SSet.yonedaEquiv.injective
    have h0 := congrArg SSet.yonedaEquiv K.left_eq
    rw [Equiv.apply_symm_apply, arrowVertexEquiv_δ_comp K.square 1, ← huSq,
      yonedaEquiv_uliftSquareIso_app (uncurry sq) _ _ (uliftSquareIso_edge_vert 1)] at h0
    rw [Equiv.apply_symm_apply, arrowVertexEquiv_δ_comp sq 1]
    exact congrArg ULift.down h0
  · apply SSet.yonedaEquiv.injective
    have h0 := congrArg SSet.yonedaEquiv K.right_eq
    rw [Equiv.apply_symm_apply, arrowVertexEquiv_δ_comp K.square 0, ← huSq,
      yonedaEquiv_uliftSquareIso_app (uncurry sq) _ _ (uliftSquareIso_edge_vert 0)] at h0
    rw [Equiv.apply_symm_apply, arrowVertexEquiv_δ_comp sq 0]
    exact congrArg ULift.down h0

/-- `SSet.uliftFunctor.{w, u}` preserves and reflects `IsExactPointedPair`. -/
theorem isExactPointedPair_lift_iff {C : SSet.{u}} [C.Quasicategory] {t : C _⦋0⦌}
    {A B C' : PointedVertex C t} (α : PointedMorphism A B) (β : PointedMorphism B C') :
    IsExactPointedPair (liftPointedMorphism.{u, w} α) (liftPointedMorphism.{u, w} β) ↔
      IsExactPointedPair α β := by
  let : (lift.{u, w}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  constructor
  · rintro ⟨K, αBar, hFac, hEpi⟩
    let hK : KernelSquare β := descendKernelSquare K
    let αBar' : Edge A.obj hK.obj := descendEdge αBar
    refine ⟨hK, αBar', ?_, ?_⟩
    · apply (homMk_liftEdge_comp_eq_iff αBar' hK.inclusion α.edge).1
      have h1 : liftEdge.{u, w} αBar' = αBar := Edge.ext rfl
      have h2 : liftEdge.{u, w} hK.inclusion = K.inclusion := Edge.ext rfl
      rw [h1, h2]
      exact hFac
    · rw [← isEffectiveEpimorphism_liftEdge_iff.{u, w}, liftEdge_descendEdge]
      exact hEpi
  · rintro ⟨K, αBar, hFac, hEpi⟩
    exact ⟨liftKernelSquare.{u, w} K, liftEdge.{u, w} αBar,
      (homMk_liftEdge_comp_eq_iff _ _ _).2 hFac,
      (isEffectiveEpimorphism_liftEdge_iff.{u, w} αBar).2 hEpi⟩

/-- Descend exactness from `PresheafAmbient.presheaves.{u, w} A` to
`printedPresheaves A = functorSimplicialSet ((SSet.uliftFunctor.{u+1, u}).obj A.op) spaces.{u}`:
a pointed pair in `PresheafAmbient.presheaves.{u, w} A` is exact iff its descent in
`printedPresheaves A` is exact. -/
theorem isExactPointedPair_presheafAmbient_iff (A : SSet.{u})
    {t : (PresheafAmbient.presheaves.{u, w} A) _⦋0⦌}
    {X Y Z : PointedVertex (PresheafAmbient.presheaves.{u, w} A) t}
    (α : PointedMorphism X Y) (β : PointedMorphism Y Z) :
    IsExactPointedPair α β ↔
      IsExactPointedPair (descendPointedMorphism α) (descendPointedMorphism β) := by
  let : (printedPresheaves A).Quasicategory := inferInstance
  have hα : liftPointedMorphism.{u + 1, w} (descendPointedMorphism α) = α := by
    cases X; cases Y; cases α; rfl
  have hβ : liftPointedMorphism.{u + 1, w} (descendPointedMorphism β) = β := by
    cases Y; cases Z; cases β; rfl
  rw [← isExactPointedPair_lift_iff.{u + 1, w}, hα, hβ]

/-- Pointwise exactness criterion in `PresheafAmbient.presheaves.{u, w} A`:
if the descended kernel factorization in `printedPresheaves A` evaluates to a
point-surjective map in `spaces.{u}` at every vertex `a : A₀`,
then the pointed pair `(α, β)` is exact in `PresheafAmbient.presheaves.{u, w} A`. -/
theorem isExactPointedPair_presheafAmbient_of_pointwise_pointSurjective
    (A : SSet.{u})
    {t : (PresheafAmbient.presheaves.{u, w} A) _⦋0⦌}
    {X Y Z : PointedVertex (PresheafAmbient.presheaves.{u, w} A) t}
    (α : PointedMorphism X Y) (β : PointedMorphism Y Z)
    (K : KernelSquare (descendPointedMorphism β))
    (αBar : Edge (descendPointedVertex X).obj K.obj)
    (hFac : HomotopyCategory.homMk αBar ≫ HomotopyCategory.homMk K.inclusion =
      HomotopyCategory.homMk (descendPointedMorphism α).edge)
    (hSurj : ∀ a : A _⦋0⦌,
      PointSurjective (αBar.map (evalAtVertex (ULift.up (opObjEquiv.symm a)) spaces.{u}))) :
    IsExactPointedPair α β := by
  rw [isExactPointedPair_presheafAmbient_iff]
  refine isExactPointedPair_functorSpaces_of_pointwise_pointSurjective _ _ K αBar hFac fun s ↦ ?_
  obtain ⟨s', rfl⟩ := ULift.up_surjective s
  obtain ⟨a, rfl⟩ := opObjEquiv.symm.surjective s'
  exact hSurj a

end UniverseLift

end

end HigherToposTheory.RelativeHomotopyBoundary
