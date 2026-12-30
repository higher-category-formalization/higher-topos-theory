module

public import HigherToposTheory.Chapter5.SaturatedOrdinaryNerve
public import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import all HigherToposTheory.Chapter5.SaturatedOrdinaryNerve
import all HigherToposTheory.Chapter6.OrdinarySimplicialObjects
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity

/-!
# Cobase change in the ordinary nerve

The pushout clause used in HTT Remark 5.5.5.4 concerns the edge of the
simplicial arrow category attached to the given ordinary commutative square.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

open CechShiftedSquares (edgeFunctor yonedaEquiv_symm_mk₁
  squarePosetToProd tensorHom_isoNerve_comp_nerveProdComparison)
open LeanFormalizations.Quasicategories

universe u w

noncomputable section

variable {C : Type u} [SmallCategory C]

/-- The edge of the simplicial arrow category associated to an ordinary square. -/
def ordinaryArrowNerveEdge {f g : Arrow C} (s : f ⟶ g) :
    (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve C) :=
  nerveEdge s ≫ ordinaryArrowNerveComparison C

/-- The ordinary square in interval coordinates: first the arrow parameter,
then the parameter of the natural transformation. -/
@[expose] def ordinaryArrowSquareFunctor {f g : Arrow C} (s : f ⟶ g) : SquarePoset.{u} ⥤ C :=
  squarePosetToProd ⋙
    (𝟭 (ULift.{u} (Fin 2))).prod (edgeFunctor s ⋙ ordinaryArrowDiagram C) ⋙
    ordinaryDiagramEvaluation (ULift.{u} (Fin 2)) C

/-- The uncurried simplicial square really is the nerve of ordinary evaluation. -/
theorem uncurry_ordinaryArrowNerveEdge {f g : Arrow C} (s : f ⟶ g) :
    uncurry (ordinaryArrowNerveEdge s) =
      squareIsoNerve.hom ≫ nerveMap (ordinaryArrowSquareFunctor s) := by
  let e := (stdSimplex.isoNerve.{u} 1).hom
  let F := edgeFunctor s ⋙ ordinaryArrowDiagram C
  unfold ordinaryArrowNerveEdge ordinaryArrowNerveComparison ordinaryArrowNerveIso
  change uncurry (nerveEdge s ≫ nerveMap (ordinaryArrowDiagram C) ≫
    ((nerveFunctorCategoryIso (ULift.{u} (Fin 2)) C).hom ≫ (pre e).app (nerve C))) = _
  simp only [nerveFunctorCategoryIso_hom]
  rw [← Category.assoc (nerveMap _) _ ((pre e).app (nerve C)),
    ← Category.assoc (nerveEdge s) _ ((pre e).app (nerve C)), uncurry_pre_app,
    ← Category.assoc (nerveEdge s) (nerveMap _) _, uncurry_natural_left,
    uncurry_nerveFunctorCategoryComparison]
  have hEdge : nerveEdge s ≫ nerveMap (ordinaryArrowDiagram C) = e ≫ nerveMap F := by
    rw [show nerveEdge s = e ≫ nerveMap (edgeFunctor s) from yonedaEquiv_symm_mk₁ s,
      Category.assoc, ← nerveMap_comp']
  rw [hEdge]
  simp only [Category.assoc, whiskerLeft_comp]
  rw [← tensorHom_def_assoc, ← id_tensorHom]
  rw [← nerveMap_id' (C := ULift.{u} (Fin 2)),
    ← Category.assoc (nerveMap _ ⊗ₘ nerveMap _), nerveProdComparison_natural,
    ← Category.assoc (e ⊗ₘ e), ← Category.assoc (e ⊗ₘ e), tensorHom_isoNerve_comp_nerveProdComparison]
  simp only [ordinaryArrowSquareFunctor, nerveMap_comp', Category.assoc]
  rfl


private def spanInSquare : SpanPoset.{u} ⥤ SquarePoset.{u} where
  obj p := ⟨p.down.1⟩
  map h := homOfLE (leOfHom h : _)

private def squareTop : SquarePoset.{u} := ⟨(1, 1)⟩

private lemma le_squareTop (p : SquarePoset.{u}) : p ≤ squareTop := by
  exact ⟨Fin.le_last _, Fin.le_last _⟩

private def squareCocone (G : SquarePoset.{u} ⥤ C) : Cocone (spanInSquare ⋙ G) where
  pt := G.obj squareTop
  ι.app p := G.map (homOfLE (le_squareTop (spanInSquare.obj p)))
  ι.naturality {p q} h := by
    simp only [Functor.comp_map, Functor.const, Category.comp_id, ← Functor.map_comp]
    congr 1

private def spanConeReindex :
    simplicialJoin (Λ[2, 0] : SSet.{u}) Δ[0] ⟶ simplicialJoin (nerve SpanPoset.{u}) Δ[0] :=
  simplicialJoinBifunctor.map (horn20IsoNerveSpan.hom ×ₘ 𝟙 (Δ[0] : SSet.{u}))

open scoped CategoryTheory.Join

private def pointToDiscrete : pointCategory.{u} ⥤ Discrete PUnit.{u + 1} where
  obj _ := ⟨PUnit.unit⟩
  map _ := 𝟙 _

private def spanJoinToSquare : SpanPoset.{u} ⋆ Discrete PUnit.{u + 1} ⥤ SquarePoset.{u} :=
  Join.mkFunctor spanInSquare ((Functor.const _).obj squareTop)
    { app := fun (p, _) ↦ homOfLE (le_squareTop (spanInSquare.obj p))
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private lemma joinSpanNerveIsoSquare_hom :
    joinSpanNerveIsoSquare.{u}.hom = nerveMap spanJoinToSquare.{u} := by
  change nerveMap _ = nerveMap _
  congr 1
  exact CategoryTheory.Functor.ext (fun p ↦ by cases p <;> rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem squareCocone_nerve (G : SquarePoset.{u} ⥤ C) :
    horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom ≫ nerveMap G =
      spanConeReindex ≫ nerveCoconeDiagram (squareCocone G) := by
  dsimp only [horn20RightConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  simp only [Iso.prod_hom, Category.assoc, Iso.inv_hom_id_assoc, joinSpanNerveIsoSquare_hom]
  have hPoint : stdZeroIsoNerveDiscretePUnit.{u}.hom =
      (stdSimplex.isoNerve.{u} 0).hom ≫ nerveMap pointToDiscrete.{u} := rfl
  rw [hPoint]
  have hJoin := nerveJoinIso_naturality (𝟭 SpanPoset.{u}) pointToDiscrete.{u}
  rw [nerveMap_id'] at hJoin
  have hJoin' : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (nerve SpanPoset.{u}) ×ₘ nerveMap pointToDiscrete.{u}) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso _ _).inv =
      (LeanFormalizations.Quasicategories.nerveJoinIso _ _).inv ≫
        nerveMap (Join.mapPair (𝟭 SpanPoset.{u}) pointToDiscrete.{u}) := by
    apply (cancel_epi (LeanFormalizations.Quasicategories.nerveJoinIso
      SpanPoset.{u} pointCategory.{u}).hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← hJoin, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hReindex : simplicialJoinBifunctor.map (horn20IsoNerveSpan.hom ×ₘ
      ((stdSimplex.isoNerve.{u} 0).hom ≫ nerveMap pointToDiscrete.{u})) =
      spanConeReindex ≫ simplicialJoinBifunctor.map
        (𝟙 (nerve SpanPoset.{u}) ×ₘ (stdSimplex.isoNerve.{u} 0).hom) ≫
        simplicialJoinBifunctor.map (𝟙 (nerve SpanPoset.{u}) ×ₘ nerveMap pointToDiscrete.{u}) := by
    unfold spanConeReindex
    rw [simplicialJoin_map_comp_map, simplicialJoin_map_comp_map]
    simp only [Category.comp_id, Category.id_comp]
  rw [hReindex]
  simp only [Category.assoc]
  apply congrArg (spanConeReindex ≫ ·)
  have hFunctor : Join.mapPair (𝟭 SpanPoset.{u}) pointToDiscrete.{u} ⋙ spanJoinToSquare ⋙ G =
      coconeJoinExtension ((Functor.const pointCategory.{u}).obj (squareCocone G)) := by
    refine CategoryTheory.Functor.hext (fun p ↦ by cases p <;> rfl) ?_
    rintro (p | p) (q | q) h
    · exact heq_of_eq rfl
    · exact heq_of_eq rfl
    · exact (h : PEmpty).elim
    · apply heq_of_eq
      change G.map (𝟙 _) = 𝟙 _
      exact G.map_id _
  have hJoinBook : simplicialJoinBifunctor.map
        (𝟙 (nerve SpanPoset.{u}) ×ₘ nerveMap pointToDiscrete.{u}) ≫
      (nerveJoinIso _ _).inv = (nerveJoinIso _ _).inv ≫
        nerveMap (Join.mapPair (𝟭 SpanPoset.{u}) pointToDiscrete.{u}) := hJoin'
  rw [← Category.assoc (simplicialJoinBifunctor.map (_ ×ₘ nerveMap pointToDiscrete.{u})),
    hJoinBook]
  simp only [Category.assoc]
  rw [← Category.assoc (nerveMap (Join.mapPair _ _)), nerveMap_comp',
    nerveMap_comp', Functor.assoc, hFunctor]
  have hCoconeBook : simplicialJoinBifunctor.map
        (𝟙 (nerve SpanPoset.{u}) ×ₘ (stdSimplex.isoNerve.{u} 0).inv) ≫
      nerveCoconeDiagram (squareCocone G) =
      (nerveJoinIso SpanPoset.{u} pointCategory.{u}).inv ≫
        nerveMap (coconeJoinExtension ((Functor.const pointCategory.{u}).obj (squareCocone G))) :=
    nerveCoconeDiagram_on_join (squareCocone G)
  rw [← hCoconeBook, ← Category.assoc, simplicialJoin_map_comp_map, Category.id_comp,
    Iso.hom_inv_id, simplicialJoin_map_id, Category.id_comp]

private theorem spanCoconeTriangle_left (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) :
    stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫ spanCoconeTriangle leg =
      leg ≫ LeanFormalizations.Quasicategories.simplicialJoinInl Λ[2, 0] Δ[0] := by
  rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, Category.assoc]
  change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[1] Δ[0] ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (leg ×ₘ 𝟙 Δ[0]) = _
  rw [Iso.hom_inv_id_assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality]

private theorem spanCoconeTriangle_right (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) :
    stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫ spanCoconeTriangle leg =
      LeanFormalizations.Quasicategories.simplicialJoinInr Λ[2, 0] Δ[0] := by
  rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, Category.assoc]
  change LeanFormalizations.Quasicategories.simplicialJoinInr Δ[1] Δ[0] ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (leg ×ₘ 𝟙 Δ[0]) = _
  rw [Iso.hom_inv_id_assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]

private theorem triangle_eq_of_blocks {a b : (Δ[2] : SSet.{u}) ⟶ nerve SquarePoset.{u}}
    (hl : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫ a =
      stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫ b)
    (hr : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫ a =
      stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫ b) : a = b := by
  have hObj {n : ℕ} (j : Fin (n + 1)) (e : ⦋n⦌ ⟶ ⦋2⦌)
      (k : (Δ[2] : SSet.{u}) ⟶ nerve SquarePoset.{u}) :
      (SSet.yonedaEquiv (stdSimplex.map e ≫ k)).obj j =
        (SSet.yonedaEquiv k).obj (e.toOrderHom j) := by
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply k, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_map, SSet.yonedaEquiv_symm_app_objEquiv_symm]
    rfl
  have hLeft (j : Fin 2) := congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ nerve SquarePoset.{u} ↦ (SSet.yonedaEquiv k).obj j) hl
  have hRight := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ nerve SquarePoset.{u} ↦ (SSet.yonedaEquiv k).obj (0 : Fin 1)) hr
  simp only [hObj] at hLeft hRight
  apply SSet.yonedaEquiv.injective
  refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases j
  · exact hLeft 0
  · exact hLeft 1
  · exact hRight

private abbrev bookSpanTriangle (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) :
    Δ[2] ⟶ simplicialJoin (Λ[2, 0] : SSet.{u}) Δ[0] := spanCoconeTriangle leg

private theorem arrowCoherentPushoutShape :
    fiberCofiberSquareShapeIso.{u}.inv ≫ cospanConeProductIso.hom ≫
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom = horn20RightConeIsoSquare.hom := by
  apply isPushout_spanCocone.hom_ext
  · have h : spanCoconeTriangle SSet.horn₂₀.ι₀₁ ≫ fiberCofiberSquareShapeIso.inv =
        cospanConeTriangle SSet.horn₂₂.ι₀₂ := by
      rw [← fiberCofiberSquareShapeIso_first_triangle, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [← Category.assoc, h, ← Category.assoc, cospanConeProductIso_triangleZero]
    apply (cancel_mono squareIsoNerve.hom).mp
    change _ = (bookSpanTriangle SSet.horn₂₀.ι₀₁ ≫ horn20RightConeIsoSquare.hom) ≫
      squareIsoNerve.hom
    have hl : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫
        bookSpanTriangle SSet.horn₂₀.ι₀₁ = SSet.horn₂₀.ι₀₁ ≫ simplicialJoinInl Λ[2, 0] Δ[0] :=
      spanCoconeTriangle_left _
    have hr : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫
        bookSpanTriangle SSet.horn₂₀.ι₀₁ = simplicialJoinInr Λ[2, 0] Δ[0] :=
      spanCoconeTriangle_right _
    apply triangle_eq_of_blocks
    · simp only [Category.assoc]
      rw [← Category.assoc _ (bookSpanTriangle _), hl, Category.assoc,
        horn20RightConeIsoSquare_hom_inl]
      apply SSet.yonedaEquiv.injective
      refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases j <;> rfl
    · simp only [Category.assoc]
      rw [← Category.assoc _ (bookSpanTriangle _), hr, horn20RightConeIsoSquare_hom_inr]
      apply SSet.yonedaEquiv.injective
      refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases j
      rfl
  · have h : spanCoconeTriangle SSet.horn₂₀.ι₀₂ ≫ fiberCofiberSquareShapeIso.inv =
        cospanConeTriangle SSet.horn₂₂.ι₁₂ := by
      rw [← fiberCofiberSquareShapeIso_second_triangle, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [← Category.assoc, h, ← Category.assoc, cospanConeProductIso_triangleOne]
    apply (cancel_mono squareIsoNerve.hom).mp
    change _ = (bookSpanTriangle SSet.horn₂₀.ι₀₂ ≫ horn20RightConeIsoSquare.hom) ≫
      squareIsoNerve.hom
    have hl : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫
        bookSpanTriangle SSet.horn₂₀.ι₀₂ = SSet.horn₂₀.ι₀₂ ≫ simplicialJoinInl Λ[2, 0] Δ[0] :=
      spanCoconeTriangle_left _
    have hr : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫
        bookSpanTriangle SSet.horn₂₀.ι₀₂ = simplicialJoinInr Λ[2, 0] Δ[0] :=
      spanCoconeTriangle_right _
    apply triangle_eq_of_blocks
    · simp only [Category.assoc]
      rw [← Category.assoc _ (bookSpanTriangle _), hl, Category.assoc,
        horn20RightConeIsoSquare_hom_inl]
      apply SSet.yonedaEquiv.injective
      refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases j <;> rfl
    · simp only [Category.assoc]
      rw [← Category.assoc _ (bookSpanTriangle _), hr, horn20RightConeIsoSquare_hom_inr]
      apply SSet.yonedaEquiv.injective
      refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases j
      rfl

private theorem arrowCoherentPushoutSquare_ordinaryArrowNerveEdge {f g : Arrow C} (s : f ⟶ g) :
    arrowCoherentPushoutSquare (ordinaryArrowNerveEdge s) =
      spanConeReindex ≫ nerveCoconeDiagram (squareCocone (ordinaryArrowSquareFunctor s)) := by
  rw [arrowCoherentPushoutSquare, arrowCoherentSquare_eq, uncurry_ordinaryArrowNerveEdge,
    ← Category.assoc (β_ (Δ[1] : SSet.{u}) Δ[1]).hom]
  calc
    _ = (fiberCofiberSquareShapeIso.inv ≫ cospanConeProductIso.hom ≫
        (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫
        squareIsoNerve.hom ≫ nerveMap (ordinaryArrowSquareFunctor s) := by
          simp only [Category.assoc]
          rfl
    _ = _ := by
      have h := congrArg (fun k : simplicialJoin (Λ[2, 0] : SSet.{u}) Δ[0] ⟶ Δ[1] ⊗ Δ[1] ↦
        k ≫ squareIsoNerve.hom ≫ nerveMap (ordinaryArrowSquareFunctor s)) arrowCoherentPushoutShape
      exact h.trans (squareCocone_nerve _)

private theorem isColimitDiagram_ordinaryArrowNerveEdge_iff {f g : Arrow C} (s : f ⟶ g) :
    IsColimitDiagram (arrowCoherentPushoutSquare (ordinaryArrowNerveEdge s)) ↔
      Nonempty (IsColimit (squareCocone (ordinaryArrowSquareFunctor s))) := by
  have h := isColimitDiagram_iff_of_iso horn20IsoNerveSpan
    (nerveCoconeDiagram (squareCocone (ordinaryArrowSquareFunctor s)))
  change IsColimitDiagram (nerveCoconeDiagram (squareCocone (ordinaryArrowSquareFunctor s))) ↔
    IsColimitDiagram (spanConeReindex ≫ nerveCoconeDiagram (squareCocone (ordinaryArrowSquareFunctor s))) at h
  rw [arrowCoherentPushoutSquare_ordinaryArrowNerveEdge]
  exact h.symm.trans (isColimitDiagram_nerveCoconeDiagram_iff _)

private def spanOrigin : SpanPoset.{u} := ⟨⟨(0, 0), by decide⟩⟩
private def spanHorizontal : SpanPoset.{u} := ⟨⟨(1, 0), by decide⟩⟩
private def spanVertical : SpanPoset.{u} := ⟨⟨(0, 1), by decide⟩⟩

private def spanToHorizontal : spanOrigin.{u} ⟶ spanHorizontal.{u} :=
  homOfLE ⟨by decide, by decide⟩

private def spanToVertical : spanOrigin.{u} ⟶ spanVertical.{u} :=
  homOfLE ⟨by decide, by decide⟩

private def squareCoconeIsColimit (G : SquarePoset.{u} ⥤ C)
    (h : IsPushout ((spanInSquare ⋙ G).map spanToVertical)
      ((spanInSquare ⋙ G).map spanToHorizontal)
      ((squareCocone G).ι.app spanVertical) ((squareCocone G).ι.app spanHorizontal)) :
    IsColimit (squareCocone G) := by
  refine {
    desc := fun c ↦ h.desc (c.ι.app spanVertical) (c.ι.app spanHorizontal)
      ((c.w spanToVertical).trans (c.w spanToHorizontal).symm)
    fac := ?_
    uniq := ?_ }
  · intro c p
    have hv := h.inl_desc (c.ι.app spanVertical) (c.ι.app spanHorizontal)
      ((c.w spanToVertical).trans (c.w spanToHorizontal).symm)
    have hh := h.inr_desc (c.ι.app spanVertical) (c.ι.app spanHorizontal)
      ((c.w spanToVertical).trans (c.w spanToHorizontal).symm)
    have h0 : (squareCocone G).ι.app spanOrigin ≫
        h.desc (c.ι.app spanVertical) (c.ι.app spanHorizontal)
          ((c.w spanToVertical).trans (c.w spanToHorizontal).symm) = c.ι.app spanOrigin := by
      rw [← (squareCocone G).w spanToVertical, Category.assoc, hv, c.w]
    rcases p with ⟨⟨⟨i, j⟩, hp⟩⟩
    fin_cases i <;> fin_cases j
    · exact h0
    · exact hv
    · exact hh
    · exact (hp rfl).elim
  · intro c m hm
    exact h.hom_ext ((hm spanVertical).trans (h.inl_desc _ _ _).symm)
      ((hm spanHorizontal).trans (h.inr_desc _ _ _).symm)

private theorem ordinaryArrowNerveEdge_endpoint {f g : Arrow C} (s : f ⟶ g) (i : Fin 2) :
    (ordinaryArrowNerveEdge s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      (ordinaryArrowNerveComparison C).app (op ⦋0⦌)
        (nerveVertex ((edgeFunctor s).obj ⟨i⟩)) := by
  fin_cases i <;> rfl

/-- The ordinary morphisms belonging to a saturated class of the nerve are closed
under cobase change (the pushout clause used in HTT Remark 5.5.5.4). -/
theorem IsSaturated.ordinaryNerveMorphismProperty_isStableUnderCobaseChange
    {S : Set ((Δ[1] : SSet.{u}) ⟶ nerve C)} (hS : IsSaturated.{u, w} S) :
    (ordinaryNerveMorphismProperty S).IsStableUnderCobaseChange := by
  constructor
  intro A A' B B' f g f' g' h hf
  let s : Arrow.mk f ⟶ Arrow.mk f' := Arrow.homMk g g' h.w
  let G := ordinaryArrowSquareFunctor s
  have hG : IsPushout ((spanInSquare ⋙ G).map spanToVertical)
      ((spanInSquare ⋙ G).map spanToHorizontal)
      ((squareCocone G).ι.app spanVertical) ((squareCocone G).ι.app spanHorizontal) := by
    have h₁ : (spanInSquare ⋙ G).map spanToVertical = g := by
      change (𝟙 A) ≫ g = g
      simp
    have h₂ : (spanInSquare ⋙ G).map spanToHorizontal = f := by
      change f ≫ 𝟙 A' = f
      simp
    have h₃ : (squareCocone G).ι.app spanVertical = f' := by
      change f' ≫ 𝟙 B' = f'
      simp
    have h₄ : (squareCocone G).ι.app spanHorizontal = g' := by
      change (𝟙 A') ≫ g' = g'
      simp
    rw [h₁, h₂, h₃, h₄]
    exact h
  have hc := (isColimitDiagram_ordinaryArrowNerveEdge_iff s).2 ⟨squareCoconeIsColimit G hG⟩
  change nerveEdge f ∈ S at hf
  change nerveEdge f' ∈ S
  have hsrc : edgeOfArrowVertex ((ordinaryArrowNerveEdge s).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) = nerveEdge f := by
    rw [ordinaryArrowNerveEdge_endpoint]
    change edgeOfArrowVertex ((ordinaryArrowNerveComparison C).app (op ⦋0⦌)
      (nerveVertex (Arrow.mk f))) = nerveEdge f
    rw [ordinaryArrowNerveComparison_vertex, edgeOfArrowVertex_arrowVertex]
  have htgt : edgeOfArrowVertex ((ordinaryArrowNerveEdge s).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1)) = nerveEdge f' := by
    rw [ordinaryArrowNerveEdge_endpoint]
    change edgeOfArrowVertex ((ordinaryArrowNerveComparison C).app (op ⦋0⦌)
      (nerveVertex (Arrow.mk f'))) = nerveEdge f'
    rw [ordinaryArrowNerveComparison_vertex, edgeOfArrowVertex_arrowVertex]
  rw [← htgt]
  exact hS.pushout hc (hsrc.symm ▸ hf)

end

end HigherToposTheory
