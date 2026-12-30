module

public import HigherToposTheory.Chapter3.LeftConeClassifierReduction
public import HigherToposTheory.Chapter3.LeftConeStrictificationModel
public import HigherToposTheory.Chapter3.LeftConeDerivedComparison
public import HigherToposTheory.Chapter3.LeftConeCartesianRestriction
import all HigherToposTheory.Chapter4.CatInfinityMarkedModel
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter3.MarkedMappingSpaces
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter3.LeftConeDerivedComparison
import all HigherToposTheory.Chapter3.LeftConeStrictificationModel

/-!
# Detecting limits in `Cat∞ᵒᵖ` by marked Cartesian equivalences (HTT Proposition 3.3.4.2)

[HTT Proposition 3.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=236)
(April 9, 2017, printed pp. 218–219). Let `K` be an arbitrary simplicial set,
`p : X̄ ⟶ K◁` a Cartesian fibration classified by `χ : (K◁)↑ ⟶ Cat∞ᵒᵖ`, and
`X = X̄ ×_{K◁} K`. The following three conditions are equivalent:
1. `χ` is a limit diagram (`ClassifierLeftConeIsLimit χ`);
2. the inclusion `X♮ ⊆ X̄♮` is a Cartesian equivalence in `(Set⁺_Δ)/K◁`
   (`MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion p hp)`);
3. the inclusion `X♮ ⊆ X̄♮` is a Cartesian equivalence in `Set⁺_Δ`
   (`MarkedSSet.absoluteCartesianEquivalences (MarkedSSet.naturalBaseChangeMap ...)`).

## Assembly

The equivalence `(2) ⇔ (3)` is proved in `LeftConeCartesianRestriction`.
For `(1) ⇔ (2)`, `LeftConeClassifierReduction` reduces `K` to `N(I)` for a
small category `I` via a left cofinal map `N(I) ⟶ K` (Proposition 4.2.3.14),
and `LeftConeStrictificationModel` replaces `(p', χ')` over `N(I)◁` by the
marked unstraightening and classifying nerve `leftConeStrictNerve F hF` of a
strict contravariant quasicategory diagram `F : (OrdinaryLeftCone I)ᵒᵖ ⥤ SSet.{u}`.
`LeftConeDerivedComparison` proves `(1) ⇔ (2)` for the ambient model nerve
`leftConeAmbientNerve` and `leftConeUnstraighteningProjection` of any pointwise
fibrant diagram `(LeftConeCat I)ᵒᵖ ⥤ MarkedSSet.{u}` via Theorem 4.2.4.1 and
Theorem 3.2.0.1.

This file identifies the two strict left-cone constructions:
- `leftConeStrictNerve_eq_leftConeAmbientNerve`: for every strict contravariant
  quasicategory diagram `F : (OrdinaryLeftCone I)ᵒᵖ ⥤ SSet.{u}`, the classifying
  nerve `leftConeStrictNerve F hF` from `LeftConeStrictificationModel` is
  strictly equal to `leftConeAmbientNerve` of its naturally marked diagram from
  `LeftConeDerivedComparison`;
- `discreteNaturalMarkedPresheafIsoFunctor`: the two enriched discrete marked
  presheaf constructions agree up to canonical isomorphism, hence their marked
  unstraightenings are isomorphic over `N(I)◁`.

Composing these with the reduction, strictification, derived-functor comparison,
and `(2) ⇔ (3)` yields the unconditional proof of HTT Proposition 3.3.4.2.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory EnrichedOrdinaryCategory
  HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Strict comparison of `strictQuasicategoryDiagramNerve` and `bifibrantDiagramNerve` -/

section DiagramNerveComparison

private abbrev UL := SSet.uliftFunctor.{u + 1, u}

private theorem liftExp_curry' {X Y : SSet.{u}} (f : X ⟶ Y) :
    Functor.LaxMonoidal.ε UL ≫ UL.map (MonoidalClosed.curry' f) ≫
        simplicialULiftExpComparison.{u, u + 1} X Y =
      MonoidalClosed.curry' (UL.map f) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp, ← uncurry_eq,
    MonoidalClosed.curry', MonoidalClosed.curry', uncurry_curry, uncurry_curry, Functor.map_comp,
    Functor.LaxMonoidal.right_unitality_assoc]

private theorem sharpEnrichment_eHomEquiv_smallHomInclusion (C D : SmallQuasicategory.{u})
    (f : CatInfinityMarkedModel.markedValue C ⟶ CatInfinityMarkedModel.markedValue D) :
    letI : EnrichedOrdinaryCategory SSet.{u} MarkedSSet.SharpEnrichment.{u} :=
      CatInfinityMarkedModel.sharpEnrichedOrdinaryCategory
    @eHomEquiv SSet.{u} _ _ MarkedSSet.SharpEnrichment.{u} _ _
        (CatInfinityMarkedModel.markedValue C) (CatInfinityMarkedModel.markedValue D) f ≫
        CatInfinityMarkedModel.smallHomInclusion C D =
      MonoidalClosed.curry' f.hom := by
  let : EnrichedOrdinaryCategory SSet.{u} MarkedSSet.SharpEnrichment.{u} :=
    CatInfinityMarkedModel.sharpEnrichedOrdinaryCategory
  change (MarkedSSet.sharpHomEquivMarkedCore (𝟙_ SSet.{u}) _ (MonoidalClosed.curry' f)) ≫
      (MarkedSSet.sharpMap (CatInfinityMarkedModel.markedValue C)
        (CatInfinityMarkedModel.markedValue D)).ι ≫
      (MarkedSSet.ihomSubcomplex (CatInfinityMarkedModel.markedValue C)
        (CatInfinityMarkedModel.markedValue D)).ι = _
  rw [← Category.assoc]
  have h1 : (MarkedSSet.sharpHomEquivMarkedCore (𝟙_ SSet.{u}) _ (MonoidalClosed.curry' f)) ≫
      (MarkedSSet.sharpMap (CatInfinityMarkedModel.markedValue C)
        (CatInfinityMarkedModel.markedValue D)).ι = (MonoidalClosed.curry' f).hom := rfl
  rw [h1]
  exact MarkedSSet.curryHom_hom_ι ((ρ_ (CatInfinityMarkedModel.markedValue C)).hom ≫ f)

private theorem homPointEquiv_comp_homIso (C D : SmallQuasicategory.{u}) (f : C.1 ⟶ D.1) :
    letI : EnrichedOrdinaryCategory SSet.{u} MarkedSSet.SharpEnrichment.{u} :=
      CatInfinityMarkedModel.sharpEnrichedOrdinaryCategory
    let fM : CatInfinityMarkedModel.markedValue C ⟶ CatInfinityMarkedModel.markedValue D :=
      ⟨f, fun {_} he ↦ letI := C.2; letI := D.2; MarkedSSet.comp_mem_naturalOverPoint f he⟩
    catInfinity.homPointEquiv C D f ≫ (CatInfinityMarkedModel.homIso C D).hom =
      Functor.LaxMonoidal.ε UL ≫ UL.map (@eHomEquiv SSet.{u} _ _ MarkedSSet.SharpEnrichment.{u} _ _
        (CatInfinityMarkedModel.markedValue C) (CatInfinityMarkedModel.markedValue D) fM) := by
  let : EnrichedOrdinaryCategory SSet.{u} MarkedSSet.SharpEnrichment.{u} :=
    CatInfinityMarkedModel.sharpEnrichedOrdinaryCategory
  let fM : CatInfinityMarkedModel.markedValue C ⟶ CatInfinityMarkedModel.markedValue D :=
    ⟨f, fun {_} he ↦ let := C.2; let := D.2; MarkedSSet.comp_mem_naturalOverPoint f he⟩
  have : Mono (CatInfinityMarkedModel.liftedSmallHomInclusion C D) :=
    CatInfinityMarkedModel.mono_liftedSmallHomInclusion C D
  apply (cancel_mono (CatInfinityMarkedModel.liftedSmallHomInclusion C D)).1
  rw [Category.assoc, CatInfinityMarkedModel.homIso_hom_inclusion,
    catInfinity.homPointEquiv_homInclusion]
  rw [CatInfinityMarkedModel.liftedSmallHomInclusion, Category.assoc,
    ← Category.assoc (UL.map _), ← Functor.map_comp]
  change _ = Functor.LaxMonoidal.ε UL ≫
    UL.map (@eHomEquiv SSet.{u} _ _ MarkedSSet.SharpEnrichment.{u} _ _
        (CatInfinityMarkedModel.markedValue C) (CatInfinityMarkedModel.markedValue D) fM ≫
      CatInfinityMarkedModel.smallHomInclusion C D) ≫ _
  rw [sharpEnrichment_eHomEquiv_smallHomInclusion C D fM]
  exact (liftExp_curry' f).symm

/-- The strict quasicategory diagram nerve of `G : A ⥤ SSet.{u}` transported
through `CatInfinityMarkedModel.nerveIso` agrees strictly with the
`bifibrantDiagramNerve` of its naturally marked diagram. -/
private theorem strictQuasicategoryDiagramNerve_comp_nerveIso_hom
    {A : Type u} [SmallCategory A]
    (G : A ⥤ SSet.{u}) (hG : ∀ a, (G.obj a).Quasicategory) :
    letI : ModelCategory MarkedSSet.{u} := canonicalAbsoluteMarkedModel.{u}
    letI : ModelCategory MarkedSSet.SharpEnrichment.{u} :=
      inferInstanceAs (ModelCategory MarkedSSet.{u})
    letI : EnrichedOrdinaryCategory SSet.{u} MarkedSSet.SharpEnrichment.{u} :=
      CatInfinityMarkedModel.sharpEnrichedOrdinaryCategory
    let hC := canonicalAbsoluteMarkedModel_cof.{u}
    let hFib := canonicalAbsoluteMarkedModel_fib.{u}
    let GM := RelativeNerve.relativeNerveEquivalenceMarkedDiagram G hG
    let hObj : ∀ a : A, IsCofibrant (GM.obj a) ∧ IsFibrant (GM.obj a) :=
      fun a ↦ ⟨CatInfinityMarkedModel.allCofibrant hC _,
        (hFib _).2 ⟨hG a, fun e ↦ by
          let := hG a
          exact MarkedSSet.mem_natural_iff_invStruct_terminal _
            (MarkedSSet.isCartesianFibration_toPoint (G.obj a)) stdSimplex.isTerminalObj₀ e⟩⟩
    RelativeNerve.strictQuasicategoryDiagramNerve G hG ≫
        (CatInfinityMarkedModel.nerveIso hC hFib).hom =
      bifibrantDiagramNerve (A := MarkedSSet.SharpEnrichment.{u})
        (pointwiseBifibrantDiagram (A := MarkedSSet.SharpEnrichment.{u}) GM hObj) := by
  let : ModelCategory MarkedSSet.{u} := canonicalAbsoluteMarkedModel.{u}
  let : ModelCategory MarkedSSet.SharpEnrichment.{u} :=
    inferInstanceAs (ModelCategory MarkedSSet.{u})
  let : EnrichedOrdinaryCategory SSet.{u} MarkedSSet.SharpEnrichment.{u} :=
    CatInfinityMarkedModel.sharpEnrichedOrdinaryCategory
  let hC := canonicalAbsoluteMarkedModel_cof.{u}
  let hFib := canonicalAbsoluteMarkedModel_fib.{u}
  let GM := RelativeNerve.relativeNerveEquivalenceMarkedDiagram G hG
  let hObj : ∀ a : A, IsCofibrant (GM.obj a) ∧ IsFibrant (GM.obj a) :=
    fun a ↦ ⟨CatInfinityMarkedModel.allCofibrant hC _,
      (hFib _).2 ⟨hG a, fun e ↦ by
        let := hG a
        exact MarkedSSet.mem_natural_iff_invStruct_terminal _
          (MarkedSSet.isCartesianFibration_toPoint (G.obj a)) stdSimplex.isTerminalObj₀ e⟩⟩
  apply SSet.hom_ext
  intro d
  rcases d with ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨c⟩
  refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) fun i j ↦ ?_
  rw [eqToHom_refl, Category.comp_id]
  by_cases hij : i.as.down ≤ j.as.down
  · let α : c.obj i.as.down ⟶ c.obj j.as.down := c.map (homOfLE hij)
    let X : SmallQuasicategory.{u} := ⟨G.obj (c.obj i.as.down), hG _⟩
    let Y : SmallQuasicategory.{u} := ⟨G.obj (c.obj j.as.down), hG _⟩
    have hR : ((bifibrantDiagramNerve (A := MarkedSSet.SharpEnrichment.{u})
        (pointwiseBifibrantDiagram (A := MarkedSSet.SharpEnrichment.{u}) GM hObj)).app
          (op ⦋n⦌) (ULift.up c)).map i j =
        toUnit _ ≫ Functor.LaxMonoidal.ε UL ≫
          UL.map (@eHomEquiv SSet.{u} _ _ MarkedSSet.SharpEnrichment.{u} _ _
            (CatInfinityMarkedModel.markedValue X) (CatInfinityMarkedModel.markedValue Y) (GM.map α)) := by
      change (ordinaryChainSimplex (c ⋙ pointwiseBifibrantDiagram (A := MarkedSSet.SharpEnrichment.{u})
        GM hObj ⋙ liftedBifibrantOrdinary.{u, u + 1, u} MarkedSSet.SharpEnrichment.{u})).map i j = _
      rw [ordinaryChainSimplex_map _ i j hij]
      congr 1
    have hpt : Functor.LaxMonoidal.ε UL ≫
          UL.map (@eHomEquiv SSet.{u} _ _ MarkedSSet.SharpEnrichment.{u} _ _
            (CatInfinityMarkedModel.markedValue X) (CatInfinityMarkedModel.markedValue Y) (GM.map α)) =
        catInfinity.homPointEquiv X Y (G.map α) ≫ (CatInfinityMarkedModel.homIso X Y).hom :=
      (homPointEquiv_comp_homIso X Y (G.map α)).symm
    rw [hR, hpt]
    apply SSet.hom_ext
    intro m
    apply ConcreteCategory.hom_ext
    intro p
    change (CatInfinityMarkedModel.homIso X Y).hom.app m
        ((catInfinity.homPointEquiv X Y (G.map
          (c.map (homOfLE (pathDownLE (i := i) (j := j) (p.obj 0)))))).app m PUnit.unit) =
      (CatInfinityMarkedModel.homIso X Y).hom.app m
        ((catInfinity.homPointEquiv X Y (G.map α)).app m PUnit.unit)
    congr 3
  · apply SSet.hom_ext
    intro m
    apply ConcreteCategory.hom_ext
    intro p
    exact (hij (pathDownLE (i := i) (j := j) (p.obj 0))).elim

end DiagramNerveComparison

/-! ### Section 2: Strict identification of `leftConeStrictNerve` and `leftConeAmbientNerve` -/

section LeftConeNerveComparison

variable {I : Type u} [SmallCategory I]

/-- The canonical isomorphism of categories `OrdinaryRightCone Iᵒᵖ ⥤ (LeftConeCat I)ᵒᵖ`
identifying the right cone on `Iᵒᵖ` with the opposite of the left cone on `I`. -/
@[expose] def rightConeOpToLeftConeOp (I : Type u) [SmallCategory I] :
    OrdinaryRightCone Iᵒᵖ ⥤ (LeftConeCat I)ᵒᵖ where
  obj
    | Join.left x => op (Join.right x.unop)
    | Join.right a => op (Join.left a)
  map {X Y} f :=
    match X, Y, f with
    | Join.left x, Join.left y, f =>
      Quiver.Hom.op (show Join.right y.unop ⟶ Join.right x.unop from ULift.up f.down.unop)
    | Join.right a, Join.right b, _ =>
      Quiver.Hom.op (show Join.left b ⟶ Join.left a from
        ULift.up (homOfLE (show b ≤ a from le_of_eq (Subsingleton.elim b a))))
    | Join.left x, Join.right a, _ => Quiver.Hom.op (Join.edge a x.unop)
    | Join.right _, Join.left _, f => PEmpty.elim f
  map_id X := by
    cases X with
    | left x => rfl
    | right a =>
      apply Quiver.Hom.unop_inj
      apply ULift.ext
      exact Subsingleton.elim _ _
  map_comp {X Y Z} f g := by
    cases X with
    | left x =>
      cases Y with
      | left y =>
        cases Z with
        | left z => rfl
        | right c => rfl
      | right b =>
        cases Z with
        | left z => exact PEmpty.elim g
        | right c => rfl
    | right a =>
      cases Y with
      | left y => exact PEmpty.elim f
      | right b =>
        cases Z with
        | left z => exact PEmpty.elim g
        | right c =>
          apply Quiver.Hom.unop_inj
          apply ULift.ext
          exact Subsingleton.elim _ _

private theorem uliftLeftConeIso_apex (K : SSet.{u}) :
    simplicialLeftConePoint.app ((SSet.uliftFunctor.{u + 1, u}).obj K) ≫
        (uliftLeftConeIso.{u, u + 1} K).inv =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConePoint.app K) := by
  rw [Iso.comp_inv_eq, Category.assoc]
  change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] ((SSet.uliftFunctor.{u + 1, u}).obj K) =
    (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
    ((SSet.uliftFunctor.{u + 1, u}).map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K) ≫
      (uliftJoinIso.{u, u + 1} Δ[0] K).hom) ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      ((uliftStdIso.{u, u + 1} ⦋0⦌).hom ×ₘ 𝟙 _)
  rw [uliftJoinIso_inl,
    LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private theorem simplicialLeftConeOpIso_inv_point (K : SSet.{u}) :
    simplicialRightConePoint.app K.op ≫ (simplicialLeftConeOpIso K).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialLeftConePoint.app K) := by
  rw [Iso.comp_inv_eq, Category.assoc]
  change LeanFormalizations.Quasicategories.simplicialJoinInr K.op Δ[0] =
    (stdSimplex.opIso ⦋0⦌).inv ≫
    (opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K) ≫
      (simplicialJoinOpIso Δ[0] K).hom) ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)
  rw [simplicialJoinOpIso_inl,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private theorem liftedRightConeIso_apex_op (I : Type u) [SmallCategory I] :
    simplicialRightConePoint.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Iᵒᵖ)) ≫
        (liftedRightConeIso.{u, u + 1} Iᵒᵖ).inv =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map
        (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex Iᵒᵖ)) : Δ[0] ⟶ _) := by
  rw [Iso.comp_inv_eq, Category.assoc, liftedRightConeIso, Iso.trans_hom, Functor.mapIso_hom,
    ← Category.assoc ((SSet.uliftFunctor.{u + 1, u}).map _), ← Functor.map_comp,
    OrdinaryRightCone.nerveIso_hom_apex]
  change _ = _ ≫ (SSet.uliftFunctor.{u + 1, u}).map
    (LeanFormalizations.Quasicategories.simplicialJoinInr (nerve Iᵒᵖ) Δ[0]) ≫ _
  rw [uliftJoinStdIso, Iso.trans_hom, ← Category.assoc ((SSet.uliftFunctor.{u + 1, u}).map _),
    uliftJoinIso_inr, Iso.eq_inv_comp]
  exact (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
    (𝟙 ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Iᵒᵖ))) (uliftStdIso.{u, u + 1} ⦋0⦌).hom).symm

private theorem rightConeOp_nerve_hom_ext (I : Type u) [SmallCategory I]
    (lhs rhs : nerve (AsSmall.{u + 1} (OrdinaryRightCone Iᵒᵖ)) ⟶
      nerve (AsSmall.{u + 1} (LeftConeCat I)ᵒᵖ))
    (hbase : nerveMap (AsSmall.down.{u, u, u + 1} ⋙ OrdinaryRightCone.incl Iᵒᵖ ⋙
        AsSmall.up.{u, u, u + 1}) ≫ lhs =
      nerveMap (AsSmall.down.{u, u, u + 1} ⋙ OrdinaryRightCone.incl Iᵒᵖ ⋙
        AsSmall.up.{u, u, u + 1}) ≫ rhs)
    (hapex : lhs.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (OrdinaryRightCone.apex Iᵒᵖ))) =
      rhs.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (OrdinaryRightCone.apex Iᵒᵖ))))
    (hrhs : rhs = (nerveAsSmallIso.{u, u, u + 1} (OrdinaryRightCone Iᵒᵖ)).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (rightConeOpToLeftConeOp I)) ≫
      (nerveAsSmallIso.{u, u, u + 1} (LeftConeCat I)ᵒᵖ).hom) :
    lhs = rhs := by
  have hobj (Z : AsSmall.{u + 1} (OrdinaryRightCone Iᵒᵖ)) :
      lhs.app (op ⦋0⦌) (nerveEquiv.symm Z) = rhs.app (op ⦋0⦌) (nerveEquiv.symm Z) := by
    rcases Z with ⟨Z⟩
    cases Z with
    | left x =>
      have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hbase (op ⦋0⦌))
        (nerveEquiv.symm (AsSmall.up.obj x))
      have heq : (nerveMap (AsSmall.down.{u, u, u + 1} ⋙ OrdinaryRightCone.incl Iᵒᵖ ⋙
            AsSmall.up.{u, u, u + 1})).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj x)) =
          nerveEquiv.symm ⟨Join.left x⟩ := ComposableArrows.ext₀ rfl
      simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, heq] using h0
    | right a =>
      have ha : a = ULift.up 0 := Subsingleton.elim a _
      subst ha
      exact hapex
  apply nerve_hom_ext
  intro X Y α
  rcases X with ⟨X⟩; rcases Y with ⟨Y⟩
  cases X with
  | left x =>
    cases Y with
    | left y =>
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hbase (op ⦋1⦌))
        (ComposableArrows.mk₁ (AsSmall.up.map α.down.down))
      have heq : (nerveMap (AsSmall.down.{u, u, u + 1} ⋙ OrdinaryRightCone.incl Iᵒᵖ ⋙
            AsSmall.up.{u, u, u + 1})).app (op ⦋1⦌)
            (ComposableArrows.mk₁ (AsSmall.up.map α.down.down)) =
          ComposableArrows.mk₁ α := nerveMap_app_mk₁ _ _
      simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, heq] using h1
    | right a =>
      have h0L : (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 0 =
          (rhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 0 := by
        have hL := ConcreteCategory.congr_hom
          (lhs.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (ComposableArrows.mk₁ α)
        have hR := ConcreteCategory.congr_hom
          (rhs.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (ComposableArrows.mk₁ α)
        exact congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0)
          (hL.symm.trans ((hobj _).trans hR))
      have h1L : (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 1 =
          (rhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 1 := by
        have hL := ConcreteCategory.congr_hom
          (lhs.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (ComposableArrows.mk₁ α)
        have hR := ConcreteCategory.congr_hom
          (rhs.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (ComposableArrows.mk₁ α)
        exact congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0)
          (hL.symm.trans ((hobj _).trans hR))
      refine ComposableArrows.ext₁ h0L h1L ?_
      have hsub : ∀ u v : (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).left ⟶
          (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).right, u = v := by
        intro u v
        have hR0 : (rhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 0 =
            AsSmall.up.obj (op (Join.right x.unop)) := by rw [hrhs]; rfl
        have hR1 : (rhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 1 =
            AsSmall.up.obj (op (Join.left a)) := by rw [hrhs]; rfl
        have hl : (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).left =
            AsSmall.up.obj (op (Join.right x.unop)) := h0L.trans hR0
        have hr : (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).right =
            AsSmall.up.obj (op (Join.left a)) := h1L.trans hR1
        generalize (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).left = L0 at hl u v
        generalize (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).right = R0 at hr u v
        subst hl hr
        apply ULift.ext
        apply Quiver.Hom.unop_inj
        exact Subsingleton.elim (α := Join.left a ⟶ Join.right x.unop) _ _
      exact hsub _ _
  | right a =>
    cases Y with
    | left y => exact PEmpty.elim α.down
    | right b =>
      have h0L : (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 0 =
          (rhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 0 := by
        have hL := ConcreteCategory.congr_hom
          (lhs.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (ComposableArrows.mk₁ α)
        have hR := ConcreteCategory.congr_hom
          (rhs.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (ComposableArrows.mk₁ α)
        exact congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0)
          (hL.symm.trans ((hobj _).trans hR))
      have h1L : (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 1 =
          (rhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 1 := by
        have hL := ConcreteCategory.congr_hom
          (lhs.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (ComposableArrows.mk₁ α)
        have hR := ConcreteCategory.congr_hom
          (rhs.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (ComposableArrows.mk₁ α)
        exact congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0)
          (hL.symm.trans ((hobj _).trans hR))
      refine ComposableArrows.ext₁ h0L h1L ?_
      have hsub : ∀ u v : (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).left ⟶
          (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).right, u = v := by
        intro u v
        have hR0 : (rhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 0 =
            AsSmall.up.obj (op (Join.left a)) := by rw [hrhs]; rfl
        have hR1 : (rhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).obj 1 =
            AsSmall.up.obj (op (Join.left b)) := by rw [hrhs]; rfl
        have hl : (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).left =
            AsSmall.up.obj (op (Join.left a)) := h0L.trans hR0
        have hr : (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).right =
            AsSmall.up.obj (op (Join.left b)) := h1L.trans hR1
        generalize (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).left = L0 at hl u v
        generalize (lhs.app (op ⦋1⦌) (ComposableArrows.mk₁ α)).right = R0 at hr u v
        subst hl hr
        apply ULift.ext
        apply Quiver.Hom.unop_inj
        apply ULift.ext
        exact Subsingleton.elim _ _
      exact hsub _ _

private theorem leftConeOp_doubleOp_cancel (I : Type u) [SmallCategory I] :
    opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (nerveDoubleOpIso (LeftConeCat I)).hom) ≫
      opFunctor.map (uliftOpIso.{u, u + 1} (nerve (LeftConeCat I)ᵒᵖ)).inv ≫
      opFunctorCompOpFunctorIso.hom.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (LeftConeCat I)ᵒᵖ)) =
      (uliftOpIso.{u, u + 1} (nerve (LeftConeCat I))).hom ≫
      (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso (LeftConeCat I)).inv := by
  ext d x
  cases d with | op d =>
  rcases d with ⟨n⟩
  change ULift.up _ = ULift.up _
  congr 1

private abbrev leftConeOpIsoL (I : Type u) [SmallCategory I] :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone Iᵒᵖ)) ≅
      (simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I))).op :=
  liftedRightConeIso.{u, u + 1} Iᵒᵖ ≪≫
    simplicialRightConeFunctor.mapIso
      (uliftOpIso.{u, u + 1} (nerve I) ≪≫
        (SSet.uliftFunctor.{u + 1, u}).mapIso (nerveOpIso I).symm).symm ≪≫
    (simplicialLeftConeOpIso ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I))).symm

private abbrev leftConeOpMapM (I : Type u) [SmallCategory I] :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone Iᵒᵖ)) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (LeftConeCat I)ᵒᵖ) :=
  (leftConeOpIsoL I).hom ≫
    opFunctor.map (uliftLeftConeIso.{u, u + 1} (nerve I)).inv ≫
    opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (ordinaryLeftConeIso I).inv) ≫
    opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (nerveDoubleOpIso (LeftConeCat I)).hom) ≫
    opFunctor.map (uliftOpIso.{u, u + 1} (nerve (LeftConeCat I)ᵒᵖ)).inv ≫
    opFunctorCompOpFunctorIso.hom.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (LeftConeCat I)ᵒᵖ))

private theorem leftConeOpMapM_base (I : Type u) [SmallCategory I] :
    (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (OrdinaryRightCone.incl Iᵒᵖ)) ≫
        leftConeOpMapM I =
      (SSet.uliftFunctor.{u + 1, u}).map
        (nerveMap (OrdinaryRightCone.incl Iᵒᵖ ⋙ rightConeOpToLeftConeOp I)) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let baseOpIso : (U.obj (nerve I)).op ≅ U.obj (nerve Iᵒᵖ) :=
    uliftOpIso.{u, u + 1} (nerve I) ≪≫ U.mapIso (nerveOpIso I).symm
  have h1 : U.map (nerveMap (OrdinaryRightCone.incl Iᵒᵖ)) ≫ (leftConeOpIsoL I).hom =
      baseOpIso.inv ≫ opFunctor.map (simplicialLeftConeDiagram.app (U.obj (nerve I))) := by
    simp only [leftConeOpIsoL, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, ← Category.assoc]
    rw [liftedRightConeIso_base Iᵒᵖ]
    have hnatD : simplicialRightConeDiagram.app (U.obj (nerve Iᵒᵖ)) ≫
        simplicialRightConeFunctor.map baseOpIso.inv =
        baseOpIso.inv ≫ simplicialRightConeDiagram.app (U.obj (nerve I)).op :=
      (simplicialRightConeDiagram.naturality baseOpIso.inv).symm
    rw [hnatD, Category.assoc, simplicialLeftConeOpIso_inv_diagram]
  unfold leftConeOpMapM
  rw [← Category.assoc (U.map _), h1, Category.assoc, ← Category.assoc (opFunctor.map _),
    ← CategoryTheory.Functor.map_comp, uliftLeftConeIso_diagram,
    ← Category.assoc (opFunctor.map _), ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, ordinaryLeftConeIso_inv_base,
    leftConeOp_doubleOp_cancel I]
  have hNat : baseOpIso.inv ≫ opFunctor.map (U.map (nerveMap (leftConeIncl I))) ≫
      (uliftOpIso.{u, u + 1} (nerve (LeftConeCat I))).hom =
      U.map ((nerveOpIso I).hom ≫ opFunctor.map (nerveMap (leftConeIncl I))) := by
    ext d x
    rfl
  rw [← Category.assoc, ← Category.assoc _ (uliftOpIso.{u, u + 1} (nerve (LeftConeCat I))).hom,
    Category.assoc baseOpIso.inv, hNat, ← U.map_comp]
  congr 1
  rw [Iso.comp_inv_eq]
  apply SSet.hom_ext
  intro d
  rcases d with ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro c
  rfl

private theorem leftConeOpMapM_apex (I : Type u) [SmallCategory I] :
    (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex Iᵒᵖ)) : Δ[0] ⟶ _) ≫
        leftConeOpMapM I =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex Iᵒᵖ)) : Δ[0] ⟶ _) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (rightConeOpToLeftConeOp I)) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let baseOpIso : (U.obj (nerve I)).op ≅ U.obj (nerve Iᵒᵖ) :=
    uliftOpIso.{u, u + 1} (nerve I) ≪≫ U.mapIso (nerveOpIso I).symm
  have h1 : (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
      U.map (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex Iᵒᵖ)) : Δ[0] ⟶ _) ≫
      (leftConeOpIsoL I).hom =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialLeftConePoint.app (U.obj (nerve I))) := by
    simp only [leftConeOpIsoL, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [← Category.assoc ((uliftStdIso.{u, u + 1} ⦋0⦌).inv),
      ← Category.assoc _ (liftedRightConeIso.{u, u + 1} Iᵒᵖ).hom,
      ← liftedRightConeIso_apex_op I,
      Category.assoc (simplicialRightConePoint.app _), Iso.inv_hom_id, Category.comp_id]
    have hnatP : simplicialRightConePoint.app (U.obj (nerve Iᵒᵖ)) ≫
        simplicialRightConeFunctor.map baseOpIso.inv =
        simplicialRightConePoint.app (U.obj (nerve I)).op := by
      have hn := simplicialRightConePoint.naturality baseOpIso.inv
      exact hn.symm.trans (Category.id_comp _)
    rw [← Category.assoc _ (simplicialRightConeFunctor.map _), hnatP,
      simplicialLeftConeOpIso_inv_point]
  have hlhs : (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
      U.map (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex Iᵒᵖ)) : Δ[0] ⟶ _) ≫
      leftConeOpMapM I =
      ((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        U.map (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex Iᵒᵖ)) : Δ[0] ⟶ _) ≫
        (leftConeOpIsoL I).hom) ≫
      opFunctor.map (uliftLeftConeIso.{u, u + 1} (nerve I)).inv ≫
      opFunctor.map (U.map (ordinaryLeftConeIso I).inv) ≫
      (uliftOpIso.{u, u + 1} (nerve (LeftConeCat I))).hom ≫
      U.map (nerveOpIso (LeftConeCat I)).inv := by
    unfold leftConeOpMapM
    rw [leftConeOp_doubleOp_cancel I]
    simp only [Category.assoc]
    rfl
  rw [hlhs, h1, Category.assoc, ← Category.assoc (opFunctor.map _),
    ← CategoryTheory.Functor.map_comp, uliftLeftConeIso_apex,
    CategoryTheory.Functor.map_comp, Category.assoc,
    ← Category.assoc (opFunctor.map (U.map _)), ← CategoryTheory.Functor.map_comp,
    ← U.map_comp, ordinaryLeftConeIso_inv_apex]
  apply SSet.yonedaEquiv.injective
  change ULift.up _ = ULift.up _
  congr 1

private theorem leftConeOpMapM_eq (I : Type u) [SmallCategory I] :
    leftConeOpMapM I =
      (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (rightConeOpToLeftConeOp I)) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let lhs : nerve (AsSmall.{u + 1} (OrdinaryRightCone Iᵒᵖ)) ⟶
      nerve (AsSmall.{u + 1} (LeftConeCat I)ᵒᵖ) :=
    (nerveAsSmallIso.{u, u, u + 1} (OrdinaryRightCone Iᵒᵖ)).inv ≫
      leftConeOpMapM I ≫
      (nerveAsSmallIso.{u, u, u + 1} (LeftConeCat I)ᵒᵖ).hom
  let rhs : nerve (AsSmall.{u + 1} (OrdinaryRightCone Iᵒᵖ)) ⟶
      nerve (AsSmall.{u + 1} (LeftConeCat I)ᵒᵖ) :=
    (nerveAsSmallIso.{u, u, u + 1} (OrdinaryRightCone Iᵒᵖ)).inv ≫
      U.map (nerveMap (rightConeOpToLeftConeOp I)) ≫
      (nerveAsSmallIso.{u, u, u + 1} (LeftConeCat I)ᵒᵖ).hom
  suffices hlr : lhs = rhs by
    apply (cancel_epi (nerveAsSmallIso.{u, u, u + 1} (OrdinaryRightCone Iᵒᵖ)).inv).1
    apply (cancel_mono (nerveAsSmallIso.{u, u, u + 1} (LeftConeCat I)ᵒᵖ).hom).1
    simpa only [lhs, rhs, Category.assoc] using hlr
  have hbase : nerveMap (AsSmall.down.{u, u, u + 1} ⋙ OrdinaryRightCone.incl Iᵒᵖ ⋙
        AsSmall.up.{u, u, u + 1}) ≫ lhs =
      nerveMap (AsSmall.down.{u, u, u + 1} ⋙ OrdinaryRightCone.incl Iᵒᵖ ⋙
        AsSmall.up.{u, u, u + 1}) ≫ rhs := by
    have hnat_as : nerveMap (AsSmall.down.{u, u, u + 1} ⋙ OrdinaryRightCone.incl Iᵒᵖ ⋙
            AsSmall.up.{u, u, u + 1}) ≫
        (nerveAsSmallIso.{u, u, u + 1} (OrdinaryRightCone Iᵒᵖ)).inv =
        (nerveAsSmallIso.{u, u, u + 1} Iᵒᵖ).inv ≫ U.map (nerveMap (OrdinaryRightCone.incl Iᵒᵖ)) := by
      ext d x; rfl
    dsimp only [lhs, rhs]
    rw [← Category.assoc, hnat_as, Category.assoc, ← Category.assoc (U.map _), leftConeOpMapM_base I]
    rw [← Category.assoc (nerveMap _), hnat_as, Category.assoc, ← Category.assoc (U.map _),
      ← U.map_comp]
    rfl
  have hapex : lhs.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (OrdinaryRightCone.apex Iᵒᵖ))) =
      rhs.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (OrdinaryRightCone.apex Iᵒᵖ))) := by
    let pt : (Δ[0] : SSet.{u + 1}) ⟶ nerve (AsSmall.{u + 1} (OrdinaryRightCone Iᵒᵖ)) :=
      SSet.const (nerveEquiv.symm (AsSmall.up.obj (OrdinaryRightCone.apex Iᵒᵖ)))
    have hpt_as : pt ≫ (nerveAsSmallIso.{u, u, u + 1} (OrdinaryRightCone Iᵒᵖ)).inv =
        (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
          U.map (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex Iᵒᵖ)) : Δ[0] ⟶ _) := by
      apply SSet.yonedaEquiv.injective
      rfl
    have hapex_map : pt ≫ lhs = pt ≫ rhs := by
      calc pt ≫ lhs
          = ((pt ≫ (nerveAsSmallIso.{u, u, u + 1} (OrdinaryRightCone Iᵒᵖ)).inv) ≫
              leftConeOpMapM I) ≫
              (nerveAsSmallIso.{u, u, u + 1} (LeftConeCat I)ᵒᵖ).hom := by
            simp only [lhs, Category.assoc]
        _ = (((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
              U.map (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex Iᵒᵖ)) : Δ[0] ⟶ _)) ≫
              leftConeOpMapM I) ≫
              (nerveAsSmallIso.{u, u, u + 1} (LeftConeCat I)ᵒᵖ).hom := by
            rw [hpt_as]
        _ = (((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
              U.map (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex Iᵒᵖ)) : Δ[0] ⟶ _)) ≫
              U.map (nerveMap (rightConeOpToLeftConeOp I))) ≫
              (nerveAsSmallIso.{u, u, u + 1} (LeftConeCat I)ᵒᵖ).hom := by
            congr 1
            rw [Category.assoc, Category.assoc]
            exact leftConeOpMapM_apex I
        _ = pt ≫ rhs := by
            rw [← hpt_as]
            simp only [rhs, Category.assoc]
    have h0 := congrArg SSet.yonedaEquiv hapex_map
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h0
  exact rightConeOp_nerve_hom_ext I lhs rhs hbase hapex rfl

/-- The base isomorphism relating the opposite of `N(I)◁` (via `nerveDoubleOpIso`)
to the right cone on `N(Iᵒᵖ)` (via `simplicialLeftConeOpIso` and `liftedRightConeIso`)
matches `nerveMap (rightConeOpToLeftConeOp I)`. -/
private theorem leftConeOp_base_comparison (I : Type u) [SmallCategory I] :
    let baseOpIso : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)).op ≅
        (SSet.uliftFunctor.{u + 1, u}).obj (nerve Iᵒᵖ) :=
      uliftOpIso.{u, u + 1} (nerve I) ≪≫
        (SSet.uliftFunctor.{u + 1, u}).mapIso (nerveOpIso I).symm
    (SSet.uliftFunctor.{u + 1, u}).map (ordinaryLeftConeIso I).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveDoubleOpIso (LeftConeCat I)).hom ≫
        (uliftOpIso.{u, u + 1} (nerve (LeftConeCat I)ᵒᵖ)).inv =
      (uliftLeftConeIso.{u, u + 1} (nerve I)).hom ≫
        opFunctorCompOpFunctorIso.inv.app
          (simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I))) ≫
        opFunctor.map (simplicialLeftConeOpIso ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I))).hom ≫
        opFunctor.map (simplicialRightConeFunctor.map baseOpIso.hom) ≫
        opFunctor.map (liftedRightConeIso.{u, u + 1} Iᵒᵖ).inv ≫
        opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (nerveMap (rightConeOpToLeftConeOp I))) := by
  intro baseOpIso
  let U := SSet.uliftFunctor.{u + 1, u}
  let L := simplicialLeftCone (U.obj (nerve I))
  have hop := congrArg opFunctor.map (leftConeOpMapM_eq I)
  unfold leftConeOpMapM at hop
  simp only [CategoryTheory.Functor.map_comp] at hop
  have hnat (A B : SSet.{u + 1}) (f : A ⟶ B) :
      opFunctorCompOpFunctorIso.inv.app A ≫ opFunctor.map (opFunctor.map f) =
        f ≫ opFunctorCompOpFunctorIso.inv.app B :=
    (opFunctorCompOpFunctorIso.inv.naturality f).symm
  have hcancel_target :
      opFunctorCompOpFunctorIso.inv.app (U.obj (nerve (LeftConeCat I)ᵒᵖ)).op ≫
        opFunctor.map (opFunctorCompOpFunctorIso.hom.app (U.obj (nerve (LeftConeCat I)ᵒᵖ))) =
        𝟙 (U.obj (nerve (LeftConeCat I)ᵒᵖ)).op := by
    ext d x; rfl
  have hstep := congrArg (fun k ↦ (uliftLeftConeIso.{u, u + 1} (nerve I)).hom ≫
    opFunctorCompOpFunctorIso.inv.app L ≫ opFunctor.map (leftConeOpIsoL I).inv ≫ k) hop
  rw [← Category.assoc (opFunctor.map (leftConeOpIsoL I).inv), ← CategoryTheory.Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp] at hstep
  rw [← Category.assoc (opFunctorCompOpFunctorIso.inv.app L),
    hnat, Category.assoc, ← Category.assoc (opFunctorCompOpFunctorIso.inv.app _),
    hnat, Category.assoc, ← Category.assoc (opFunctorCompOpFunctorIso.inv.app _),
    hnat, Category.assoc, ← Category.assoc (opFunctorCompOpFunctorIso.inv.app _),
    hnat, Category.assoc, hcancel_target, Category.comp_id,
    ← Category.assoc (uliftLeftConeIso.{u, u + 1} (nerve I)).hom, Iso.hom_inv_id,
    Category.id_comp] at hstep
  rw [hstep]
  simp only [leftConeOpIsoL, Iso.symm_inv, Iso.trans_inv, Functor.mapIso_inv,
    CategoryTheory.Functor.map_comp, Category.assoc]
  rfl

/-- **Strict equality of the two classifying nerves.**
For any small category `I` and any contravariant quasicategory diagram
`F : (OrdinaryLeftCone I)ᵒᵖ ⥤ SSet.{u}`, the classifying nerve
`leftConeStrictNerve F hF` (from `LeftConeStrictificationModel`) is strictly
equal to `leftConeAmbientNerve` (from `LeftConeDerivedComparison`) applied to
the naturally marked diagram `RelativeNerve.relativeNerveEquivalenceMarkedDiagram F hF`. -/
theorem leftConeStrictNerve_eq_leftConeAmbientNerve
    (F : (OrdinaryLeftCone I)ᵒᵖ ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).Quasicategory) :
    let FM : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet.{u} :=
      RelativeNerve.relativeNerveEquivalenceMarkedDiagram F hF
    let hFM : ∀ z : (LeftConeCat I)ᵒᵖ, (FM.obj z).obj.Quasicategory ∧
        ∀ e : (Δ[1] : SSet.{u}) ⟶ (FM.obj z).obj,
          e ∈ (FM.obj z).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct :=
      fun z ↦ ⟨hF z, fun e ↦ by
        let := hF z
        exact MarkedSSet.mem_natural_iff_invStruct_terminal _
          (MarkedSSet.isCartesianFibration_toPoint (F.obj z)) stdSimplex.isTerminalObj₀ e⟩
    leftConeStrictNerve F hF = leftConeAmbientNerve FM hFM := by
  intro FM hFM
  let : ModelCategory MarkedSSet.{u} := canonicalAbsoluteMarkedModel.{u}
  let : ModelCategory MarkedSSet.SharpEnrichment.{u} :=
    inferInstanceAs (ModelCategory MarkedSSet.{u})
  let : EnrichedOrdinaryCategory SSet.{u} MarkedSSet.SharpEnrichment.{u} :=
    CatInfinityMarkedModel.sharpEnrichedOrdinaryCategory
  let hC := canonicalAbsoluteMarkedModel_cof.{u}
  let hFib := canonicalAbsoluteMarkedModel_fib.{u}
  let G : OrdinaryRightCone Iᵒᵖ ⥤ SSet.{u} := rightConeOpToLeftConeOp I ⋙ F
  have hG : ∀ a, (G.obj a).Quasicategory := fun a ↦ hF ((rightConeOpToLeftConeOp I).obj a)
  let hObj : ∀ x : Iᵒᵖ, IsCofibrant (((leftConeIncl I).op ⋙ FM).obj x) ∧
      IsFibrant (((leftConeIncl I).op ⋙ FM).obj x) :=
    fun _ ↦ ⟨CatInfinityMarkedModel.allCofibrant hC _, (hFib _).2 (hFM _)⟩
  let hApex : IsCofibrant (leftConeCocone FM).pt ∧ IsFibrant (leftConeCocone FM).pt :=
    ⟨CatInfinityMarkedModel.allCofibrant hC _, (hFib _).2 (hFM _)⟩
  let GM := RelativeNerve.relativeNerveEquivalenceMarkedDiagram G hG
  let hObjG : ∀ a : OrdinaryRightCone Iᵒᵖ, IsCofibrant (GM.obj a) ∧ IsFibrant (GM.obj a) :=
    fun a ↦ ⟨CatInfinityMarkedModel.allCofibrant hC _,
      (hFib _).2 (hFM ((rightConeOpToLeftConeOp I).obj a))⟩
  -- Step 1: Identify `ordinaryRightConeExtension` of `leftConeCocone FM` with `pointwiseBifibrantDiagram GM`.
  have hext : ordinaryRightConeExtension.{u, u + 1}
        ((liftedBifibrantOrdinary.{u, u + 1, u} MarkedSSet.SharpEnrichment.{u}).mapCocone
          (pointwiseBifibrantCocone (A := MarkedSSet.SharpEnrichment.{u}) hObj (leftConeCocone FM) hApex)) =
      pointwiseBifibrantDiagram (A := MarkedSSet.SharpEnrichment.{u}) GM hObjG ⋙
        liftedBifibrantOrdinary.{u, u + 1, u} MarkedSSet.SharpEnrichment.{u} := by
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
    · cases x with
      | left a =>
        apply congrArg (liftedBifibrantOrdinary.{u, u + 1, u} MarkedSSet.SharpEnrichment.{u}).obj
        apply ObjectProperty.FullSubcategory.ext
        rfl
      | right a =>
        have ha : a = ULift.up 0 := Subsingleton.elim a _
        subst ha
        apply congrArg (liftedBifibrantOrdinary.{u, u + 1, u} MarkedSSet.SharpEnrichment.{u}).obj
        apply ObjectProperty.FullSubcategory.ext
        rfl
    · cases x with
      | left a =>
        cases y with
        | left b => simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
        | right b =>
          have hb : b = ULift.up 0 := Subsingleton.elim b _
          subst hb
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          rfl
      | right a =>
        have ha : a = ULift.up 0 := Subsingleton.elim a _
        subst ha
        cases y with
        | left b => exact PEmpty.elim f
        | right b =>
          have hb : b = ULift.up 0 := Subsingleton.elim b _
          subst hb
          have hf : f = 𝟙 (Join.right (ULift.up 0)) := by
            apply ULift.ext
            exact Subsingleton.elim _ _
          subst hf
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
          rfl
  -- Step 2: Compare `bifibrantCoconeNerve ≫ nerveIso.inv` with `strictQuasicategoryDiagramNerve G hG`.
  have hdiag : bifibrantCoconeNerve (A := MarkedSSet.SharpEnrichment.{u})
        (pointwiseBifibrantCocone (A := MarkedSSet.SharpEnrichment.{u}) hObj (leftConeCocone FM) hApex) ≫
        (CatInfinityMarkedModel.nerveIso hC hFib).inv =
      (liftedRightConeIso.{u, u + 1} Iᵒᵖ).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (rightConeOpToLeftConeOp I)) ≫
        RelativeNerve.strictQuasicategoryDiagramNerve F hF := by
    rw [bifibrantCoconeNerve, strictCoconeNerve, hext, Category.assoc]
    congr 1
    have hcomp := strictQuasicategoryDiagramNerve_comp_nerveIso_hom G hG
    have hinv : bifibrantDiagramNerve (A := MarkedSSet.SharpEnrichment.{u})
          (pointwiseBifibrantDiagram (A := MarkedSSet.SharpEnrichment.{u}) GM hObjG) ≫
          (CatInfinityMarkedModel.nerveIso hC hFib).inv =
        RelativeNerve.strictQuasicategoryDiagramNerve G hG := by
      rw [← hcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← bifibrantDiagramNerve, hinv]
    apply SSet.hom_ext
    intro d
    rcases d with ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro c
    refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) fun i j ↦ ?_
    simp only [eqToHom_refl, Category.comp_id]
    rfl
  -- Step 3: Combine `hdiag` with `leftConeOp_base_comparison`.
  unfold leftConeStrictNerve strictContravariantNerve leftConeAmbientNerve
  rw [← Category.assoc ((SSet.uliftFunctor.{u + 1, u}).map (ordinaryLeftConeNerveIso I).inv),
    ← Category.assoc _ (uliftOpIso.{u, u + 1} (nerve (LeftConeCat I)ᵒᵖ)).inv,
    Category.assoc ((SSet.uliftFunctor.{u + 1, u}).map (ordinaryLeftConeNerveIso I).inv)]
  rw [show (SSet.uliftFunctor.{u + 1, u}).map (ordinaryLeftConeNerveIso I).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveDoubleOpIso (LeftConeCat I)).hom ≫
        (uliftOpIso.{u, u + 1} (nerve (LeftConeCat I)ᵒᵖ)).inv = _ from
      leftConeOp_base_comparison I]
  simp only [Category.assoc, CategoryTheory.Functor.map_comp]
  congr 4
  rw [← Category.assoc (opFunctor.map (liftedRightConeIso.{u, u + 1} Iᵒᵖ).inv),
    ← Category.assoc _ (opFunctor.map (RelativeNerve.strictQuasicategoryDiagramNerve F hF)),
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← Category.assoc (opFunctor.map (bifibrantCoconeNerve _)),
    ← CategoryTheory.Functor.map_comp, Category.assoc (liftedRightConeIso.{u, u + 1} Iᵒᵖ).inv,
    ← hdiag]

end LeftConeNerveComparison

/-! ### Section 3: Identification of the two marked unstraightenings -/

section UnstraighteningComparison

variable {I : Type u} [SmallCategory I]

/-- The two discrete enriched marked presheaf constructions
(`discreteNaturalMarkedPresheaf` from `LeftConeStrictificationModel` and
`discreteMarkedPresheafFunctor` from `LeftConeDerivedComparison`) are
canonically isomorphic. -/
def discreteNaturalMarkedPresheafIsoFunctor
    (F : (OrdinaryLeftCone I)ᵒᵖ ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).Quasicategory) :
    discreteNaturalMarkedPresheaf F hF ≅
      (discreteMarkedPresheafFunctor (LeftConeCat I)).obj
        (RelativeNerve.relativeNerveEquivalenceMarkedDiagram F hF) :=
  MarkedSimplicialPresheafDiagram.isoOfValues _ _ (fun _ ↦ Iso.refl _) fun x y ↦ by
    change _ ≫ 𝟙 _ = (x ⟶[SSet.{u}] y) ◁ 𝟙 _ ≫ _
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, z⟩
    let x' : OrdinaryLeftCone I := x
    let y' : OrdinaryLeftCone I := y
    let f' : x' ⟶ y' := f
    change ((discreteNaturalMarkedPresheaf F hF).diagram.presheaf.action x' y').app d ⟨f', z⟩ =
      ((discreteSimplicialPresheaf
        (RelativeNerve.relativeNerveEquivalenceMarkedDiagram F hF ⋙ MarkedSSet.forget)).action
          x' y').app d ⟨f', z⟩
    rw [discreteSimplicialPresheaf_action]
    exact discreteContravariantMarkedPresheaf_action_app
      (RelativeNerve.relativeNerveEquivalenceMarkedDiagram F hF) f' d z

/-- The two unstraightened Cartesian fibrations over `N(I)◁` agree up to
isomorphism over `N(I)◁`, hence are Cartesian equivalent. -/
theorem cartesianFibrationsEquivalent_leftConeUnstraightening_models
    (F : (OrdinaryLeftCone I)ᵒᵖ ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).Quasicategory) :
    CartesianFibrationsEquivalent
      (unstraighteningProjection (leftConeOrdinaryAugmentation I)
        (discreteNaturalMarkedPresheaf F hF))
      (leftConeUnstraighteningProjection
        (RelativeNerve.relativeNerveEquivalenceMarkedDiagram F hF)) := by
  let e : (coherentMarkedUnstraighteningFunctor (leftConeOrdinaryAugmentation I)).obj
        (discreteNaturalMarkedPresheaf F hF) ≅
      leftConeUnstraightening (RelativeNerve.relativeNerveEquivalenceMarkedDiagram F hF) :=
    (coherentMarkedUnstraighteningFunctor (leftConeOrdinaryAugmentation I)).mapIso
      (discreteNaturalMarkedPresheafIsoFunctor F hF)
  let eForget := (MarkedSSet.forgetOver (simplicialLeftCone (nerve I))).mapIso e
  exact .of_iso ((Over.forget _).mapIso eForget) (Over.w eForget.hom)

end UnstraighteningComparison

/-! ### Section 4: Unconditional proof of HTT Proposition 3.3.4.2 -/

section MainTheorem

/-- **HTT Proposition 3.3.4.2, `(1) ⇔ (2)`.**
Let `K` be an arbitrary simplicial set, `p : X̄ ⟶ K◁` a Cartesian fibration
classified by `χ : (K◁)↑ ⟶ Cat∞ᵒᵖ`, and `X = X̄ ×_{K◁} K`. Then `χ` is a limit
diagram (`ClassifierLeftConeIsLimit χ`) if and only if the inclusion
`X♮ ⊆ X̄♮` is a Cartesian equivalence in `(Set⁺_Δ)/K◁`. -/
theorem classifierLeftConeIsLimit_iff_isCartesianEquivalence_leftConeRestrictionInclusion
    {K Xb : SSet.{u}}
    (p : Xb ⟶ simplicialLeftCone K) (hp : IsCartesianFibration p)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u})
    (hχ : ClassifiesCartesianFibration p χ) :
    ClassifierLeftConeIsLimit χ ↔
      MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion p hp) := by
  obtain ⟨I, _, _, F, hF, -, hLim, hCond2, -⟩ :=
    exists_nerve_strictificationModel_reduction p hp χ hχ
  let FM : (LeftConeCat I)ᵒᵖ ⥤ MarkedSSet.{u} :=
    RelativeNerve.relativeNerveEquivalenceMarkedDiagram F hF
  have hFM : ∀ z : (LeftConeCat I)ᵒᵖ, (FM.obj z).obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ (FM.obj z).obj,
        e ∈ (FM.obj z).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct :=
    fun z ↦ ⟨hF z, fun e ↦ by
      let := hF z
      exact MarkedSSet.mem_natural_iff_invStruct_terminal _
        (MarkedSSet.isCartesianFibration_toPoint (F.obj z)) stdSimplex.isTerminalObj₀ e⟩
  have hNerveEq : leftConeStrictNerve F hF = leftConeAmbientNerve FM hFM :=
    leftConeStrictNerve_eq_leftConeAmbientNerve F hF
  have hPartB :=
    classifierLeftConeIsLimit_leftConeAmbientNerve_iff_isCartesianEquivalence_leftConeRestrictionInclusion
      FM hFM
  have hUnEq :
      MarkedSSet.IsCartesianEquivalence
        (MarkedSSet.leftConeRestrictionInclusion
          (unstraighteningProjection (leftConeOrdinaryAugmentation I)
            (discreteNaturalMarkedPresheaf F hF))
          (isCartesianFibration_unstraightening (leftConeOrdinaryAugmentation I)
            (discreteNaturalMarkedPresheaf F hF)
            (discreteNaturalMarkedPresheaf_isNaturallyMarked F hF))) ↔
      MarkedSSet.IsCartesianEquivalence
        (MarkedSSet.leftConeRestrictionInclusion
          (leftConeUnstraighteningProjection FM)
          (isCartesianFibration_leftConeUnstraighteningProjection FM hFM)) :=
    isCartesianEquivalence_leftConeRestrictionInclusion_iff_of_equivalent
      (isCartesianFibration_unstraightening (leftConeOrdinaryAugmentation I)
        (discreteNaturalMarkedPresheaf F hF)
        (discreteNaturalMarkedPresheaf_isNaturallyMarked F hF))
      (isCartesianFibration_leftConeUnstraighteningProjection FM hFM)
      (cartesianFibrationsEquivalent_leftConeUnstraightening_models F hF)
  rw [hLim, hNerveEq, hPartB, ← hUnEq, ← hCond2]

/-- **HTT Proposition 3.3.4.2, `(1) ⇔ (3)`.**
Under the hypotheses of Proposition 3.3.4.2, `χ` is a limit diagram if and only
if the inclusion `X♮ ⊆ X̄♮` is a Cartesian equivalence in `Set⁺_Δ`. -/
theorem classifierLeftConeIsLimit_iff_absoluteCartesianEquivalences_leftConeRestriction
    {K Xb : SSet.{u}}
    (p : Xb ⟶ simplicialLeftCone K) (hp : IsCartesianFibration p)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u})
    (hχ : ClassifiesCartesianFibration p χ) :
    ClassifierLeftConeIsLimit χ ↔
      MarkedSSet.absoluteCartesianEquivalences
        (MarkedSSet.naturalBaseChangeMap
          (IsPullback.of_hasPullback p (simplicialLeftConeDiagram.app K)) hp) :=
  (classifierLeftConeIsLimit_iff_isCartesianEquivalence_leftConeRestrictionInclusion p hp χ hχ).trans
    (MarkedSSet.isCartesianEquivalence_leftConeRestrictionInclusion_iff p hp)

/-- **HTT Proposition 3.3.4.2, `(1) ⇔ (3)` for an arbitrary pullback square.**
If `i : X ⟶ X̄` exhibits `q : X ⟶ K` as the pullback of `p : X̄ ⟶ K◁` along
`K ⊆ K◁`, then `χ` is a limit diagram if and only if the induced map `X♮ ⟶ X̄♮`
is an absolute Cartesian equivalence in `Set⁺_Δ`. -/
theorem classifierLeftConeIsLimit_iff_absoluteCartesianEquivalences_of_isPullback
    {K X Xb : SSet.{u}}
    {i : X ⟶ Xb} {q : X ⟶ K} {p : Xb ⟶ simplicialLeftCone K}
    (hpb : IsPullback i q p (simplicialLeftConeDiagram.app K))
    (hp : IsCartesianFibration p)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u})
    (hχ : ClassifiesCartesianFibration p χ) :
    ClassifierLeftConeIsLimit χ ↔
      MarkedSSet.absoluteCartesianEquivalences (MarkedSSet.naturalBaseChangeMap hpb hp) := by
  rw [classifierLeftConeIsLimit_iff_absoluteCartesianEquivalences_leftConeRestriction p hp χ hχ]
  let hcan := IsPullback.of_hasPullback p (simplicialLeftConeDiagram.app K)
  let hnat1 := MarkedSSet.isPullback_naturalHom_of_isPullback hpb hp
  let hnat2 := MarkedSSet.isPullback_naturalHom_of_isPullback hcan hp
  let e := hnat1.isoIsPullback _ _ hnat2
  have he : e.hom ≫ MarkedSSet.naturalBaseChangeMap hcan hp =
      MarkedSSet.naturalBaseChangeMap hpb hp := hnat1.isoIsPullback_hom_fst _ _ hnat2
  have heA : MarkedSSet.absoluteCartesianEquivalences e.hom :=
    MarkedSSet.isCartesianEquivalence_of_isIso (MarkedSSet.overPointFunctor.map e.hom)
  rw [← he]
  exact ⟨fun h ↦ MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ heA h,
    fun h ↦ MarkedSSet.absoluteCartesianEquivalences.of_precomp _ _ heA h⟩

/-- **HTT Proposition 3.3.4.2.**
Let `K` be a simplicial set, `p : X̄ ⟶ K◁` a Cartesian fibration classified by
`χ : (K◁)↑ ⟶ Cat∞ᵒᵖ`, and `X = X̄ ×_{K◁} K`. The following three conditions are
equivalent:
1. `χ` is a limit diagram (`ClassifierLeftConeIsLimit χ`);
2. the inclusion `X♮ ⊆ X̄♮` is a Cartesian equivalence in `(Set⁺_Δ)/K◁`;
3. the inclusion `X♮ ⊆ X̄♮` is a Cartesian equivalence in `Set⁺_Δ`. -/
theorem classifiedCartesianFibrationLimitConditions_tfae
    {K Xb : SSet.{u}}
    (p : Xb ⟶ simplicialLeftCone K) (hp : IsCartesianFibration p)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u})
    (hχ : ClassifiesCartesianFibration p χ) :
    List.TFAE
      [ClassifierLeftConeIsLimit χ,
       MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion p hp),
       MarkedSSet.absoluteCartesianEquivalences
         (MarkedSSet.naturalBaseChangeMap
           (IsPullback.of_hasPullback p (simplicialLeftConeDiagram.app K)) hp)] := by
  tfae_have 1 ↔ 2 :=
    classifierLeftConeIsLimit_iff_isCartesianEquivalence_leftConeRestrictionInclusion p hp χ hχ
  tfae_have 2 ↔ 3 :=
    MarkedSSet.isCartesianEquivalence_leftConeRestrictionInclusion_iff p hp
  tfae_finish

end MainTheorem

end

end HigherToposTheory
