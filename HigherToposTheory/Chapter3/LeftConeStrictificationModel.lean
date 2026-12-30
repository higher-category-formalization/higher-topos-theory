module

public import HigherToposTheory.Chapter3.LeftConeClassifierReduction
public import HigherToposTheory.Chapter3.QuasicategoryRelativeNerveClassification
public import HigherToposTheory.Chapter3.BicartesianDualClassification
public import HigherToposTheory.Chapter3.MarkedStraighteningArbitraryLabel
public import HigherToposTheory.Chapter3.MarkedStraighteningIdentityLabelEquivalence
public import HigherToposTheory.Chapter3.OrdinaryNerveAttachmentComparison
public import HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCone
public import HigherToposTheory.Chapter4.StrictKanHomotopyLimits
public import HigherToposTheory.Chapter4.DiscreteOppositeRestriction
public import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
import all HigherToposTheory.Chapter3.QuasicategoryRelativeNerveClassification
import all HigherToposTheory.Chapter3.MarkedLabelDiagrams
import all HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter6.UniversalColimitsUnconditional
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCone
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter1.DiscreteSimplicialCategory
import all HigherToposTheory.Chapter3.OrdinaryOppositeMarkedPresheaf
import all HigherToposTheory.Chapter3.RelativeNerveUnstraightening
import all HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import all HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all HigherToposTheory.Chapter4.DiscreteOppositeRestriction
import all HigherToposTheory.Chapter6.CartesianClassifierUniqueness
import all HigherToposTheory.Chapter6.UniversalCartesianTransport

/-!
# Strictification and unstraightening model over a left cone

[HTT Proposition 3.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=236)
(April 9, 2017, printed pp. 218–219). After reducing conditions (1) and (2) to
a Cartesian fibration `p : X̄ ⟶ N(C)◁` classified by
`χ : (N(C)◁)↑ ⟶ Cat∞ᵒᵖ` (`LeftConeClassifierReduction`), the proof replaces `χ`
by the nerve of a strict contravariant diagram `F : (C◁)ᵒᵖ ⥤ SetΔ⁺` of
naturally marked small quasicategories and replaces `p` by its marked
unstraightening `Un⁺_φ(F)` along the counit `φ : ℭ[N(C)◁] ⟶ C◁`.

This file builds that strictification and unstraightening model:

1. **Discrete marked presheaves** (`discreteContravariantMarkedPresheaf`,
   `discreteMarkedDiagramFunctor`, `discreteNaturalMarkedPresheaf`): identifies
   `MarkedSimplicialPresheafDiagram (discreteSimplicialCategory (Cat.of D))`
   with ordinary contravariant functors `Dᵒᵖ ⥤ MarkedSSet.{u}`.
2. **Classification of unstraightening** (`strictContravariantNerve`,
   `classifiesCartesianFibration_unstraightening_discreteNaturalMarkedPresheaf`):
   for any small category `D` and quasicategory diagram `F : Dᵒᵖ ⥤ SSet.{u}`,
   the contravariant nerve `strictContravariantNerve F hF` classifies the marked
   unstraightening of `discreteNaturalMarkedPresheaf F hF` over `N(D)`.
3. **Strictification over `N(D)`** (`exists_strictModel_over_nerve`): every
   Cartesian fibration `p : X ⟶ N(D)` classified by `χ : N(D)↑ ⟶ Cat∞ᵒᵖ` admits
   a strict quasicategory diagram `F : Dᵒᵖ ⥤ SSet.{u}` whose nerve is homotopic
   to `χ` and whose marked unstraightening is Cartesian equivalent to `p` over
   `N(D)`, preserving all vertex fibers.
4. **Left-cone model for HTT 3.3.4.2** (`exists_leftConeStrictificationModel`,
   `exists_nerve_strictificationModel_reduction`): specializes to `D = C◁`,
   preserving conditions (1) and (2), the restriction to `N(C)`, the counit
   reformulation of condition (2), and the fiber over the cone point.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory HomotopicalAlgebra Limits
  MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Contravariant marked diagrams on discrete simplicial categories -/

section DiscreteMarkedPresheaf

variable {D : Type u} [SmallCategory D]

private abbrev DiscreteBase (D : Type u) [SmallCategory D] : SmallSimplicialCategory.{u} :=
  discreteSimplicialCategory (Cat.of D)

local instance (priority := 2000) leftConeStrictification_enrichedCategorySSet :
    EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

/-- The contravariant simplicial presheaf on `discreteSimplicialCategory (Cat.of D)` induced by
an ordinary functor `F : Dᵒᵖ ⥤ SSet.{u}`. -/
@[expose] def discreteContravariantPresheaf (F : Dᵒᵖ ⥤ SSet.{u}) :
    SimplicialPresheaf (discreteSimplicialCategory (Cat.of D)) :=
  (DiscreteIndex.fromEnrichedOpposite D).comp SSet.{u}
    (@ordinaryFunctorEnriched Dᵒᵖ _ SSet.{u} _ (MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}) F)

theorem discreteContravariantPresheaf_action_app (F : Dᵒᵖ ⥤ SSet.{u}) {d : SimplexCategoryᵒᵖ}
    (x y : D) (f : x ⟶ y) (z : (F.obj (op y)).obj d) :
    ((discreteContravariantPresheaf F).action x y).app d ⟨f, z⟩ = (F.map f.op).app d z := by
  let A := F.obj (op y)
  let E := F.obj (op x)
  let H := @EnrichedCategory.Hom SSet.{u} _ _ (discreteSimplicialCategory (Cat.of D)) _ x y
  let k : A ⟶ E := F.map f.op
  let η : H ⟶ (CategoryTheory.ihom A).obj E :=
    (discreteContravariantPresheaf F).map (op (y : discreteSimplicialCategory (Cat.of D)))
      (op (x : discreteSimplicialCategory (Cat.of D)))
  change (MonoidalClosed.uncurry η : A ⊗ H ⟶ E).app d ⟨z, f⟩ = k.app d z
  have hη : η.app d f = (MonoidalClosed.curry' k).app d PUnit.unit := rfl
  rw [MonoidalClosed.uncurry_eq]
  change ((CategoryTheory.ihom.ev A).app E).app d ⟨z, η.app d f⟩ = k.app d z
  rw [hη]
  have h : MonoidalClosed.uncurry (MonoidalClosed.curry' k) = (ρ_ A).hom ≫ k := by
    rw [MonoidalClosed.curry', MonoidalClosed.uncurry_curry]
  rw [MonoidalClosed.uncurry_eq] at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) ⟨z, PUnit.unit⟩

/-- Regard an ordinary contravariant diagram `F : Dᵒᵖ ⥤ MarkedSSet.{u}` as an enriched marked
simplicial presheaf diagram on the discrete simplicial category `D`. -/
@[expose] def discreteContravariantMarkedPresheaf (F : Dᵒᵖ ⥤ MarkedSSet.{u}) :
    MarkedSimplicialPresheafDiagram (discreteSimplicialCategory (Cat.of D)) where
  diagram := ⟨discreteContravariantPresheaf (F ⋙ MarkedSSet.forget)⟩
  marked x := (F.obj (op x)).marked
  const_mem x := (F.obj (op x)).const_mem
  action_mem {x y} g {e} he := by
    rw [SimplicialPresheaf.translateSimplex_eq]
    let f : (show D from x) ⟶ (show D from y) := SSet.yonedaEquiv g
    have hEq : lift g e ≫ (discreteContravariantPresheaf (F ⋙ MarkedSSet.forget)).action x y =
        e ≫ (F.map f.op).hom := by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro v
      have hg : g.app d v = f := RelativeNerve.discreteHomSimplex_app g d v
      change ((discreteContravariantPresheaf (F ⋙ MarkedSSet.forget)).action x y).app d
          ⟨g.app d v, e.app d v⟩ = (F.map f.op).hom.app d (e.app d v)
      rw [hg]
      exact discreteContravariantPresheaf_action_app (F ⋙ MarkedSSet.forget) x y f (e.app d v)
    rw [hEq]
    exact (F.map f.op).map_mem he

/-- The value of `discreteContravariantMarkedPresheaf F` at `d : D` is `F.obj (op d)`. -/
@[simp] theorem discreteContravariantMarkedPresheaf_value (F : Dᵒᵖ ⥤ MarkedSSet.{u}) (d : D) :
    (discreteContravariantMarkedPresheaf F).value d = F.obj (op d) :=
  rfl

/-- The action of `discreteContravariantMarkedPresheaf F` applies the functor `F` to the underlying arrow. -/
theorem discreteContravariantMarkedPresheaf_action_app (F : Dᵒᵖ ⥤ MarkedSSet.{u})
    {x y : D} (f : x ⟶ y) (d : SimplexCategoryᵒᵖ) (z : (F.obj (op y)).obj.obj d) :
    ((discreteContravariantMarkedPresheaf F).diagram.presheaf.action x y).app d ⟨f, z⟩ =
      (F.map f.op).hom.app d z :=
  discreteContravariantPresheaf_action_app (F ⋙ MarkedSSet.forget) x y f z

/-- Evaluate a marked presheaf diagram on `discreteSimplicialCategory (Cat.of D)` on an arrow of `D`. -/
@[expose] def discreteArrowAction
    (M : MarkedSimplicialPresheafDiagram (discreteSimplicialCategory (Cat.of D)))
    {x y : D} (f : x ⟶ y) : M.value y ⟶ M.value x :=
  lift ((MarkedSSet.sharpHomEquiv (M.value y) _).symm
    (SSet.const (show (@EnrichedCategory.Hom SSet.{u} _ _
      (discreteSimplicialCategory (Cat.of D)) _ x y) _⦋0⦌ from f)))
    (𝟙 _) ≫ M.action x y

theorem discreteArrowAction_app
    (M : MarkedSimplicialPresheafDiagram (discreteSimplicialCategory (Cat.of D)))
    {x y : D} (f : x ⟶ y) (d : SimplexCategoryᵒᵖ) (z : (M.value y).obj.obj d) :
    (discreteArrowAction M f).hom.app d z =
      (M.diagram.presheaf.action x y).app d ⟨f, z⟩ := by
  change (M.diagram.presheaf.action x y).app d ⟨_, z⟩ = _
  congr 2
  exact discreteSimplicialHom_restrict (C := Cat.of D) (x := x) (y := y) _ f

/-- Extract the ordinary contravariant diagram `Dᵒᵖ ⥤ MarkedSSet.{u}` from a marked simplicial
presheaf diagram on the discrete simplicial category `D`. -/
@[expose] def discreteMarkedDiagramFunctor
    (M : MarkedSimplicialPresheafDiagram (discreteSimplicialCategory (Cat.of D))) :
    Dᵒᵖ ⥤ MarkedSSet.{u} where
  obj x := M.value x.unop
  map {x y} f := discreteArrowAction M f.unop
  map_id x := by
    apply MarkedSSet.hom_ext
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    exact (discreteArrowAction_app M (𝟙 x.unop) d z).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (M.diagram.presheaf.action_id x.unop) d) z)
  map_comp {x y z} f g := by
    apply MarkedSSet.hom_ext
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro v
    refine (discreteArrowAction_app M (g.unop ≫ f.unop) d v).trans ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (M.diagram.presheaf.action_comp z.unop y.unop x.unop) d)
        ⟨g.unop, f.unop, v⟩).trans ?_)
    refine Eq.trans ?_ (discreteArrowAction_app M g.unop d _).symm
    exact congrArg (fun t ↦ (M.diagram.presheaf.action z.unop y.unop).app d ⟨g.unop, t⟩)
      (discreteArrowAction_app M f.unop d v).symm

/-- Every marked simplicial presheaf diagram on the discrete simplicial category `D` is canonically
isomorphic to `discreteContravariantMarkedPresheaf (discreteMarkedDiagramFunctor M)`. -/
def discreteContravariantMarkedPresheafIso
    (M : MarkedSimplicialPresheafDiagram (discreteSimplicialCategory (Cat.of D))) :
    discreteContravariantMarkedPresheaf (discreteMarkedDiagramFunctor M) ≅ M :=
  MarkedSimplicialPresheafDiagram.isoOfValues _ _ (fun x ↦ Iso.refl (M.value x)) fun x y ↦ by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, z⟩
    change ((discreteContravariantMarkedPresheaf (discreteMarkedDiagramFunctor M)).diagram.presheaf.action x y).app d
        ⟨f, z⟩ = (M.diagram.presheaf.action x y).app d ⟨f, z⟩
    exact (discreteContravariantMarkedPresheaf_action_app (discreteMarkedDiagramFunctor M) f d z).trans
      (discreteArrowAction_app M f d z)

/-- The naturally marked enriched presheaf diagram on `discreteSimplicialCategory (Cat.of D)`
associated to a contravariant diagram `F : Dᵒᵖ ⥤ SSet.{u}` of small quasicategories. -/
@[expose] def discreteNaturalMarkedPresheaf (F : Dᵒᵖ ⥤ SSet.{u})
    (hF : ∀ x, (F.obj x).Quasicategory) :
    MarkedSimplicialPresheafDiagram (discreteSimplicialCategory (Cat.of D)) :=
  discreteContravariantMarkedPresheaf (RelativeNerve.relativeNerveEquivalenceMarkedDiagram F hF)

/-- Every value of `discreteNaturalMarkedPresheaf F hF` is a naturally marked small
quasicategory. -/
theorem discreteNaturalMarkedPresheaf_isNaturallyMarked (F : Dᵒᵖ ⥤ SSet.{u})
    (hF : ∀ x, (F.obj x).Quasicategory) (d : D) :
    ((discreteNaturalMarkedPresheaf F hF).value d).IsNaturallyMarked :=
  ⟨F.obj (op d), hF (op d), rfl⟩

/-- Restricting `discreteNaturalMarkedPresheaf F hF` along an ordinary functor `G : C ⥤ D`
is canonically isomorphic to `discreteNaturalMarkedPresheaf (G.op ⋙ F)`. -/
def discreteNaturalMarkedPresheafRestrictIso {C : Type u} [SmallCategory C]
    (G : C ⥤ D) (F : Dᵒᵖ ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).Quasicategory) :
    (MarkedSimplicialPresheafDiagram.restrict (discreteSimplicialMap G.toCatHom)).obj
        (discreteNaturalMarkedPresheaf F hF) ≅
      discreteNaturalMarkedPresheaf (G.op ⋙ F) (fun x ↦ hF (G.op.obj x)) :=
  MarkedSimplicialPresheafDiagram.isoOfValues _ _
    (fun x : C ↦ Iso.refl ((discreteNaturalMarkedPresheaf (G.op ⋙ F) (fun a ↦ hF (G.op.obj a))).value x))
    fun x y ↦ by
      have hact := MarkedSimplicialPresheafDiagram.restrict_obj_action
        (discreteSimplicialMap G.toCatHom) (discreteNaturalMarkedPresheaf F hF) x y
      change _ ≫ 𝟙 _ = (x ⟶[SSet.{u}] y) ◁ 𝟙 _ ≫ _
      rw [Category.comp_id, whiskerLeft_id, Category.id_comp, hact]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨f, z⟩
      let x' : C := x
      let y' : C := y
      let f' : x' ⟶ y' := f
      have hf : ((discreteSimplicialMap G.toCatHom).map x y).app d f = G.map f' := rfl
      change ((discreteNaturalMarkedPresheaf F hF).diagram.presheaf.action (G.obj x') (G.obj y')).app d
          ⟨((discreteSimplicialMap G.toCatHom).map x y).app d f, z⟩ =
        ((discreteNaturalMarkedPresheaf (G.op ⋙ F) (fun a ↦ hF (G.op.obj a))).diagram.presheaf.action
          x' y').app d ⟨f', z⟩
      rw [hf]
      have h1 := discreteContravariantMarkedPresheaf_action_app
        (RelativeNerve.relativeNerveEquivalenceMarkedDiagram F hF) (G.map f') d z
      have h2 := discreteContravariantMarkedPresheaf_action_app
        (RelativeNerve.relativeNerveEquivalenceMarkedDiagram (G.op ⋙ F) (fun a ↦ hF (G.op.obj a)))
        f' d z
      exact h1.trans h2.symm

private theorem naturalOverPoint_eq_of_isNaturallyMarked (X : MarkedSSet.{u})
    (hX : X.IsNaturallyMarked) (hQ : X.obj.Quasicategory) :
    (MarkedSSet.naturalOverPoint X.obj).left = X := by
  obtain ⟨C, hC, rfl⟩ := hX
  rfl

/-- A marked presheaf diagram on `discreteSimplicialCategory (Cat.of D)` with naturally marked
values is isomorphic to `discreteNaturalMarkedPresheaf` of its underlying contravariant diagram. -/
def discreteNaturalMarkedPresheafIsoOfNaturallyMarked
    (M : MarkedSimplicialPresheafDiagram (discreteSimplicialCategory (Cat.of D)))
    (hM : ∀ d : D, (M.value d).IsNaturallyMarked) :
    let F : Dᵒᵖ ⥤ SSet.{u} := discreteMarkedDiagramFunctor M ⋙ MarkedSSet.forget
    let hF : ∀ x, (F.obj x).Quasicategory := fun x ↦ by
      obtain ⟨C, hC, hEq⟩ := hM x.unop
      change (M.value x.unop).obj.Quasicategory
      rw [hEq]
      exact hC
    discreteNaturalMarkedPresheaf F hF ≅ M := by
  intro F hF
  have hval (d : D) : (discreteNaturalMarkedPresheaf F hF).value d = M.value d :=
    naturalOverPoint_eq_of_isNaturallyMarked (M.value d) (hM d) (hF (op d))
  refine MarkedSimplicialPresheafDiagram.isoOfValues _ _ (fun d ↦ eqToIso (hval d)) fun x y ↦ ?_
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, z⟩
  have hEqHom (a : D) : (eqToIso (hval a)).hom.hom = 𝟙 (M.value a).obj := by
    change MarkedSSet.forget.map (eqToHom (hval a)) = 𝟙 _
    rw [eqToHom_map]
    rfl
  change ((eqToIso (hval x)).hom.hom).app d
      (((discreteNaturalMarkedPresheaf F hF).diagram.presheaf.action x y).app d ⟨f, z⟩) =
    (M.diagram.presheaf.action x y).app d ⟨f, ((eqToIso (hval y)).hom.hom).app d z⟩
  rw [hEqHom x, hEqHom y]
  change ((discreteNaturalMarkedPresheaf F hF).diagram.presheaf.action x y).app d ⟨f, z⟩ =
    (M.diagram.presheaf.action x y).app d ⟨f, z⟩
  exact (discreteContravariantMarkedPresheaf_action_app _ f d z).trans (discreteArrowAction_app M f d z)

end DiscreteMarkedPresheaf

/-! ### Section 2: Contravariant nerve and classification of marked unstraightening -/

section ContravariantNerve

variable {D : Type u} [SmallCategory D]

/-- The canonical isomorphism `N(D) ≅ N(Dᵒᵖ)ᵒᵖ`. -/
@[expose] def nerveDoubleOpIso (D : Type u) [SmallCategory D] :
    nerve D ≅ (nerve Dᵒᵖ).op :=
  (SSet.opFunctorCompOpFunctorIso.app (nerve D)).symm ≪≫
    SSet.opFunctor.mapIso (nerveOpIso D).symm

/-- The canonical isomorphism `Cat.of D ≅ Cat.of Dᵒᵖᵒᵖ`. -/
private def catOpOpFunctor (D : Type u) [SmallCategory D] : D ⥤ Dᵒᵖᵒᵖ where
  obj d := op (op d)
  map f := f.op.op

private def catOpOpInvFunctor (D : Type u) [SmallCategory D] : Dᵒᵖᵒᵖ ⥤ D where
  obj d := d.unop.unop
  map f := f.unop.unop

private def discreteDoubleOpIso (D : Type u) [SmallCategory D] :
    discreteSimplicialCategory (Cat.of D) ≅ RelativeNerve.OrdinaryOppositeBase Dᵒᵖ where
  hom := discreteSimplicialMap (catOpOpFunctor D).toCatHom
  inv := discreteSimplicialMap (catOpOpInvFunctor D).toCatHom
  hom_inv_id := rfl
  inv_hom_id := rfl

private theorem nerveDoubleOpIso_augmentation_square (D : Type u) [SmallCategory D] :
    coherentRealization.map (nerveDoubleOpIso D).hom ≫
        RelativeNerve.ordinaryOppositeAugmentation Dᵒᵖ =
      coherentRealizationOrdinaryAugmentation D ≫ (discreteDoubleOpIso D).hom := by
  apply (coherentRealizationAdjunction.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  rw [RelativeNerve.ordinaryOppositeAugmentation, Adjunction.homEquiv_naturality_left,
    coherentRealizationOrdinaryAugmentation, coherentRealizationOrdinaryAugmentation,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (nerveDoubleOpIso D).hom ≫ (nerveOpIso Dᵒᵖ).inv ≫ nerveToDiscreteSimplicialNerve Dᵒᵖᵒᵖ =
    nerveToDiscreteSimplicialNerve D ≫
      simplicialNerveFunctor.map (discreteSimplicialMap (catOpOpFunctor D).toCatHom)
  rw [← nerveToDiscreteSimplicialNerve_naturality (catOpOpFunctor D)]
  apply SSet.hom_ext
  intro d
  rcases d with ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro c
  have h1 : ((nerveDoubleOpIso D).hom ≫ (nerveOpIso Dᵒᵖ).inv).app (op ⦋n⦌) c =
      (nerveMap (catOpOpFunctor D)).app (op ⦋n⦌) c := by
    have hD : (nerveDoubleOpIso D).hom.app (op ⦋n⦌) c =
        opObjEquiv.symm (reverseNerveChain D c) := rfl
    change (nerveOpIso Dᵒᵖ).inv.app (op ⦋n⦌) ((nerveDoubleOpIso D).hom.app (op ⦋n⦌) c) = _
    rw [hD, nerveOpIso_inv_app]
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
    · change op (op (c.obj i.rev.rev)) = op (op (c.obj i))
      rw [Fin.rev_rev]
    · have hf : homOfLE (Fin.rev_le_rev.2 (Fin.rev_le_rev.2 (leOfHom f))) =
          eqToHom (Fin.rev_rev i) ≫ f ≫ eqToHom (Fin.rev_rev j).symm :=
        Subsingleton.elim _ _
      change (c.map (homOfLE (Fin.rev_le_rev.2 (Fin.rev_le_rev.2 (leOfHom f))))).op.op =
        eqToHom _ ≫ (c.map f).op.op ≫ eqToHom _
      rw [hf, c.map_comp, c.map_comp, op_comp, op_comp, op_comp, op_comp,
        eqToHom_map, eqToHom_map]
      simp only [eqToHom_op]
  exact congrArg ((nerveToDiscreteSimplicialNerve Dᵒᵖᵒᵖ).app (op ⦋n⦌)) h1

/-- The classifying map `N(D)↑ ⟶ Cat∞ᵒᵖ` of a contravariant diagram `F : Dᵒᵖ ⥤ SSet.{u}` of
small quasicategories, obtained by taking the opposite of `strictQuasicategoryDiagramNerve F hF`
into `ambientOppositeCatInfinity`. -/
@[expose] def strictContravariantNerve (F : Dᵒᵖ ⥤ SSet.{u})
    (hF : ∀ x, (F.obj x).Quasicategory) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve D) ⟶ ambientOppositeCatInfinity.{u} :=
  (SSet.uliftFunctor.{u + 1, u}).map (nerveDoubleOpIso D).hom ≫
    (uliftOpIso.{u, u + 1} (nerve Dᵒᵖ)).inv ≫
    SSet.opFunctor.map (RelativeNerve.strictQuasicategoryDiagramNerve F hF) ≫
    catInfinity.oppositeIso.{u}.hom

/-- On vertices, `strictContravariantNerve F hF` sends `d : D` to `F.obj (op d)`. -/
theorem strictContravariantNerve_vertex (F : Dᵒᵖ ⥤ SSet.{u})
    (hF : ∀ x, (F.obj x).Quasicategory) (d : D) :
    ambientOppositeVertex
        ((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
          (SSet.uliftFunctor.{u + 1, u}).map (nervePoint d) ≫
          strictContravariantNerve F hF) =
      ⟨F.obj (op d), hF (op d)⟩ := by
  have hpt : ((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (nervePoint d) ≫
      (SSet.uliftFunctor.{u + 1, u}).map (nerveDoubleOpIso D).hom ≫
      (uliftOpIso.{u, u + 1} (nerve Dᵒᵖ)).inv).app (op ⦋0⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))) =
      opObjEquiv.symm (ULift.up (nerveEquiv.symm (op d))) := by
    apply opObjEquiv.injective
    apply ULift.ext
    apply (nerveEquiv (C := Dᵒᵖ)).injective
    have h0 : ((nerveDoubleOpIso D).hom).app (op ⦋0⦌) (nerveEquiv.symm d) =
        opObjEquiv.symm (reverseNerveChain D (nerveEquiv.symm d)) := rfl
    change nerveEquiv (opObjEquiv ((nerveDoubleOpIso D).hom.app (op ⦋0⦌) (nerveEquiv.symm d))) = op d
    rw [h0, Equiv.apply_symm_apply]
    rfl
  have hcomp :
      ((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nervePoint d) ≫
        strictContravariantNerve F hF) =
      ((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nervePoint d) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveDoubleOpIso D).hom ≫
        (uliftOpIso.{u, u + 1} (nerve Dᵒᵖ)).inv) ≫
      SSet.opFunctor.map (RelativeNerve.strictQuasicategoryDiagramNerve F hF) ≫
      catInfinity.oppositeIso.{u}.hom := by
    simp only [strictContravariantNerve, Category.assoc]
  rw [ambientOppositeVertex, hcomp, SSet.yonedaEquiv_comp]
  change (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
    ((catInfinity.oppositeIso.{u}.hom.app (op ⦋0⦌))
      ((SSet.opFunctor.map (RelativeNerve.strictQuasicategoryDiagramNerve F hF)).app (op ⦋0⦌)
        (((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
          (SSet.uliftFunctor.{u + 1, u}).map (nervePoint d) ≫
          (SSet.uliftFunctor.{u + 1, u}).map (nerveDoubleOpIso D).hom ≫
          (uliftOpIso.{u, u + 1} (nerve Dᵒᵖ)).inv).app (op ⦋0⦌)
            (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))))))).unop = _
  rw [hpt]
  change (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
    (catInfinity.oppositeIso.{u}.hom.app (op ⦋0⦌)
      (opObjEquiv.symm ((RelativeNerve.strictQuasicategoryDiagramNerve F hF).app (op ⦋0⦌)
        (ULift.up (nerveEquiv.symm (op d))))))).unop = _
  rw [catInfinity.oppositeIso_vertex, RelativeNerve.strictQuasicategoryDiagramNerve_vertex]

/-- `strictContravariantNerve` is strictly compatible with precomposition along an ordinary functor
`G : C ⥤ D`. -/
@[reassoc]
theorem strictContravariantNerve_restrict {C : Type u} [SmallCategory C]
    (G : C ⥤ D) (F : Dᵒᵖ ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).Quasicategory) :
    (SSet.uliftFunctor.{u + 1, u}).map (nerveMap G) ≫ strictContravariantNerve F hF =
      strictContravariantNerve (G.op ⋙ F) (fun x ↦ hF (G.op.obj x)) := by
  have hBase : nerveMap G ≫ (nerveDoubleOpIso D).hom =
      (nerveDoubleOpIso C).hom ≫ SSet.opFunctor.map (nerveMap G.op) := by
    simp only [nerveDoubleOpIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [← Category.assoc, Category.assoc ((SSet.opFunctorCompOpFunctorIso.app (nerve C)).inv)]
    have hnat : nerveMap G ≫ SSet.opFunctorCompOpFunctorIso.inv.app (nerve D) =
        SSet.opFunctorCompOpFunctorIso.inv.app (nerve C) ≫
          SSet.opFunctor.map (SSet.opFunctor.map (nerveMap G)) :=
      (SSet.opFunctorCompOpFunctorIso.inv.naturality (nerveMap G)).symm
    change (nerveMap G ≫ SSet.opFunctorCompOpFunctorIso.inv.app (nerve D)) ≫ _ =
      SSet.opFunctorCompOpFunctorIso.inv.app (nerve C) ≫ _
    rw [hnat, Category.assoc]
    congr 1
  have hNerve : (SSet.uliftFunctor.{u + 1, u}).map (nerveMap G.op) ≫
      RelativeNerve.strictQuasicategoryDiagramNerve F hF =
      RelativeNerve.strictQuasicategoryDiagramNerve (G.op ⋙ F) (fun x ↦ hF (G.op.obj x)) := by
    apply SSet.hom_ext
    intro d
    rcases d with ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro c
    refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) fun i j ↦ ?_
    simp only [eqToHom_refl, Category.comp_id]
    rfl
  unfold strictContravariantNerve
  rw [← Category.assoc, ← Functor.map_comp, hBase, Functor.map_comp, Category.assoc]
  have hU : (SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (nerveMap G.op)) ≫
      (uliftOpIso.{u, u + 1} (nerve Dᵒᵖ)).inv =
      (uliftOpIso.{u, u + 1} (nerve Cᵒᵖ)).inv ≫
        SSet.opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (nerveMap G.op)) := rfl
  rw [← Category.assoc ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (nerveMap G.op))),
    hU, Category.assoc, ← Category.assoc (SSet.opFunctor.map _), ← Functor.map_comp, hNerve]

/-- Pulling back `ordinaryOppositeMarkedPresheaf` of `F ⋙ SSet.opFunctor` along
`discreteDoubleOpIso D` recovers `discreteNaturalMarkedPresheaf F hF`. -/
private def restrictOppositeDiagramIso (F : Dᵒᵖ ⥤ SSet.{u})
    (hF : ∀ x, (F.obj x).Quasicategory) :
    (MarkedSimplicialPresheafDiagram.restrict (discreteDoubleOpIso D).hom).obj
        (RelativeNerve.ordinaryOppositeMarkedPresheaf
          (RelativeNerve.relativeNerveEquivalenceMarkedDiagram (F ⋙ SSet.opFunctor)
            (fun x ↦ letI := hF x; quasicategory_op))) ≅
      discreteNaturalMarkedPresheaf F hF := by
  let hFop : ∀ x, ((F ⋙ SSet.opFunctor).obj x).Quasicategory := fun x ↦
    letI := hF x; quasicategory_op
  let P := (MarkedSimplicialPresheafDiagram.restrict (discreteDoubleOpIso D).hom).obj
    (RelativeNerve.ordinaryOppositeMarkedPresheaf
      (RelativeNerve.relativeNerveEquivalenceMarkedDiagram (F ⋙ SSet.opFunctor) hFop))
  let Q := discreteNaturalMarkedPresheaf F hF
  let hvalIso (d : D) : P.value d ≅ Q.value d := by
    let C := F.obj (op d)
    let : C.Quasicategory := hF (op d)
    let : C.op.Quasicategory := quasicategory_op
    let : C.op.op.Quasicategory := quasicategory_op
    let eS : C.op.op ≅ C := SSet.opFunctorCompOpFunctorIso.app C
    have hmem (e : (Δ[1] : SSet.{u}) ⟶ C.op.op) :
        e ∈ (P.value d).marked ↔ e ≫ eS.hom ∈ (Q.value d).marked := by
      have hL : e ∈ (P.value d).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
        change MarkedSSet.unopEdge e ∈
          ((RelativeNerve.relativeNerveEquivalenceMarkedDiagram (F ⋙ SSet.opFunctor) hFop).obj
            (op d)).marked ↔ _
        rw [RelativeNerve.equivalenceMarkedDiagram_marks, MarkedSSet.yonedaEquiv_unopEdge]
        exact MarkedSSet.invStruct_unop_iff _
      have hR : e ≫ eS.hom ∈ (Q.value d).marked ↔
          Nonempty (Edge.mk' (SSet.yonedaEquiv (e ≫ eS.hom))).InvStruct :=
        MarkedSSet.mem_natural_iff_invStruct_terminal _
          (MarkedSSet.isCartesianFibration_toPoint C) stdSimplex.isTerminalObj₀ (e ≫ eS.hom)
      rw [hL, hR]
      constructor
      · intro h
        have hm := MarkedSSet.comp_mem_naturalOverPoint eS.hom
          ((MarkedSSet.mem_natural_iff_invStruct_terminal _
            (MarkedSSet.isCartesianFibration_toPoint C.op.op) stdSimplex.isTerminalObj₀ e).2 h)
        exact (MarkedSSet.mem_natural_iff_invStruct_terminal _
          (MarkedSSet.isCartesianFibration_toPoint C) stdSimplex.isTerminalObj₀ _).1 hm
      · intro h
        have hm := MarkedSSet.comp_mem_naturalOverPoint eS.inv
          ((MarkedSSet.mem_natural_iff_invStruct_terminal _
            (MarkedSSet.isCartesianFibration_toPoint C) stdSimplex.isTerminalObj₀
              (e ≫ eS.hom)).2 h)
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hm
        exact (MarkedSSet.mem_natural_iff_invStruct_terminal _
          (MarkedSSet.isCartesianFibration_toPoint C.op.op) stdSimplex.isTerminalObj₀ e).1 hm
    exact
      { hom := ⟨eS.hom, fun {_} he ↦ (hmem _).1 he⟩
        inv := ⟨eS.inv, fun {e} he ↦ (hmem (e ≫ eS.inv)).2 (by
          rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id])⟩
        hom_inv_id := MarkedSSet.hom_ext eS.hom_inv_id
        inv_hom_id := MarkedSSet.hom_ext eS.inv_hom_id }
  refine MarkedSimplicialPresheafDiagram.isoOfValues P Q hvalIso fun x y ↦ ?_
  have hact := MarkedSimplicialPresheafDiagram.restrict_obj_action (discreteDoubleOpIso D).hom
    (RelativeNerve.ordinaryOppositeMarkedPresheaf
      (RelativeNerve.relativeNerveEquivalenceMarkedDiagram (F ⋙ SSet.opFunctor) hFop)) x y
  rw [hact]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, z⟩
  have hl := RelativeNerve.ordinaryOppositePresheaf_action_app
    (RelativeNerve.relativeNerveEquivalenceMarkedDiagram (F ⋙ SSet.opFunctor) hFop ⋙
      MarkedSSet.forget) (op (show D from x)) (op (show D from y))
      (show (show D from x) ⟶ (show D from y) from f).op z
  have hr := discreteContravariantMarkedPresheaf_action_app
    (RelativeNerve.relativeNerveEquivalenceMarkedDiagram F hF)
    (show (show D from x) ⟶ (show D from y) from f) d
    (((hvalIso y).hom).hom.app d z)
  have hnat := ConcreteCategory.congr_hom
    (NatTrans.congr_app (SSet.opFunctorCompOpFunctorIso.hom.naturality
      (F.map (show (show D from x) ⟶ (show D from y) from f).op)) d) z
  change ((hvalIso x).hom.hom).app d
      (((RelativeNerve.ordinaryOppositePresheaf
        (RelativeNerve.relativeNerveEquivalenceMarkedDiagram (F ⋙ SSet.opFunctor) hFop ⋙
          MarkedSSet.forget)).action (op (op (show D from x))) (op (op (show D from y)))).app d
        ⟨(show (show D from x) ⟶ (show D from y) from f).op.op, z⟩) =
    (Q.diagram.presheaf.action x y).app d ⟨f, ((hvalIso y).hom.hom).app d z⟩
  rw [hl]
  have hnat' : ((hvalIso x).hom.hom).app d
      ((SSet.opFunctor.map ((RelativeNerve.relativeNerveEquivalenceMarkedDiagram (F ⋙ SSet.opFunctor)
        hFop ⋙ MarkedSSet.forget).map (show (show D from x) ⟶ (show D from y) from f).op)).app d z) =
      ((RelativeNerve.relativeNerveEquivalenceMarkedDiagram F hF).map
        (show (show D from x) ⟶ (show D from y) from f).op).hom.app d (((hvalIso y).hom.hom).app d z) :=
    hnat
  exact hnat'.trans hr.symm

/-- The universe lift reflects Cartesian edges. -/
theorem isCartesianEdge_of_uliftFunctor_map {E S : SSet.{u}} {p : E ⟶ S}
    {e : (Δ[1] : SSet.{u}) ⟶ E}
    (he : IsCartesianEdge ((SSet.uliftFunctor.{u + 1, u}).map p)
      ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map e)) :
    IsCartesianEdge p e := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn p e).2
  intro n f g sq hLast
  let eH := uliftHornIso.{u, u + 1} (0 + n + 2) (Fin.last (0 + n + 2))
  let eS := uliftStdIso.{u, u + 1} ⦋0 + n + 2⦌
  let f' : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u + 1}) ⟶ L.obj E := eH.inv ≫ L.map f
  let g' : (Δ[0 + n + 2] : SSet.{u + 1}) ⟶ L.obj S := eS.inv ≫ L.map g
  have hsq' : CommSq f' (horn.{u + 1} (0 + n + 2) (Fin.last (0 + n + 2))).ι (L.map p) g' := ⟨by
    dsimp only [f', g']
    rw [Category.assoc, ← L.map_comp, sq.w, L.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1⟩
  have hLast' : lastOuterHornFinalEdge.{u + 1} n ≫ f' =
      (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map e := by
    dsimp only [f']
    rw [← Category.assoc]
    have hEdgeCompat : lastOuterHornFinalEdge.{u + 1} n ≫ eH.inv =
        (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map (lastOuterHornFinalEdge.{u} n) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      apply (cancel_mono (horn.{u + 1} (0 + n + 2) (Fin.last (0 + n + 2))).ι).1
      rw [Category.assoc, Category.assoc, uliftHornIso_ι (0 + n + 2) (Fin.last (0 + n + 2)),
        lastOuterHornFinalEdge_comp_inclusion]
      dsimp only [L]
      rw [← Category.assoc, ← Functor.map_comp, lastOuterHornFinalEdge_comp_inclusion]
      rfl
    rw [hEdgeCompat, Category.assoc, ← L.map_comp, hLast]
  obtain ⟨⟨l'⟩⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn (L.map p) _).1 he) n hsq' hLast'
  let l : (Δ[0 + n + 2] : SSet.{u}) ⟶ E := ff.preimage (eS.hom ≫ l'.l)
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply ff.map_injective
    change L.map ((horn.{u} (0 + n + 2) (Fin.last (0 + n + 2))).ι ≫ l) = L.map f
    rw [L.map_comp, ff.map_preimage, ← Category.assoc]
    have hi : L.map (horn.{u} (0 + n + 2) (Fin.last (0 + n + 2))).ι ≫ eS.hom =
        eH.hom ≫ (horn.{u + 1} (0 + n + 2) (Fin.last (0 + n + 2))).ι :=
      (uliftHornIso_ι (0 + n + 2) (Fin.last (0 + n + 2))).symm
    rw [hi, Category.assoc, l'.fac_left, Iso.hom_inv_id_assoc]
  · apply ff.map_injective
    change L.map (l ≫ p) = L.map g
    rw [L.map_comp, ff.map_preimage, Category.assoc, l'.fac_right, Iso.hom_inv_id_assoc]

/-- The one-step universe lift preserves equivalence of Cartesian fibrations. -/
theorem CartesianFibrationsEquivalent.uliftFunctor_map {X Y S : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} (h : CartesianFibrationsEquivalent p q) :
    CartesianFibrationsEquivalent
      ((SSet.uliftFunctor.{u + 1, u}).map p) ((SSet.uliftFunctor.{u + 1, u}).map q) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}
  obtain ⟨f, hf, hfe, hfc⟩ := h
  refine ⟨L.map f, by rw [← L.map_comp, hf], fun a ha ↦ ?_,
    .of_categoricalEquivalences _ (categoricalEquivalences_uliftFunctor_map hfc.categoricalEquivalences)⟩
  let a₀ : (Δ[1] : SSet.{u}) ⟶ X := ff.preimage ((uliftStdIso.{u, u + 1} ⦋1⦌).hom ≫ a)
  have haEq : a = (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map a₀ := by
    rw [ff.map_preimage, Iso.inv_hom_id_assoc]
  rw [haEq] at ha ⊢
  rw [Category.assoc, ← L.map_comp]
  exact isCartesianEdge_uliftFunctor_map (hfe a₀ (isCartesianEdge_of_uliftFunctor_map ha))

/-- Classification of Cartesian fibrations is invariant under `CartesianFibrationsEquivalent`. -/
theorem ClassifiesCartesianFibration.of_cartesianFibrationsEquivalent {X Y S : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ ambientOppositeCatInfinity.{u}}
    (hp : IsCartesianFibration p) (h : CartesianFibrationsEquivalent p q)
    (hχ : ClassifiesCartesianFibration q χ) :
    ClassifiesCartesianFibration p χ :=
  ⟨hp, h.uliftFunctor_map.trans hχ.2⟩

/-- **Classification of marked unstraightening on an ordinary small category.**
For every small category `D` and every contravariant diagram `F : Dᵒᵖ ⥤ SSet.{u}` of small
quasicategories, the contravariant nerve `strictContravariantNerve F hF` classifies the marked
unstraightening of `discreteNaturalMarkedPresheaf F hF` along `coherentRealizationOrdinaryAugmentation D`. -/
theorem classifiesCartesianFibration_unstraightening_discreteNaturalMarkedPresheaf
    (F : Dᵒᵖ ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).Quasicategory) :
    ClassifiesCartesianFibration
      (unstraighteningProjection (coherentRealizationOrdinaryAugmentation D)
        (discreteNaturalMarkedPresheaf F hF))
      (strictContravariantNerve F hF) := by
  let Fop := F ⋙ SSet.opFunctor
  have hFop : ∀ x, (Fop.obj x).Quasicategory := fun x ↦ letI := hF x; quasicategory_op
  let φD := coherentRealizationOrdinaryAugmentation D
  let φOp := RelativeNerve.ordinaryOppositeAugmentation Dᵒᵖ
  let M := discreteNaturalMarkedPresheaf F hF
  let MOp := RelativeNerve.ordinaryOppositeMarkedPresheaf
    (RelativeNerve.relativeNerveEquivalenceMarkedDiagram Fop hFop)
  let eB := nerveDoubleOpIso D
  let eC := discreteDoubleOpIso D
  -- Step 1: Identify `Un⁺_{φD}(M)` with the pullback of `Un⁺_{φOp}(MOp)` along `eB.hom`.
  let ePb := (coherentMarkedUnstraighteningPullbackIso eB.hom eC.hom φD φOp
    (nerveDoubleOpIso_augmentation_square D)).app MOp
  let eDiag := (coherentMarkedUnstraighteningFunctor φD).mapIso (restrictOppositeDiagramIso F hF)
  let eUn : (Over.pullback (MarkedSSet.sharp.map eB.hom)).obj
        ((coherentMarkedUnstraighteningFunctor φOp).obj MOp) ≅
      (coherentMarkedUnstraighteningFunctor φD).obj M :=
    ePb ≪≫ eDiag
  -- Step 2: Compare `Un⁺_{φOp}(MOp)` with the opposite relative nerve of `Fop` over `N(Dᵒᵖ)ᵒᵖ`.
  let pRel : (relativeNerve Fop).op ⟶ (nerve Dᵒᵖ).op :=
    SSet.opFunctor.map (relativeNerveProjection Fop)
  have hpRel : IsCartesianFibration pRel :=
    RelativeNerve.isCocartesianFibration_relativeNerveProjection hFop
  let pRelD : pullback pRel eB.hom ⟶ nerve D := pullback.snd pRel eB.hom
  have hpRelD : IsCartesianFibration pRelD :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback pRel eB.hom) hpRel
  have hpUn : IsCartesianFibration (unstraighteningProjection φD M) :=
    isCartesianFibration_unstraightening φD M (discreteNaturalMarkedPresheaf_isNaturallyMarked F hF)
  have hpUnOp : IsCartesianFibration (unstraighteningProjection φOp MOp) :=
    ((MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1
      (RelativeNerve.classifiedOrdinaryDiagramOver_rlp Fop hFop)).1
  have hRelToUnOp : CartesianFibrationsEquivalent pRel (unstraighteningProjection φOp MOp) := by
    refine (MarkedSSet.exists_isCartesianEquivalence_iff hpRel _
      (RelativeNerve.classifiedOrdinaryDiagramOver_rlp Fop hFop)).1 ?_
    refine ⟨(RelativeNerve.oppositeMarkedRelativeNerveIsoNatural Fop hFop).hom ≫
      RelativeNerve.markedRelativeNerveComparisonOver
        (RelativeNerve.relativeNerveEquivalenceMarkedDiagram Fop hFop), ?_⟩
    exact (MarkedSSet.cartesianEquivalences _).comp_mem _ _
      (MarkedSSet.isCartesianEquivalence_of_isIso _)
      (RelativeNerve.isCartesianEquivalence_markedRelativeNerveComparisonOver Fop hFop)
  -- Pull back along `eB.hom` to get `CartesianFibrationsEquivalent pRelD (unstraighteningProjection φD M)`.
  have hPbEquiv : CartesianFibrationsEquivalent pRelD
      (pullback.snd (unstraighteningProjection φOp MOp) eB.hom) :=
    hRelToUnOp.pullback_snd hpRel hpUnOp eB.hom
  let eForget : Over.mk (pullback.snd (unstraighteningProjection φOp MOp) eB.hom) ≅
      Over.mk (unstraighteningProjection φD M) :=
    (forgetMarkedPullbackIso eB.hom ((coherentMarkedUnstraighteningFunctor φOp).obj MOp)).symm ≪≫
      (MarkedSSet.forgetOver (nerve D)).mapIso eUn
  have hRelToUn : CartesianFibrationsEquivalent pRelD (unstraighteningProjection φD M) :=
    hPbEquiv.trans (.of_iso ((Over.forget _).mapIso eForget) (Over.w eForget.hom))
  -- Step 3: `pRel` is classified by `op (strictQuasicategoryDiagramNerve F hF) ≫ oppositeIso.hom`.
  have hClassRel : ClassifiesCartesianFibration pRel
      ((uliftOpIso.{u, u + 1} (nerve Dᵒᵖ)).inv ≫
        SSet.opFunctor.map (RelativeNerve.strictQuasicategoryDiagramNerve F hF) ≫
        catInfinity.oppositeIso.{u}.hom) := by
    have hRaw := RelativeNerve.isCartesianClassifiedBy_opposite_relativeNerve_opDiagram F hF
    -- Transport `IsCartesianClassifiedBy` along `uliftOpIso` on both total space and base.
    have hClass := (BicartesianDualClassification.classifiesCartesianFibration_iff_isCartesianClassifiedBy
      (p := pRel)
      (χ := (uliftOpIso.{u, u + 1} (nerve Dᵒᵖ)).inv ≫
        SSet.opFunctor.map (RelativeNerve.strictQuasicategoryDiagramNerve F hF) ≫
        catInfinity.oppositeIso.{u}.hom)).2
    apply hClass
    refine ⟨hpRel, ?_⟩
    obtain ⟨hpL, cmp, hcmp⟩ := hRaw
    let L := SSet.uliftFunctor.{u + 1, u}
    let eSrcBase := (uliftOpIso.{u, u + 1} (nerve Dᵒᵖ)).symm
    let eSrcTot := (uliftOpIso.{u, u + 1} (relativeNerve Fop)).symm
    have hsq : IsPullback eSrcTot.hom (L.map pRel)
        (SSet.opFunctor.map (L.map (relativeNerveProjection Fop))) eSrcBase.hom :=
      IsPullback.of_horiz_isIso ⟨rfl⟩
    have hpb := MarkedSSet.isPullback_naturalHom_of_isPullback hsq hpL
    let e1 : MarkedSSetOver.mk (MarkedSSet.natural (L.map pRel)
          (isCartesianFibration_uliftFunctor_map hpRel)) (L.map pRel) ≅
        (Over.pullback (MarkedSSet.sharp.map eSrcBase.hom)).obj
          (MarkedSSetOver.mk (MarkedSSet.natural _ hpL) _) :=
      Over.isoMk hpb.isoPullback hpb.isoPullback_hom_snd
    let m1 := (Over.pullback (MarkedSSet.sharp.map eSrcBase.hom)).map cmp
    let e2 := (Over.pullbackComp (MarkedSSet.sharp.map eSrcBase.hom)
      (MarkedSSet.sharp.map (SSet.opFunctor.map (RelativeNerve.strictQuasicategoryDiagramNerve F hF) ≫
        catInfinity.oppositeIso.{u}.hom))).symm.app ambientMarkedUniversalProjection.{u}
    have hX : MarkedSSet.markedAnodyne.rlp
        (MarkedSSetOver.mk (MarkedSSet.natural _ hpL) _).hom :=
      MarkedSSet.rlp_markedAnodyne_naturalHom hpL
    have hY : MarkedSSet.markedAnodyne.rlp
        ((Over.pullback (MarkedSSet.sharp.map
          (SSet.opFunctor.map (RelativeNerve.strictQuasicategoryDiagramNerve F hF) ≫
            catInfinity.oppositeIso.{u}.hom))).obj ambientMarkedUniversalProjection.{u}).hom :=
      MarkedSSet.markedAnodyne.rlp.of_isPullback (IsPullback.of_hasPullback _ _)
        (rlp_markedAnodyne_unstraightening _ _ fun x ↦
          ⟨_, (quasicategory_ulift_iff _).2 x.unop.2, rfl⟩)
    have hm1 : MarkedSSet.IsCartesianEquivalence m1 :=
      RelativeNerve.isCartesianEquivalence_pullback_of_isIso eSrcBase hX hY cmp hcmp
    refine ⟨isCartesianFibration_uliftFunctor_map hpRel, e1.hom ≫ m1 ≫ e2.hom, ?_⟩
    exact (MarkedSSet.cartesianEquivalences _).comp_mem _ _
      (MarkedSSet.isCartesianEquivalence_of_isIso _)
      ((MarkedSSet.cartesianEquivalences _).comp_mem _ _ hm1
        (MarkedSSet.isCartesianEquivalence_of_isIso _))
  -- Step 4: Pull back classification along `eB.hom` and transfer along `hRelToUn.symm`.
  have hClassRelD : ClassifiesCartesianFibration pRelD (strictContravariantNerve F hF) :=
    hClassRel.of_isPullback (IsPullback.of_hasPullback pRel eB.hom)
  exact hClassRelD.of_cartesianFibrationsEquivalent hpUn (hRelToUn.symm hpRelD hpUn)

end ContravariantNerve

/-! ### Section 3: Strictification of any classified Cartesian fibration over `N(D)` -/

section StrictificationOverNerve

variable {D : Type u} [SmallCategory D]

/-- A Cartesian fibration classified by `χ : S↑ ⟶ Cat∞ᵒᵖ` has its strict fiber over any vertex
`s : Δ[0] ⟶ S` categorically equivalent to the quasicategory value `χ(s)`. -/
theorem ClassifiesCartesianFibration.exists_fiber_equivalence_vertex
    {E S : SSet.{u}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ ambientOppositeCatInfinity.{u}}
    (hχ : ClassifiesCartesianFibration p χ) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    ∃ f : (ambientOppositeVertex
        ((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map s ≫ χ)).1 ⟶
        pullback p s,
      SimplicialMap.IsCategoricalEquivalence f := by
  have h := exists_fiber_equivalence_liftPoint hχ s
  exact h

/-- **Strictification and unstraightening model over the nerve of a small category.**
Given a small category `D`, a Cartesian fibration `p : X ⟶ N(D)`, and a classifying diagram
`χ : N(D)↑ ⟶ Cat∞ᵒᵖ`, there exists a strict contravariant diagram `F : Dᵒᵖ ⥤ SSet.{u}` of
small quasicategories such that, setting `R := discreteNaturalMarkedPresheaf F hF` and
`φ := coherentRealizationOrdinaryAugmentation D`:
1. `χ` is homotopic to the contravariant nerve `strictContravariantNerve F hF`;
2. `strictContravariantNerve F hF` classifies `unstraighteningProjection φ R`;
3. `p` is Cartesian equivalent to `unstraighteningProjection φ R` over `N(D)`, witnessed by a
   marked Cartesian equivalence `X♮ ⟶ Un⁺_φ(R)` over `N(D)`;
4. for every `d : D`, the fiber `pullback p (nervePoint d)` is categorically equivalent both to
   `F.obj (op d)` and to `pullback (unstraighteningProjection φ R) (nervePoint d)`. -/
theorem exists_strictModel_over_nerve {X : SSet.{u}}
    (p : X ⟶ nerve D) (hp : IsCartesianFibration p)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (nerve D) ⟶ ambientOppositeCatInfinity.{u})
    (hχ : ClassifiesCartesianFibration p χ) :
    ∃ (F : Dᵒᵖ ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).Quasicategory),
      let R := discreteNaturalMarkedPresheaf F hF
      let φ := coherentRealizationOrdinaryAugmentation D
      AreHomotopic χ (strictContravariantNerve F hF) ∧
      ClassifiesCartesianFibration (unstraighteningProjection φ R) (strictContravariantNerve F hF) ∧
      CartesianFibrationsEquivalent p (unstraighteningProjection φ R) ∧
      (∃ w : MarkedSSetOver.mk (MarkedSSet.natural p hp) p ⟶
          (coherentMarkedUnstraighteningFunctor φ).obj R,
        MarkedSSet.IsCartesianEquivalence w) ∧
      (∀ d : D,
        (∃ f : F.obj (op d) ⟶ pullback p (nervePoint d),
          SimplicialMap.IsCategoricalEquivalence f) ∧
        (∃ g : pullback p (nervePoint d) ⟶ pullback (unstraighteningProjection φ R) (nervePoint d),
          SimplicialMap.IsCategoricalEquivalence g)) := by
  let B := discreteSimplicialCategory (Cat.of D)
  let φ := coherentRealizationOrdinaryAugmentation D
  obtain ⟨slice, projective, _, hSC, hSW, hAllCof, hPC, hPW, hPF, _, hIdCrit⟩ :=
    exists_originalMarkedStraighteningIdentityLabelEquivalence.{u}
  let : ModelCategory (MarkedSSetOver (nerve D)) := slice (nerve D)
  let : ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj (nerve D))) :=
    projective (coherentRealization.obj (nerve D))
  let : ModelCategory (MarkedSimplicialPresheafDiagram B) := projective B
  have hφ : SimplicialFunctor.IsGeometricEquivalence φ :=
    (JoyalBergner.bergnerWeakEquivalences_iff φ).1
      (coherentRealizationOrdinaryAugmentation_weakEquivalence (Cat.of D))
  have hCrit := coherentMarkedStraightening_criterion_of_geometricEquivalence φ
    (hSC (nerve D)) (hSW (nerve D)) (hPC _) (hPC B) (hPF _) (hPF B) (hPW _) (hPW B)
    (hIdCrit (nerve D)) hφ
  let M : MarkedSSetOver (nerve D) := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
  let : IsCofibrant M := hAllCof (nerve D) M
  let adj := coherentMarkedStraighteningAdjunction φ
  let fac := factorizationData (trivialCofibrations (MarkedSimplicialPresheafDiagram B))
    (fibrations (MarkedSimplicialPresheafDiagram B))
    (terminal.from ((coherentMarkedStraighteningFunctor φ).obj M))
  let R₀ : MarkedSimplicialPresheafDiagram B := fac.Z
  let η : (coherentMarkedStraighteningFunctor φ).obj M ⟶ R₀ := fac.i
  have hηt := (mem_trivialCofibrations_iff η).1 fac.hi
  let : WeakEquivalence η := hηt.2
  have hR₀f : IsFibrant R₀ := by
    rw [isFibrant_iff, fibration_iff]
    have hTerm : terminal.from R₀ = fac.p := terminal.hom_ext _ _
    rw [hTerm]
    exact fac.hp
  have hR₀ : ∀ d : B, (R₀.value d).IsNaturallyMarked := by
    intro d
    obtain ⟨hQ, hM⟩ := markedValues_of_projectiveFibrant (hPF B) R₀
    let : (R₀.value d).obj.Quasicategory := hQ d
    refine ⟨(R₀.value d).obj, hQ d, markedSSet_eq_of_marked_eq rfl fun e ↦ ?_⟩
    change e ∈ _ ↔ e ≫ 𝟙 (R₀.value d).obj ∈ _
    rw [Category.comp_id, mem_naturalOverPoint_iff]
    exact hM d e
  let F : Dᵒᵖ ⥤ SSet.{u} := discreteMarkedDiagramFunctor R₀ ⋙ MarkedSSet.forget
  have hF : ∀ x, (F.obj x).Quasicategory := fun x ↦ by
    obtain ⟨C, hC, hEq⟩ := hR₀ x.unop
    change (R₀.value x.unop).obj.Quasicategory
    rw [hEq]
    exact hC
  let R := discreteNaturalMarkedPresheaf F hF
  let eRF : R ≅ R₀ := discreteNaturalMarkedPresheafIsoOfNaturallyMarked R₀ hR₀
  have huW : WeakEquivalence (adj.homEquiv M R₀ η) := by
    apply (hCrit M R₀ _).2
    rw [Equiv.symm_apply_apply]
    infer_instance
  have huCE : MarkedSSet.IsCartesianEquivalence (adj.homEquiv M R₀ η) := by
    have h := (weakEquivalence_iff _).1 huW
    rw [hSW (nerve D)] at h
    exact h
  let w : M ⟶ (coherentMarkedUnstraighteningFunctor φ).obj R :=
    adj.homEquiv M R₀ η ≫ ((coherentMarkedUnstraighteningFunctor φ).mapIso eRF.symm).hom
  have hwCE : MarkedSSet.IsCartesianEquivalence w :=
    (MarkedSSet.cartesianEquivalences (nerve D)).comp_mem _ _ huCE
      (MarkedSSet.isCartesianEquivalence_of_isIso _)
  have hRnat : ∀ d : B, (R.value d).IsNaturallyMarked :=
    discreteNaturalMarkedPresheaf_isNaturallyMarked F hF
  have hq : IsCartesianFibration (unstraighteningProjection φ R) :=
    isCartesianFibration_unstraightening φ R hRnat
  have hEquiv : CartesianFibrationsEquivalent p (unstraighteningProjection φ R) :=
    (MarkedSSet.exists_isCartesianEquivalence_iff hp _
      (rlp_markedAnodyne_unstraightening φ R hRnat)).1 ⟨w, hwCE⟩
  have hClassUn : ClassifiesCartesianFibration (unstraighteningProjection φ R)
      (strictContravariantNerve F hF) :=
    classifiesCartesianFibration_unstraightening_discreteNaturalMarkedPresheaf F hF
  have hClassP : ClassifiesCartesianFibration p (strictContravariantNerve F hF) :=
    hClassUn.of_cartesianFibrationsEquivalent hp hEquiv
  have hHom : AreHomotopic χ (strictContravariantNerve F hF) :=
    hχ.areHomotopic hClassP
  refine ⟨F, hF, hHom, hClassUn, hEquiv, ⟨w, hwCE⟩, fun d ↦ ⟨?_, ?_⟩⟩
  · have hfib := hClassP.exists_fiber_equivalence_vertex (nervePoint d)
    have hvert := strictContravariantNerve_vertex F hF d
    rw [hvert] at hfib
    exact hfib
  · exact hEquiv.exists_fiber_equivalence hp hq (nervePoint d)

end StrictificationOverNerve

/-! ### Section 4: Left-cone strictification model for HTT Proposition 3.3.4.2 -/

section LeftConeModel

/-- Postcomposition `Over.map (sharp.map g)` preserves Cartesian equivalences for any map of bases
`g : T ⟶ S`. -/
theorem MarkedSSet.isCartesianEquivalence_overMap {T S : SSet.{u}} (g : T ⟶ S)
    {X Y : MarkedSSetOver T} {f : X ⟶ Y} (hf : MarkedSSet.IsCartesianEquivalence f) :
    MarkedSSet.IsCartesianEquivalence ((Over.map (MarkedSSet.sharp.map g)).map f) := by
  intro Z p hp
  let p' := pullback.snd p g
  have hp' : IsCartesianFibration p' :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p g) hp
  let Z' : MarkedSSetOver T := MarkedSSetOver.mk (MarkedSSet.natural p' hp') p'
  let Z0 : MarkedSSetOver S := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
  have hpb := MarkedSSet.isPullback_naturalHom_of_isPullback (IsPullback.of_hasPullback p g) hp
  let toM (A : MarkedSSetOver T) :
      MarkedSSet.markedMapOver ((Over.map (MarkedSSet.sharp.map g)).obj A) Z0 ⟶
        MarkedSSet.markedMapOver A Z' :=
    (MarkedSSet.markedMapOverEquiv A Z' _).symm
      ⟨hpb.lift
        (MarkedSSet.markedMapOverEquiv ((Over.map (MarkedSSet.sharp.map g)).obj A) Z0 _ (𝟙 _)).1
        (fst A.left _ ≫ A.hom) (by
          have h := (MarkedSSet.markedMapOverEquiv
            ((Over.map (MarkedSSet.sharp.map g)).obj A) Z0 _ (𝟙 _)).2
          exact h.trans (Category.assoc _ _ _).symm),
        hpb.lift_snd _ _ _⟩
  let invM (A : MarkedSSetOver T) :
      MarkedSSet.markedMapOver A Z' ⟶
        MarkedSSet.markedMapOver ((Over.map (MarkedSSet.sharp.map g)).obj A) Z0 :=
    (MarkedSSet.markedMapOverEquiv ((Over.map (MarkedSSet.sharp.map g)).obj A) Z0 _).symm
      ⟨(MarkedSSet.markedMapOverEquiv A Z' _ (𝟙 _)).1 ≫
          MarkedSSet.naturalBaseChangeMap (IsPullback.of_hasPullback p g) hp, by
        rw [Category.assoc]
        change (MarkedSSet.markedMapOverEquiv A Z' _ (𝟙 _)).1 ≫
            MarkedSSet.naturalBaseChangeMap (IsPullback.of_hasPullback p g) hp ≫
            MarkedSSet.naturalHom p hp = _
        rw [hpb.w, ← Category.assoc]
        change ((MarkedSSet.markedMapOverEquiv A Z' _ (𝟙 _)).1 ≫ Z'.hom) ≫ _ = _
        rw [(MarkedSSet.markedMapOverEquiv A Z' _ (𝟙 _)).2, Category.assoc]
        rfl⟩
  let baseIso (A : MarkedSSetOver T) :
      MarkedSSet.markedMapOver ((Over.map (MarkedSSet.sharp.map g)).obj A) Z0 ≅
        MarkedSSet.markedMapOver A Z' :=
    { hom := toM A
      inv := invM A
      hom_inv_id := by
        apply (MarkedSSet.markedMapOverEquiv
          ((Over.map (MarkedSSet.sharp.map g)).obj A) Z0 _).injective
        apply Subtype.ext
        rw [MarkedSSet.markedMapOverEquiv_comp]
        change A.left ◁ toM A ≫
            (MarkedSSet.markedMapOverEquiv _ Z0 _ (invM A)).1 = _
        dsimp only [invM]
        rw [Equiv.apply_symm_apply, ← Category.assoc, ← MarkedSSet.markedMapOverEquiv_comp,
          Category.comp_id]
        dsimp only [toM]
        rw [Equiv.apply_symm_apply]
        exact hpb.lift_fst _ _ _
      inv_hom_id := by
        apply (MarkedSSet.markedMapOverEquiv A Z' _).injective
        apply Subtype.ext
        rw [MarkedSSet.markedMapOverEquiv_comp]
        dsimp only [toM]
        rw [Equiv.apply_symm_apply]
        apply hpb.hom_ext
        · rw [Category.assoc, hpb.lift_fst]
          change ((Over.map (MarkedSSet.sharp.map g)).obj A).left ◁ invM A ≫
              (MarkedSSet.markedMapOverEquiv ((Over.map (MarkedSSet.sharp.map g)).obj A) Z0 _
                (𝟙 _)).1 = _
          rw [← MarkedSSet.markedMapOverEquiv_comp, Category.comp_id]
          dsimp only [invM]
          rw [Equiv.apply_symm_apply]
        · rw [Category.assoc, hpb.lift_snd, ← Category.assoc, whiskerLeft_fst]
          exact (MarkedSSet.markedMapOverEquiv A Z' _ (𝟙 _)).2.symm }
  have hnatM : MarkedSSet.markedMapOverPrecomp ((Over.map (MarkedSSet.sharp.map g)).map f) Z0 ≫
        (baseIso X).hom =
      (baseIso Y).hom ≫ MarkedSSet.markedMapOverPrecomp f Z' := by
    apply (MarkedSSet.markedMapOverEquiv X Z' _).injective
    apply Subtype.ext
    rw [MarkedSSet.markedMapOverEquiv_comp, MarkedSSet.markedMapOverEquiv_comp_precomp]
    dsimp only [baseIso, toM]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply hpb.hom_ext
    · rw [Category.assoc, hpb.lift_fst, Category.assoc, hpb.lift_fst]
      change ((Over.map (MarkedSSet.sharp.map g)).obj X).left ◁
            MarkedSSet.markedMapOverPrecomp ((Over.map (MarkedSSet.sharp.map g)).map f) Z0 ≫
          (MarkedSSet.markedMapOverEquiv ((Over.map (MarkedSSet.sharp.map g)).obj X) Z0 _
            (𝟙 _)).1 =
        ((Over.map (MarkedSSet.sharp.map g)).map f).left ▷ _ ≫
          (MarkedSSet.markedMapOverEquiv ((Over.map (MarkedSSet.sharp.map g)).obj Y) Z0 _
            (𝟙 _)).1
      rw [← MarkedSSet.markedMapOverEquiv_comp, Category.comp_id,
        ← MarkedSSet.markedMapOverEquiv_comp_precomp, Category.id_comp]
    · rw [Category.assoc, hpb.lift_snd, Category.assoc, hpb.lift_snd,
        ← Category.assoc, whiskerLeft_fst, ← Category.assoc, whiskerRight_fst, Category.assoc,
        Over.w f]
  have hnat : MarkedSSet.flatMapOverPrecomp ((Over.map (MarkedSSet.sharp.map g)).map f) Z0 ≫
        (baseIso X).hom.hom =
      (baseIso Y).hom.hom ≫ MarkedSSet.flatMapOverPrecomp f Z' :=
    congrArg MarkedSSet.Hom.hom hnatM
  have hIsoX : IsIso (baseIso X).hom.hom := (MarkedSSet.forget.mapIso (baseIso X)).isIso_hom
  have hIsoY : IsIso (baseIso Y).hom.hom := (MarkedSSet.forget.mapIso (baseIso Y)).isIso_hom
  have hEq := (hf p' hp').categoricalEquivalences
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply SSet.categoricalEquivalences.of_postcomp _ (baseIso X).hom.hom
    (SSet.categoricalEquivalences.of_isIso _)
  rw [hnat]
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) hEq

/-- For any Cartesian fibration `q : Yb ⟶ K◁`, condition (2) of HTT Proposition 3.3.4.2
(`IsCartesianEquivalence (leftConeRestrictionInclusion q hq)`) is equivalent to the counit of
`Over.map (sharp.map ι) ⊣ Over.pullback (sharp.map ι)` at `Yb♮` being a Cartesian equivalence
over `K◁`. -/
theorem isCartesianEquivalence_leftConeRestrictionInclusion_iff_counit
    {K Yb : SSet.{u}} (q : Yb ⟶ simplicialLeftCone K) (hq : IsCartesianFibration q) :
    MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion q hq) ↔
      MarkedSSet.IsCartesianEquivalence
        ((Over.mapPullbackAdj (MarkedSSet.sharp.map (simplicialLeftConeDiagram.app K))).counit.app
          (MarkedSSetOver.mk (MarkedSSet.natural q hq) q)) := by
  let ι := simplicialLeftConeDiagram.app K
  let Y := MarkedSSetOver.mk (MarkedSSet.natural q hq) q
  let hpb := MarkedSSet.isPullback_naturalHom_of_isPullback (IsPullback.of_hasPullback q ι) hq
  let ePb : (Over.pullback (MarkedSSet.sharp.map ι)).obj Y ≅
      MarkedSSetOver.mk (MarkedSSet.natural (pullback.snd q ι)
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q ι) hq))
        (pullback.snd q ι) :=
    Over.isoMk hpb.isoPullback.symm hpb.isoPullback_inv_snd
  let eSrc := (Over.map (MarkedSSet.sharp.map ι)).mapIso ePb
  have hcomm : eSrc.inv ≫
      (Over.mapPullbackAdj (MarkedSSet.sharp.map ι)).counit.app Y =
      MarkedSSet.leftConeRestrictionInclusion q hq := by
    apply Over.OverMorphism.ext
    exact hpb.isoPullback_hom_fst
  rw [← hcomm]
  exact ⟨fun h ↦ (MarkedSSet.cartesianEquivalences _).of_precomp _ _
      (MarkedSSet.isCartesianEquivalence_of_isIso eSrc.inv) h,
    fun h ↦ (MarkedSSet.cartesianEquivalences _).comp_mem _ _
      (MarkedSSet.isCartesianEquivalence_of_isIso eSrc.inv) h⟩

/-- Condition (2) of HTT Proposition 3.3.4.2 is invariant under equivalence of Cartesian fibrations
over `K◁`. -/
theorem isCartesianEquivalence_leftConeRestrictionInclusion_iff_of_equivalent
    {K Xb Yb : SSet.{u}} {p : Xb ⟶ simplicialLeftCone K} {q : Yb ⟶ simplicialLeftCone K}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (h : CartesianFibrationsEquivalent p q) :
    MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion p hp) ↔
      MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion q hq) := by
  let ι := simplicialLeftConeDiagram.app K
  let X := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
  let Y := MarkedSSetOver.mk (MarkedSSet.natural q hq) q
  rw [isCartesianEquivalence_leftConeRestrictionInclusion_iff_counit p hp,
    isCartesianEquivalence_leftConeRestrictionInclusion_iff_counit q hq]
  obtain ⟨u, hu⟩ := (MarkedSSet.exists_isCartesianEquivalence_iff hp Y
    (MarkedSSet.rlp_markedAnodyne_naturalHom hq)).2 h
  have hXfib : MarkedSSet.IsCartesianFibrant X := MarkedSSet.isCartesianFibrant_natural p hp
  have hYfib : MarkedSSet.IsCartesianFibrant Y := MarkedSSet.isCartesianFibrant_natural q hq
  have hPbX : MarkedSSet.IsCartesianFibrant ((Over.pullback (MarkedSSet.sharp.map ι)).obj X) :=
    MarkedSSet.isCartesianFibrant_pullback_natural p hp ι
  have hPbY : MarkedSSet.IsCartesianFibrant ((Over.pullback (MarkedSSet.sharp.map ι)).obj Y) :=
    MarkedSSet.isCartesianFibrant_pullback_natural q hq ι
  have huPb : MarkedSSet.IsCartesianEquivalence
      ((Over.pullback (MarkedSSet.sharp.map ι)).map u) := by
    refine (cartesianEquivalence_iff_absoluteCartesianEquivalences_vertexFibers
      hPbX hPbY _).2 fun s ↦ ?_
    have hfib := (cartesianEquivalence_iff_absoluteCartesianEquivalences_vertexFibers
      hXfib hYfib u).1 hu (s ≫ ι)
    let E := Over.pullbackComp (MarkedSSet.sharp.map s) (MarkedSSet.sharp.map ι)
    have hnat : ((Over.pullback (MarkedSSet.sharp.map s ≫ MarkedSSet.sharp.map ι)).map u).left ≫
          (E.hom.app Y).left =
        (E.hom.app X).left ≫
          ((Over.pullback (MarkedSSet.sharp.map s)).map
            ((Over.pullback (MarkedSSet.sharp.map ι)).map u)).left :=
      congrArg Over.Hom.left (E.hom.naturality u)
    rw [Functor.map_comp] at hfib
    have h1 : MarkedSSet.absoluteCartesianEquivalences (E.hom.app X).left :=
      MarkedSSet.isCartesianEquivalence_of_isIso (MarkedSSet.overPointFunctor.map _)
    have h2 : MarkedSSet.absoluteCartesianEquivalences (E.hom.app Y).left :=
      MarkedSSet.isCartesianEquivalence_of_isIso (MarkedSSet.overPointFunctor.map _)
    refine MarkedSSet.absoluteCartesianEquivalences.of_precomp _ _ h1 ?_
    rw [← hnat]
    exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ hfib h2
  have huMapPb : MarkedSSet.IsCartesianEquivalence
      ((Over.map (MarkedSSet.sharp.map ι)).map
        ((Over.pullback (MarkedSSet.sharp.map ι)).map u)) :=
    MarkedSSet.isCartesianEquivalence_overMap ι huPb
  have hnat := (Over.mapPullbackAdj (MarkedSSet.sharp.map ι)).counit.naturality u
  constructor
  · intro hX
    exact (MarkedSSet.cartesianEquivalences _).of_precomp _ _ huMapPb
      (hnat.symm ▸ (MarkedSSet.cartesianEquivalences _).comp_mem _ _ hX hu)
  · intro hY
    exact (MarkedSSet.cartesianEquivalences _).of_postcomp _ _ hu
      (hnat ▸ (MarkedSSet.cartesianEquivalences _).comp_mem _ _ huMapPb hY)

variable {C : Type u} [SmallCategory C]

/-- The coherent-realization augmentation `ℭ[N(C)◁] ⟶ C◁` obtained by transporting
`coherentRealizationOrdinaryAugmentation (OrdinaryLeftCone C)` along `ordinaryLeftConeNerveIso C`. -/
@[expose] def leftConeOrdinaryAugmentation (C : Type u) [SmallCategory C] :
    coherentRealization.obj (simplicialLeftCone (nerve C)) ⟶
      discreteSimplicialCategory (Cat.of (OrdinaryLeftCone C)) :=
  coherentRealization.map (ordinaryLeftConeNerveIso C).inv ≫
    coherentRealizationOrdinaryAugmentation (OrdinaryLeftCone C)

/-- Restricting `leftConeOrdinaryAugmentation C` to `N(C)` agrees strictly with
`coherentRealizationOrdinaryAugmentation C` followed by the discrete inclusion `C ↪ C◁`. -/
theorem leftConeOrdinaryAugmentation_restrict_diagram (C : Type u) [SmallCategory C] :
    coherentRealization.map (simplicialLeftConeDiagram.app (nerve C)) ≫
        leftConeOrdinaryAugmentation C =
      coherentRealizationOrdinaryAugmentation C ≫
        discreteSimplicialMap (OrdinaryLeftCone.incl C).toCatHom := by
  unfold leftConeOrdinaryAugmentation ordinaryLeftConeNerveIso
  rw [← Category.assoc, ← coherentRealization.map_comp, ordinaryLeftConeIso_inv_base]
  exact coherentRealizationOrdinaryAugmentation_naturality (OrdinaryLeftCone.incl C)

/-- Pulling back the marked unstraightening over `N(C)◁` to `N(C)` agrees canonically with
unstraightening the restricted diagram over `N(C)`. -/
def leftConeUnstraighteningRestrictionIso
    (F : (OrdinaryLeftCone C)ᵒᵖ ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).Quasicategory) :
    (Over.pullback (MarkedSSet.sharp.map (simplicialLeftConeDiagram.app (nerve C)))).obj
        ((coherentMarkedUnstraighteningFunctor (leftConeOrdinaryAugmentation C)).obj
          (discreteNaturalMarkedPresheaf F hF)) ≅
      (coherentMarkedUnstraighteningFunctor (coherentRealizationOrdinaryAugmentation C)).obj
        (discreteNaturalMarkedPresheaf ((OrdinaryLeftCone.incl C).op ⋙ F)
          (fun x ↦ hF ((OrdinaryLeftCone.incl C).op.obj x))) :=
  (coherentMarkedUnstraighteningPullbackIso
      (simplicialLeftConeDiagram.app (nerve C))
      (discreteSimplicialMap (OrdinaryLeftCone.incl C).toCatHom)
      (coherentRealizationOrdinaryAugmentation C)
      (leftConeOrdinaryAugmentation C)
      (leftConeOrdinaryAugmentation_restrict_diagram C)).app
      (discreteNaturalMarkedPresheaf F hF) ≪≫
    (coherentMarkedUnstraighteningFunctor (coherentRealizationOrdinaryAugmentation C)).mapIso
      (discreteNaturalMarkedPresheafRestrictIso (OrdinaryLeftCone.incl C) F hF)

/-- The classifying map `(N(C)◁)↑ ⟶ Cat∞ᵒᵖ` of a contravariant quasicategory diagram
`F : (OrdinaryLeftCone C)ᵒᵖ ⥤ SSet.{u}` on the left cone of `C`. -/
@[expose] def leftConeStrictNerve
    (F : (OrdinaryLeftCone C)ᵒᵖ ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).Quasicategory) :
    (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone (nerve C)) ⟶
      ambientOppositeCatInfinity.{u} :=
  (SSet.uliftFunctor.{u + 1, u}).map (ordinaryLeftConeNerveIso C).inv ≫
    strictContravariantNerve F hF

/-- Restricting `leftConeStrictNerve F hF` to `N(C)↑` recovers `strictContravariantNerve` of
the restricted diagram `F|_C`. -/
theorem leftConeStrictNerve_diagram
    (F : (OrdinaryLeftCone C)ᵒᵖ ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).Quasicategory) :
    (SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConeDiagram.app (nerve C)) ≫
        leftConeStrictNerve F hF =
      strictContravariantNerve ((OrdinaryLeftCone.incl C).op ⋙ F)
        (fun x ↦ hF ((OrdinaryLeftCone.incl C).op.obj x)) := by
  unfold leftConeStrictNerve ordinaryLeftConeNerveIso
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, ordinaryLeftConeIso_inv_base]
  exact strictContravariantNerve_restrict (OrdinaryLeftCone.incl C) F hF

/-- Evaluating `leftConeStrictNerve F hF` at the cone point of `N(C)◁` yields `F(apex)`. -/
theorem leftConeStrictNerve_apex
    (F : (OrdinaryLeftCone C)ᵒᵖ ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).Quasicategory) :
    ambientOppositeVertex
        ((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
          (SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConePoint.app (nerve C)) ≫
          leftConeStrictNerve F hF) =
      ⟨F.obj (op (OrdinaryLeftCone.apex C)), hF (op (OrdinaryLeftCone.apex C))⟩ := by
  have hapex : simplicialLeftConePoint.app (nerve C) ≫ (ordinaryLeftConeNerveIso C).inv =
      nervePoint (OrdinaryLeftCone.apex C) :=
    ordinaryLeftConeIso_inv_apex
  have hcomp :
      (SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConePoint.app (nerve C)) ≫
        leftConeStrictNerve F hF =
      (SSet.uliftFunctor.{u + 1, u}).map (nervePoint (OrdinaryLeftCone.apex C)) ≫
        strictContravariantNerve F hF := by
    unfold leftConeStrictNerve
    rw [← Category.assoc, ← Functor.map_comp, hapex]
  rw [hcomp]
  exact strictContravariantNerve_vertex F hF (OrdinaryLeftCone.apex C)

/-- Restricting a marked presheaf diagram along the identity functor is canonically isomorphic
to the original diagram. -/
private def restrictIdDiagramIso {B : SmallSimplicialCategory.{u}}
    (R : MarkedSimplicialPresheafDiagram B) :
    (MarkedSimplicialPresheafDiagram.restrict (𝟙 B)).obj R ≅ R :=
  MarkedSimplicialPresheafDiagram.isoOfValues _ _ (fun x ↦ Iso.refl (R.value x)) fun x y ↦ by
    have hact := MarkedSimplicialPresheafDiagram.restrict_obj_action (𝟙 B) R x y
    change _ ≫ 𝟙 _ = (x ⟶[SSet.{u}] y) ◁ 𝟙 _ ≫ _
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp, hact]
    change 𝟙 (x ⟶[SSet.{u}] y) ▷ (R.value y).obj ≫ R.diagram.presheaf.action x y = _
    rw [id_whiskerRight, Category.id_comp]

/-- The marked unstraightening `Un⁺_{φ_cone}(discreteNaturalMarkedPresheaf F hF)` is classified
by `leftConeStrictNerve F hF`. -/
theorem classifiesCartesianFibration_leftConeUnstraightening
    (F : (OrdinaryLeftCone C)ᵒᵖ ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).Quasicategory) :
    ClassifiesCartesianFibration
      (unstraighteningProjection (leftConeOrdinaryAugmentation C)
        (discreteNaturalMarkedPresheaf F hF))
      (leftConeStrictNerve F hF) := by
  let D := OrdinaryLeftCone C
  let e := ordinaryLeftConeNerveIso C
  let φD := coherentRealizationOrdinaryAugmentation D
  let φC := leftConeOrdinaryAugmentation C
  let R := discreteNaturalMarkedPresheaf F hF
  have hsq : coherentRealization.map e.inv ≫ φD = φC ≫ 𝟙 _ := (Category.comp_id φC).symm
  let ePb := (coherentMarkedUnstraighteningPullbackIso e.inv (𝟙 _) φC φD hsq).app R ≪≫
    (coherentMarkedUnstraighteningFunctor φC).mapIso (restrictIdDiagramIso R)
  let eForget := (forgetMarkedPullbackIso e.inv
      ((coherentMarkedUnstraighteningFunctor φD).obj R)).symm ≪≫
    (MarkedSSet.forgetOver (simplicialLeftCone (nerve C))).mapIso ePb
  have hClassD := classifiesCartesianFibration_unstraightening_discreteNaturalMarkedPresheaf F hF
  have hClassPb := hClassD.of_isPullback
    (IsPullback.of_hasPullback (unstraighteningProjection φD R) e.inv)
  exact BicartesianDualClassification.classifiesCartesianFibration_of_iso_over
    ((Over.forget _).mapIso eForget.symm) (Over.w eForget.inv) hClassPb

/-- For any projectively fibrant diagram `F` on `C◁`, the counit of
`Over.map (sharp.map ι) ⊣ Over.pullback (sharp.map ι)` at `Un⁺_{φ_cone}(R)` is a Cartesian
equivalence over `N(C)◁` if and only if `leftConeRestrictionInclusion` for the underlying
Cartesian fibration is a Cartesian equivalence over `N(C)◁`. -/
theorem isCartesianEquivalence_leftConeUnstraightening_counit_iff
    (F : (OrdinaryLeftCone C)ᵒᵖ ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).Quasicategory) :
    let R := discreteNaturalMarkedPresheaf F hF
    let φ := leftConeOrdinaryAugmentation C
    let q := unstraighteningProjection φ R
    let hq : IsCartesianFibration q :=
      isCartesianFibration_unstraightening φ R (discreteNaturalMarkedPresheaf_isNaturallyMarked F hF)
    MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion q hq) ↔
      MarkedSSet.IsCartesianEquivalence
        ((Over.mapPullbackAdj (MarkedSSet.sharp.map (simplicialLeftConeDiagram.app (nerve C)))).counit.app
          ((coherentMarkedUnstraighteningFunctor φ).obj R)) := by
  intro R φ q hq
  let ι := simplicialLeftConeDiagram.app (nerve C)
  let M := (coherentMarkedUnstraighteningFunctor φ).obj R
  let N := MarkedSSetOver.mk (MarkedSSet.natural q hq) q
  have hrlp := rlp_markedAnodyne_unstraightening φ R
    (discreteNaturalMarkedPresheaf_isNaturallyMarked F hF)
  obtain ⟨_, hmark⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural M.left M.hom.hom).1 hrlp
  let eMN : M ≅ N := Over.isoMk (eqToIso hmark) (by
    apply MarkedSSet.hom_ext
    have hId : (eqToHom hmark).hom = 𝟙 M.left.obj := by
      change MarkedSSet.forget.map (eqToHom hmark) = 𝟙 _
      rw [eqToHom_map]
      rfl
    exact (congrArg (· ≫ q) hId).trans (Category.id_comp _))
  rw [isCartesianEquivalence_leftConeRestrictionInclusion_iff_counit q hq]
  have hnat := (Over.mapPullbackAdj (MarkedSSet.sharp.map ι)).counit.naturality eMN.hom
  have h1 : MarkedSSet.IsCartesianEquivalence eMN.hom :=
    MarkedSSet.isCartesianEquivalence_of_isIso eMN.hom
  have h2 : MarkedSSet.IsCartesianEquivalence
      ((Over.map (MarkedSSet.sharp.map ι)).map
        ((Over.pullback (MarkedSSet.sharp.map ι)).map eMN.hom)) :=
    MarkedSSet.isCartesianEquivalence_of_isIso _
  constructor
  · intro hN
    exact (MarkedSSet.cartesianEquivalences _).of_postcomp _ _ h1
      (hnat.symm ▸ (MarkedSSet.cartesianEquivalences _).comp_mem _ _ h2 hN)
  · intro hM
    exact (MarkedSSet.cartesianEquivalences _).of_precomp _ _ h2
      (hnat ▸ (MarkedSSet.cartesianEquivalences _).comp_mem _ _ hM h1)

/-- **HTT Proposition 3.3.4.2, strictification and unstraightening model over `N(C)◁` (Part (a)).**
Let `C` be a small category, `p : X̄ ⟶ N(C)◁` a Cartesian fibration, and
`χ : (N(C)◁)↑ ⟶ Cat∞ᵒᵖ` a classifying functor for `p`. Then there exists a strict contravariant
diagram `F : (OrdinaryLeftCone C)ᵒᵖ ⥤ SSet.{u}` of small quasicategories such that, setting
`R := discreteNaturalMarkedPresheaf F hF`, `φ := leftConeOrdinaryAugmentation C`,
`q := unstraighteningProjection φ R`, and `χ_F := leftConeStrictNerve F hF`:
1. `χ` is homotopic to `χ_F` in `Fun((N(C)◁)↑, Cat∞ᵒᵖ)`;
2. `χ_F` classifies `q`;
3. `p` and `q` are Cartesian equivalent over `N(C)◁`, witnessed by a marked Cartesian equivalence
   `X̄♮ ⟶ Un⁺_φ(R)` over `N(C)◁`;
4. condition (1) of HTT 3.3.4.2 holds for `χ` iff it holds for `χ_F`;
5. condition (2) of HTT 3.3.4.2 holds for `p` iff it holds for `q`, and iff the counit
   `F' G' (Un⁺_φ(R)) ⟶ Un⁺_φ(R)` is a Cartesian equivalence over `N(C)◁`;
6. the restriction of `p` to `N(C)` is Cartesian equivalent over `N(C)` to the unstraightening
   of `F|_C` along `coherentRealizationOrdinaryAugmentation C`;
7. the fiber of `p` over the cone point of `N(C)◁` is categorically equivalent both to `F(apex)`
   and to the fiber of `q` over the cone point. -/
theorem exists_leftConeStrictificationModel {Xb : SSet.{u}}
    (p : Xb ⟶ simplicialLeftCone (nerve C)) (hp : IsCartesianFibration p)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone (nerve C)) ⟶
      ambientOppositeCatInfinity.{u})
    (hχ : ClassifiesCartesianFibration p χ) :
    ∃ (F : (OrdinaryLeftCone C)ᵒᵖ ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).Quasicategory),
      let R := discreteNaturalMarkedPresheaf F hF
      let φ := leftConeOrdinaryAugmentation C
      let q := unstraighteningProjection φ R
      let hq : IsCartesianFibration q :=
        isCartesianFibration_unstraightening φ R (discreteNaturalMarkedPresheaf_isNaturallyMarked F hF)
      AreHomotopic χ (leftConeStrictNerve F hF) ∧
      ClassifiesCartesianFibration q (leftConeStrictNerve F hF) ∧
      CartesianFibrationsEquivalent p q ∧
      (∃ w : MarkedSSetOver.mk (MarkedSSet.natural p hp) p ⟶
          (coherentMarkedUnstraighteningFunctor φ).obj R,
        MarkedSSet.IsCartesianEquivalence w) ∧
      (ClassifierLeftConeIsLimit χ ↔ ClassifierLeftConeIsLimit (leftConeStrictNerve F hF)) ∧
      (MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion p hp) ↔
        MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion q hq)) ∧
      (MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion q hq) ↔
        MarkedSSet.IsCartesianEquivalence
          ((Over.mapPullbackAdj (MarkedSSet.sharp.map (simplicialLeftConeDiagram.app (nerve C)))).counit.app
            ((coherentMarkedUnstraighteningFunctor φ).obj R))) ∧
      CartesianFibrationsEquivalent
        (pullback.snd p (simplicialLeftConeDiagram.app (nerve C)))
        (unstraighteningProjection (coherentRealizationOrdinaryAugmentation C)
          (discreteNaturalMarkedPresheaf ((OrdinaryLeftCone.incl C).op ⋙ F)
            (fun x ↦ hF ((OrdinaryLeftCone.incl C).op.obj x)))) ∧
      (∃ f : F.obj (op (OrdinaryLeftCone.apex C)) ⟶
          pullback p (simplicialLeftConePoint.app (nerve C)),
        SimplicialMap.IsCategoricalEquivalence f) ∧
      (∃ g : pullback p (simplicialLeftConePoint.app (nerve C)) ⟶
          pullback q (simplicialLeftConePoint.app (nerve C)),
        SimplicialMap.IsCategoricalEquivalence g) := by
  let D := OrdinaryLeftCone C
  let e := ordinaryLeftConeNerveIso C
  let pD : Xb ⟶ nerve D := p ≫ e.inv
  have hPbD : IsPullback (𝟙 Xb) pD p e.hom :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  have hpD : IsCartesianFibration pD := isCartesianFibration_of_isPullback hPbD hp
  let χD : (SSet.uliftFunctor.{u + 1, u}).obj (nerve D) ⟶ ambientOppositeCatInfinity.{u} :=
    (SSet.uliftFunctor.{u + 1, u}).map e.hom ≫ χ
  have hχD : ClassifiesCartesianFibration pD χD := hχ.of_isPullback hPbD
  obtain ⟨F, hF, hHomD, _, hEquivD, _, _⟩ := exists_strictModel_over_nerve pD hpD χD hχD
  let R := discreteNaturalMarkedPresheaf F hF
  let φ := leftConeOrdinaryAugmentation C
  let q := unstraighteningProjection φ R
  have hRnat := discreteNaturalMarkedPresheaf_isNaturallyMarked F hF
  have hq : IsCartesianFibration q := isCartesianFibration_unstraightening φ R hRnat
  have hHom : AreHomotopic χ (leftConeStrictNerve F hF) := by
    have h1 := hHomD.comp_left ((SSet.uliftFunctor.{u + 1, u}).map e.inv)
    have hL : (SSet.uliftFunctor.{u + 1, u}).map e.inv ≫ χD = χ := by
      dsimp only [χD]
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    rwa [hL] at h1
  have hClassQ : ClassifiesCartesianFibration q (leftConeStrictNerve F hF) :=
    classifiesCartesianFibration_leftConeUnstraightening F hF
  -- Transport `hEquivD : pD ≃ Un⁺_{φD}(R)` along `e.inv` to `p ≃ q`.
  have hsq : coherentRealization.map e.inv ≫ coherentRealizationOrdinaryAugmentation D = φ ≫ 𝟙 _ :=
    (Category.comp_id φ).symm
  let ePb := (coherentMarkedUnstraighteningPullbackIso e.inv (𝟙 _) φ
      (coherentRealizationOrdinaryAugmentation D) hsq).app R ≪≫
    (coherentMarkedUnstraighteningFunctor φ).mapIso (restrictIdDiagramIso R)
  let eForget := (forgetMarkedPullbackIso e.inv
      ((coherentMarkedUnstraighteningFunctor (coherentRealizationOrdinaryAugmentation D)).obj R)).symm ≪≫
    (MarkedSSet.forgetOver (simplicialLeftCone (nerve C))).mapIso ePb
  have hPbP : IsPullback (𝟙 Xb) p pD e.inv :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]⟩
  have hEquivP : CartesianFibrationsEquivalent p (pullback.snd pD e.inv) :=
    .of_iso hPbP.isoPullback hPbP.isoPullback_hom_snd
  have hpUnD : IsCartesianFibration
      (unstraighteningProjection (coherentRealizationOrdinaryAugmentation D) R) :=
    isCartesianFibration_unstraightening _ R hRnat
  have hEquiv : CartesianFibrationsEquivalent p q :=
    hEquivP.trans ((hEquivD.pullback_snd hpD hpUnD e.inv).trans
      (.of_iso ((Over.forget _).mapIso eForget) (Over.w eForget.hom)))
  obtain ⟨w, hw⟩ := (MarkedSSet.exists_isCartesianEquivalence_iff hp _
    (rlp_markedAnodyne_unstraightening φ R hRnat)).2 hEquiv
  have hLim : ClassifierLeftConeIsLimit χ ↔ ClassifierLeftConeIsLimit (leftConeStrictNerve F hF) :=
    isLimitDiagram_iff_of_areHomotopic (hHom.comp_left (uliftLeftConeIso.{u, u + 1} (nerve C)).inv)
  have hCond2 : MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion p hp) ↔
      MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion q hq) :=
    isCartesianEquivalence_leftConeRestrictionInclusion_iff_of_equivalent hp hq hEquiv
  have hCounit := isCartesianEquivalence_leftConeUnstraightening_counit_iff F hF
  -- Preservation of restriction to `N(C)`.
  let ι := simplicialLeftConeDiagram.app (nerve C)
  let eRestrForget := (forgetMarkedPullbackIso ι ((coherentMarkedUnstraighteningFunctor φ).obj R)).symm ≪≫
    (MarkedSSet.forgetOver (nerve C)).mapIso (leftConeUnstraighteningRestrictionIso F hF)
  have hRestr : CartesianFibrationsEquivalent (pullback.snd p ι)
      (unstraighteningProjection (coherentRealizationOrdinaryAugmentation C)
        (discreteNaturalMarkedPresheaf ((OrdinaryLeftCone.incl C).op ⋙ F)
          (fun x ↦ hF ((OrdinaryLeftCone.incl C).op.obj x)))) :=
    (hEquiv.pullback_snd hp hq ι).trans
      (.of_iso ((Over.forget _).mapIso eRestrForget) (Over.w eRestrForget.hom))
  -- Preservation of fiber over the cone point.
  have hApexF : ∃ f : F.obj (op (OrdinaryLeftCone.apex C)) ⟶
      pullback p (simplicialLeftConePoint.app (nerve C)),
      SimplicialMap.IsCategoricalEquivalence f := by
    have hClassP : ClassifiesCartesianFibration p (leftConeStrictNerve F hF) :=
      hχ.of_areHomotopic hHom
    have hfib := hClassP.exists_fiber_equivalence_vertex (simplicialLeftConePoint.app (nerve C))
    have hv := leftConeStrictNerve_apex F hF
    rw [hv] at hfib
    exact hfib
  have hApexPQ := hEquiv.exists_fiber_equivalence hp hq (simplicialLeftConePoint.app (nerve C))
  exact ⟨F, hF, hHom, hClassQ, hEquiv, ⟨w, hw⟩, hLim, hCond2, hCounit, hRestr, hApexF, hApexPQ⟩

/-- **Combined nerve reduction and strictification model for HTT Proposition 3.3.4.2.**
Combines `exists_nerve_classifierLeftCone_reduction` with `exists_leftConeStrictificationModel`:
for any simplicial set `K`, Cartesian fibration `p : X̄ ⟶ K◁`, and classifying functor
`χ : (K◁)↑ ⟶ Cat∞ᵒᵖ`, there exist a small category `I`, a left cofinal map `g : N(I) ⟶ K`,
and a strict contravariant quasicategory diagram `F : (OrdinaryLeftCone I)ᵒᵖ ⥤ SSet.{u}` such
that both condition (1) and condition (2) of HTT 3.3.4.2 for `(p, χ)` are equivalent to the
corresponding conditions for the strict model `Un⁺_φ(F)` and its nerve `leftConeStrictNerve F hF`. -/
theorem exists_nerve_strictificationModel_reduction {K Xb : SSet.{u}}
    (p : Xb ⟶ simplicialLeftCone K) (hp : IsCartesianFibration p)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u})
    (hχ : ClassifiesCartesianFibration p χ) :
    ∃ (I : Type u) (_ : SmallCategory I) (g : nerve I ⟶ K)
      (F : (OrdinaryLeftCone I)ᵒᵖ ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).Quasicategory),
      IsLeftCofinal g ∧
      let R := discreteNaturalMarkedPresheaf F hF
      let φ := leftConeOrdinaryAugmentation I
      let q := unstraighteningProjection φ R
      let hq : IsCartesianFibration q :=
        isCartesianFibration_unstraightening φ R (discreteNaturalMarkedPresheaf_isNaturallyMarked F hF)
      (ClassifierLeftConeIsLimit χ ↔ ClassifierLeftConeIsLimit (leftConeStrictNerve F hF)) ∧
      (MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion p hp) ↔
        MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion q hq)) ∧
      (MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion q hq) ↔
        MarkedSSet.IsCartesianEquivalence
          ((Over.mapPullbackAdj (MarkedSSet.sharp.map (simplicialLeftConeDiagram.app (nerve I)))).counit.app
            ((coherentMarkedUnstraighteningFunctor φ).obj R))) := by
  obtain ⟨I, _, g, hg, hLim1, hCond2_1, hClass1⟩ :=
    exists_nerve_classifierLeftCone_reduction p hp χ
  let p' := pullback.snd p (simplicialLeftConeFunctor.map g)
  have hp' : IsCartesianFibration p' :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp
  obtain ⟨F, hF, -, -, -, -, hLim2, hCond2_2, hCounit, -, -, -⟩ :=
    exists_leftConeStrictificationModel p' hp' _ (hClass1 hχ)
  exact ⟨I, inferInstance, g, F, hF, hg, hLim1.trans hLim2, hCond2_1.trans hCond2_2, hCounit⟩

end LeftConeModel

end

end HigherToposTheory
