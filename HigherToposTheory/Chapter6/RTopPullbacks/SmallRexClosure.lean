module

public import HigherToposTheory.Chapter6.RTopPullbacks.PresheafFunctor
public import HigherToposTheory.Chapter6.CatInfinityStrictLimits
public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter5.FullSubcategoryCocompletion
public import HigherToposTheory.Chapter5.EssentiallySmallInfinityCategories
public import HigherToposTheory.Chapter5.FilteredStageUnion
public import HigherToposTheory.Chapter5.FilteredSpaceLimitConverse
import all HigherToposTheory.Chapter5.FullSubcategoryCocompletion
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter5.FilteredSpaceLimitConverse
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import HigherToposTheory.Chapter4.LimitSectionCriterion
import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.RightExactColimits
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.ToposSectionProperties

/-!
# Representable limit detection and closed small right-exact subcategories

Two foundational tools used to prove that `covPresheafNerveFunctor` sends pushout squares in
`Cat_∞^{rex}` to pullback squares in `RTop`:

1. **Representable limit detection (`isLimitDiagram_iff_forall_covariantHomLabel`,
   `isPullbackSquare_iff_forall_covariantHomLabel`)**: for a locally Kan small simplicial category
   `B`, a left cone (in particular a square) in the coherent nerve `N(B)` is a limit diagram if and
   only if its postcomposition with `liftedSimplicialNerveMap (covariantHomLabel hB a)` is a limit
   diagram in `spaces` for every object `a : B`.
2. **Closed small right-exact subcategories (`ClosedSmallRexSubcat`)**: in any locally `u`-small
   quasicategory `C : SSet.{u + 1}` admitting finite colimits, every `u`-small set of vertices is
   contained in a `u`-small set `S` whose full subcategory `M_S ⊆ C` is closed under finite
   colimits in `C` (hence admits finite colimits, has a right exact inclusion `M_S ↪ C` that
   reflects right exactness, and is categorically equivalent to a `u`-small object of
   `catInfinityRexSimplicial.{u}`). The poset `ClosedSmallRexSubcat C` is therefore filtered.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open HigherToposTheory.EssentiallySmallInfinityCategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.RTopPullbacks

noncomputable section

/-! ### Section 1: Representable limit detection via `liftedSimplicialNerveMap` -/

section RepresentableLimits

local instance (priority := 2000) instEnrichedSSetSelf :
    EnrichedCategory SSet.{v} SSet.{v} :=
  MonoidalClosed.enrichedCategorySelf SSet.{v}

set_option backward.isDefEq.respectTransparency false in
/-- Covariant representable enriched functor `Hom_B(a, -) : B ⟶ KanCat.{v}` for a locally Kan
small simplicial category `B` and an object `a : B`. -/
@[expose] def covariantHomLabel {B : SmallSimplicialCategory.{v}}
    (hB : ∀ x y : B, (x ⟶[SSet.{v}] y).KanComplex) (a : B) :
    EnrichedFunctor SSet.{v} B KanCat.{v} where
  obj x := ⟨a ⟶[SSet.{v}] x, hB a x⟩
  map x y := curry (eComp SSet.{v} a x y)
  map_id x := by
    let G := coherentKanPresheafLabel
      (coherentRepresentableDiagram (B := NativeCoherentOpposite.O B) (op a)).presheaf
      (fun (b : NativeCoherentOpposite.O B) ↦ hB a b.unop)
    have hMap : curry (eComp SSet.{v} a x x) = G.map (op x) (op x) := by
      change _ = curry ((β_ (a ⟶[SSet.{v}] x) (x ⟶[SSet.{v}] x)).hom ≫
        (𝟙 (x ⟶[SSet.{v}] x) ▷ (a ⟶[SSet.{v}] x)) ≫
          eComp SSet.{v} (C := NativeCoherentOpposite.O B) (op x) (op x) (op a))
      rw [id_whiskerRight, Category.id_comp, eComp_op_eq, SymmetricCategory.symmetry_assoc]
    rw [hMap]
    exact G.map_id (op x)
  map_comp x y z := by
    let G := coherentKanPresheafLabel
      (coherentRepresentableDiagram (B := NativeCoherentOpposite.O B) (op a)).presheaf
      (fun (b : NativeCoherentOpposite.O B) ↦ hB a b.unop)
    have hMap : ∀ p q : B, curry (eComp SSet.{v} a p q) = G.map (op q) (op p) := fun p q ↦ by
      change _ = curry ((β_ (a ⟶[SSet.{v}] p) (p ⟶[SSet.{v}] q)).hom ≫
        (𝟙 (p ⟶[SSet.{v}] q) ▷ (a ⟶[SSet.{v}] p)) ≫
          eComp SSet.{v} (C := NativeCoherentOpposite.O B) (op q) (op p) (op a))
      rw [id_whiskerRight, Category.id_comp, eComp_op_eq, SymmetricCategory.symmetry_assoc]
    rw [hMap x y, hMap y z, hMap x z]
    have h := G.map_comp (op z) (op y) (op x)
    rw [tensorHom_eComp_op_eq, eComp_op_eq, Category.assoc] at h
    exact (cancel_epi (β_ (y ⟶[SSet.{v}] z) (x ⟶[SSet.{v}] y)).hom).1 h

@[simp]
theorem covariantHomLabel_obj {B : SmallSimplicialCategory.{v}}
    (hB : ∀ x y : B, (x ⟶[SSet.{v}] y).KanComplex) (a x : B) :
    ((covariantHomLabel hB a).obj x).obj = (a ⟶[SSet.{v}] x) := rfl

theorem covariantHomLabel_map {B : SmallSimplicialCategory.{v}}
    (hB : ∀ x y : B, (x ⟶[SSet.{v}] y).KanComplex) (a x y : B) :
    (covariantHomLabel hB a).map x y =
      curry (eComp SSet.{v} a x y) := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem opposite_covariantHomNerve' {B : SmallSimplicialCategory.{v}}
    (hB : ∀ x y : B, (x ⟶[SSet.{v}] y).KanComplex) (a : B) :
    SSet.opFunctor.map (liftedSimplicialNerveMap (covariantHomLabel hB a)) ≫
        (simplicialNerveOppositeIso KanCat.{v}).hom =
      (SSet.uliftFunctor.{v + 1, v}).map (reversedNerveIso B).hom ≫
        liftedSimplicialNerveMap
          (coherentKanPresheafLabel
            (coherentRepresentableDiagram (B := NativeCoherentOpposite.O B) (op a)).presheaf
            (fun (b : NativeCoherentOpposite.O B) ↦ hB a b.unop)) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let F := (SSet.opObjEquiv s).down
  let vF := NativeCoherentOpposite.revForward.{v} d.unop
  let G := covariantHomLabel hB a
  let H := coherentKanPresheafLabel
    (coherentRepresentableDiagram (B := NativeCoherentOpposite.O B) (op a)).presheaf
    (fun (b : NativeCoherentOpposite.O B) ↦ hB a b.unop)
  change vF.comp _ (enrichedOppositeFunctor (F.comp _ G)) =
    (vF.comp _ (enrichedOppositeFunctor F)).comp _ H
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id]
  change vF.map x y ≫ (F.map _ _ ≫ G.map _ _) = (vF.map x y ≫ F.map _ _) ≫ H.map _ _
  rw [Category.assoc]
  refine congrArg (vF.map x y ≫ ·) (congrArg (F.map _ _ ≫ ·) ?_)
  let p : B := F.obj (vF.obj y).unop
  let q : B := F.obj (vF.obj x).unop
  change curry (eComp SSet.{v} a p q) = curry ((β_ (a ⟶[SSet.{v}] p) (p ⟶[SSet.{v}] q)).hom ≫
    (𝟙 (p ⟶[SSet.{v}] q) ▷ (a ⟶[SSet.{v}] p)) ≫
      eComp SSet.{v} (C := NativeCoherentOpposite.O B) (op q) (op p) (op a))
  rw [id_whiskerRight, Category.id_comp, eComp_op_eq, SymmetricCategory.symmetry_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- `liftedSimplicialNerveMap (covariantHomLabel hB a)` agrees on the nose with the
`coherentCovariantYonedaDiagram` of `coherentNerveRepresentableIso B`. -/
theorem liftedSimplicialNerveMap_covariantHomLabel_eq {B : SmallSimplicialCategory.{v}}
    (hB : ∀ x y : B, (x ⟶[SSet.{v}] y).KanComplex) (a : B) :
    liftedSimplicialNerveMap (covariantHomLabel hB a) =
      coherentCovariantYonedaDiagram (coherentNerveRepresentableIso B).hom (op a)
        (fun x ↦ hB a x.unop) := by
  let O := SSet.opFunctor.{v + 1}
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  apply O.map_injective
  apply (cancel_mono (simplicialNerveOppositeIso KanCat.{v}).hom).1
  rw [coherentCovariantYonedaDiagram_op, opposite_covariantHomNerve']
  have hIsoOp : O.map (coherentNerveRepresentableIso B).hom ≫
      (opFunctorCompOpFunctorIso.app _).hom =
      (SSet.uliftFunctor.{v + 1, v}).map (reversedNerveIso B).hom ≫
        (coherentYonedaLiftNerveIso (NativeCoherentOpposite.O B)).hom := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
  rw [hIsoOp, Category.assoc]
  exact congrArg ((SSet.uliftFunctor.{v + 1, v}).map (reversedNerveIso B).hom ≫ ·)
    (liftedRepresentableNerve (B := NativeCoherentOpposite.O B) (op a)
      (fun x ↦ hB a x.unop)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem coherentCovariantYonedaDiagram_precomp {B : SmallSimplicialCategory.{v}}
    {S T : SSet.{v + 1}} (f : S ⟶ T)
    (i : T ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift B)).op) (a : B)
    (h : ∀ x : B, (x ⟶[SSet.{v}] a).KanComplex) :
    coherentCovariantYonedaDiagram (f ≫ i) a h =
      f ≫ coherentCovariantYonedaDiagram i a h := by
  let O := SSet.opFunctor.{v + 1}
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  apply O.map_injective
  apply (cancel_mono (simplicialNerveOppositeIso KanCat.{v}).hom).1
  rw [Functor.map_comp, Category.assoc, coherentCovariantYonedaDiagram_op,
    coherentCovariantYonedaDiagram_op, Functor.map_comp]
  simp only [O, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- **Representable limit detection in coherent nerves (both directions).**
A left cone `q` in the coherent nerve `N(B)` of a locally Kan simplicial category `B` is a limit
diagram if and only if for every `a : B`, the induced cone in `spaces` via
`liftedSimplicialNerveMap (covariantHomLabel hB a)` is a limit diagram. -/
theorem isLimitDiagram_iff_forall_covariantHomLabel {B : SmallSimplicialCategory.{v}}
    (hKan : ∀ x y : B, (x ⟶[SSet.{v}] y).KanComplex) {K : SSet.{v}}
    (q : simplicialLeftCone K ⟶ simplicialNerveFunctor.obj B) :
    IsLimitDiagram q ↔
      ∀ a : B,
        IsLimitDiagram ((uliftLeftConeIso.{v, v + 1} K).inv ≫
          (SSet.uliftFunctor.{v + 1, v}).map q ≫
          liftedSimplicialNerveMap (covariantHomLabel hKan a)) := by
  let : (simplicialNerveFunctor.obj B).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{v} B) _ _ hKan
  let OB := NativeCoherentOpposite.O B
  have hOB : ∀ x y : coherentYonedaLift OB, (x ⟶[SSet.{v + 1}] y).KanComplex := fun x y ↦
    (kanComplex_ulift_iff _).2 (hKan y.down.unop x.down.unop)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift OB)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{v + 1} (coherentYonedaLift OB)) _ _ hOB
  let E := (simplicialNerveFunctor.obj (coherentYonedaLift OB)).op
  let : E.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{v + 1, v}).obj (simplicialNerveFunctor.obj B)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let qL := (uliftLeftConeIso.{v, v + 1} K).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map q
  have hIso : SimplicialMap.IsCategoricalEquivalence (coherentNerveRepresentableIso B).hom :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
      (coherentNerveRepresentableIso B).hom (MorphismProperty.of_isIso _ _)
  let q' := qL ≫ (coherentNerveRepresentableIso B).hom
  rw [← isLimitDiagram_ulift_iff.{v, v + 1} q,
    ← isLimitDiagram_comp_iff_of_isCategoricalEquivalence hIso qL,
    isLimitDiagram_iff_representableSectionRestriction q']
  have hAt : ∀ a : B,
      HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (simplicialLeftConeDiagram.app _)
          (simplicialUndercategoryProjection
            (SSet.const (coherentCovariantYonedaVertex (B := OB) (op a)) : (Δ[0] : SSet.{v + 1}) ⟶ E))
          q') ↔
      IsLimitDiagram ((uliftLeftConeIso.{v, v + 1} K).inv ≫
        (SSet.uliftFunctor.{v + 1, v}).map q ≫
        liftedSimplicialNerveMap (covariantHomLabel hKan a)) := by
    intro a
    let p := simplicialUndercategoryProjection
      (SSet.const (coherentCovariantYonedaVertex (B := OB) (op a)) : (Δ[0] : SSet.{v + 1}) ⟶ E)
    have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations p).1
      (isLeftFibration_simplicialUndercategoryProjection _)
    have hpb := leftFibrations.of_isPullback
      (IsPullback.of_hasPullback pointedSpacesProjection
        (coherentCovariantYonedaDiagram q' (op a) (fun x ↦ hKan a x.unop)))
      leftFibrations_pointedSpacesProjection
    have e := coherentCovariantYonedaDiagramIso q' (op a) (fun x ↦ hKan a x.unop)
    have hEq : coherentCovariantYonedaDiagram q' (op a) (fun x ↦ hKan a x.unop) =
        (uliftLeftConeIso.{v, v + 1} K).inv ≫
          (SSet.uliftFunctor.{v + 1, v}).map q ≫
          liftedSimplicialNerveMap (covariantHomLabel hKan a) := by
      rw [coherentCovariantYonedaDiagram_precomp (B := OB) qL (coherentNerveRepresentableIso B).hom
        (op a) (fun x ↦ hKan a x.unop), ← liftedSimplicialNerveMap_covariantHomLabel_eq hKan a,
        Category.assoc]
    rw [sectionRestriction_iff_baseChange hp q' (simplicialLeftConeDiagram.app _),
      ← isLimitDiagram_iff_classifiedSectionRestriction _ _
        (LeftFibrationCovariantZigzag.of_iso e hpb), hEq]
  constructor
  · intro h a
    exact (hAt a).1 (h (coherentCovariantYonedaVertex (B := OB) (op a)))
  · intro h y
    let a : ForgetEnrichment SSet.{v} B :=
      (coherentNerveVertexEquiv (coherentYonedaLift OB) (opObjEquiv y)).down.unop
    have hy : y = coherentCovariantYonedaVertex (B := OB) (op a) := by
      apply opObjEquiv.injective
      apply (coherentNerveVertexEquiv (coherentYonedaLift OB)).injective
      rw [coherentCovariantYonedaVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    rw [hy]
    exact (hAt a).2 (h a)

/-- Universe-lift isomorphism `(Δ[1] ⊗ Δ[1])↑ ≅ Δ[1] ⊗ Δ[1]`. -/
def uliftSquareIso :
    (SSet.uliftFunctor.{v + 1, v}).obj ((Δ[1] : SSet.{v}) ⊗ Δ[1]) ≅
      (Δ[1] : SSet.{v + 1}) ⊗ Δ[1] :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦
        (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.down.1),
         SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.down.2))
      invFun := fun p ↦
        ULift.up (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv p.1),
                  SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv p.2))
      left_inv := fun ⟨⟨_, _⟩⟩ ↦ by
        apply ULift.ext; exact Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
      right_inv := fun ⟨_, _⟩ ↦
        Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _) })
    (fun {_ _} _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl)

private def uliftHorn22Iso :
    (SSet.uliftFunctor.{v + 1, v}).obj (horn 2 (2 : Fin 3) : SSet.{v}) ≅
      (horn 2 (2 : Fin 3) : SSet.{v + 1}) :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.down.val),
        by
          obtain ⟨j, hj, hmiss⟩ := (SSet.mem_horn_iff_notMem_range x.down.val (2 : Fin 3)).1 x.down.property
          exact (SSet.mem_horn_iff_notMem_range _ (2 : Fin 3)).2 ⟨j, hj, hmiss⟩⟩
      invFun := fun x ↦ ULift.up ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.val),
        by
          obtain ⟨j, hj, hmiss⟩ := (SSet.mem_horn_iff_notMem_range x.val (2 : Fin 3)).1 x.property
          exact (SSet.mem_horn_iff_notMem_range _ (2 : Fin 3)).2 ⟨j, hj, hmiss⟩⟩
      left_inv := fun ⟨⟨_, _⟩⟩ ↦ by apply ULift.ext; apply Subtype.ext; exact Equiv.symm_apply_apply _ _
      right_inv := fun ⟨_, _⟩ ↦ by apply Subtype.ext; exact Equiv.symm_apply_apply _ _ })
    (by
      intro d₁ d₂ f
      apply ConcreteCategory.hom_ext
      intro x
      apply Subtype.ext
      rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem horn22LeftConeIsoSquare_hom_inr' :
    simplicialJoinInr (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v}) ≫
        horn22LeftConeIsoSquare.{v}.hom ≫ squareIsoNerve.{v}.hom =
      horn22IsoNerveCospan.{v}.hom ≫
        nerveMap
          { obj := fun p : CospanPoset.{v} ↦ ⟨p.down.1⟩
            map := fun {x y} h ↦ homOfLE (show (⟨x.down.1⟩ : SquarePoset.{v}) ≤ ⟨y.down.1⟩ from
              have hxy : x ≤ y := leOfHom h
              hxy) } := by
  dsimp only [horn22LeftConeIsoSquare, joinCospanNerveIsoSquare, joinRemoveBotNerveIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality,
    Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr',
    nerveMap_comp']
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem horn22LeftConeIsoSquare_hom_inl' :
    simplicialJoinInl (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v}) ≫
        horn22LeftConeIsoSquare.{v}.hom ≫ squareIsoNerve.{v}.hom =
      SSet.const ((Functor.const _).obj (⟨(0, 0)⟩ : SquarePoset.{v})) := by
  apply nerve_poset_hom_ext
  intro y
  dsimp only [horn22LeftConeIsoSquare, joinCospanNerveIsoSquare, joinRemoveBotNerveIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
    Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl']
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rfl

private theorem horn22IsoNerveCospan_obj0 (z : (horn 2 (2 : Fin 3) : SSet.{v}) _⦋0⦌) :
    (horn22IsoNerveCospan.{v}.hom.app (op ⦋0⦌) z).obj 0 =
      fin3ToCospan (stdSimplex.asOrderHom z.val 0) := rfl

private theorem uliftHorn22Iso_asOrderHom (z : (horn 2 (2 : Fin 3) : SSet.{v}) _⦋0⦌) :
    stdSimplex.asOrderHom (uliftHorn22Iso.{v}.hom.app (op ⦋0⦌) (ULift.up z)).val 0 =
      stdSimplex.asOrderHom z.val 0 := rfl

private theorem asOrderHom_obj0Equiv_symm (i : Fin 3) :
    stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm i : (Δ[2] : SSet.{v}) _⦋0⦌) 0 = i := by
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem horn22_eL_inr_obj0 (z : (horn 2 (2 : Fin 3) : SSet.{v}) _⦋0⦌) :
    ((horn22LeftConeIsoSquare.{v}.hom ≫ squareIsoNerve.{v}.hom).app (op ⦋0⦌)
      ((simplicialJoinInr (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v})).app (op ⦋0⦌) z)).obj 0 =
      ⟨(fin3ToCospan.{v} (stdSimplex.asOrderHom z.val 0)).down.1⟩ := by
  have h := congrArg (fun F : (nerve SquarePoset.{v}).obj (op ⦋0⦌) ↦ F.obj 0)
    (ConcreteCategory.congr_hom (NatTrans.congr_app horn22LeftConeIsoSquare_hom_inr'.{v} (op ⦋0⦌)) z)
  exact h.trans (congrArg (fun p : CospanPoset.{v} ↦ (⟨p.down.1⟩ : SquarePoset.{v}))
    (horn22IsoNerveCospan_obj0.{v} z))

set_option backward.isDefEq.respectTransparency false in
private theorem horn22_eL_inl_obj0 (u : (Δ[0] : SSet.{v}) _⦋0⦌) :
    ((horn22LeftConeIsoSquare.{v}.hom ≫ squareIsoNerve.{v}.hom).app (op ⦋0⦌)
      ((simplicialJoinInl (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v})).app (op ⦋0⦌) u)).obj 0 =
      ⟨(0, 0)⟩ :=
  congrArg (fun F : (nerve SquarePoset.{v}).obj (op ⦋0⦌) ↦ F.obj 0)
    (ConcreteCategory.congr_hom (NatTrans.congr_app horn22LeftConeIsoSquare_hom_inl'.{v} (op ⦋0⦌)) u)

private theorem uliftSquareIso_nerve_obj0 (w : ((Δ[1] : SSet.{v}) ⊗ Δ[1]) _⦋0⦌) :
    ((uliftSquareIso.{v}.hom ≫ squareIsoNerve.{v + 1}.hom).app (op ⦋0⦌) (ULift.up w)).obj 0 =
      ⟨((squareIsoNerve.{v}.hom.app (op ⦋0⦌) w).obj 0).down⟩ := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem uliftSquareIso_cone_compat :
    (uliftLeftConeIso.{v, v + 1} (horn 2 (2 : Fin 3) : SSet.{v})).hom ≫
        simplicialLeftConeFunctor.map uliftHorn22Iso.{v}.hom ≫
        horn22LeftConeIsoSquare.{v + 1}.hom =
      (SSet.uliftFunctor.{v + 1, v}).map horn22LeftConeIsoSquare.{v}.hom ≫
        uliftSquareIso.{v}.hom := by
  let U := SSet.uliftFunctor.{v + 1, v}
  let eL : simplicialJoin (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v}) ⟶ nerve SquarePoset.{v} :=
    horn22LeftConeIsoSquare.{v}.hom ≫ squareIsoNerve.{v}.hom
  have heLMono : Mono eL := inferInstance
  let fR : U.obj (simplicialJoin (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v})) ⟶
      nerve SquarePoset.{v + 1} :=
    U.map horn22LeftConeIsoSquare.{v}.hom ≫ uliftSquareIso.{v}.hom ≫ squareIsoNerve.{v + 1}.hom
  have hRVal : ∀ y : (simplicialJoin (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v})) _⦋0⦌,
      (fR.app (op ⦋0⦌) (ULift.up y)).obj 0 = ⟨((eL.app (op ⦋0⦌) y).obj 0).down⟩ := fun y ↦
    uliftSquareIso_nerve_obj0 (horn22LeftConeIsoSquare.{v}.hom.app (op ⦋0⦌) y)
  let fL : U.obj (simplicialJoin (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v})) ⟶
      nerve SquarePoset.{v + 1} :=
    (uliftLeftConeIso.{v, v + 1} (horn 2 (2 : Fin 3) : SSet.{v})).hom ≫
      simplicialLeftConeFunctor.map uliftHorn22Iso.{v}.hom ≫
      horn22LeftConeIsoSquare.{v + 1}.hom ≫ squareIsoNerve.{v + 1}.hom
  have hfLMono : Mono fL := by
    dsimp only [fL]
    infer_instance
  rw [← cancel_mono squareIsoNerve.{v + 1}.hom, Category.assoc, Category.assoc, Category.assoc]
  change fL = fR
  apply nerve_poset_hom_ext
  rintro ⟨y⟩
  apply CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  subst hi
  have hInj : Function.Injective (eL.app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app eL).1 heLMono (op ⦋0⦌))
  have hObj : ∀ a b : (nerve SquarePoset.{v}).obj (op ⦋0⦌), a.obj 0 = b.obj 0 → a = b := fun a b h ↦
    CategoryTheory.Functor.ext (fun i ↦ by fin_cases i; exact h) (fun _ _ _ ↦ Subsingleton.elim _ _)
  let z0 : (horn 2 (2 : Fin 3) : SSet.{v}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm 0, (SSet.mem_horn_iff_notMem_range _ _).2
      ⟨1, by decide, by rintro ⟨i, hi⟩; fin_cases i; exact absurd hi (by decide)⟩⟩
  let z1 : (horn 2 (2 : Fin 3) : SSet.{v}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm 1, (SSet.mem_horn_iff_notMem_range _ _).2
      ⟨0, by decide, by rintro ⟨i, hi⟩; fin_cases i; exact absurd hi (by decide)⟩⟩
  let z2 : (horn 2 (2 : Fin 3) : SSet.{v}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm 2, (SSet.mem_horn_iff_notMem_range _ _).2
      ⟨0, by decide, by rintro ⟨i, hi⟩; fin_cases i; exact absurd hi (by decide)⟩⟩
  have hz0 : (eL.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v})).app (op ⦋0⦌) z0)).obj 0 = ⟨(1, 0)⟩ :=
    (horn22_eL_inr_obj0 z0).trans (by rw [asOrderHom_obj0Equiv_symm 0]; rfl)
  have hz1 : (eL.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v})).app (op ⦋0⦌) z1)).obj 0 = ⟨(0, 1)⟩ :=
    (horn22_eL_inr_obj0 z1).trans (by rw [asOrderHom_obj0Equiv_symm 1]; rfl)
  have hz2 : (eL.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v})).app (op ⦋0⦌) z2)).obj 0 = ⟨(1, 1)⟩ :=
    (horn22_eL_inr_obj0 z2).trans (by rw [asOrderHom_obj0Equiv_symm 2]; rfl)
  have hVert : y = (simplicialJoinInl (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v})).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) ∨
      ∃ z : (horn 2 (2 : Fin 3) : SSet.{v}) _⦋0⦌,
        y = (simplicialJoinInr (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v})).app (op ⦋0⦌) z := by
    rcases hp : (eL.app (op ⦋0⦌) y).obj 0 with ⟨⟨a, b⟩⟩
    fin_cases a <;> fin_cases b
    · left; apply hInj; apply hObj; rw [hp, horn22_eL_inl_obj0]; rfl
    · right; refine ⟨z1, ?_⟩; apply hInj; apply hObj; rw [hp, hz1]; rfl
    · right; refine ⟨z0, ?_⟩; apply hInj; apply hObj; rw [hp, hz0]; rfl
    · right; refine ⟨z2, ?_⟩; apply hInj; apply hObj; rw [hp, hz2]; rfl
  have hDiag : U.map (simplicialJoinInr (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v})) ≫
      (uliftLeftConeIso.{v, v + 1} (horn 2 (2 : Fin 3) : SSet.{v})).hom =
      simplicialJoinInr (Δ[0] : SSet.{v + 1}) (U.obj (horn 2 (2 : Fin 3) : SSet.{v})) :=
    ((Iso.comp_inv_eq _).1 (uliftLeftConeIso_diagram.{v, v + 1} _)).symm
  let cospanInc : CospanPoset.{v + 1} ⥤ SquarePoset.{v + 1} :=
    { obj := fun p ↦ ⟨p.down.1⟩
      map := fun {x y} h ↦ homOfLE (show (⟨x.down.1⟩ : SquarePoset.{v + 1}) ≤ ⟨y.down.1⟩ from
        have hxy : x ≤ y := leOfHom h
        hxy) }
  have hInrComp :
      U.map (simplicialJoinInr (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v})) ≫ fL =
      uliftHorn22Iso.{v}.hom ≫ horn22IsoNerveCospan.{v + 1}.hom ≫ nerveMap cospanInc := by
    dsimp only [fL]
    rw [← Category.assoc, hDiag, ← Category.assoc]
    have hNat : simplicialJoinInr (Δ[0] : SSet.{v + 1}) (U.obj (horn 2 (2 : Fin 3) : SSet.{v})) ≫
        simplicialLeftConeFunctor.map uliftHorn22Iso.{v}.hom =
        uliftHorn22Iso.{v}.hom ≫ simplicialJoinInr (Δ[0] : SSet.{v + 1}) (horn 2 (2 : Fin 3) : SSet.{v + 1}) :=
      simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{v + 1})) uliftHorn22Iso.{v}.hom
    rw [hNat, Category.assoc, horn22LeftConeIsoSquare_hom_inr'.{v + 1}]
  have hOnInr : ∀ z : (horn 2 (2 : Fin 3) : SSet.{v}) _⦋0⦌,
      (fL.app (op ⦋0⦌) (ULift.up ((simplicialJoinInr (Δ[0] : SSet.{v})
        (horn 2 (2 : Fin 3) : SSet.{v})).app (op ⦋0⦌) z))).obj 0 =
      (fR.app (op ⦋0⦌) (ULift.up ((simplicialJoinInr (Δ[0] : SSet.{v})
        (horn 2 (2 : Fin 3) : SSet.{v})).app (op ⦋0⦌) z))).obj 0 := by
    intro z
    rw [hRVal, horn22_eL_inr_obj0]
    have h1 := congrArg (fun F : (nerve SquarePoset.{v + 1}).obj (op ⦋0⦌) ↦ F.obj 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hInrComp (op ⦋0⦌))
        (ULift.up z : (U.obj (horn 2 (2 : Fin 3) : SSet.{v})) _⦋0⦌))
    refine h1.trans ?_
    change (⟨((horn22IsoNerveCospan.{v + 1}.hom.app (op ⦋0⦌)
      (uliftHorn22Iso.{v}.hom.app (op ⦋0⦌) (ULift.up z))).obj 0).down.1⟩ : SquarePoset.{v + 1}) = _
    rw [horn22IsoNerveCospan_obj0, uliftHorn22Iso_asOrderHom]
    generalize stdSimplex.asOrderHom z.val 0 = k
    fin_cases k <;> rfl
  rcases hVert with rfl | ⟨z, rfl⟩
  · have hFullInj : Function.Injective (fL.app (op ⦋0⦌)) :=
      (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app fL).1 hfLMono (op ⦋0⦌))
    have hObj' : ∀ a b : (nerve SquarePoset.{v + 1}).obj (op ⦋0⦌), a.obj 0 = b.obj 0 → a = b := fun a b h ↦
      CategoryTheory.Functor.ext (fun i ↦ by fin_cases i; exact h) (fun _ _ _ ↦ Subsingleton.elim _ _)
    let y₀ : (U.obj (simplicialJoin (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v}))) _⦋0⦌ :=
      ULift.up ((simplicialJoinInl (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v})).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))
    rw [hRVal, horn22_eL_inl_obj0]
    change (fL.app (op ⦋0⦌) y₀).obj 0 = ⟨(0, 0)⟩
    rcases hq : (fL.app (op ⦋0⦌) y₀).obj 0 with ⟨⟨a, b⟩⟩
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      have hZ : (fL.app (op ⦋0⦌) (ULift.up ((simplicialJoinInr (Δ[0] : SSet.{v})
          (horn 2 (2 : Fin 3) : SSet.{v})).app (op ⦋0⦌) z1))).obj 0 =
          ⟨(0, 1)⟩ := (hOnInr z1).trans (by rw [hRVal, hz1])
      have hEq := hObj' _ _ (hq.trans hZ.symm)
      have hYEq := congrArg (fun u ↦ (eL.app (op ⦋0⦌) u.down).obj 0) (hFullInj hEq)
      rw [horn22_eL_inl_obj0, hz1] at hYEq
      exact absurd (congrArg ULift.down hYEq) (by decide)
    · exfalso
      have hZ : (fL.app (op ⦋0⦌) (ULift.up ((simplicialJoinInr (Δ[0] : SSet.{v})
          (horn 2 (2 : Fin 3) : SSet.{v})).app (op ⦋0⦌) z0))).obj 0 =
          ⟨(1, 0)⟩ := (hOnInr z0).trans (by rw [hRVal, hz0])
      have hEq := hObj' _ _ (hq.trans hZ.symm)
      have hYEq := congrArg (fun u ↦ (eL.app (op ⦋0⦌) u.down).obj 0) (hFullInj hEq)
      rw [horn22_eL_inl_obj0, hz0] at hYEq
      exact absurd (congrArg ULift.down hYEq) (by decide)
    · exfalso
      have hZ : (fL.app (op ⦋0⦌) (ULift.up ((simplicialJoinInr (Δ[0] : SSet.{v})
          (horn 2 (2 : Fin 3) : SSet.{v})).app (op ⦋0⦌) z2))).obj 0 =
          ⟨(1, 1)⟩ := (hOnInr z2).trans (by rw [hRVal, hz2])
      have hEq := hObj' _ _ (hq.trans hZ.symm)
      have hYEq := congrArg (fun u ↦ (eL.app (op ⦋0⦌) u.down).obj 0) (hFullInj hEq)
      rw [horn22_eL_inl_obj0, hz2] at hYEq
      exact absurd (congrArg ULift.down hYEq) (by decide)
  · exact hOnInr z

set_option backward.isDefEq.respectTransparency false in
/-- **Representable pullback square detection in coherent nerves (both directions).** -/
theorem isPullbackSquare_iff_forall_covariantHomLabel {B : SmallSimplicialCategory.{v}}
    (hKan : ∀ x y : B, (x ⟶[SSet.{v}] y).KanComplex)
    (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj B) :
    IsPullbackSquare s ↔
      ∀ a : B,
        IsPullbackSquare (uliftSquareIso.{v}.inv ≫
          (SSet.uliftFunctor.{v + 1, v}).map s ≫
          liftedSimplicialNerveMap (covariantHomLabel hKan a)) := by
  change IsLimitDiagram (horn22LeftConeIsoSquare.{v}.hom ≫ s) ↔ _
  rw [isLimitDiagram_iff_forall_covariantHomLabel hKan (horn22LeftConeIsoSquare.{v}.hom ≫ s)]
  refine forall_congr' fun a ↦ ?_
  have hCone : (uliftLeftConeIso.{v, v + 1} (horn 2 (2 : Fin 3) : SSet.{v})).inv ≫
      (SSet.uliftFunctor.{v + 1, v}).map (horn22LeftConeIsoSquare.{v}.hom ≫ s) ≫
      liftedSimplicialNerveMap (covariantHomLabel hKan a) =
      simplicialLeftConeFunctor.map uliftHorn22Iso.{v}.hom ≫
      horn22LeftConeIsoSquare.{v + 1}.hom ≫
      uliftSquareIso.{v}.inv ≫
      (SSet.uliftFunctor.{v + 1, v}).map s ≫
      liftedSimplicialNerveMap (covariantHomLabel hKan a) := by
    have hC := uliftSquareIso_cone_compat.{v}
    have hC' : (uliftLeftConeIso.{v, v + 1} (horn 2 (2 : Fin 3) : SSet.{v})).inv ≫
        (SSet.uliftFunctor.{v + 1, v}).map horn22LeftConeIsoSquare.{v}.hom =
        simplicialLeftConeFunctor.map uliftHorn22Iso.{v}.hom ≫
          horn22LeftConeIsoSquare.{v + 1}.hom ≫ uliftSquareIso.{v}.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv]
      exact hC.symm
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, hC']
    simp only [Category.assoc]
  exact (iff_of_eq (congrArg IsLimitDiagram hCone)).trans
    (isLimitDiagram_iff_of_iso uliftHorn22Iso.{v} _).symm

end RepresentableLimits

/-! ### Section 2: Finite simplicial sets in `Type 0` and closed small right-exact subcategories -/

/-- A small (`Type 0`) model of a finite simplicial set, with degree-`n` simplices `Fin (obj n)`. -/
structure FinSSet where
  obj : ℕ → ℕ
  map : ∀ {m n : ℕ}, (⦋m⦌ ⟶ ⦋n⦌) → Fin (obj n) → Fin (obj m)
  map_id : ∀ (n : ℕ) (x : Fin (obj n)), map (𝟙 ⦋n⦌) x = x
  map_comp : ∀ {k m n : ℕ} (f : ⦋k⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) (x : Fin (obj n)),
    map (f ≫ g) x = map f (map g x)

/-- Realize a `FinSSet` as a simplicial set in `SSet.{0}`. -/
def FinSSet.toSSet (F : FinSSet) : SSet.{0} where
  obj d := Fin (F.obj d.unop.len)
  map f := TypeCat.ofHom (F.map f.unop)
  map_id d := by apply ConcreteCategory.hom_ext; intro x; exact F.map_id d.unop.len x
  map_comp f g := by apply ConcreteCategory.hom_ext; intro x; exact F.map_comp g.unop f.unop x

/-- A `Type 0` model of a finite simplicial set (`FinSSet` whose realization is `SSet.Finite`). -/
abbrev SmallFinSSet : Type 0 := { F : FinSSet // F.toSSet.Finite }

private theorem finite_ulift_of_finite {K : SSet.{0}} (hK : K.Finite) :
    ((SSet.uliftFunctor.{v, 0}).obj K).Finite := by
  rw [← LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{v, 0}]
  exact (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff.{0, v, 0} K
    Cardinal.aleph0).2 ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{0, 0} K).2 hK)

/-- Every finite simplicial set `K : SSet.{v}` is isomorphic to a universe-lifted `SmallFinSSet`. -/
theorem exists_iso_ulift_finSSet (K : SSet.{v}) [K.Finite] :
    ∃ (F : SmallFinSSet), Nonempty (K ≅ (SSet.uliftFunctor.{v, 0}).obj F.1.toSSet) := by
  have hFin : ∀ n : ℕ, ∃ (k : ℕ), Nonempty (K.obj (op ⦋n⦌) ≃ Fin k) := fun n ↦ by
    have : Finite (K.obj (op ⦋n⦌)) := inferInstance
    exact Finite.exists_equiv_fin (K.obj (op ⦋n⦌))
  choose obj e using hFin
  let eqv (n : ℕ) : K.obj (op ⦋n⦌) ≃ Fin (obj n) := (e n).some
  let F : FinSSet :=
    { obj := obj
      map := fun {m n} f x ↦ eqv m (K.map f.op ((eqv n).symm x))
      map_id := fun n x ↦ by
        simp [CategoryTheory.Functor.map_id, Equiv.apply_symm_apply]
      map_comp := fun {k m n} f g x ↦ by
        simp [op_comp, CategoryTheory.Functor.map_comp, Equiv.symm_apply_apply] }
  let iso : K ≅ (SSet.uliftFunctor.{v, 0}).obj F.toSSet :=
    NatIso.ofComponents (fun d ↦ Equiv.toIso ((eqv d.unop.len).trans Equiv.ulift.symm)) fun {d₁ d₂} f ↦ by
      apply ConcreteCategory.hom_ext; intro x; apply ULift.ext
      change eqv d₂.unop.len (K.map f x) =
        eqv d₂.unop.len (K.map f ((eqv d₁.unop.len).symm (eqv d₁.unop.len x)))
      rw [Equiv.symm_apply_apply]
  have hF : F.toSSet.Finite := by
    rw [← LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{0, 0},
      ← LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff.{0, v, 0}]
    exact ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{v, 0} K).2
      inferInstance).of_mono iso.inv
  exact ⟨⟨F, hF⟩, ⟨iso⟩⟩

theorem small_hom_finSSet (F : FinSSet) (A : SSet.{u}) :
    Small.{u} ((SSet.uliftFunctor.{u, 0}).obj F.toSSet ⟶ A) := by
  let emb : ((SSet.uliftFunctor.{u, 0}).obj F.toSSet ⟶ A) →
      (∀ n : ℕ, Fin (F.obj n) → A.obj (op ⦋n⦌)) :=
    fun f n x ↦ f.app (op ⦋n⦌) (ULift.up x)
  have hinj : Function.Injective emb := by
    intro f g h
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x⟩
    exact congrFun (congrFun h d.unop.len) x
  exact small_of_injective hinj

/-- Full subcategory of `C` spanned by a set of vertices `S ⊆ C _⦋0⦌`. -/
abbrev subcatOfSet (C : SSet.{u + 1}) (S : Set (C _⦋0⦌)) : C.Subcomplex :=
  fullSubcategory C (fun x ↦ HomotopyCategory.objEquiv x ∈ S)

theorem mem_subcatOfSet_zero {C : SSet.{u + 1}} (S : Set (C _⦋0⦌)) (x : C _⦋0⦌) :
    x ∈ (subcatOfSet C S).obj (op ⦋0⦌) ↔ x ∈ S :=
  mem_fullSubcategory_obj_zero _ x

/-- A `u`-small set of vertices `S ⊆ C _⦋0⦌` whose full subcategory `subcatOfSet C S` is closed
under finite colimits in `C`: every finite diagram in `subcatOfSet C S` has a colimit cone in `C`
whose cone apex belongs to `S`. -/
abbrev ClosedSmallRexSubcat (C : SSet.{u + 1}) : Type (u + 1) :=
  { S : Set (C _⦋0⦌) //
      Small.{u} S ∧
      ∀ (K : SSet.{u + 1}) [K.Finite] (d : K ⟶ (subcatOfSet C S : SSet.{u + 1})),
        ∃ c : simplicialRightCone K ⟶ C,
          simplicialRightConeDiagram.app K ≫ c = d ≫ (subcatOfSet C S).ι ∧
          IsColimitDiagram c ∧ colimitConeApex c ∈ S }

private theorem isKappaClosed_of_admitsFiniteColimits {A : SSet.{v}} [A.Quasicategory]
    (hA : AdmitsFiniteColimits A) : IsKappaClosed A Cardinal.aleph0.{v} := by
  refine ⟨inferInstance, Cardinal.isRegular_aleph0, ?_⟩
  intro K hK p
  let : K.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1 hK
  exact (admitsFiniteColimits_iff_exists_isInfinityColimit A).1 hA K p

/-- For `S : ClosedSmallRexSubcat C`, `subcatOfSet C S.1` admits finite colimits. -/
theorem admitsFiniteColimits_closedSubcat {C : SSet.{u + 1}} [C.Quasicategory]
    (S : ClosedSmallRexSubcat C) :
    AdmitsFiniteColimits (subcatOfSet C S.1 : SSet.{u + 1}) := by
  let : (subcatOfSet C S.1 : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  intro K hK d
  have : K.Finite := hK
  obtain ⟨c, hcBase, hcColim, hcApex⟩ := S.2.2 K d
  have hBase : ∀ k : K _⦋0⦌,
      HomotopyCategory.objEquiv (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) ∈ S.1 := by
    intro k
    rw [hcBase]
    exact (mem_subcatOfSet_zero S.1 _).1 (d.app (op ⦋0⦌) k).2
  obtain ⟨c', hc'ι, hc'Colim⟩ := hcColim.exists_lift_fullSubcategory
    (Q := fun x ↦ HomotopyCategory.objEquiv x ∈ S.1) hBase hcApex
  refine ⟨c', ?_, hc'Colim⟩
  apply (cancel_mono (subcatOfSet C S.1).ι).1
  change (simplicialRightConeDiagram.app K ≫ c') ≫ (subcatOfSet C S.1).ι = _
  rw [Category.assoc, hc'ι]
  exact hcBase

/-- For `S : ClosedSmallRexSubcat C`, the inclusion `subcatOfSet C S.1 ↪ C` is right exact. -/
theorem isRightExact_closedSubcat_ι {C : SSet.{u + 1}} [C.Quasicategory]
    (S : ClosedSmallRexSubcat C) :
    IsRightExact (subcatOfSet C S.1).ι := by
  let M := (subcatOfSet C S.1 : SSet.{u + 1})
  let : M.Quasicategory := fullSubcategory_quasicategory _
  have hClosed : IsKappaClosed M Cardinal.aleph0.{u + 1} :=
    isKappaClosed_of_admitsFiniteColimits (admitsFiniteColimits_closedSubcat S)
  refine (isRightExact_iff_preservesFiniteColimits hClosed (subcatOfSet C S.1).ι).2 ?_
  intro K hFin q hq
  have : K.Finite := hFin
  let d := simplicialRightConeDiagram.app K ≫ q
  obtain ⟨c, hcBase, hcColim, hcApex⟩ := S.2.2 K d
  have hBase : ∀ k : K _⦋0⦌,
      HomotopyCategory.objEquiv (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) ∈ S.1 := by
    intro k
    rw [hcBase]
    exact (mem_subcatOfSet_zero S.1 _).1 (d.app (op ⦋0⦌) k).2
  obtain ⟨c', hc'ι, hc'Colim⟩ := hcColim.exists_lift_fullSubcategory
    (Q := fun x ↦ HomotopyCategory.objEquiv x ∈ S.1) hBase hcApex
  have hc'Base : simplicialRightConeDiagram.app K ≫ c' = d := by
    apply (cancel_mono (subcatOfSet C S.1).ι).1
    change (simplicialRightConeDiagram.app K ≫ c') ≫ (subcatOfSet C S.1).ι = _
    rw [Category.assoc, hc'ι]
    exact hcBase
  have hHom : AreHomotopic q c' :=
    areHomotopic_of_isColimitDiagram_same_base hq hc'Colim hc'Base.symm
  have hHomι : AreHomotopic (q ≫ (subcatOfSet C S.1).ι) c := by
    rw [← hc'ι]; exact hHom.comp_right (subcatOfSet C S.1).ι
  exact (isColimitDiagram_iff_of_areHomotopic hHomι).2 hcColim

/-- For `S : ClosedSmallRexSubcat C` and a quasicategory `A` admitting finite colimits, a functor
`Φ : A ⟶ subcatOfSet C S.1` is right exact if and only if `Φ ≫ (subcatOfSet C S.1).ι : A ⟶ C` is
right exact. -/
theorem isRightExact_iff_comp_closedSubcat_ι {C : SSet.{u + 1}} [C.Quasicategory]
    (S : ClosedSmallRexSubcat C) {A : SSet.{u + 1}} [A.Quasicategory]
    (hA : AdmitsFiniteColimits A)
    (Φ : A ⟶ (subcatOfSet C S.1 : SSet.{u + 1})) :
    IsRightExact Φ ↔ IsRightExact (Φ ≫ (subcatOfSet C S.1).ι) := by
  let : (subcatOfSet C S.1 : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hClosedA : IsKappaClosed A Cardinal.aleph0.{u + 1} :=
    isKappaClosed_of_admitsFiniteColimits hA
  constructor
  · intro hΦ
    exact hΦ.comp (isRightExact_closedSubcat_ι S)
  · intro hΦι
    refine (isRightExact_iff_preservesFiniteColimits hClosedA Φ).2 ?_
    intro K hFin q hq
    have hComp : IsColimitDiagram ((q ≫ Φ) ≫ (subcatOfSet C S.1).ι) := by
      rw [Category.assoc]
      exact (isRightExact_iff_preservesFiniteColimits hClosedA _).1 hΦι hFin hq
    let p := simplicialRightConeDiagram.app K ≫ (q ≫ Φ)
    let a := (simplicialUndercategoryVertexEquiv p).symm ⟨q ≫ Φ, rfl⟩
    have ha : (simplicialUndercategoryVertexEquiv p a).val = q ≫ Φ :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hb : IsInfinityColimit (p ≫ (subcatOfSet C S.1).ι)
        ((simplicialUndercategoryPostcomp p (subcatOfSet C S.1).ι).app (op ⦋0⦌) a) := by
      rwa [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp, ha]
    exact ha ▸ (isInfinityColimit_iff_isColimitDiagram p a).1
      (isInfinityColimit_of_fullSubcategory _ p a hb)

private theorem exists_uSmallModel_of_isEssentiallySmall {M : SSet.{u + 1}} [M.Quasicategory]
    (hEss : IsEssentiallySmall.{u} M) :
    ∃ (A : SSet.{u}) (_ : A.Quasicategory) (e : U1.obj A ⟶ M),
      SimplicialMap.IsCategoricalEquivalence e := by
  obtain ⟨A₀, hA₀Small, hA₀Cat, f, hf⟩ :=
    (isEssentiallySmall_iff_isEssentiallySmallQuasicategory M).1 hEss
  let : FunctorToTypes.Small.{u} A₀ := hA₀Small
  let : A₀.Quasicategory := hA₀Cat
  let A : SSet.{u} := FunctorToTypes.shrink.{u} A₀
  let iso : U1.obj A ≅ A₀ := IndAmbient.shrinkLiftIso.{u, u + 1} A₀
  have hUA : (U1.obj A).Quasicategory := quasicategory_of_iso iso
  have hACat : A.Quasicategory := (quasicategory_ulift_iff A).1 hUA
  let e : U1.obj A ⟶ M := iso.hom ≫ f
  have he : SimplicialMap.IsCategoricalEquivalence e :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e
      (MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) hf)
  exact ⟨A, hACat, e, he⟩

set_option backward.isDefEq.respectTransparency false in
private theorem admitsFiniteColimits_of_ulift' {A : SSet.{u}} [A.Quasicategory]
    (hUA : AdmitsFiniteColimits (U1.obj A)) : AdmitsFiniteColimits A := by
  let : (U1.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  intro K hK d
  have hUK : (U1.obj K).Finite := by
    rw [← LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{u + 1, 0}]
    exact (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff.{u, u + 1, 0} K
      Cardinal.aleph0).2 ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{u, 0} K).2 hK)
  obtain ⟨cU, hcUBase, hcUColim⟩ := hUA (U1.obj K) (U1.map d)
  let c : simplicialRightCone K ⟶ A :=
    fullyFaithfulSSetULift.{u, u + 1}.preimage ((uliftRightConeIso.{u, u + 1} K).hom ≫ cU)
  have hcMap : U1.map c = (uliftRightConeIso.{u, u + 1} K).hom ≫ cU :=
    fullyFaithfulSSetULift.{u, u + 1}.map_preimage _
  have hcInv : (uliftRightConeIso.{u, u + 1} K).inv ≫ U1.map c = cU := by
    rw [hcMap, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  refine ⟨c, ?_, ?_⟩
  · apply fullyFaithfulSSetULift.{u, u + 1}.map_injective
    have hDiag : U1.map (simplicialRightConeDiagram.app K) ≫ (uliftRightConeIso.{u, u + 1} K).hom =
        simplicialRightConeDiagram.app (U1.obj K) :=
      ((Iso.comp_inv_eq _).1 (uliftRightConeIso_diagram.{u, u + 1} K)).symm
    change U1.map (simplicialRightConeDiagram.app K ≫ c) = _
    rw [Functor.map_comp, hcMap, ← Category.assoc, hDiag]
    exact hcUBase
  · exact (isColimitDiagram_ulift_iff.{u, u + 1} c).1 (hcInv.symm ▸ hcUColim)

/-- Every `S : ClosedSmallRexSubcat C` in a locally `u`-small quasicategory `C` admits a `u`-small
model `A : catInfinityRexSimplicial.{u}` with a categorical equivalence
`U1.obj A.1.1 ⟶ subcatOfSet C S.1`. -/
theorem exists_smallModel_closedSubcat {C : SSet.{u + 1}} [C.Quasicategory]
    (hLocal : ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y))
    (S : ClosedSmallRexSubcat C) :
    ∃ (A : catInfinityRexSimplicial.{u})
      (e : U1.obj A.1.1 ⟶ (subcatOfSet C S.1 : SSet.{u + 1})),
      SimplicialMap.IsCategoricalEquivalence e := by
  let M := (subcatOfSet C S.1 : SSet.{u + 1})
  let : M.Quasicategory := fullSubcategory_quasicategory _
  have hEss : IsEssentiallySmall.{u} M :=
    (locallySmall_iff_fullSubcategory_isEssentiallySmall C).1 hLocal S.1 S.2.1
  obtain ⟨A₀, hA₀, e, he⟩ := exists_uSmallModel_of_isEssentiallySmall hEss
  let : A₀.Quasicategory := hA₀
  let : (U1.obj A₀).Quasicategory := (quasicategory_ulift_iff A₀).2 hA₀
  have hUCol : AdmitsFiniteColimits (U1.obj A₀) :=
    (admitsFiniteColimits_iff_of_categoricalEquivalences he.categoricalEquivalences).2
      (admitsFiniteColimits_closedSubcat S)
  have hA₀Col : AdmitsFiniteColimits A₀ :=
    admitsFiniteColimits_of_ulift' hUCol
  exact ⟨⟨⟨A₀, hA₀⟩, hA₀Col⟩, e, he⟩

private theorem simplicialJoinInl_ne_inr' {A B : SSet.{v}} (a : A _⦋0⦌) (b : B _⦋0⦌) :
    (simplicialJoinInl A B).app (op ⦋0⦌) a ≠ (simplicialJoinInr A B).app (op ⦋0⦌) b := by
  let tA := stdSimplex.isTerminalObj₀.from A
  let tB := stdSimplex.isTerminalObj₀.from B
  let π : simplicialJoin A B ⟶ (Δ[1] : SSet.{v}) :=
    simplicialJoinBifunctor.map (tA ×ₘ tB) ≫ (simplicialJoinStdIso 0 0).hom
  intro hEq
  have hπ := congrArg (stdSimplex.obj₀Equiv ∘ π.app (op ⦋0⦌)) hEq
  have hL : stdSimplex.obj₀Equiv (π.app (op ⦋0⦌) ((simplicialJoinInl A B).app (op ⦋0⦌) a)) = 0 := by
    change stdSimplex.obj₀Equiv (((simplicialJoinInl A B ≫
      simplicialJoinBifunctor.map (tA ×ₘ tB) ≫ (simplicialJoinStdIso 0 0).hom).app (op ⦋0⦌)) a) = 0
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, simplicialJoinStdIso_inl]
    have hx : tA.app (op ⦋0⦌) a = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    change stdSimplex.obj₀Equiv ((stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)).app
      (op ⦋0⦌) (tA.app (op ⦋0⦌) a)) = 0
    rw [hx]
    rfl
  have hR : stdSimplex.obj₀Equiv (π.app (op ⦋0⦌) ((simplicialJoinInr A B).app (op ⦋0⦌) b)) = 1 := by
    change stdSimplex.obj₀Equiv (((simplicialJoinInr A B ≫
      simplicialJoinBifunctor.map (tA ×ₘ tB) ≫ (simplicialJoinStdIso 0 0).hom).app (op ⦋0⦌)) b) = 1
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, simplicialJoinStdIso_inr]
    have hy : tB.app (op ⦋0⦌) b = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    change stdSimplex.obj₀Equiv ((stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)).app
      (op ⦋0⦌) (tB.app (op ⦋0⦌) b)) = 1
    rw [hy]
    rfl
  exact absurd (hL.symm.trans (hπ.trans hR)) (by decide)

set_option backward.isDefEq.respectTransparency false in
/-- Modifying a right cone along a base homotopy while keeping the exact same cone apex. -/
theorem exists_homotopic_cone_same_apex_of_base_homotopy {K D : SSet.{v}} [D.Quasicategory]
    (c₀ : simplicialRightCone K ⟶ D) {d : K ⟶ D}
    (hBaseH : AreHomotopic (simplicialRightConeDiagram.app K ≫ c₀) d) :
    ∃ c : simplicialRightCone K ⟶ D,
      simplicialRightConeDiagram.app K ≫ c = d ∧
      AreHomotopic c₀ c ∧
      colimitConeApex c = colimitConeApex c₀ := by
  classical
  obtain ⟨H₀, hH0, hH1⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentCylinder_of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hBaseH)
  let H : K ⊗ SSet.coherentIso.{v} ⟶ D := H₀
  have hH0' : CartesianMonoidalCategory.lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) ≫ H =
      simplicialRightConeDiagram.app K ≫ c₀ := hH0
  have hH1' : CartesianMonoidalCategory.lift (𝟙 K) (SSet.const SSet.coherentIso.x₁) ≫ H = d := hH1
  let inl : K ⟶ simplicialRightCone K := simplicialJoinInl K (Δ[0] : SSet.{v})
  let inr : (Δ[0] : SSet.{v}) ⟶ simplicialRightCone K := simplicialJoinInr K (Δ[0] : SSet.{v})
  let B : (simplicialRightCone K).Subcomplex := Subcomplex.range inl ⊔ Subcomplex.range inr
  have hInlInj : ∀ (n : SimplexCategoryᵒᵖ), Function.Injective (inl.app n) := fun n ↦
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 (mono_rightConeInclusion K) n)
  have hDisj : ∀ (n : SimplexCategoryᵒᵖ) (x : K.obj n) (y : (Δ[0] : SSet.{v}).obj n),
      inl.app n x ≠ inr.app n y := by
    intro n x y hab
    have h0 : (simplicialRightCone K).map (SimplexCategory.const ⦋0⦌ n.unop 0).op (inl.app n x) =
        (simplicialRightCone K).map (SimplexCategory.const ⦋0⦌ n.unop 0).op (inr.app n y) :=
      congrArg _ hab
    have hL : (simplicialRightCone K).map (SimplexCategory.const ⦋0⦌ n.unop 0).op (inl.app n x) =
        inl.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x) :=
      (ConcreteCategory.congr_hom (NatTrans.naturality inl _) x).symm
    have hR : (simplicialRightCone K).map (SimplexCategory.const ⦋0⦌ n.unop 0).op (inr.app n y) =
        inr.app (op ⦋0⦌) ((Δ[0] : SSet.{v}).map (SimplexCategory.const ⦋0⦌ n.unop 0).op y) :=
      (ConcreteCategory.congr_hom (NatTrans.naturality inr _) y).symm
    rw [hL, hR] at h0
    exact simplicialJoinInl_ne_inr' _ _ h0
  let H' : (B : SSet.{v}) ⊗ SSet.coherentIso.{v} ⟶ D :=
    { app := fun n ↦ TypeCat.ofHom fun ⟨⟨z, _⟩, t⟩ ↦
        if h : ∃ x : K.obj n, inl.app n x = z then H.app n (h.choose, t)
        else (SSet.const (colimitConeApex c₀) : (Δ[0] : SSet.{v}) ⟶ D).app n
          (stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0))
      naturality := fun m n f ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨z, hz⟩, t⟩
        change (if h : ∃ x : K.obj n, inl.app n x = (simplicialRightCone K).map f z then
            H.app n (h.choose, SSet.coherentIso.map f t)
          else (SSet.const (colimitConeApex c₀) : (Δ[0] : SSet.{v}) ⟶ D).app n
            (stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0))) =
          D.map f (if h : ∃ x : K.obj m, inl.app m x = z then H.app m (h.choose, t)
            else (SSet.const (colimitConeApex c₀) : (Δ[0] : SSet.{v}) ⟶ D).app m
              (stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0)))
        by_cases h : ∃ x : K.obj m, inl.app m x = z
        · obtain ⟨x, hx⟩ := h
          have h1 : ∃ x' : K.obj n, inl.app n x' = (simplicialRightCone K).map f z :=
            ⟨K.map f x, by rw [← hx]; exact ConcreteCategory.congr_hom (NatTrans.naturality inl f) x⟩
          have h0 : ∃ x' : K.obj m, inl.app m x' = z := ⟨x, hx⟩
          simp only [h0, h1, ↓reduceDIte]
          have hEq : h1.choose = K.map f h0.choose := by
            apply hInlInj n
            exact h1.choose_spec.trans
              ((congrArg ((simplicialRightCone K).map f) h0.choose_spec.symm).trans
                (ConcreteCategory.congr_hom (NatTrans.naturality inl f) h0.choose).symm)
          rw [hEq]
          exact ConcreteCategory.congr_hom (NatTrans.naturality H f)
            ((h0.choose, t) : (K ⊗ SSet.coherentIso.{v}).obj m)
        · have hR : ∃ y : (Δ[0] : SSet.{v}).obj m, inr.app m y = z := by
            rcases hz with ⟨x, hx⟩ | ⟨y, hy⟩
            · exact (h ⟨x, hx⟩).elim
            · exact ⟨y, hy⟩
          obtain ⟨y, hy⟩ := hR
          have hNot : ¬ ∃ x' : K.obj n, inl.app n x' = (simplicialRightCone K).map f z := by
            rintro ⟨x', hx'⟩
            have hMap : (simplicialRightCone K).map f z = inr.app n ((Δ[0] : SSet.{v}).map f y) := by
              rw [← hy]; exact (ConcreteCategory.congr_hom (NatTrans.naturality inr f) y).symm
            exact hDisj n x' _ (hx'.trans hMap)
          simp only [h, hNot, ↓reduceDIte]
          have hNat := ConcreteCategory.congr_hom
            (NatTrans.naturality (SSet.const (colimitConeApex c₀) : (Δ[0] : SSet.{v}) ⟶ D) f)
            (stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0))
          have hUniq : (Δ[0] : SSet.{v}).map f
              (stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0)) =
              stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0) := by
            apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
            funext i; exact Subsingleton.elim (α := Fin 1) _ _
          rw [← hUniq]
          exact hNat }
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) B.ι
    SSet.coherentIso.sourceInclusion.{v}
  have hAnod : categoricalAnodyneExtensions sq.ι :=
    categoricalAnodyneExtensions_coherentSource_pushoutProduct sq
  let topMap : simplicialRightCone K ⊗ (Δ[0] : SSet.{v}) ⟶ D :=
    CartesianMonoidalCategory.fst _ _ ≫ c₀
  have hCompat : (B.ι ▷ (Δ[0] : SSet.{v})) ≫ topMap =
      ((B : SSet.{v}) ◁ SSet.coherentIso.sourceInclusion.{v}) ≫ H' := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟨z, hz⟩, s⟩
    change c₀.app n z =
      if h : ∃ x : K.obj n, inl.app n x = z then
        H.app n (h.choose, SSet.coherentIso.sourceInclusion.app n s)
      else (SSet.const (colimitConeApex c₀) : (Δ[0] : SSet.{v}) ⟶ D).app n
        (stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0))
    by_cases h : ∃ x : K.obj n, inl.app n x = z
    · simp only [h, ↓reduceDIte]
      have hx : inl.app n h.choose = z := h.choose_spec
      have h0 : SSet.coherentIso.sourceInclusion.app n s =
          (SSet.const SSet.coherentIso.x₀ : K ⟶ SSet.coherentIso.{v}).app n h.choose := by
        have hEq : (stdSimplex.isTerminalObj₀.from K) ≫ SSet.coherentIso.sourceInclusion.{v} =
            SSet.const SSet.coherentIso.x₀ := by
          rw [SSet.coherentIso.sourceInclusion_eq_const, SSet.comp_const]
        have hs : (stdSimplex.isTerminalObj₀.from K).app n h.choose = s := by
          apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
          funext i; exact Subsingleton.elim (α := Fin 1) _ _
        rw [← hs]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hEq n) h.choose
      rw [h0]
      exact (congrArg (c₀.app n) hx.symm).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hH0' n) h.choose).symm
    · simp only [h, ↓reduceDIte]
      rcases hz with ⟨x, hx⟩ | ⟨y, hy⟩
      · exact (h ⟨x, hx⟩).elim
      · rw [← hy]
        have hInr : inr ≫ c₀ = SSet.const (colimitConeApex c₀) := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
        have hy' : y = stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0) := by
          apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
          funext i; exact Subsingleton.elim (α := Fin 1) _ _
        rw [hy']
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hInr n) _
  let descMap : sq.pt ⟶ D := sq.isPushout.desc topMap H' hCompat
  have hSq : CommSq descMap sq.ι (terminal.from D) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  have hLiftProp : HasLiftingProperty sq.ι (terminal.from D) :=
    ((quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance) sq.ι hAnod
  obtain ⟨l⟩ := (hLiftProp.sq_hasLift hSq).exists_lift
  let c : simplicialRightCone K ⟶ D :=
    CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone K)) (SSet.const SSet.coherentIso.x₁) ≫ l.l
  have hR : (B.ι ▷ SSet.coherentIso.{v}) ≫ l.l = H' := by
    have hInr' : sq.inr ≫ sq.ι = B.ι ▷ SSet.coherentIso.{v} := sq.inr_ι
    rw [← hInr', Category.assoc, l.fac_left]
    exact sq.isPushout.inr_desc topMap H' hCompat
  let toB_inl : K ⟶ (B : SSet.{v}) := Subcomplex.lift inl le_sup_left
  let toB_inr : (Δ[0] : SSet.{v}) ⟶ (B : SSet.{v}) := Subcomplex.lift inr le_sup_right
  refine ⟨c, ?_, ?_, ?_⟩
  · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x
    have h1 : (simplicialRightConeDiagram.app K ≫ c).app n x =
        H'.app n (toB_inl.app n x, (SSet.const SSet.coherentIso.x₁ : K ⟶ _).app n x) := by
      have hFac : simplicialRightConeDiagram.app K ≫ c =
          CartesianMonoidalCategory.lift toB_inl (SSet.const SSet.coherentIso.x₁) ≫
            (B.ι ▷ SSet.coherentIso.{v}) ≫ l.l := by
        dsimp only [c]
        rw [← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ l.l) ?_
        apply CartesianMonoidalCategory.hom_ext
        · simp [toB_inl, inl]; rfl
        · simp [SSet.comp_const]
      rw [hFac, hR]; rfl
    rw [h1]
    change (if h : ∃ x' : K.obj n, inl.app n x' = (toB_inl.app n x).1 then
        H.app n (h.choose, (SSet.const SSet.coherentIso.x₁ : K ⟶ _).app n x)
      else _) = _
    have hex : ∃ x' : K.obj n, inl.app n x' = (toB_inl.app n x).1 := ⟨x, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hxEq : hex.choose = x := hInlInj n hex.choose_spec
    rw [hxEq]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hH1' n) x
  · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    refine LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder l.l ?_ rfl
    have h0 : CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone K))
        (SSet.const SSet.coherentIso.x₀) =
        CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone K))
          (stdSimplex.isTerminalObj₀.from (simplicialRightCone K)) ≫
          (simplicialRightCone K ◁ SSet.coherentIso.sourceInclusion.{v}) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.coherentIso.sourceInclusion_eq_const, SSet.comp_const]
    have hL : (simplicialRightCone K ◁ SSet.coherentIso.sourceInclusion.{v}) ≫ l.l = topMap := by
      have hInl' : sq.inl ≫ sq.ι = simplicialRightCone K ◁ SSet.coherentIso.sourceInclusion.{v} :=
        sq.inl_ι
      rw [← hInl', Category.assoc, l.fac_left]
      exact sq.isPushout.inl_desc topMap H' hCompat
    rw [h0, Category.assoc, hL]
    simp [topMap]
  · change SSet.yonedaEquiv (inr ≫ c) = colimitConeApex c₀
    have hFac : inr ≫ c =
        CartesianMonoidalCategory.lift toB_inr (SSet.const SSet.coherentIso.x₁) ≫
          (B.ι ▷ SSet.coherentIso.{v}) ≫ l.l := by
      dsimp only [c]
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ l.l) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp [toB_inr, inr]
      · simp [SSet.comp_const]
    rw [hFac, hR]
    change (if h : ∃ x' : K _⦋0⦌, inl.app (op ⦋0⦌) x' = (toB_inr.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _))).1 then
        _
      else (SSet.const (colimitConeApex c₀) : (Δ[0] : SSet.{v}) ⟶ D).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))) = colimitConeApex c₀
    have hNot : ¬ ∃ x' : K _⦋0⦌, inl.app (op ⦋0⦌) x' = (toB_inr.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _))).1 := by
      rintro ⟨x', hx'⟩
      exact hDisj (op ⦋0⦌) x' _ hx'
    simp only [hNot, ↓reduceDIte]
    exact SSet.yonedaEquiv_const (colimitConeApex c₀)

set_option backward.isDefEq.respectTransparency false in
/-- Given a `u`-small set of vertices `S₀ ⊆ C _⦋0⦌` in a locally `u`-small quasicategory `C`
admitting finite colimits, there exists `S : ClosedSmallRexSubcat C` with `S₀ ⊆ S.1`. -/
theorem exists_closedSmallRexSubcat_superset {C : SSet.{u + 1}} [C.Quasicategory]
    (hLocal : ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y))
    (hCol : AdmitsFiniteColimits C)
    (S₀ : Set (C _⦋0⦌)) (hS₀ : Small.{u} S₀) :
    ∃ S : ClosedSmallRexSubcat C, S₀ ⊆ S.1 := by
  let modelOf : ∀ (T : { T : Set (C _⦋0⦌) // Small.{u} T }),
      Σ' (A : SSet.{u}) (_ : A.Quasicategory)
        (e : U1.obj A ⟶ (subcatOfSet C T.1 : SSet.{u + 1})),
        SimplicialMap.IsCategoricalEquivalence e := fun ⟨T, hT⟩ ↦ by
    let M := (subcatOfSet C T : SSet.{u + 1})
    have : M.Quasicategory := fullSubcategory_quasicategory _
    have hEss : IsEssentiallySmall.{u} M :=
      (locallySmall_iff_fullSubcategory_isEssentiallySmall C).1 hLocal T hT
    let ex := exists_uSmallModel_of_isEssentiallySmall hEss
    exact ⟨ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.choose,
      ex.choose_spec.choose_spec.choose_spec⟩
  let step : { T : Set (C _⦋0⦌) // Small.{u} T } → { T : Set (C _⦋0⦌) // Small.{u} T } :=
    fun T ↦ by
      let m := modelOf T
      let A : SSet.{u} := m.1
      let e : U1.obj A ⟶ (subcatOfSet C T.1 : SSet.{u + 1}) := m.2.2.1
      let idx := Σ F : SmallFinSSet, (SSet.uliftFunctor.{u, 0}).obj F.1.toSSet ⟶ A
      have hSmallIdx : Small.{u} idx := by
        have : Small.{u} SmallFinSSet :=
          small_of_injective (f := ULift.up.{u, 0} (α := SmallFinSSet)) ULift.up_injective
        have : ∀ F : SmallFinSSet, Small.{u} ((SSet.uliftFunctor.{u, 0}).obj F.1.toSSet ⟶ A) :=
          fun F ↦ small_hom_finSSet F.1 A
        exact small_sigma _
      let apexOf : idx → C _⦋0⦌ := fun ⟨F, d⟩ ↦ by
        let K : SSet.{u + 1} := U1.obj ((SSet.uliftFunctor.{u, 0}).obj F.1.toSSet)
        have : K.Finite := by
          let K0 : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, 0}).obj F.1.toSSet
          have hK0 : K0.Finite := finite_ulift_of_finite F.2
          have eK : K ≅ K0 := NatIso.ofComponents (fun _ ↦ Equiv.toIso
            (Equiv.ulift.trans (Equiv.ulift.trans Equiv.ulift.symm))) (fun {_ _} _ ↦ rfl)
          rw [← LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{u + 1, 0}]
          exact ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{u + 1, 0} K0).2 hK0).of_mono eK.hom
        exact colimitConeApex (hCol K (U1.map d ≫ e ≫ (subcatOfSet C T.1).ι)).choose
      have : Small.{u} (Set.range apexOf) := small_range apexOf
      have : Small.{u} T.1 := T.2
      exact ⟨T.1 ∪ Set.range apexOf, small_union T.1 (Set.range apexOf)⟩
  let chain : ℕ → { T : Set (C _⦋0⦌) // Small.{u} T } :=
    Nat.rec ⟨S₀, hS₀⟩ (fun _ x ↦ step x)
  have hStepSub : ∀ n : ℕ, (chain n).1 ⊆ (chain (n + 1)).1 := fun _ ↦ Set.subset_union_left
  have hMono : Monotone (fun n : ℕ ↦ (chain n).1) := monotone_nat_of_le_succ hStepSub
  let S : Set (C _⦋0⦌) := ⋃ n : ℕ, (chain n).1
  have hSmallS : Small.{u} S := by
    have : ∀ n : ℕ, Small.{u} (chain n).1 := fun n ↦ (chain n).2
    exact small_iUnion _
  have hClosed : ∀ (K : SSet.{u + 1}) [K.Finite] (d : K ⟶ (subcatOfSet C S : SSet.{u + 1})),
      ∃ c : simplicialRightCone K ⟶ C,
        simplicialRightConeDiagram.app K ≫ c = d ≫ (subcatOfSet C S).ι ∧
        IsColimitDiagram c ∧ colimitConeApex c ∈ S := by
    intro K hK d
    have : Finite (K _⦋0⦌) := inferInstance
    let : Fintype (K _⦋0⦌) := Fintype.ofFinite (K _⦋0⦌)
    have hMem : ∀ k : K _⦋0⦌, ∃ n : ℕ, (d.app (op ⦋0⦌) k).1 ∈ (chain n).1 := fun k ↦
      Set.mem_iUnion.1 ((mem_subcatOfSet_zero S _).1 (d.app (op ⦋0⦌) k).2)
    choose idxOf hIdxOf using hMem
    let N : ℕ := Finset.univ.sup idxOf
    have hSubN : Subcomplex.range (d ≫ (subcatOfSet C S).ι) ≤ subcatOfSet C (chain N).1 := by
      refine range_le_fullSubcategory_of_vertices _ _ fun k ↦ ?_
      exact hMono (Finset.le_sup (f := idxOf) (Finset.mem_univ k)) (hIdxOf k)
    let dN : K ⟶ (subcatOfSet C (chain N).1 : SSet.{u + 1}) :=
      Subcomplex.lift (d ≫ (subcatOfSet C S).ι) hSubN
    have hdNι : dN ≫ (subcatOfSet C (chain N).1).ι = d ≫ (subcatOfSet C S).ι :=
      Subcomplex.lift_ι _ _
    obtain ⟨F, ⟨eK0⟩⟩ := exists_iso_ulift_finSSet K
    let KF : SSet.{u + 1} := U1.obj ((SSet.uliftFunctor.{u, 0}).obj F.1.toSSet)
    let eUlift : (SSet.uliftFunctor.{u + 1, 0}).obj F.1.toSSet ≅ KF :=
      NatIso.ofComponents (fun _ ↦ Equiv.toIso
        (Equiv.ulift.trans (Equiv.ulift.symm.trans Equiv.ulift.symm))) (fun {_ _} _ ↦ rfl)
    let eK : K ≅ KF := eK0 ≪≫ eUlift
    let m := modelOf (chain N)
    let A : SSet.{u} := m.1
    let : A.Quasicategory := m.2.1
    let : (U1.obj A).Quasicategory := (quasicategory_ulift_iff A).2 m.2.1
    let : (subcatOfSet C (chain N).1 : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    let eN : U1.obj A ⟶ (subcatOfSet C (chain N).1 : SSet.{u + 1}) := m.2.2.1
    have heN : SimplicialMap.IsCategoricalEquivalence eN := m.2.2.2
    have hMapCat : categoricalEquivalences ((ihom KF).map eN) :=
      heN.categoricalEquivalences.ihom_map KF
    have hEssSurj := ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
      ((ihom KF).map eN)).1 hMapCat).1
    obtain ⟨v0, ⟨hvIso⟩⟩ := hEssSurj.mem_essImage (HomotopyCategory.mk
      (SSet.functionSpaceVertexEquiv KF (subcatOfSet C (chain N).1 : SSet.{u + 1}) (eK.inv ≫ dN)))
    let g0 : KF ⟶ U1.obj A := (SSet.functionSpaceVertexEquiv KF (U1.obj A)).symm (HomotopyCategory.objEquiv v0)
    let d' : (SSet.uliftFunctor.{u, 0}).obj F.1.toSSet ⟶ A :=
      fullyFaithfulSSetULift.{u, u + 1}.preimage g0
    have hd' : U1.map d' = g0 := fullyFaithfulSSetULift.{u, u + 1}.map_preimage g0
    have hHomN : AreHomotopic (U1.map d' ≫ eN) (eK.inv ≫ dN) := by
      have hv0 : HomotopyCategory.objEquiv v0 = SSet.functionSpaceVertexEquiv KF (U1.obj A) (U1.map d') := by
        rw [hd']; exact (Equiv.apply_symm_apply _ _).symm
      have hImg : ((ihom KF).map eN).app (op ⦋0⦌) (HomotopyCategory.objEquiv v0) =
          SSet.functionSpaceVertexEquiv KF _ (U1.map d' ≫ eN) := by
        rw [hv0]
        apply SSet.yonedaEquiv.symm.injective
        rw [← SSet.yonedaEquiv_symm_comp]
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_functionSpaceVertex, uncurry_functionSpaceVertex,
          Category.assoc]
      have hvIso' : HomotopyCategory.mk (SSet.functionSpaceVertexEquiv KF _ (U1.map d' ≫ eN)) ≅
          HomotopyCategory.mk (SSet.functionSpaceVertexEquiv KF _ (eK.inv ≫ dN)) :=
        eqToIso (congrArg HomotopyCategory.mk hImg.symm) ≪≫ hvIso
      exact ⟨hvIso'⟩
    have hHomC : AreHomotopic (U1.map d' ≫ eN ≫ (subcatOfSet C (chain N).1).ι)
        (eK.inv ≫ d ≫ (subcatOfSet C S).ι) := by
      have h1 := hHomN.comp_right (subcatOfSet C (chain N).1).ι
      simpa only [Category.assoc, hdNι] using h1
    have : KF.Finite := by
      have h0 : ((SSet.uliftFunctor.{u + 1, 0}).obj F.1.toSSet).Finite := finite_ulift_of_finite F.2
      rw [← LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{u + 1, 0}]
      exact ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{u + 1, 0} _).2 h0).of_mono eUlift.inv
    let c₀ := (hCol KF (U1.map d' ≫ eN ≫ (subcatOfSet C (chain N).1).ι)).choose
    have hc₀Base : simplicialRightConeDiagram.app KF ≫ c₀ =
        U1.map d' ≫ eN ≫ (subcatOfSet C (chain N).1).ι :=
      (hCol KF (U1.map d' ≫ eN ≫ (subcatOfSet C (chain N).1).ι)).choose_spec.1
    have hc₀Colim : IsColimitDiagram c₀ :=
      (hCol KF (U1.map d' ≫ eN ≫ (subcatOfSet C (chain N).1).ι)).choose_spec.2
    have hc₀Apex : colimitConeApex c₀ ∈ S := by
      refine Set.mem_iUnion.2 ⟨N + 1, ?_⟩
      exact Set.mem_union_right _ ⟨⟨F, d'⟩, rfl⟩
    have hBaseH : AreHomotopic (simplicialRightConeDiagram.app KF ≫ c₀)
        (eK.inv ≫ d ≫ (subcatOfSet C S).ι) := by
      rw [hc₀Base]; exact hHomC
    obtain ⟨c₁, hc₁Base, hc₁Hom, hc₁Apex⟩ :=
      exists_homotopic_cone_same_apex_of_base_homotopy c₀ hBaseH
    let c : simplicialRightCone K ⟶ C := simplicialRightConeFunctor.map eK.hom ≫ c₁
    refine ⟨c, ?_, ?_, ?_⟩
    · have hc₁Base' : simplicialRightConeDiagram.app KF ≫ c₁ =
          eK.inv ≫ d ≫ (subcatOfSet C S).ι := hc₁Base
      dsimp only [c]
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality eK.hom, Category.assoc,
        hc₁Base', Functor.id_map, ← Category.assoc, eK.hom_inv_id]
      exact Category.id_comp _
    · exact (isColimitDiagram_iff_of_iso eK c₁).1
        ((isColimitDiagram_iff_of_areHomotopic hc₁Hom).1 hc₀Colim)
    · have hApexEq : colimitConeApex c = colimitConeApex c₁ := by
        have hInr : simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫
            simplicialRightConeFunctor.map eK.hom = simplicialJoinInr KF (Δ[0] : SSet.{u + 1}) :=
          (simplicialJoinInr_naturality eK.hom (𝟙 _)).trans (Category.id_comp _)
        change SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ (simplicialRightConeFunctor.map eK.hom ≫ c₁)) =
          SSet.yonedaEquiv (simplicialJoinInr KF Δ[0] ≫ c₁)
        rw [← Category.assoc, hInr]
      rw [hApexEq, hc₁Apex]
      exact hc₀Apex
  exact ⟨⟨S, hSmallS, hClosed⟩, Set.subset_iUnion (fun n ↦ (chain n).1) 0⟩

/-- `ClosedSmallRexSubcat C` is a filtered category (directed partial order). -/
theorem isFiltered_closedSmallRexSubcat {C : SSet.{u + 1}} [C.Quasicategory]
    (hLocal : ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y))
    (hCol : AdmitsFiniteColimits C) :
    CategoryTheory.IsFiltered (ClosedSmallRexSubcat C) := by
  have hNe : Nonempty (ClosedSmallRexSubcat C) := by
    obtain ⟨S, _⟩ := exists_closedSmallRexSubcat_superset hLocal hCol ∅ inferInstance
    exact ⟨S⟩
  refine
    { nonempty := hNe
      cocone_objs := fun S₁ S₂ ↦ by
        have : Small.{u} S₁.1 := S₁.2.1
        have : Small.{u} S₂.1 := S₂.2.1
        obtain ⟨S₃, hS₃⟩ := exists_closedSmallRexSubcat_superset hLocal hCol (S₁.1 ∪ S₂.1)
          (small_union S₁.1 S₂.1)
        exact ⟨S₃, homOfLE (Set.subset_union_left.trans hS₃),
          homOfLE (Set.subset_union_right.trans hS₃), trivial⟩
      cocone_maps := fun _ S _ _ ↦ ⟨S, 𝟙 S, Subsingleton.elim _ _⟩ }

/-- The nerve of `ULift.{u + 2} (ClosedSmallRexSubcat C)` (lifted to `SSet.{u + 3}`) is
`ℵ₀`-filtered. -/
theorem isKappaFiltered_ulift_nerve_closedSmallRexSubcat {C : SSet.{u + 1}} [C.Quasicategory]
    (hLocal : ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y))
    (hCol : AdmitsFiniteColimits C) :
    IsKappaFiltered ((SSet.uliftFunctor.{u + 3, u + 2}).obj
      (nerve (ULift.{u + 2} (ClosedSmallRexSubcat C)))) Cardinal.aleph0.{u + 2} := by
  have hFilt : CategoryTheory.IsFiltered (ClosedSmallRexSubcat C) :=
    isFiltered_closedSmallRexSubcat hLocal hCol
  have hBase : IsKappaFiltered (nerve (ULift.{u + 2} (ClosedSmallRexSubcat C)))
      Cardinal.aleph0.{u + 2} := by
    refine (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun B hB ↦ ?_
    have hFin : B.Finite := by
      rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.lt_aleph0_iff_set_finite] at hB
      exact hB
    let S₀ : Set (C _⦋0⦌) := ⋃ b ∈ B, b.down.1
    have hSmallB : Small.{u} B := by
      have : Finite B := hFin.to_subtype
      infer_instance
    have hSmallS₀ : Small.{u} S₀ := by
      have : ∀ b : B, Small.{u} b.1.down.1 := fun b ↦ b.1.down.2.1
      simpa only [S₀, Set.biUnion_eq_iUnion] using small_iUnion (fun b : B ↦ b.1.down.1)
    obtain ⟨S, hS⟩ := exists_closedSmallRexSubcat_superset hLocal hCol S₀ hSmallS₀
    exact ⟨ULift.up S, fun b hb ↦ (Set.subset_biUnion_of_mem hb).trans hS⟩
  exact (isKappaFiltered_iff_shared _ _).2
    ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff _ _).2
      ((isKappaFiltered_iff_shared _ _).1 hBase))

end

end HigherToposTheory.RTopPullbacks
