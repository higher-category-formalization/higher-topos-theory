module

import HigherToposTheory.Chapter1.TopologicalHomotopyLimits
import Mathlib.Topology.UnitInterval

/-!
# Moving example for HTT Remark 1.2.13.3

We construct a concrete non-discrete topological category `intervalRetractCat` with two
objects `false` and `true` whose hom spaces are `PUnit` except `Map(true, true) = [0, 1]`
(with multiplication and identity `1`, and `p ≫ s = 0` for the unique maps
`s : false ⟶ true` and `p : true ⟶ false`).

In `intervalRetractCat`:
1. `false` and `true` are NOT isomorphic in `ForgetEnrichment CG intervalRetractCat`
   (since `p ≫ s = 0 ≠ 1 = 𝟙 true`), yet ARE homotopy equivalent in
   `TopologicalCategory.HomotopyCategory intervalRetractCat` (via the path `t ↦ t` from `0` to `1`).
2. `false` is strictly terminal and strictly initial, hence exhibits both a
   `IsTopologicalHomotopyLimit` and a `IsTopologicalHomotopyColimit` of the empty diagram.
3. By `isTopologicalHomotopyLimit_of_homotopyEquiv` and
   `isTopologicalHomotopyColimit_of_homotopyEquiv`, the non-terminal, non-initial object
   `true` (with non-discrete endomorphism space `[0, 1]`) ALSO exhibits both a homotopy
   limit and a homotopy colimit of the empty diagram, and uniqueness
   (`isTopologicalHomotopyLimit_unique`, `isTopologicalHomotopyColimit_unique`)
   recovers their equivalence in `TopologicalCategory.HomotopyCategory intervalRetractCat`.
-/

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra Opposite SSet
open HigherToposTheory
open scoped Simplicial unitInterval

namespace HigherToposTheory.Examples.TopologicalHomotopyLimits

noncomputable section

private abbrev cgUnit : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of PUnit.{1}, isWeakHausdorff_of_t2 PUnit.{1}⟩

private abbrev cgInterval : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of unitInterval, isWeakHausdorff_of_t2 unitInterval⟩

private abbrev homObj (x y : Bool) : CompactlyGeneratedWeakHausdorff.{0} :=
  match x, y with
  | true, true => cgInterval
  | _, _ => cgUnit

private def homId (x : Bool) : (𝟙_ CompactlyGeneratedWeakHausdorff.{0} ⟶ homObj x x) :=
  match x with
  | false => cgHom (ContinuousMap.const PUnit.{1} PUnit.unit)
  | true => cgHom (ContinuousMap.const PUnit.{1} (1 : unitInterval))

private def homComp (x y z : Bool) : (homObj x y ⊗ homObj y z ⟶ homObj x z) :=
  match x, y, z with
  | true, true, true =>
      cgHom ⟨fun p ↦ (cgContinuousMap (fst cgInterval cgInterval) p) *
            (cgContinuousMap (snd cgInterval cgInterval) p),
        (cgContinuousMap (fst cgInterval cgInterval)).continuous.mul
          (cgContinuousMap (snd cgInterval cgInterval)).continuous⟩
  | true, false, true =>
      cgHom (ContinuousMap.const _ (0 : unitInterval))
  | false, false, false => cgHom (ContinuousMap.const _ PUnit.unit)
  | false, false, true => cgHom (ContinuousMap.const _ PUnit.unit)
  | false, true, false => cgHom (ContinuousMap.const _ PUnit.unit)
  | false, true, true => cgHom (ContinuousMap.const _ PUnit.unit)
  | true, false, false => cgHom (ContinuousMap.const _ PUnit.unit)
  | true, true, false => cgHom (ContinuousMap.const _ PUnit.unit)

private lemma cgFst_apply (X Y : CompactlyGeneratedWeakHausdorff.{0}) (p : (X ⊗ Y).obj.toTop) :
    cgContinuousMap (fst X Y) p = p.1 := rfl

private lemma cgSnd_apply (X Y : CompactlyGeneratedWeakHausdorff.{0}) (p : (X ⊗ Y).obj.toTop) :
    cgContinuousMap (snd X Y) p = p.2 := rfl

private lemma cgLeftUnitor_whiskerRight_apply (X Y : CompactlyGeneratedWeakHausdorff.{0})
    (f : 𝟙_ CompactlyGeneratedWeakHausdorff.{0} ⟶ X) (a : Y.obj.toTop) :
    ((λ_ Y).inv ≫ (f ▷ Y)).hom a = (f.hom PUnit.unit, a) := by
  apply Prod.ext
  · change cgContinuousMap ((λ_ Y).inv ≫ (f ▷ Y) ≫ fst X Y) a = _
    rw [whiskerRight_fst, ← Category.assoc]
    rfl
  · change cgContinuousMap ((λ_ Y).inv ≫ (f ▷ Y) ≫ snd X Y) a = _
    rw [whiskerRight_snd, leftUnitor_inv_snd]
    rfl

private lemma cgRightUnitor_whiskerLeft_apply (X Y : CompactlyGeneratedWeakHausdorff.{0})
    (f : 𝟙_ CompactlyGeneratedWeakHausdorff.{0} ⟶ Y) (a : X.obj.toTop) :
    ((ρ_ X).inv ≫ (X ◁ f)).hom a = (a, f.hom PUnit.unit) := by
  apply Prod.ext
  · change cgContinuousMap ((ρ_ X).inv ≫ (X ◁ f) ≫ fst X Y) a = _
    rw [whiskerLeft_fst, rightUnitor_inv_fst]
    rfl
  · change cgContinuousMap ((ρ_ X).inv ≫ (X ◁ f) ≫ snd X Y) a = _
    rw [whiskerLeft_snd, ← Category.assoc]
    rfl

private lemma cgAssoc_whiskerRight_apply (W X Y Z : CompactlyGeneratedWeakHausdorff.{0})
    (f : W ⊗ X ⟶ Y) (a : W.obj.toTop) (b : X.obj.toTop) (c : Z.obj.toTop) :
    ((α_ W X Z).inv ≫ (f ▷ Z)).hom (a, (b, c)) = (f.hom (a, b), c) := by
  apply Prod.ext
  · change cgContinuousMap ((α_ W X Z).inv ≫ (f ▷ Z) ≫ fst Y Z) (a, (b, c)) = _
    rw [whiskerRight_fst]
    have h : (α_ W X Z).inv ≫ fst (W ⊗ X) Z = lift (fst W (X ⊗ Z)) (snd W (X ⊗ Z) ≫ fst X Z) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, h]
    have hl : (lift (fst W (X ⊗ Z)) (snd W (X ⊗ Z) ≫ fst X Z)).hom (a, (b, c)) = (a, b) := by
      apply Prod.ext
      · change cgContinuousMap (lift (fst W (X ⊗ Z)) (snd W (X ⊗ Z) ≫ fst X Z) ≫ fst W X) (a, (b, c)) = a
        rw [lift_fst]; rfl
      · change cgContinuousMap (lift (fst W (X ⊗ Z)) (snd W (X ⊗ Z) ≫ fst X Z) ≫ snd W X) (a, (b, c)) = b
        rw [lift_snd]; rfl
    change f.hom ((lift (fst W (X ⊗ Z)) (snd W (X ⊗ Z) ≫ fst X Z)).hom (a, (b, c))) = f.hom (a, b)
    rw [hl]
  · change cgContinuousMap ((α_ W X Z).inv ≫ (f ▷ Z) ≫ snd Y Z) (a, (b, c)) = _
    rw [whiskerRight_snd, associator_inv_snd]
    rfl

private lemma cgWhiskerLeft_apply (W X Y Z : CompactlyGeneratedWeakHausdorff.{0})
    (g : X ⊗ Y ⟶ Z) (a : W.obj.toTop) (b : X.obj.toTop) (c : Y.obj.toTop) :
    (W ◁ g).hom (a, (b, c)) = (a, g.hom (b, c)) := by
  apply Prod.ext
  · change cgContinuousMap ((W ◁ g) ≫ fst W Z) (a, (b, c)) = _
    rw [whiskerLeft_fst]
    rfl
  · change cgContinuousMap ((W ◁ g) ≫ snd W Z) (a, (b, c)) = _
    rw [whiskerLeft_snd]
    rfl

@[instance_reducible]
private def intervalRetractEnriched :
    EnrichedCategory CompactlyGeneratedWeakHausdorff.{0} Bool where
  Hom := homObj
  id := homId
  comp := homComp
  id_comp x y := by
    cases x <;> cases y
    · apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro a; rfl
    · apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro a; rfl
    · apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro a; rfl
    · apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro a
      change cgContinuousMap (homComp true true true)
        (((λ_ cgInterval).inv ≫ (homId true ▷ cgInterval)).hom a) = a
      rw [cgLeftUnitor_whiskerRight_apply]
      change (1 : unitInterval) * a = a
      exact one_mul a
  comp_id x y := by
    cases x <;> cases y
    · apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro a; rfl
    · apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro a; rfl
    · apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro a; rfl
    · apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro a
      change cgContinuousMap (homComp true true true)
        (((ρ_ cgInterval).inv ≫ (cgInterval ◁ homId true)).hom a) = a
      rw [cgRightUnitor_whiskerLeft_apply]
      change a * (1 : unitInterval) = a
      exact mul_one a
  assoc w x y z := by
    cases w <;> cases x <;> cases y <;> cases z
    all_goals
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      rintro ⟨a, b, c⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change (0 : unitInterval) = 0; rfl
    · rfl
    · change cgContinuousMap (homComp true true true)
          (((α_ cgUnit cgUnit cgInterval).inv ≫
            (homComp true false true ▷ cgInterval)).hom (a, (b, c))) = (0 : unitInterval)
      rw [cgAssoc_whiskerRight_apply]
      change (0 : unitInterval) * (c : unitInterval) = 0
      exact zero_mul c
    · rfl
    · change (0 : unitInterval) = cgContinuousMap (homComp true true true)
          ((cgInterval ◁ homComp true false true).hom (a, (b, c)))
      rw [cgWhiskerLeft_apply]
      change (0 : unitInterval) = (a : unitInterval) * (0 : unitInterval)
      exact (mul_zero a).symm
    · rfl
    · change cgContinuousMap (homComp true true true)
          (((α_ cgInterval cgInterval cgInterval).inv ≫
            (homComp true true true ▷ cgInterval)).hom (a, (b, c))) =
        cgContinuousMap (homComp true true true)
          ((cgInterval ◁ homComp true true true).hom (a, (b, c)))
      rw [cgAssoc_whiskerRight_apply, cgWhiskerLeft_apply]
      change (a * b) * c = a * (b * c)
      exact mul_assoc a b c

/-- Two-object non-discrete topological category with `Map(true, true) = [0, 1]` and
`Map(x, y) = PUnit` otherwise, where `true ⟶ false ⟶ true` is `0 ≠ 1 = 𝟙 true`. -/
abbrev intervalRetractCat : TopologicalCategory.{0, 0} where
  Obj := Bool
  enrichment := intervalRetractEnriched

private local instance : EnrichedCategory CompactlyGeneratedWeakHausdorff.{0} Bool :=
  intervalRetractEnriched

private abbrev objFalse : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{0} intervalRetractCat :=
  ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{0} false

private abbrev objTrue : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{0} intervalRetractCat :=
  ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{0} true

private def mapTrueFalse : objTrue ⟶ objFalse :=
  forgetEnrichmentHomOfPoint (C := intervalRetractCat) (x := true) (y := false) PUnit.unit

private def mapFalseTrue : objFalse ⟶ objTrue :=
  forgetEnrichmentHomOfPoint (C := intervalRetractCat) (x := false) (y := true) PUnit.unit

private lemma comp_true_false_true_eq_zero (a : objTrue ⟶ objFalse) (b : objFalse ⟶ objTrue) :
    a ≫ b = forgetEnrichmentHomOfPoint (C := intervalRetractCat) (x := true) (y := true)
      (0 : unitInterval) := by
  rw [← ForgetEnrichment.homOf_homTo CompactlyGeneratedWeakHausdorff.{0} (a ≫ b)]
  congr 1

private lemma id_true_eq_one :
    (𝟙 objTrue : objTrue ⟶ objTrue) =
      forgetEnrichmentHomOfPoint (C := intervalRetractCat) (x := true) (y := true)
        (1 : unitInterval) := by
  rw [← ForgetEnrichment.homOf_homTo CompactlyGeneratedWeakHausdorff.{0} (𝟙 objTrue)]
  congr 1

private lemma comp_false_true_false_eq_id (a : objFalse ⟶ objTrue) (b : objTrue ⟶ objFalse) :
    a ≫ b = 𝟙 objFalse := by
  rw [← ForgetEnrichment.homOf_homTo CompactlyGeneratedWeakHausdorff.{0} (a ≫ b),
    ← ForgetEnrichment.homOf_homTo CompactlyGeneratedWeakHausdorff.{0} (𝟙 objFalse)]
  congr 1

/-- `false` and `true` are strictly NON-isomorphic in `ForgetEnrichment CG intervalRetractCat`:
any morphism `true ⟶ false ⟶ true` equals `0 : unitInterval`, whereas `𝟙 true` is `1`. -/
theorem intervalRetract_not_strictIso : IsEmpty (objFalse ≅ objTrue) := by
  refine ⟨fun e ↦ ?_⟩
  have heq : forgetEnrichmentHomOfPoint (C := intervalRetractCat) (x := true) (y := true)
        (0 : unitInterval) =
      forgetEnrichmentHomOfPoint (C := intervalRetractCat) (x := true) (y := true)
        (1 : unitInterval) := by
    rw [← comp_true_false_true_eq_zero e.inv e.hom, e.inv_hom_id, id_true_eq_one]
  have hhom := congrArg
    (fun k ↦ (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{0} k).hom PUnit.unit) heq
  rw [forgetEnrichmentHomOfPoint, forgetEnrichmentHomOfPoint, ForgetEnrichment.homTo_homOf,
    ForgetEnrichment.homTo_homOf] at hhom
  exact zero_ne_one (congrArg Subtype.val hhom)

/-- `mapTrueFalse : true ⟶ false` IS an equivalence in
`TopologicalCategory.HomotopyCategory intervalRetractCat`, witnessed by the path `t ↦ t`
in `[0, 1]` connecting `0 = p ≫ s` to `1 = 𝟙 true`. -/
theorem mapTrueFalse_isIso_ho :
    IsIso ((TopologicalCategory.toHomotopyCategory intervalRetractCat).map mapTrueFalse) := by
  let Q := TopologicalCategory.toHomotopyCategory intervalRetractCat
  refine ⟨⟨Q.map mapFalseTrue, ?_, ?_⟩⟩
  · rw [← Q.map_comp, comp_true_false_true_eq_zero, ← Q.map_id, id_true_eq_one,
      toHomotopyCategory_map_forgetEnrichmentHomOfPoint,
      toHomotopyCategory_map_forgetEnrichmentHomOfPoint]
    exact (TopologicalCategory.classOf_eq_iff (C := intervalRetractCat) (x := true) (y := true)
      (0 : unitInterval) (1 : unitInterval)).2 ⟨⟨ContinuousMap.id unitInterval, rfl, rfl⟩⟩
  · rw [← Q.map_comp, comp_false_true_false_eq_id, Q.map_id]

/-- `mapFalseTrue : false ⟶ true` is likewise an equivalence in
`TopologicalCategory.HomotopyCategory intervalRetractCat`. -/
theorem mapFalseTrue_isIso_ho :
    IsIso ((TopologicalCategory.toHomotopyCategory intervalRetractCat).map mapFalseTrue) := by
  let Q := TopologicalCategory.toHomotopyCategory intervalRetractCat
  refine ⟨⟨Q.map mapTrueFalse, ?_, ?_⟩⟩
  · rw [← Q.map_comp, comp_false_true_false_eq_id, Q.map_id]
  · rw [← Q.map_comp, comp_true_false_true_eq_zero, ← Q.map_id, id_true_eq_one,
      toHomotopyCategory_map_forgetEnrichmentHomOfPoint,
      toHomotopyCategory_map_forgetEnrichmentHomOfPoint]
    exact (TopologicalCategory.classOf_eq_iff (C := intervalRetractCat) (x := true) (y := true)
      (0 : unitInterval) (1 : unitInterval)).2 ⟨⟨ContinuousMap.id unitInterval, rfl, rfl⟩⟩

private def emptyDiagram :
    Discrete PEmpty.{1} ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{0} intervalRetractCat :=
  Functor.empty _

private def emptyConeFalse : Cone emptyDiagram where
  pt := objFalse
  π := { app := fun k ↦ k.as.elim }

private def emptyCoconeFalse : Cocone emptyDiagram where
  pt := objFalse
  ι := { app := fun k ↦ k.as.elim }

private lemma isHomotopyLimit_empty_of_cgUnit {K : Type 0} [SmallCategory K]
    (hK : IsEmpty K) (G : K ⥤ SSet.{0}) (c : Cone G)
    (hpt : c.pt = cgSingular.obj cgUnit) :
    @IsHomotopyLimit K _ SSet.{0} _ kanQuillenModelCategory.{0} _ G c := by
  let : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
  let R : InjectiveFibrantReplacement G :=
    { diagram := G
      hom := 𝟙 G
      weakEquivalence := fun k ↦ (hK.false k).elim
      fibrant := fun A B i _ ↦
        ⟨fun {f g} sq ↦ ⟨⟨{
          l := { app := fun k ↦ (hK.false k).elim
                 naturality := fun k _ _ ↦ (hK.false k).elim }
          fac_left := by ext k; exact (hK.false k).elim
          fac_right := by ext k; exact (hK.false k).elim }⟩⟩⟩ }
  refine ⟨R, ?_⟩
  have hLimTerm : IsTerminal (limit R.diagram) :=
    IsTerminal.ofUniqueHom
      (fun X ↦ limit.lift R.diagram
        { pt := X
          π := { app := fun k ↦ (hK.false k).elim
                 naturality := fun k _ _ ↦ (hK.false k).elim } })
      (fun X m ↦ by apply limit.hom_ext; intro k; exact (hK.false k).elim)
  have hPtTerm : IsTerminal c.pt := by
    rw [hpt]
    have hSing : IsTerminal (TopCat.toSSet.obj (cgForgetToTop.obj cgUnit)) := by
      refine IsTerminal.ofUniqueHom
        (fun X ↦
          { app := fun n ↦ TypeCat.ofHom fun _ ↦
              (TopCat.toSSetObjEquiv (cgForgetToTop.obj cgUnit) n).symm
                (ContinuousMap.const _ PUnit.unit)
            naturality := fun n m f ↦ by
              ext x
              apply (TopCat.toSSetObjEquiv (cgForgetToTop.obj cgUnit) m).injective
              ext w
              rfl })
        (fun X m ↦ by
          ext n x
          apply (TopCat.toSSetObjEquiv (cgForgetToTop.obj cgUnit) n).injective
          ext w
          rfl)
    exact hSing.ofIso (cgSingularIso.app cgUnit).symm
  have hIso : IsIso (R.comparison c) := by
    refine ⟨hPtTerm.from (limit R.diagram), hPtTerm.hom_ext _ _, hLimTerm.hom_ext _ _⟩
  exact inferInstance

/-- In `intervalRetractCat`, both `false` (strictly terminal) and `true` (non-terminal, with
endomorphism space `[0, 1]`) are homotopy limits AND homotopy colimits of the empty diagram;
they are non-isomorphic in `ForgetEnrichment CG intervalRetractCat`, yet equivalent in
`TopologicalCategory.HomotopyCategory intervalRetractCat`. -/
theorem intervalRetract_homotopyLimit_and_colimit :
    IsEmpty (objFalse ≅ objTrue) ∧
    IsTopologicalHomotopyLimit emptyConeFalse ∧
    IsTopologicalHomotopyLimit (emptyConeFalse.extend mapTrueFalse) ∧
    IsTopologicalHomotopyColimit emptyCoconeFalse ∧
    IsTopologicalHomotopyColimit (emptyCoconeFalse.extend mapFalseTrue) ∧
    Nonempty (TopologicalCategory.toHo (C := intervalRetractCat) false ≅
      TopologicalCategory.toHo (C := intervalRetractCat) true) := by
  have hLimFalse : IsTopologicalHomotopyLimit emptyConeFalse := by
    intro Y
    have hpt : (representedLimitCone emptyConeFalse Y).pt = cgSingular.obj cgUnit := by
      cases Y <;> rfl
    exact isHomotopyLimit_empty_of_cgUnit ⟨fun k ↦ k.as.elim⟩ _ _ hpt
  have hLimTrue : IsTopologicalHomotopyLimit (emptyConeFalse.extend mapTrueFalse) :=
    isTopologicalHomotopyLimit_of_homotopyEquiv hLimFalse mapTrueFalse mapTrueFalse_isIso_ho
  have hColimFalse : IsTopologicalHomotopyColimit emptyCoconeFalse := by
    intro Y
    have hpt : (representedColimitCone emptyCoconeFalse Y).pt = cgSingular.obj cgUnit := by
      cases Y <;> rfl
    exact isHomotopyLimit_empty_of_cgUnit ⟨fun k ↦ k.unop.as.elim⟩ _ _ hpt
  have hColimTrue : IsTopologicalHomotopyColimit (emptyCoconeFalse.extend mapFalseTrue) :=
    isTopologicalHomotopyColimit_of_homotopyEquiv hColimFalse mapFalseTrue mapFalseTrue_isIso_ho
  have hUniq : Nonempty (TopologicalCategory.toHo (C := intervalRetractCat) false ≅
      TopologicalCategory.toHo (C := intervalRetractCat) true) :=
    isTopologicalHomotopyLimit_unique hLimFalse hLimTrue
  exact ⟨intervalRetract_not_strictIso, hLimFalse, hLimTrue, hColimFalse, hColimTrue, hUniq⟩

end

end HigherToposTheory.Examples.TopologicalHomotopyLimits
