module

import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import all HigherToposTheory.Chapter4.WeakExponentialLimit.Evaluation
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
The mate is applied to a realized evaluation along the nonidentity twisted
arrow from `(3,0)` to `(2,2)`. The factor labels and the evaluation target
are those of the original product diagram.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite OrderDual SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev A := Raised.{0,2} (Fin 4)
private abbrev C := nerve A
private abbrev K := nerve Aᵒᵖ
private abbrev B := nerve (Index A)

private def reverseFunctor : Aᵒᵖ ⥤ A where
  obj a := ULift.up a.unop.down.rev
  map f := homOfLE (Fin.rev_le_rev.2 (show (_ : A) ≤ _ from leOfHom f.unop))

private def minimum : A × A ⥤ A where
  obj a := min a.1 a.2
  map f := homOfLE (min_le_min (leOfHom f.1) (leOfHom f.2))

private def mul : C ⊗ C ⟶ C :=
  nerveProdComparison A A ≫ nerveMap minimum

private def fixedMinimum (a : A) : A ⥤ A :=
  (show Monotone (fun b : A ↦ min b a) from fun _ _ h ↦ min_le_min h le_rfl).functor

private def implication (a b : A) : A := if a ≤ b then ⊤ else b

private theorem minimum_gc (a : A) :
    GaloisConnection (fun b : A ↦ min b a) (implication a) := by
  intro b c
  rw [min_le_iff]
  by_cases h : a ≤ c
  · simp [implication, h]
  · simp [implication, h]

private def fixedRightAdjoint (a : A) : A ⥤ A := (minimum_gc a).monotone_u.functor

private def minimumAdjunction (a : A) : fixedMinimum a ⊣ fixedRightAdjoint a :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun b c ↦
        ⟨fun f ↦ homOfLE ((minimum_gc a b c).1 (leOfHom f)),
          fun f ↦ homOfLE ((minimum_gc a b c).2 (leOfHom f)),
          fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }

set_option backward.isDefEq.respectTransparency false in
private theorem fixedMinimum_nerve (y : C _⦋0⦌) :
    lift (𝟙 C) (SSet.const y) ≫ mul = nerveMap (fixedMinimum (nerveEquiv y)) := by
  apply hom_ext_thinNerve
  intro z
  have hy : (SSet.const (X := C) y).app (op ⦋0⦌) z = y := by
    rw [SSet.const_app]
    change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = _
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by
      apply SimplexCategory.Hom.ext
      ext i
      fin_cases i
      rfl]
    simp
  apply nerveEquiv.injective
  simp only [mul, NatTrans.comp_app, ConcreteCategory.comp_apply, lift_app_value, hy,
    NatTrans.id_app, ConcreteCategory.id_apply, nerveProdComparison_app]
  rfl

private def chosen : ProductAdjointFamily mul :=
  (exists_productAdjointFamily mul (fun y ↦ by
    rw [fixedMinimum_nerve]
    exact ⟨nerveMap (fixedRightAdjoint (nerveEquiv y)),
      isQuasicategoryLeftAdjoint_nerve_poset (minimumAdjunction (nerveEquiv y))⟩)).some

private def product : Index A ⥤ A :=
  ((first ⋙ reverseFunctor).prod' second) ⋙ minimum

private def x : C _⦋0⦌ := nerveEquiv.symm (ULift.up 1)

private def evaluation : Cocone product where
  pt := ULift.up 1
  ι :=
    { app := fun a ↦ homOfLE (by
        change min a.val.1.down.rev a.val.2.down ≤ (1 : Fin 4)
        have h : a.val.2.down ≤ a.val.1.down := a.property
        have hh : a.val.1.down.val < 4 := a.val.1.down.isLt
        by_cases le : a.val.1.down.val ≤ 1
        · exact (min_le_right _ _).trans (h.trans le)
        · apply (min_le_left _ _).trans
          change a.val.1.down.rev.val ≤ 1
          rw [Fin.val_rev]
          omega)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private def productDiagram : B ⟶ C :=
  lift (nerveMap (first (A := A)) ≫ nerveMap reverseFunctor) (nerveMap (second (A := A))) ≫ mul

set_option backward.isDefEq.respectTransparency false in
private theorem productDiagram_eq : productDiagram = nerveMap product := by
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  intro b
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro i
  change ((nerveMap minimum).app (op n) ((nerveProdComparison A A).app (op n)
    ((lift (nerveMap (first (A := A)) ≫ nerveMap reverseFunctor)
      (nerveMap (second (A := A)))).app (op n) b))).obj i = _
  rw [lift_app_value, nerveProdComparison_app]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rfl

private def originalSlice : B ⟶ PointSlice x :=
  evaluationSlice x (nerveCoconeDiagram evaluation) (by
    rw [nerveCoconeDiagram_inr]
    exact SSet.yonedaEquiv_symm_zero x)

private theorem originalSlice_source : originalSlice ≫ sliceSource x = productDiagram := by
  rw [productDiagram_eq]
  exact (evaluationSlice_source _ _ _).trans (nerveCoconeDiagram_inl _)

private def interval (a b : Fin 4) (h : b ≤ a) : Index A :=
  ⟨(toDual (ULift.up a), ULift.up b), h⟩

private def movingInterval : B _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := interval 3 0 (by decide))
    (X₁ := interval 2 2 (by decide)) (homOfLE ⟨by decide, by decide⟩)

private def moving : (twistedArrow K) _⦋1⦌ :=
  (twistedIndexIso A).inv.app (op ⦋1⦌) movingInterval

private theorem moving_chart :
    (twistedIndexIso A).hom.app (op ⦋1⦌) moving = movingInterval := by
  change ((twistedIndexIso A).inv ≫ (twistedIndexIso A).hom).app (op ⦋1⦌) movingInterval = _
  rw [Iso.inv_hom_id]
  rfl

/-- The moving simplex has distinct endpoints in the actual twisted-arrow set. -/
example : (twistedArrow K).δ (n := 0) 1 moving ≠ (twistedArrow K).δ (n := 0) 0 moving := by
  intro h
  have hn (i : Fin 2) := ConcreteCategory.congr_hom
    ((twistedIndexIso A).hom.naturality (SimplexCategory.δ i).op) moving
  have hi (i : Fin 2) :
      (twistedIndexIso A).hom.app (op ⦋0⦌) ((twistedArrow K).δ i moving) =
        B.δ i movingInterval := by
    have hni := hn i
    change (twistedIndexIso A).hom.app (op ⦋0⦌) ((twistedArrow K).δ i moving) =
      B.δ i ((twistedIndexIso A).hom.app (op ⦋1⦌) moving) at hni
    exact hni.trans (congrArg (B.δ i ·) moving_chart)
  have hEnds := (hi 1).symm.trans ((congrArg ((twistedIndexIso A).hom.app (op ⦋0⦌) ·) h).trans (hi 0))
  have hLabels : (3 : Fin 4) = 2 :=
    congrArg (fun v : B _⦋0⦌ ↦ (ofDual (v.obj 0).val.1).down) hEnds
  exact (by decide : (3 : Fin 4) ≠ 2) hLabels

private def originalLift : twistedArrow K ⟶ twistedArrow C :=
  (twistedIndexIso A).hom ≫ originalSlice ≫ pointOvercategoryToTwistedArrow x

private theorem originalLift_source :
    originalLift ≫ twistedArrowSource C = (twistedIndexIso A).hom ≫ productDiagram := by
  unfold originalLift
  rw [Category.assoc, Category.assoc, pointOvercategoryToTwistedArrow_source, originalSlice_source]

private theorem originalLift_target :
    originalLift ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x) := by
  simp only [originalLift, Category.assoc, pointOvercategoryToTwistedArrow_target, SSet.comp_const]

private abbrev target (P : ProductAdjointFamily mul) :=
  twistedArrowTarget K ≫ opFunctor.map ((nerveOpIso A).hom ≫ opFunctor.map (𝟙 C) ≫ P.exponential x)

private def mate (P : ProductAdjointFamily mul) :
    EndMate ((twistedIndexIso A).hom ≫ productDiagram) (twistedArrowSource K ≫ nerveMap reverseFunctor)
      (SSet.const (opObjEquiv.symm x)) (target P) := by
  simpa only [Category.comp_id, productDiagram] using P.posetOriginalEndMate x (𝟙 C) (nerveMap reverseFunctor)

set_option backward.isDefEq.respectTransparency false in
/-- One map of the literal pullbacks acts on the evaluation simplex for the
nonidentity arrow and projects to the same moving arrow of the right-fibration index. -/
example :
    let P := chosen
    let u := (mate P).applyLift originalLift originalLift_source originalLift_target
    let m := prod.lift (twistedArrowSource K ≫ nerveMap reverseFunctor) (target P)
    ∃ v : (pullback (twistedArrowProjection C) m) _⦋1⦌,
      (pullback.snd (twistedArrowProjection C) m).app (op ⦋1⦌) v = moving ∧
        (pullback.fst (twistedArrowProjection C) m).app (op ⦋1⦌) v = u.app (op ⦋1⦌) moving := by
  let P := chosen
  let p := twistedArrowProjection C
  let q := prod.lift ((twistedIndexIso A).hom ≫ productDiagram) (SSet.const (opObjEquiv.symm x))
  let s : twistedArrow K ⟶ pullback p q := pullback.lift originalLift (𝟙 (twistedArrow K)) (by
    rw [Category.id_comp]
    apply prod.hom_ext
    · rw [Category.assoc]
      change originalLift ≫ twistedArrowProjection C ≫ prod.fst = _
      rw [twistedArrowProjection_fst, originalLift_source]
      exact (prod.lift_fst _ _).symm
    · rw [Category.assoc]
      change originalLift ≫ twistedArrowProjection C ≫ prod.snd = _
      rw [twistedArrowProjection_snd, originalLift_target]
      exact (prod.lift_snd _ _).symm)
  refine ⟨(s ≫ (mate P).map).app (op ⦋1⦌) moving, ?_, ?_⟩
  · have h : (s ≫ (mate P).map) ≫ pullback.snd _ _ = 𝟙 _ := by
      rw [Category.assoc, (mate P).over]
      exact pullback.lift_snd _ _ _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) moving
  · unfold EndMate.applyLift
    rfl

/-- The output on a diagonal is the edge of the same mated evaluation. -/
example (a : K _⦋0⦌) :
    MappingEnd.edgeAt (evaluationEnd x originalSlice originalSlice_source ≫ (mate chosen).onEnds)
      (SSet.Edge.id a).edge =
      ((mate chosen).applyLift originalLift originalLift_source originalLift_target).app
        (op ⦋0⦌) (SSet.Edge.id a).edge :=
  (mate chosen).onEnds_edgeAt originalLift originalLift_source originalLift_target _

private def coherentChosen :=
  chosen.posetCoherentMate x (twistedArrowSource K ≫ nerveMap reverseFunctor)
    ((twistedIndexIso A).hom ≫ nerveMap (second (A := A)))

private theorem originalLift_coherentSource :
    originalLift ≫ twistedArrowSource C =
      lift (twistedArrowSource K ≫ nerveMap reverseFunctor)
        ((twistedIndexIso A).hom ≫ nerveMap (second (A := A))) ≫ mul := by
  rw [originalLift_source, productDiagram, ← Category.assoc, comp_lift,
    twistedIndex_source_assoc]

/-- At the diagonal the edge read from the end is the transpose of the
specified evaluation under the chosen unit. -/
example (a : K _⦋0⦌) :
    let b : (twistedArrow K) _⦋0⦌ := (SSet.Edge.id a).edge
    chosen.Transposes x
      (((twistedIndexIso A).hom ≫ nerveMap (second (A := A))).app (op ⦋0⦌) b)
      ((twistedArrowSource K ≫ nerveMap reverseFunctor).app (op ⦋0⦌) b)
      (originalLift.app (op ⦋0⦌) b)
      (MappingEnd.edgeAt (mappingEndPoint originalLift originalLift_coherentSource originalLift_target ≫
        coherentChosen.mate.onEnds) b) :=
  coherentChosen.onEnds_transposes _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The symmetric adjunction for the very same exponential used by the
moving mate is induced by commutativity of minimum. -/
example : IsQuasicategoryLeftAdjoint (oppositeExponential (chosen.exponential x))
    (chosen.exponential x) := by
  apply chosen.posetExponentialAdjunction
  intro y z
  apply nerveEquiv.injective
  change nerveEquiv ((nerveMap minimum).app (op ⦋0⦌) ((nerveProdComparison A A).app (op ⦋0⦌) (y, z))) =
    nerveEquiv ((nerveMap minimum).app (op ⦋0⦌) ((nerveProdComparison A A).app (op ⦋0⦌) (z, y)))
  rw [nerveProdComparison_app, nerveProdComparison_app]
  change min (nerveEquiv y) (nerveEquiv z) = min (nerveEquiv z) (nerveEquiv y)
  exact min_comm _ _
