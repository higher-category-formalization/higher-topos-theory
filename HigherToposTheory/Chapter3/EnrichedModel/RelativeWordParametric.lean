module

public import HigherToposTheory.Chapter3.EnrichedModel.RelativeWordColimit

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HigherToposTheory.EnrichedModel.RelativeWordStages

universe v u v' u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {L : Letters (C := C)} {J : C ⥤ D} {M : D}

noncomputable section

/-- Interpreting one additional full letter in a parameterized evaluation. -/
structure EvaluationOps (L : Letters (C := C)) (J : C ⥤ D) (M : D) where
  fold {P : C} : (J.obj P ⟶ M) → (J.obj (L.full.obj P) ⟶ M)
  natural {P Q : C} (f : P ⟶ Q) (g : J.obj Q ⟶ M) :
    J.map (L.full.map f) ≫ fold g = fold (J.map f ≫ g)
  restrict {P : C} (g : J.obj P ⟶ M) :
    J.map (L.inclusion.app P) ≫ fold g = J.map (L.interpret.app P) ≫ g

attribute [reassoc] EvaluationOps.natural EvaluationOps.restrict

variable (m : EvaluationOps L J M)
  [HasPushouts C] [PreservesColimitsOfShape WalkingSpan L.full]
  [PreservesColimitsOfShape WalkingSpan L.restricted] [PreservesColimitsOfShape WalkingSpan J]

structure ParametricEvaluation (s : Stage L) where
  map : J.obj s.P ⟶ M
  append : J.map s.append ≫ map = m.fold (J.map s.old ≫ map)

namespace ParametricEvaluation

variable {m} {s : Stage L} (e : ParametricEvaluation m s)

omit [PreservesColimitsOfShape WalkingSpan L.full]
  [PreservesColimitsOfShape WalkingSpan L.restricted] in
theorem nextCondition :
    J.map s.nextBoundary ≫ m.fold (J.map s.word ≫ e.map) = J.map s.nextReduce ≫ e.map := by
  apply (J.map_isPushout (IsPushout.of_hasPushout
    (L.inclusion.app s.B) (L.restricted.map s.boundary))).hom_ext
  · change J.map s.prefixFace ≫ _ = J.map s.prefixFace ≫ _
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, s.prefixFace_nextBoundary,
      s.prefixFace_nextReduce, Functor.map_comp_assoc, m.natural, e.append, m.natural,
      ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, s.square.w]
  · change J.map s.lastFace ≫ _ = J.map s.lastFace ≫ _
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, s.lastFace_nextBoundary,
      s.lastFace_nextReduce, m.restrict, Functor.map_comp_assoc]

def nextMap : J.obj s.next.P ⟶ M :=
  (J.map_isPushout s.nextSquare).desc (m.fold (J.map s.word ≫ e.map)) e.map e.nextCondition

@[reassoc (attr := simp)] theorem word_nextMap :
    J.map s.next.word ≫ e.nextMap = m.fold (J.map s.word ≫ e.map) :=
  (J.map_isPushout s.nextSquare).inl_desc _ _ _

@[reassoc (attr := simp)] theorem old_nextMap : J.map s.next.old ≫ e.nextMap = e.map :=
  (J.map_isPushout s.nextSquare).inr_desc _ _ _

def next : ParametricEvaluation m s.next where
  map := e.nextMap
  append := by
    apply (J.map_isPushout (L.full.map_isPushout s.square)).hom_ext
    · change J.map (L.full.map s.word) ≫ J.map s.nextAppend ≫ e.nextMap =
        J.map (L.full.map s.word) ≫ m.fold (J.map s.next.old ≫ e.nextMap)
      erw [← Functor.map_comp_assoc, s.word_nextAppend, e.word_nextMap, e.old_nextMap, m.natural]
    · change J.map (L.full.map s.old) ≫ J.map s.nextAppend ≫ e.nextMap =
        J.map (L.full.map s.old) ≫ m.fold (J.map s.next.old ≫ e.nextMap)
      erw [← Functor.map_comp_assoc, s.old_nextAppend, Functor.map_comp_assoc,
        ← show s.next.old = s.nextOld from rfl, e.old_nextMap, e.append, m.natural]

end ParametricEvaluation

variable [HasInitial C]
  [PreservesColimit (Functor.empty.{0} C) L.full]
  [PreservesColimit (Functor.empty.{0} C) L.restricted]
  [PreservesColimit (Functor.empty.{0} C) J]
  [HasColimitsOfShape ℕ C] [PreservesColimitsOfShape ℕ J]
  [PreservesColimitsOfShape ℕ L.full]
  {A : C} (f : J.obj A ⟶ M)

def paramEvaluate : ∀ n, ParametricEvaluation m (stage (L := L) A n)
  | 0 =>
    { map := f
      append := ((initialIsInitial.isInitialObj L.full _).isInitialObj J _).hom_ext _ _ }
  | n + 1 => (paramEvaluate n).next

def paramCocone : Cocone (diagram (L := L) A ⋙ J) :=
  Cocone.mk M (NatTrans.ofSequence (fun n => (paramEvaluate m f n).map) (by
    intro n
    simp only [Functor.const_obj_map, Functor.comp_map]
    erw [Functor.ofSequence_map_homOfLE_succ, Category.comp_id]
    exact (paramEvaluate m f n).old_nextMap))

def paramLift : J.obj (result (L := L) A) ⟶ M :=
  (isColimitOfPreserves J (colimit.isColimit (diagram (L := L) A))).desc (paramCocone m f)

omit [PreservesColimitsOfShape ℕ L.full] in
@[reassoc (attr := simp)] theorem leg_paramLift (n : ℕ) :
    J.map (leg (L := L) A n) ≫ paramLift m f = (paramEvaluate m f n).map :=
  (isColimitOfPreserves J (colimit.isColimit (diagram (L := L) A))).fac _ n

theorem resultAct_paramLift :
    J.map (resultAct (L := L) A) ≫ paramLift m f = m.fold (paramLift m f) := by
  apply (isColimitOfPreserves J (isColimitOfPreserves L.full
    (colimit.isColimit (diagram (L := L) A)))).hom_ext
  intro n
  change J.map (L.full.map (leg (L := L) A n)) ≫
    J.map (resultAct (L := L) A) ≫ paramLift m f =
      J.map (L.full.map (leg (L := L) A n)) ≫ m.fold (paramLift m f)
  erw [← Functor.map_comp_assoc, leg_resultAct, Functor.map_comp_assoc, leg_paramLift,
    (paramEvaluate m f (n + 1)).append, m.natural, leg_paramLift]
  congr 1
  exact (paramEvaluate m f n).old_nextMap

theorem paramLift_unique (g : J.obj (result (L := L) A) ⟶ M)
    (old : J.map (leg (L := L) A 0) ≫ g = f)
    (act : J.map (resultAct (L := L) A) ≫ g = m.fold g) : g = paramLift m f := by
  apply (isColimitOfPreserves J (colimit.isColimit (diagram (L := L) A))).hom_ext
  intro n
  change J.map (leg (L := L) A n) ≫ g = J.map (leg (L := L) A n) ≫ paramLift m f
  rw [leg_paramLift]
  induction n with
  | zero => exact old
  | succ n ih =>
    apply (J.map_isPushout (stage (L := L) A (n + 1)).square).hom_ext
    · change J.map (stage (L := L) A (n + 1)).word ≫ J.map (leg (L := L) A (n + 1)) ≫ g =
        J.map (stage (L := L) A (n + 1)).word ≫ (paramEvaluate m f n).nextMap
      erw [(paramEvaluate m f n).word_nextMap]
      have eq : (stage (L := L) A (n + 1)).word ≫ leg (L := L) A (n + 1) =
          L.full.map ((stage (L := L) A n).word ≫ leg (L := L) A n) ≫ resultAct (L := L) A := by
        erw [Functor.map_comp, Category.assoc, leg_resultAct]
        exact ((stage (L := L) A n).word_nextAppend_assoc _).symm
      erw [← Functor.map_comp_assoc, eq, Functor.map_comp_assoc, act, m.natural,
        Functor.map_comp_assoc, ih]
    · change J.map (stage (L := L) A (n + 1)).old ≫ J.map (leg (L := L) A (n + 1)) ≫ g =
        J.map (stage (L := L) A (n + 1)).old ≫ (paramEvaluate m f n).nextMap
      erw [← Functor.map_comp_assoc, step_leg, (paramEvaluate m f n).old_nextMap, ih]

end

end HigherToposTheory.EnrichedModel.RelativeWordStages
