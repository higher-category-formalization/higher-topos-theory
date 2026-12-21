module

public import HigherToposTheory.Chapter3.EnrichedModel.RelativeWordStages
public import Mathlib.CategoryTheory.Functor.OfSequence

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HigherToposTheory.EnrichedModel.RelativeWordStages

universe v u

variable {C : Type u} [Category.{v} C] {L : Letters (C := C)}

noncomputable section

/-- An action of the adjoined letter that evaluates restricted letters as prescribed. -/
structure Action (L : Letters (C := C)) (M : C) where
  act : L.full.obj M ⟶ M
  restrict : L.inclusion.app M ≫ act = L.interpret.app M

attribute [reassoc] Action.restrict Stage.restrict_append

section

variable [HasPushouts C] [PreservesColimitsOfShape WalkingSpan L.full]
  [PreservesColimitsOfShape WalkingSpan L.restricted] {M : C} (m : Action L M)

/-- A stage evaluation compatible with appending one letter from the preceding stage. -/
structure Evaluation (s : Stage L) where
  map : s.P ⟶ M
  append : s.append ≫ map = L.full.map (s.old ≫ map) ≫ m.act

namespace Evaluation

variable {m} {s : Stage L} (e : Evaluation m s)

omit [PreservesColimitsOfShape WalkingSpan L.full]
  [PreservesColimitsOfShape WalkingSpan L.restricted] in
theorem nextCondition :
    s.nextBoundary ≫ L.full.map (s.word ≫ e.map) ≫ m.act = s.nextReduce ≫ e.map := by
  apply pushout.hom_ext
  · rw [s.prefixFace_nextBoundary_assoc, s.prefixFace_nextReduce_assoc,
      e.append, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Category.assoc s.boundary, s.square.w, Category.assoc]
  · rw [s.lastFace_nextBoundary_assoc, s.lastFace_nextReduce_assoc,
      ← L.inclusion.naturality_assoc, m.restrict]
    exact L.interpret.naturality _

/-- Evaluate a full new word in the target action, and retain the old evaluation. -/
def nextMap : s.next.P ⟶ M :=
  s.nextSquare.desc (L.full.map (s.word ≫ e.map) ≫ m.act) e.map e.nextCondition

@[reassoc (attr := simp)] theorem word_nextMap :
    s.next.word ≫ e.nextMap = L.full.map (s.word ≫ e.map) ≫ m.act :=
  s.nextSquare.inl_desc _ _ _

@[reassoc (attr := simp)] theorem old_nextMap : s.next.old ≫ e.nextMap = e.map :=
  s.nextSquare.inr_desc _ _ _

def next : Evaluation m s.next where
  map := e.nextMap
  append := by
    apply (L.full.map_isPushout s.square).hom_ext
    · change L.full.map s.word ≫ s.nextAppend ≫ e.nextMap =
        L.full.map s.word ≫ L.full.map (s.next.old ≫ e.nextMap) ≫ m.act
      erw [s.word_nextAppend_assoc, e.word_nextMap, e.old_nextMap, ← Functor.map_comp_assoc]
    · change L.full.map s.old ≫ s.nextAppend ≫ e.nextMap =
        L.full.map s.old ≫ L.full.map (s.next.old ≫ e.nextMap) ≫ m.act
      erw [s.old_nextAppend_assoc, ← show s.next.old = s.nextOld from rfl, e.old_nextMap,
        e.append, ← Functor.map_comp_assoc]

end Evaluation

end

variable [HasInitial C] [HasPushouts C]
  [PreservesColimitsOfShape WalkingSpan L.full] [PreservesColimitsOfShape WalkingSpan L.restricted]
  [PreservesColimit (Functor.empty.{0} C) L.full]
  [PreservesColimit (Functor.empty.{0} C) L.restricted]
  (A : C)

abbrev stage (n : ℕ) : Stage L := stages L A n

abbrev diagram : ℕ ⥤ C :=
  Functor.ofSequence (fun n => (stage (L := L) A (n + 1)).old)

variable [HasColimitsOfShape ℕ C]
  [PreservesColimitsOfShape ℕ L.full] [PreservesColimitsOfShape ℕ L.restricted]

abbrev result := colimit (diagram (L := L) A)

abbrev leg (n : ℕ) : (stage (L := L) A n).P ⟶ result (L := L) A := colimit.ι (diagram (L := L) A) n

omit [PreservesColimitsOfShape ℕ L.full] [PreservesColimitsOfShape ℕ L.restricted] in
@[reassoc (attr := simp)] theorem step_leg (n : ℕ) :
    (stage (L := L) A (n + 1)).old ≫ leg (L := L) A (n + 1) = leg (L := L) A n := by
  have hw := colimit.w (diagram (L := L) A) (homOfLE (Nat.le_add_right n 1))
  erw [Functor.ofSequence_map_homOfLE_succ] at hw
  exact hw

/-- The action on the sequential colimit uses the append maps on its actual legs. -/
def resultAct : L.full.obj (result (L := L) A) ⟶ result (L := L) A :=
  (isColimitOfPreserves L.full (colimit.isColimit (diagram (L := L) A))).desc
    (Cocone.mk (result (L := L) A) (NatTrans.ofSequence
      (fun n => (stage (L := L) A (n + 1)).append ≫ leg (L := L) A (n + 1)) (by
        intro n
        simp only [Functor.comp_map, Functor.const_obj_map]
        erw [Functor.ofSequence_map_homOfLE_succ, Category.comp_id]
        change L.full.map (stage (L := L) A (n + 1)).old ≫
          (stage (L := L) A (n + 2)).append ≫ leg (L := L) A (n + 2) =
          (stage (L := L) A (n + 1)).append ≫ leg (L := L) A (n + 1)
        erw [show (stage (L := L) A (n + 2)).append = (stage (L := L) A (n + 1)).nextAppend from rfl,
          (stage (L := L) A (n + 1)).old_nextAppend_assoc]
        exact congrArg ((stage (L := L) A (n + 1)).append ≫ ·) (step_leg (L := L) A (n + 1)))))

omit [PreservesColimitsOfShape ℕ L.restricted] in
@[reassoc (attr := simp)] theorem leg_resultAct (n : ℕ) :
    L.full.map (leg (L := L) A n) ≫ resultAct (L := L) A = (stage (L := L) A (n + 1)).append ≫ leg (L := L) A (n + 1) :=
  (isColimitOfPreserves L.full (colimit.isColimit (diagram (L := L) A))).fac _ n

def resultAction : Action L (result (L := L) A) where
  act := resultAct (L := L) A
  restrict := by
    apply (isColimitOfPreserves L.restricted (colimit.isColimit (diagram (L := L) A))).hom_ext
    intro n
    change L.restricted.map (leg (L := L) A n) ≫ L.inclusion.app (result (L := L) A) ≫ resultAct (L := L) A =
      L.restricted.map (leg (L := L) A n) ≫ L.interpret.app (result (L := L) A)
    erw [L.inclusion.naturality_assoc, leg_resultAct, (stage (L := L) A (n + 1)).restrict_append_assoc,
      step_leg, L.interpret.naturality]
    rfl

variable {A} {M : C} (m : Action L M) (f : A ⟶ M)

def evaluate : ∀ n, Evaluation m (stage (L := L) A n)
  | 0 =>
    { map := f
      append := (initialIsInitial.isInitialObj L.full _).hom_ext _ _ }
  | n + 1 => (evaluate n).next

def evaluationCocone : Cocone (diagram (L := L) A) :=
  Cocone.mk M (NatTrans.ofSequence (fun n => (evaluate m f n).map) (by
    intro n
    simp only [Functor.const_obj_map]
    erw [Functor.ofSequence_map_homOfLE_succ, Category.comp_id]
    exact (evaluate m f n).old_nextMap))

/-- Extend the specified map from the old row to the colimit of the word stages. -/
def lift : result (L := L) A ⟶ M := colimit.desc _ (evaluationCocone m f)

omit [PreservesColimitsOfShape ℕ L.full] [PreservesColimitsOfShape ℕ L.restricted] in
@[reassoc (attr := simp)] theorem leg_lift (n : ℕ) :
    leg (L := L) A n ≫ lift m f = (evaluate m f n).map := colimit.ι_desc _ _

omit [PreservesColimitsOfShape ℕ L.restricted] in
theorem resultAct_lift : resultAct (L := L) A ≫ lift m f = L.full.map (lift m f) ≫ m.act := by
  apply (isColimitOfPreserves L.full (colimit.isColimit (diagram (L := L) A))).hom_ext
  intro n
  change L.full.map (leg (L := L) A n) ≫ resultAct (L := L) A ≫ lift m f =
    L.full.map (leg (L := L) A n) ≫ L.full.map (lift m f) ≫ m.act
  erw [leg_resultAct_assoc, Category.assoc, leg_lift, (evaluate m f (n + 1)).append,
    ← Functor.map_comp_assoc, leg_lift]
  congr 2
  exact (evaluate m f n).old_nextMap

omit [PreservesColimitsOfShape ℕ L.restricted] in
theorem lift_unique (g : result (L := L) A ⟶ M)
    (old : leg (L := L) A 0 ≫ g = f)
    (act : resultAct (L := L) A ≫ g = L.full.map g ≫ m.act) : g = lift m f := by
  apply colimit.hom_ext
  intro n
  change leg (L := L) A n ≫ g = leg (L := L) A n ≫ lift m f
  rw [leg_lift]
  induction n with
  | zero => exact old
  | succ n ih =>
    apply (stage (L := L) A (n + 1)).square.hom_ext
    · change (stage (L := L) A (n + 1)).word ≫ leg (L := L) A (n + 1) ≫ g =
        (stage (L := L) A (n + 1)).word ≫ (evaluate m f n).nextMap
      erw [(evaluate m f n).word_nextMap]
      have eq : (stage (L := L) A (n + 1)).word ≫ leg (L := L) A (n + 1) =
          L.full.map ((stage (L := L) A n).word ≫ leg (L := L) A n) ≫ resultAct (L := L) A := by
        erw [Functor.map_comp, Category.assoc, leg_resultAct]
        exact ((stage (L := L) A n).word_nextAppend_assoc _).symm
      erw [← Category.assoc, eq, Category.assoc, act, ← Functor.map_comp_assoc, Category.assoc, ih]
    · change (stage (L := L) A (n + 1)).old ≫ leg (L := L) A (n + 1) ≫ g =
        (stage (L := L) A (n + 1)).old ≫ (evaluate m f n).nextMap
      erw [step_leg_assoc, (evaluate m f n).old_nextMap, ih]

end

end HigherToposTheory.EnrichedModel.RelativeWordStages
