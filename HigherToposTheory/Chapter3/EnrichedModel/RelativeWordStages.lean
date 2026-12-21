module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HigherToposTheory.EnrichedModel.RelativeWordStages

universe v u

variable {C : Type u} [Category.{v} C]

/-- Two possible final letters, with a specified interpretation of the restricted one. -/
structure Letters where
  restricted : C ⥤ C
  full : C ⥤ C
  inclusion : restricted ⟶ full
  interpret : restricted ⟶ 𝟭 C

variable (L : Letters (C := C))

/-- A single attachment step, retaining the map that appends a full letter to the old stage. -/
structure Stage (L : Letters (C := C)) where
  B : C
  W : C
  Q : C
  P : C
  boundary : B ⟶ W
  reduce : B ⟶ Q
  word : W ⟶ P
  old : Q ⟶ P
  square : IsPushout boundary reduce word old
  append : L.full.obj Q ⟶ P
  restrict_append : L.inclusion.app Q ≫ append = L.interpret.app Q ≫ old

namespace Stage

variable {L} (s : Stage L) [HasPushouts C]

noncomputable abbrev nextBoundaryObj : C :=
  pushout (L.inclusion.app s.B) (L.restricted.map s.boundary)

noncomputable abbrev prefixFace : L.full.obj s.B ⟶ s.nextBoundaryObj :=
  pushout.inl _ _

noncomputable abbrev lastFace : L.restricted.obj s.W ⟶ s.nextBoundaryObj :=
  pushout.inr _ _

/-- Restrict a slot in the prefix, or restrict the final slot. -/
noncomputable def nextBoundary : s.nextBoundaryObj ⟶ L.full.obj s.W :=
  pushout.desc (L.full.map s.boundary) (L.inclusion.app s.W)
    (L.inclusion.naturality s.boundary).symm

@[reassoc (attr := simp)] theorem prefixFace_nextBoundary :
    s.prefixFace ≫ s.nextBoundary = L.full.map s.boundary := pushout.inl_desc _ _ _

@[reassoc (attr := simp)] theorem lastFace_nextBoundary :
    s.lastFace ≫ s.nextBoundary = L.inclusion.app s.W := pushout.inr_desc _ _ _

omit [HasPushouts C] in
/-- The two reductions on the intersection agree in the current stage. -/
theorem reduction_intersection :
    L.inclusion.app s.B ≫ L.full.map s.reduce ≫ s.append =
      L.restricted.map s.boundary ≫ L.interpret.app s.W ≫ s.word := by
  rw [← L.inclusion.naturality_assoc, s.restrict_append, L.interpret.naturality_assoc]
  change L.interpret.app s.B ≫ s.reduce ≫ s.old = _
  rw [← s.square.w]
  exact (L.interpret.naturality_assoc s.boundary s.word).symm

/-- On the prefix face reduce the prefix and append the remaining letter.
On the last face interpret the final letter and take the current word leg. -/
noncomputable def nextReduce : s.nextBoundaryObj ⟶ s.P :=
  pushout.desc (L.full.map s.reduce ≫ s.append) (L.interpret.app s.W ≫ s.word)
    s.reduction_intersection

@[reassoc (attr := simp)] theorem prefixFace_nextReduce :
    s.prefixFace ≫ s.nextReduce = L.full.map s.reduce ≫ s.append := pushout.inl_desc _ _ _

@[reassoc (attr := simp)] theorem lastFace_nextReduce :
    s.lastFace ≫ s.nextReduce = L.interpret.app s.W ≫ s.word := pushout.inr_desc _ _ _

noncomputable abbrev nextObj : C := pushout s.nextBoundary s.nextReduce

noncomputable abbrev nextWord : L.full.obj s.W ⟶ s.nextObj := pushout.inl _ _

noncomputable abbrev nextOld : s.P ⟶ s.nextObj := pushout.inr _ _

theorem nextSquare : IsPushout s.nextBoundary s.nextReduce s.nextWord s.nextOld :=
  IsPushout.of_hasPushout _ _

@[reassoc] theorem nextWord_prefix :
    L.full.map s.boundary ≫ s.nextWord = L.full.map s.reduce ≫ s.append ≫ s.nextOld := by
  rw [← s.prefixFace_nextBoundary, Category.assoc, s.nextSquare.w,
    s.prefixFace_nextReduce_assoc]

@[reassoc] theorem nextWord_last :
    L.inclusion.app s.W ≫ s.nextWord = L.interpret.app s.W ≫ s.word ≫ s.nextOld := by
  rw [← s.lastFace_nextBoundary, Category.assoc, s.nextSquare.w,
    s.lastFace_nextReduce_assoc]

section

variable [PreservesColimitsOfShape WalkingSpan L.full]

/-- Append a full letter to a current-stage word. The functor on the final letter
preserves the previous attachment square. -/
noncomputable def nextAppend : L.full.obj s.P ⟶ s.nextObj :=
  (L.full.map_isPushout s.square).desc s.nextWord (s.append ≫ s.nextOld)
    s.nextWord_prefix

@[reassoc (attr := simp)] theorem word_nextAppend :
    L.full.map s.word ≫ s.nextAppend = s.nextWord :=
  (L.full.map_isPushout s.square).inl_desc _ _ _

@[reassoc (attr := simp)] theorem old_nextAppend :
    L.full.map s.old ≫ s.nextAppend = s.append ≫ s.nextOld :=
  (L.full.map_isPushout s.square).inr_desc _ _ _

variable [PreservesColimitsOfShape WalkingSpan L.restricted]

theorem nextRestrictAppend :
    L.inclusion.app s.P ≫ s.nextAppend = L.interpret.app s.P ≫ s.nextOld := by
  apply (L.restricted.map_isPushout s.square).hom_ext
  · rw [L.inclusion.naturality_assoc, s.word_nextAppend, s.nextWord_last,
      L.interpret.naturality_assoc]
    rfl
  · rw [L.inclusion.naturality_assoc, s.old_nextAppend, ← Category.assoc (L.inclusion.app s.Q), s.restrict_append, Category.assoc,
      L.interpret.naturality_assoc]
    rfl

/-- The successor is the pushout of the actual punctured boundary and its reduction. -/
noncomputable def next : Stage L where
  B := s.nextBoundaryObj
  W := L.full.obj s.W
  Q := s.P
  P := s.nextObj
  boundary := s.nextBoundary
  reduce := s.nextReduce
  word := s.nextWord
  old := s.nextOld
  square := s.nextSquare
  append := s.nextAppend
  restrict_append := s.nextRestrictAppend

end

end Stage

section

variable [HasInitial C] [PreservesColimit (Functor.empty.{0} C) L.full]
    [PreservesColimit (Functor.empty.{0} C) L.restricted]

/-- The zero-length stage is the old hom, with an initial boundary. -/
noncomputable def zero (A : C) : Stage L where
  B := ⊥_ C
  W := A
  Q := ⊥_ C
  P := A
  boundary := initial.to A
  reduce := 𝟙 _
  word := 𝟙 _
  old := initial.to A
  square := IsPushout.of_vert_isIso (by simp)
  append := (initialIsInitial.isInitialObj L.full _).to A
  restrict_append := by
    apply (initialIsInitial.isInitialObj L.restricted _).hom_ext

end

noncomputable def stages [HasInitial C] [HasPushouts C]
    [PreservesColimit (Functor.empty.{0} C) L.full]
    [PreservesColimit (Functor.empty.{0} C) L.restricted]
    [PreservesColimitsOfShape WalkingSpan L.full]
    [PreservesColimitsOfShape WalkingSpan L.restricted] (A : C) : ℕ → Stage L
  | 0 => zero L A
  | n + 1 => (stages A n).next

end HigherToposTheory.EnrichedModel.RelativeWordStages
