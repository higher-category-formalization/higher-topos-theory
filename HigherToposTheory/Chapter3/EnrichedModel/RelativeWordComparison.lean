module

public import HigherToposTheory.Chapter3.EnrichedModel.RelativeWordColimit

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HigherToposTheory.EnrichedModel.RelativeWordStages

universe v u v' u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {L : Letters (C := C)} {L' : Letters (C := D)} {F : D ⥤ C}

noncomputable section

/-- A comparison of the generators and their prescribed restrictions. -/
structure CompareLetters (L : Letters (C := C)) (L' : Letters (C := D)) (F : D ⥤ C) where
  restricted : F ⋙ L.restricted ⟶ L'.restricted ⋙ F
  full : F ⋙ L.full ⟶ L'.full ⋙ F
  incl (M : D) : L.inclusion.app (F.obj M) ≫ full.app M =
    restricted.app M ≫ F.map (L'.inclusion.app M)
  interp (M : D) : L.interpret.app (F.obj M) =
    restricted.app M ≫ F.map (L'.interpret.app M)

attribute [reassoc] CompareLetters.incl CompareLetters.interp

variable (ℓ : CompareLetters L L' F)

/-- A comparison preserving all four maps of a stage and its append map. -/
structure CompareStage (s : Stage L) (t : Stage L') where
  B : s.B ⟶ F.obj t.B
  W : s.W ⟶ F.obj t.W
  Q : s.Q ⟶ F.obj t.Q
  P : s.P ⟶ F.obj t.P
  boundary : s.boundary ≫ W = B ≫ F.map t.boundary
  reduce : s.reduce ≫ Q = B ≫ F.map t.reduce
  word : s.word ≫ P = W ≫ F.map t.word
  old : s.old ≫ P = Q ≫ F.map t.old
  append : s.append ≫ P = L.full.map Q ≫ ℓ.full.app t.Q ≫ F.map t.append

attribute [reassoc] CompareStage.boundary CompareStage.reduce CompareStage.word CompareStage.old
  CompareStage.append

namespace CompareStage

variable {ℓ} {s : Stage L} {t : Stage L'} (c : CompareStage ℓ s t)
  [HasPushouts C] [HasPushouts D]

def nextW : L.full.obj s.W ⟶ F.obj (L'.full.obj t.W) :=
  L.full.map c.W ≫ ℓ.full.app t.W

def nextB : s.nextBoundaryObj ⟶ F.obj t.nextBoundaryObj :=
  pushout.desc (L.full.map c.B ≫ ℓ.full.app t.B ≫ F.map t.prefixFace)
    (L.restricted.map c.W ≫ ℓ.restricted.app t.W ≫ F.map t.lastFace) (by
      rw [← L.inclusion.naturality_assoc, ℓ.incl_assoc, ← F.map_comp, pushout.condition,
        F.map_comp]
      have eq := ℓ.restricted.naturality_assoc t.boundary (F.map t.lastFace)
      change L.restricted.map (F.map t.boundary) ≫ ℓ.restricted.app t.W ≫ F.map t.lastFace =
          ℓ.restricted.app t.B ≫ F.map (L'.restricted.map t.boundary) ≫ F.map t.lastFace at eq
      erw [← eq, ← L.restricted.map_comp_assoc, ← c.boundary, L.restricted.map_comp_assoc])

@[reassoc (attr := simp)] theorem prefix_nextB :
    s.prefixFace ≫ c.nextB = L.full.map c.B ≫ ℓ.full.app t.B ≫ F.map t.prefixFace :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)] theorem last_nextB :
    s.lastFace ≫ c.nextB = L.restricted.map c.W ≫ ℓ.restricted.app t.W ≫ F.map t.lastFace :=
  pushout.inr_desc _ _ _

@[reassoc] theorem nextBoundary :
    s.nextBoundary ≫ c.nextW = c.nextB ≫ F.map t.nextBoundary := by
  apply pushout.hom_ext
  · rw [s.prefixFace_nextBoundary_assoc, c.prefix_nextB_assoc]
    unfold nextW
    rw [← L.full.map_comp_assoc, c.boundary, L.full.map_comp_assoc, ← F.map_comp,
      t.prefixFace_nextBoundary]
    exact congrArg (L.full.map c.B ≫ ·) (ℓ.full.naturality t.boundary)
  · rw [s.lastFace_nextBoundary_assoc, c.last_nextB_assoc]
    unfold nextW
    rw [← L.inclusion.naturality_assoc, ℓ.incl, ← F.map_comp, t.lastFace_nextBoundary]

@[reassoc] theorem nextReduce :
    s.nextReduce ≫ c.P = c.nextB ≫ F.map t.nextReduce := by
  apply pushout.hom_ext
  · rw [s.prefixFace_nextReduce_assoc, c.append, c.prefix_nextB_assoc,
      ← L.full.map_comp_assoc, c.reduce, L.full.map_comp_assoc,
      ← F.map_comp, t.prefixFace_nextReduce, F.map_comp]
    exact congrArg (L.full.map c.B ≫ ·) (ℓ.full.naturality_assoc t.reduce (F.map t.append))
  · rw [s.lastFace_nextReduce_assoc, c.word, c.last_nextB_assoc, ← F.map_comp,
      t.lastFace_nextReduce, F.map_comp]
    have eq := L.interpret.naturality_assoc c.W (F.map t.word)
    change L.restricted.map c.W ≫ L.interpret.app (F.obj t.W) ≫ F.map t.word = _ at eq
    erw [← eq, ℓ.interp_assoc]

def nextP : s.nextObj ⟶ F.obj t.nextObj :=
  s.nextSquare.desc (c.nextW ≫ F.map t.nextWord) (c.P ≫ F.map t.nextOld) (by
    rw [c.nextBoundary_assoc, c.nextReduce_assoc, ← F.map_comp, ← F.map_comp, t.nextSquare.w])

@[reassoc (attr := simp)] theorem nextWord_nextP :
    s.nextWord ≫ c.nextP = c.nextW ≫ F.map t.nextWord := s.nextSquare.inl_desc _ _ _

@[reassoc (attr := simp)] theorem nextOld_nextP :
    s.nextOld ≫ c.nextP = c.P ≫ F.map t.nextOld := s.nextSquare.inr_desc _ _ _

variable [PreservesColimitsOfShape WalkingSpan L.full]
  [PreservesColimitsOfShape WalkingSpan L.restricted]
  [PreservesColimitsOfShape WalkingSpan L'.full]
  [PreservesColimitsOfShape WalkingSpan L'.restricted]

def next : CompareStage ℓ s.next t.next where
  B := c.nextB
  W := c.nextW
  Q := c.P
  P := c.nextP
  boundary := c.nextBoundary
  reduce := c.nextReduce
  word := c.nextWord_nextP
  old := c.nextOld_nextP
  append := by
    apply (L.full.map_isPushout s.square).hom_ext
    · change L.full.map s.word ≫ s.nextAppend ≫ c.nextP =
        L.full.map s.word ≫ L.full.map c.P ≫ ℓ.full.app t.P ≫ F.map t.nextAppend
      erw [s.word_nextAppend_assoc, c.nextWord_nextP, ← L.full.map_comp_assoc, c.word,
        L.full.map_comp_assoc]
      have eq := ℓ.full.naturality_assoc t.word (F.map t.nextAppend)
      change L.full.map (F.map t.word) ≫ ℓ.full.app t.P ≫ F.map t.nextAppend =
        ℓ.full.app t.W ≫ F.map (L'.full.map t.word) ≫ F.map t.nextAppend at eq
      erw [eq, ← F.map_comp, t.word_nextAppend]
      exact Category.assoc _ _ _
    · change L.full.map s.old ≫ s.nextAppend ≫ c.nextP =
        L.full.map s.old ≫ L.full.map c.P ≫ ℓ.full.app t.P ≫ F.map t.nextAppend
      erw [s.old_nextAppend_assoc, c.nextOld_nextP, c.append_assoc, ← F.map_comp,
        ← L.full.map_comp_assoc, c.old, L.full.map_comp_assoc]
      have eq := ℓ.full.naturality_assoc t.old (F.map t.nextAppend)
      change L.full.map (F.map t.old) ≫ ℓ.full.app t.P ≫ F.map t.nextAppend =
        ℓ.full.app t.Q ≫ F.map (L'.full.map t.old) ≫ F.map t.nextAppend at eq
      erw [eq, ← F.map_comp, t.old_nextAppend]

end CompareStage

variable [HasInitial C] [HasInitial D] [HasPushouts C] [HasPushouts D]
  [PreservesColimit (Functor.empty.{0} C) L.full] [PreservesColimit (Functor.empty.{0} C) L.restricted]
  [PreservesColimit (Functor.empty.{0} D) L'.full] [PreservesColimit (Functor.empty.{0} D) L'.restricted]
  [PreservesColimitsOfShape WalkingSpan L.full] [PreservesColimitsOfShape WalkingSpan L.restricted]
  [PreservesColimitsOfShape WalkingSpan L'.full] [PreservesColimitsOfShape WalkingSpan L'.restricted]
  {A : C} {A' : D} (f : A ⟶ F.obj A')

def compareZero : CompareStage ℓ (zero L A) (zero L' A') where
  B := initial.to _
  W := f
  Q := initial.to _
  P := f
  boundary := initialIsInitial.hom_ext _ _
  reduce := initialIsInitial.hom_ext _ _
  word := by change 𝟙 A ≫ f = f ≫ F.map (𝟙 A'); rw [F.map_id, Category.comp_id, Category.id_comp]
  old := initialIsInitial.hom_ext _ _
  append := (initialIsInitial.isInitialObj L.full _).hom_ext _ _

def compareStages : ∀ n, CompareStage ℓ (stage (L := L) A n) (stage (L := L') A' n)
  | 0 => compareZero ℓ f
  | n + 1 => (compareStages n).next

def compareDiagram : diagram (L := L) A ⟶ diagram (L := L') A' ⋙ F :=
  NatTrans.ofSequence (fun n => (compareStages ℓ f n).P) (by
    intro n
    erw [Functor.comp_map, Functor.ofSequence_map_homOfLE_succ,
      Functor.ofSequence_map_homOfLE_succ]
    exact (compareStages ℓ f (n + 1)).old)

variable [HasColimitsOfShape ℕ C] [HasColimitsOfShape ℕ D]

def compareResult : result (L := L) A ⟶ F.obj (result (L := L') A') :=
  colimit.desc _ ⟨_, compareDiagram ℓ f ≫ (F.mapCocone (colimit.cocone _)).ι⟩

@[reassoc] theorem leg_compareResult (n : ℕ) :
    leg (L := L) A n ≫ compareResult ℓ f =
      (compareStages ℓ f n).P ≫ F.map (leg (L := L') A' n) := colimit.ι_desc _ _

variable [PreservesColimitsOfShape ℕ L.full] [PreservesColimitsOfShape ℕ L'.full]

theorem compareResult_act :
    resultAct (L := L) A ≫ compareResult ℓ f =
      L.full.map (compareResult ℓ f) ≫ ℓ.full.app (result (L := L') A') ≫
        F.map (resultAct (L := L') A') := by
  apply (isColimitOfPreserves L.full (colimit.isColimit (diagram (L := L) A))).hom_ext
  intro n
  change L.full.map (leg (L := L) A n) ≫ resultAct (L := L) A ≫ compareResult ℓ f =
    L.full.map (leg (L := L) A n) ≫ L.full.map (compareResult ℓ f) ≫
      ℓ.full.app (result (L := L') A') ≫ F.map (resultAct (L := L') A')
  erw [leg_resultAct_assoc, Category.assoc, leg_compareResult, (compareStages ℓ f (n + 1)).append_assoc,
    ← F.map_comp, ← L.full.map_comp_assoc, leg_compareResult, L.full.map_comp_assoc]
  have eq := ℓ.full.naturality_assoc (leg (L := L') A' n) (F.map (resultAct (L := L') A'))
  change L.full.map (F.map (leg (L := L') A' n)) ≫ ℓ.full.app (result (L := L') A') ≫
      F.map (resultAct (L := L') A') =
    ℓ.full.app (stage (L := L') A' n).P ≫ F.map (L'.full.map (leg (L := L') A' n)) ≫
      F.map (resultAct (L := L') A') at eq
  erw [eq, ← F.map_comp, leg_resultAct]
  rfl

end

end HigherToposTheory.EnrichedModel.RelativeWordStages
