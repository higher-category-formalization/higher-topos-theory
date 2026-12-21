module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingWordGenerator
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingModuleRestriction

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.RelativeWordStages HigherToposTheory.EnrichedModel.EnrichedReflexiveCoequalizers

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w u o

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {X : Type w} {Y : Type o} {E : EnrichedCategory V X} {D : EnrichedCategory V Y}
  {a b : X} {S T : V} {i : S ⟶ T} {h : S ⟶ E.Hom a b}

set_option backward.isDefEq.respectTransparency false

noncomputable section

def actionOfBare {M : WalkingRightModule E} (g : M.obj a ⊗ T ⟶ M.obj b)
    (hg : (M.obj a ◁ i) ≫ g = (M.obj a ◁ h) ≫ M.act a b) : Action (letters i h) M where
  act := extend g
  restrict := by
    apply Hom.ext
    funext y
    change (((M.obj a ◁ i) ▷ E.Hom b y) ≫ (g ▷ E.Hom b y) ≫ M.act b y) =
      (((M.obj a ◁ h) ≫ M.act a b) ▷ E.Hom b y) ≫ M.act b y
    rw [← comp_whiskerRight_assoc, hg]

theorem bareAction_ofBare {M : WalkingRightModule E} (g : M.obj a ⊗ T ⟶ M.obj b)
    (hg : (M.obj a ◁ i) ≫ g = (M.obj a ◁ h) ≫ M.act a b) :
    bareAction (actionOfBare (i := i) (h := h) g hg) = g :=
  freeIn_extend g

theorem actionHom_iff {M N : WalkingRightModule E}
    (m : Action (letters i h) M) (n : Action (letters i h) N) (F : M ⟶ N) :
    m.act ≫ F = (letters i h).full.map F ≫ n.act ↔
      bareAction m ≫ F.app b = (F.app a ▷ T) ≫ bareAction n := by
  have eq (p q : (letter E a b T).obj M ⟶ N) :
      p = q ↔ freeIn b (M.obj a ⊗ T) ≫ p.app b = freeIn b (M.obj a ⊗ T) ≫ q.app b := by
    refine ⟨fun e => congrArg (fun t => freeIn b (M.obj a ⊗ T) ≫ t.app b) e, ?_⟩
    intro e
    erw [← extend_freeIn p, ← extend_freeIn q, e]
    rfl
  rw [eq]
  change freeIn (E := E) b (M.obj a ⊗ T) ≫ m.act.app b ≫ F.app b =
    freeIn (E := E) b (M.obj a ⊗ T) ≫ (F.app a ▷ T ▷ E.Hom b b) ≫ n.act.app b ↔ _
  erw [reassoc_of% (freeIn_natural (b := b) (F.app a ▷ T))]
  simp only [bareAction, Category.assoc]

variable {k : X → Y} (F : Over E D k) (t : T ⟶ D.Hom (k a) (k b))
  (ht : i ≫ t = h ≫ F.map a b)

abbrev targetRow (x : X) : WalkingRightModule E := restrictObj F (representable D (k x))

def targetAction (x : X) : Action (letters i h) (targetRow F x) :=
  actionOfBare (D.Hom (k x) (k a) ◁ t ≫ D.comp (k x) (k a) (k b)) (by
    change (D.Hom (k x) (k a) ◁ i) ≫ (D.Hom (k x) (k a) ◁ t) ≫ D.comp (k x) (k a) (k b) =
      (D.Hom (k x) (k a) ◁ h) ≫ (D.Hom (k x) (k a) ◁ F.map a b) ≫ D.comp (k x) (k a) (k b)
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ht])

@[reassoc] theorem target_bare (x : X) :
    bareAction (targetAction F t ht x) =
      (D.Hom (k x) (k a) ◁ t) ≫ D.comp (k x) (k a) (k b) := bareAction_ofBare _ _

/-- Composition by a specified left factor in a target enrichment. -/
def targetPrecomp {x y : X} {K : V} (f : K ⟶ D.Hom (k x) (k y)) :
    tensorObj K (targetRow F y) ⟶ targetRow F x where
  app z := (f ▷ D.Hom (k y) (k z)) ≫ D.comp (k x) (k y) (k z)
  comm z v := by
    dsimp [targetRow, tensorObj, representable, restrictObj]
    erw [comp_whiskerRight_assoc, ← whisker_exchange_assoc, ← (representable D (k x)).assoc,
      associator_naturality_right_assoc, associator_naturality_left_assoc]
    erw [Category.assoc,
      ← whiskerLeft_comp_assoc, ← whisker_exchange_assoc]
    rfl

theorem targetPrecomp_bare {x y : X} {K : V} (f : K ⟶ D.Hom (k x) (k y)) :
    Linear (targetAction F t ht y) (targetAction F t ht x) (targetPrecomp F f) := by
  apply (Linear.iff_bare _ _ _).mpr
  erw [target_bare, target_bare]
  change (K ◁ ((D.Hom (k y) (k a) ◁ t) ≫ D.comp (k y) (k a) (k b))) ≫
      (f ▷ D.Hom (k y) (k b)) ≫ D.comp (k x) (k y) (k b) =
    (α_ K (D.Hom (k y) (k a)) T).inv ≫
      (((f ▷ D.Hom (k y) (k a)) ≫ D.comp (k x) (k y) (k a)) ▷ T) ≫
      (D.Hom (k x) (k a) ◁ t) ≫ D.comp (k x) (k a) (k b)
  erw [whiskerLeft_comp_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    comp_whiskerRight_assoc, ← whisker_exchange_assoc (D.comp (k x) (k y) (k a)) t,
    ← (representable D (k x)).assoc, ← whisker_exchange_assoc (f ▷ D.Hom (k y) (k a)) t,
    ← associator_inv_naturality_right_assoc, associator_naturality_left_assoc]
  erw [← whisker_exchange_assoc f (D.Hom (k y) (k a) ◁ t), Iso.inv_hom_id_assoc]
  rfl

variable [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorRight K) :=
  preservesSmallestColimits_of_preservesColimits (tensorRight K)

/-- Each hom row maps to the target by the actual old map and the given letter action. -/
def liftRow (x : X) : row i h x ⟶ targetRow F x :=
  lift (targetAction F t ht x) (oldMap F x)

omit [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)] in
@[reassoc] theorem rowOld_liftRow (x : X) :
    rowOld i h x ≫ liftRow F t ht x = oldMap F x := leg_lift _ _ 0

omit [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)] in
@[reassoc] theorem oldHom_liftRow (x y : X) :
    oldHom i h x y ≫ (liftRow F t ht x).app y = F.map x y :=
  congrArg (fun f : representable E x ⟶ targetRow F x => f.app y) (rowOld_liftRow F t ht x)

omit [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)] in
@[reassoc] theorem bare_liftRow (x : X) :
    bareAction (rowAction i h x) ≫ (liftRow F t ht x).app b =
      ((liftRow F t ht x).app a ▷ T) ≫ bareAction (targetAction F t ht x) :=
  (actionHom_iff _ _ _).mp (resultAct_lift (targetAction F t ht x) (oldMap F x))

omit [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)] in
@[reassoc] theorem id_liftRow (x : X) :
    rowId i h x ≫ (liftRow F t ht x).app x = D.id (k x) := by
  rw [rowId, Category.assoc, oldHom_liftRow, F.id]

omit [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)] in
@[reassoc] theorem generator_liftRow :
    generator i h ≫ (liftRow F t ht a).app b = t := by
  erw [generator, Category.assoc, Category.assoc, bare_liftRow,
    ← comp_whiskerRight_assoc, id_liftRow, target_bare,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, D.id_comp, Category.comp_id]

theorem rowComp_liftRow (x y z : X) :
    rowComp i h x y z ≫ (liftRow F t ht x).app z =
      ((liftRow F t ht x).app y ⊗ₘ (liftRow F t ht y).app z) ≫ D.comp (k x) (k y) (k z) := by
  let K := rowHom i h x y
  let m := targetAction F t ht x
  let p := (liftRow F t ht x).app y
  have h₁ : compRow i h x y ≫ liftRow F t ht x = eval i h m p := by
    apply eval_unique i h m p
    · apply (Linear.iff_bare _ _ _).mpr
      change (K ◁ bareAction (rowAction i h y)) ≫ rowComp i h x y b ≫
          (liftRow F t ht x).app b =
        (α_ K (rowHom i h y a) T).inv ≫
          ((rowComp i h x y a ≫ (liftRow F t ht x).app a) ▷ T) ≫ bareAction m
      have hg := (Linear.iff_bare _ _ _).mp (linear_eval i h (rowAction i h x) (𝟙 K))
      erw [reassoc_of% hg, bare_liftRow, comp_whiskerRight_assoc]
    · change K ◁ rowId i h y ≫ rowComp i h x y y ≫ (liftRow F t ht x).app y = _
      rw [rowComp_id_assoc]
  have h₂ : (tensorModule K).map (liftRow F t ht y) ≫ targetPrecomp F p = eval i h m p := by
    apply eval_unique i h m p
    · apply (Linear.iff_bare _ _ _).mpr
      change (K ◁ bareAction (rowAction i h y)) ≫ (K ◁ (liftRow F t ht y).app b) ≫
          (targetPrecomp F p).app b =
        (α_ K (rowHom i h y a) T).inv ≫
          (((K ◁ (liftRow F t ht y).app a) ≫ (targetPrecomp F p).app a) ▷ T) ≫ bareAction m
      rw [← whiskerLeft_comp_assoc, bare_liftRow, whiskerLeft_comp_assoc,
        (Linear.iff_bare _ _ _).mp (targetPrecomp_bare F t ht p),
        associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
    · change (K ◁ rowId i h y) ≫ (K ◁ (liftRow F t ht y).app y) ≫
          (p ▷ D.Hom (k y) (k y)) ≫ D.comp (k x) (k y) (k y) = _
      erw [← whiskerLeft_comp_assoc, id_liftRow, whisker_exchange_assoc,
        (representable D (k x)).unit, rightUnitor_naturality]
  have eq := congrArg (fun f : tensorObj K (row i h y) ⟶ targetRow F x => f.app z)
    (h₁.trans h₂.symm)
  change rowComp i h x y z ≫ (liftRow F t ht x).app z =
    K ◁ (liftRow F t ht y).app z ≫ (p ▷ D.Hom (k y) (k z)) ≫ D.comp (k x) (k y) (k z) at eq
  erw [← tensorHom_def'_assoc] at eq
  exact eq

/-- The extension acts on the specified objects and has the given legs. -/
def desc : Over (enrichment i h) D k where
  map x y := (liftRow F t ht x).app y
  id x := id_liftRow F t ht x
  comp := rowComp_liftRow F t ht

/-- Any extension with the prescribed old and generator legs is the same
enriched map over the prescribed object function. -/
theorem desc_unique (G : Over (enrichment i h) D k)
    (old : ∀ x y, oldHom i h x y ≫ G.map x y = F.map x y)
    (gen : generator i h ≫ G.map a b = t) :
    ∀ x y, G.map x y = (desc F t ht).map x y := by
  intro x y
  let g : row i h x ⟶ targetRow F x :=
    ⟨G.map x, fun v z => by
      change (G.map x v ▷ E.Hom v z) ≫
          (D.Hom (k x) (k v) ◁ F.map v z) ≫ D.comp (k x) (k v) (k z) =
        (row i h x).act v z ≫ G.map x z
      erw [← comp_old_right, Category.assoc, G.comp, tensorHom_def', Category.assoc,
        ← whiskerLeft_comp_assoc, old, whisker_exchange_assoc]⟩
  have go : rowOld i h x ≫ g = oldMap F x := by
    apply Hom.ext
    funext z
    exact old x z
  have ga : (rowAction i h x).act ≫ g = (letters i h).full.map g ≫ (targetAction F t ht x).act := by
    apply (actionHom_iff _ _ _).mpr
    change bareAction (rowAction i h x) ≫ G.map x b =
      (G.map x a ▷ T) ≫ bareAction (targetAction F t ht x)
    erw [← generator_comp, Category.assoc, G.comp, tensorHom_def', Category.assoc,
      ← whiskerLeft_comp_assoc, gen, target_bare, whisker_exchange_assoc]
  exact congrArg (fun f : row i h x ⟶ targetRow F x => f.app y)
    (lift_unique (targetAction F t ht x) (oldMap F x) g go ga)

end

end HigherToposTheory.EnrichedModel.WalkingRightModule
