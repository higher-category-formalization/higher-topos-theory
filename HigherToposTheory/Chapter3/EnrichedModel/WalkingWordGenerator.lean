module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingWordEnrichment

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.RelativeWordStages

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w u

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {X : Type w} {E : EnrichedCategory V X}
  {a b : X} {S T : V} {i : S ⟶ T} {h : S ⟶ E.Hom a b}

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The action on the bare generator, before composing with the old suffix. -/
def bareAction {M : WalkingRightModule E} (m : Action (letters i h) M) :
    M.obj a ⊗ T ⟶ M.obj b :=
  freeIn b (M.obj a ⊗ T) ≫ m.act.app b

theorem extend_bareAction {M : WalkingRightModule E} (m : Action (letters i h) M) :
    (extend (bareAction m) : (letters i h).full.obj M ⟶ M) = m.act :=
  extend_freeIn m.act

theorem freeIn_natural {L K : V} (f : L ⟶ K) :
    freeIn (E := E) b L ≫ f ▷ E.Hom b b = f ≫ freeIn (E := E) b K := by
  change ((ρ_ L).inv ≫ L ◁ E.id b) ≫ f ▷ E.Hom b b = f ≫ (ρ_ K).inv ≫ K ◁ E.id b
  rw [Category.assoc, whisker_exchange, rightUnitor_inv_naturality_assoc]

@[reassoc] theorem bareAction_restrict {M : WalkingRightModule E} (m : Action (letters i h) M) :
    M.obj a ◁ i ≫ bareAction m = (M.obj a ◁ h) ≫ M.act a b := by
  have eq := congrArg (fun g : (letter E a b S).obj M ⟶ M =>
    freeIn (E := E) b (M.obj a ⊗ S) ≫ g.app b) m.restrict
  dsimp [letters, letter, free, ev, tensorRight] at eq
  erw [freeIn_extend,
    reassoc_of% (freeIn_natural (b := b) (M.obj a ◁ i))] at eq
  exact eq

theorem tensorFree_freeIn (K L : V) :
    (K ◁ freeIn (E := E) b L) ≫ (α_ K L (E.Hom b b)).inv =
      freeIn (E := E) b (K ⊗ L) := by
  change K ◁ ((ρ_ L).inv ≫ L ◁ E.id b) ≫ (α_ K L (E.Hom b b)).inv =
    (ρ_ (K ⊗ L)).inv ≫ (K ⊗ L) ◁ E.id b
  monoidal

/-- A map out of a tensor of a free row is determined on the free generator. -/
theorem tensorFree_ext {K L : V} {M : WalkingRightModule E}
    {f g : tensorObj K (freeObj E b L) ⟶ M}
    (eq : (K ◁ freeIn b L) ≫ f.app b = (K ◁ freeIn b L) ≫ g.app b) : f = g := by
  apply Hom.ext
  funext y
  have comp : ((K ◁ freeIn (E := E) b L) ▷ E.Hom b y) ≫
      (tensorObj K (freeObj E b L)).act b y = (α_ K L (E.Hom b y)).hom := by
    have unit : (E.id b ▷ E.Hom b y) ≫ E.comp b b y = (λ_ _).hom := by
      have hh := E.id_comp b y
      rw [Iso.inv_comp_eq] at hh
      simpa using hh
    dsimp [tensorObj, freeObj]
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, freeIn,
      comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp, unit,
      triangle, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.comp_id]
  apply (cancel_epi (α_ K L (E.Hom b y)).hom).mp
  erw [← comp, Category.assoc, ← f.comm, ← comp_whiskerRight_assoc, eq,
    comp_whiskerRight_assoc, g.comm, ← Category.assoc]

theorem Linear.iff_bare {K : V} {M N : WalkingRightModule E}
    (m : Action (letters i h) M) (n : Action (letters i h) N) (f : tensorObj K M ⟶ N) :
    Linear m n f ↔
      (K ◁ bareAction m) ≫ f.app b =
        (α_ K (M.obj a) T).inv ≫ (f.app a ▷ T) ≫ bareAction n := by
  have lin (p q : tensorObj K ((letter E a b T).obj M) ⟶ N) :
      p = q ↔ (K ◁ freeIn b (M.obj a ⊗ T)) ≫ p.app b =
        (K ◁ freeIn b (M.obj a ⊗ T)) ≫ q.app b :=
    ⟨fun eq => congrArg (fun g => (K ◁ freeIn b (M.obj a ⊗ T)) ≫ g.app b) eq,
      tensorFree_ext⟩
  unfold Linear
  rw [lin]
  change (K ◁ freeIn b (M.obj a ⊗ T)) ≫ (K ◁ m.act.app b) ≫ f.app b = _ ↔ _
  rw [← whiskerLeft_comp_assoc]
  have eq : (K ◁ freeIn (E := E) b (M.obj a ⊗ T)) ≫
      ((wordOps i h K n).fold f).app b = (α_ K (M.obj a) T).inv ≫ (f.app a ▷ T) ≫ bareAction n := by
    dsimp [wordOps, tensorLetter, tensorFree, letter, ev, free, tensorRight, letters, bareAction]
    simp only [Category.assoc]
    erw [reassoc_of% (tensorFree_freeIn (b := b) K (M.obj a ⊗ T)),
      reassoc_of% (freeIn_natural (b := b) (α_ K (M.obj a) T).inv),
      reassoc_of% (freeIn_natural (b := b) (f.app a ▷ T))]
  rw [eq]
  rfl

variable [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]
  (i h)

/-- Insert the new generator on both endpoints of the original walking arrow. -/
def generator : T ⟶ rowHom i h a b :=
  (λ_ T).inv ≫ rowId i h a ▷ T ≫ bareAction (rowAction i h a)

@[reassoc] theorem generator_comp (x : X) :
    rowHom i h x a ◁ generator i h ≫ rowComp i h x a b = bareAction (rowAction i h x) := by
  have eq := (Linear.iff_bare (rowAction i h a) (rowAction i h x) (compRow i h x a)).mp
    (linear_eval i h (rowAction i h x) (𝟙 (rowHom i h x a)))
  let K := rowHom i h x a
  change (K ◁ bareAction (rowAction i h a)) ≫ rowComp i h x a b =
    (α_ K (rowHom i h a a) T).inv ≫ (rowComp i h x a a ▷ T) ≫ bareAction (rowAction i h x) at eq
  rw [generator, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, eq,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, rowComp_id,
    ← triangle, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
    Category.id_comp]

omit [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)] in
theorem generator_restrict : i ≫ generator i h = h ≫ oldHom i h a b := by
  rw [generator, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, bareAction_restrict,
    ← whisker_exchange_assoc, rowId, comp_whiskerRight_assoc, (rowOld i h a).comm]
  change (λ_ S).inv ≫ (𝟙_ V) ◁ h ≫ (E.id a ▷ E.Hom a b) ≫ E.comp a a b ≫ oldHom i h a b = _
  rw [← leftUnitor_inv_naturality_assoc, reassoc_of% (E.id_comp a b)]

end

end HigherToposTheory.EnrichedModel.WalkingRightModule
