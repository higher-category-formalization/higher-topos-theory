module

public import LeanFormalizations.Quasicategories.WellOrderedCellAttachments
public import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
public import Mathlib.Order.Sigma

/-!
# The post-cell diagram of a relative cell complex

For the concatenation step in [HTT Remark A.1.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=810),
use the actual cells of the specified complex. A vertex is the partial attachment
immediately after its cell. The cocone under the original source uses the original
complex's endpoint legs.
-/

@[expose] public section

open CategoryTheory Limits

universe w w' t v u

namespace HomotopicalAlgebra.RelativeCellComplex

noncomputable section

variable {C : Type u} [Category.{v} C]
  {J : Type w'} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {α : J → Type t} {A B : (j : J) → α j → C}
  {g : (j : J) → (i : α j) → A j i ⟶ B j i} {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} g f)

local notation "Stage" => {j : J // ¬ IsMax j}

/-- The specified attachment at a nonfinal coarse stage. -/
abbrev attachmentBlock (s : Stage) :
    AttachCells.{w} (g s.val) (c.F.map (homOfLE (Order.le_succ s.val))) :=
  c.attachCells s.val s.property

section BlockOrder

variable {β : Type t} {P Q : β → C} {d : ∀ b, P b ⟶ Q b}
  {U V : C} {e : U ⟶ V}

/-- Use Shared's chosen well-order on the actual cells of a block. -/
@[instance_reducible]
def blockOrder (b : AttachCells.{w} d e) : LinearOrder b.ι :=
  b.cellIndexLinearOrder

attribute [local instance] blockOrder

theorem blockWellFoundedLT (b : AttachCells.{w} d e) : WellFoundedLT b.ι :=
  b.cellIndexWellFoundedLT

attribute [local instance] blockWellFoundedLT

/-- Use the well-founded successor at cuts of a block, including its adjoined top. -/
@[instance_reducible]
def blockSuccOrder (b : AttachCells.{w} d e) : SuccOrder (WithTop b.ι) :=
  SuccOrder.ofLinearWellFoundedLT _

end BlockOrder

attribute [local instance] blockOrder blockSuccOrder blockWellFoundedLT

/-- Express the original cells as a dependent sum over the nonfinal coarse stages. -/
def cellsSigmaEquiv : c.Cells ≃ (Σₗ s : Stage, (c.attachmentBlock s).ι) where
  toFun a := ⟨⟨a.j, a.hj⟩, a.k⟩
  invFun a := ⟨a.1.val, a.1.property, a.2⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

/-- Order the actual cells by coarse stage and then by position in that block. -/
instance cellsLinearOrder : LinearOrder c.Cells :=
  LinearOrder.lift' c.cellsSigmaEquiv c.cellsSigmaEquiv.injective

instance cellsWellFoundedLT : WellFoundedLT c.Cells := by
  let toPSigma (a : c.Cells) : PSigma (fun s : Stage => (c.attachmentBlock s).ι) :=
    ⟨⟨a.j, a.hj⟩, a.k⟩
  refine .intro (((WellFounded.psigma_lex (α := Stage) wellFounded_lt (fun _ => wellFounded_lt)).onFun
    (f := toPSigma)).mono ?_).apply
  intro a b h
  change c.cellsSigmaEquiv a < c.cellsSigmaEquiv b at h
  rcases Sigma.Lex.lt_def.mp h with h | ⟨h, hab⟩
  · exact PSigma.Lex.left _ _ h
  · rcases a with ⟨i, hi, a⟩
    rcases b with ⟨j, hj, b⟩
    obtain rfl : i = j := congrArg Subtype.val h
    exact PSigma.Lex.right _ hab

lemma cells_le_of_stage_lt {a b : c.Cells} (h : a.j < b.j) : a ≤ b :=
  Sigma.Lex.left _ _ h

lemma cells_le_same_stage {s : Stage} {a b : (c.attachmentBlock s).ι} (h : a ≤ b) :
    (⟨s.val, s.property, a⟩ : c.Cells) ≤ ⟨s.val, s.property, b⟩ :=
  Sigma.Lex.right _ _ h

private lemma cells_le_cases {a b : c.Cells} (h : a ≤ b)
    (P : c.Cells → c.Cells → Prop)
    (across : ∀ a b, a.j < b.j → P a b)
    (within : ∀ (s : Stage) (a b : (c.attachmentBlock s).ι), a ≤ b →
      P ⟨s.val, s.property, a⟩ ⟨s.val, s.property, b⟩) : P a b := by
  rcases Sigma.Lex.le_def.mp (show c.cellsSigmaEquiv a ≤ c.cellsSigmaEquiv b from h) with
    h | ⟨h, hab⟩
  · exact across a b h
  · rcases a with ⟨i, hi, a⟩
    rcases b with ⟨j, hj, b⟩
    obtain rfl : i = j := congrArg Subtype.val h
    exact within ⟨i, hi⟩ a b hab

lemma cells_stage_eq_of_le_of_not_lt {a b : c.Cells} (h : a ≤ b)
    (hn : ¬ a.j < b.j) : a.j = b.j :=
  c.cells_le_cases h (fun a b => ¬ a.j < b.j → a.j = b.j)
    (fun _ _ h hn => (hn h).elim) (fun _ _ _ _ _ => rfl) hn

lemma within_le_of_cells_le {s : Stage} {a b : (c.attachmentBlock s).ι}
    (h : (⟨s.val, s.property, a⟩ : c.Cells) ≤ ⟨s.val, s.property, b⟩) : a ≤ b := by
  rcases Sigma.Lex.le_def.mp (show c.cellsSigmaEquiv _ ≤ c.cellsSigmaEquiv _ from h) with
    hlt | ⟨heq, hle⟩
  · exact (lt_irrefl _ hlt).elim
  · have : heq = rfl := Subsingleton.elim _ _
    rw [this] at hle
    exact hle

/-- The cut immediately after an actual cell. -/
abbrev postCellCut (a : c.Cells) : WithTop (c.attachmentBlock ⟨a.j, a.hj⟩).ι :=
  let k : (c.attachmentBlock ⟨a.j, a.hj⟩).ι := a.k
  Order.succ (↑k)

/-- The leg from the original source to a coarse stage. -/
def coarseBase (j : J) : X ⟶ c.F.obj j :=
  c.isoBot.inv ≫ c.F.map (homOfLE bot_le)

@[reassoc (attr := simp)]
lemma coarseBase_map {i j : J} (h : i ≤ j) :
    c.coarseBase i ≫ c.F.map (homOfLE h) = c.coarseBase j := by
  simp only [coarseBase, Category.assoc, ← c.F.map_comp, homOfLE_comp]

@[reassoc (attr := simp)]
lemma coarseBase_incl (j : J) : c.coarseBase j ≫ c.incl.app j = f := by
  rw [coarseBase, Category.assoc, c.incl.naturality (homOfLE (bot_le : ⊥ ≤ j))]
  simp

variable [HasCoproducts.{w} C] [HasPushouts C]

/-- A cut of the Shared block, regarded as an object under the original source. -/
abbrev blockObj (s : Stage) (q : WithTop (c.attachmentBlock s).ι) : Under X :=
  Under.mk (c.coarseBase s.val ≫ (c.attachmentBlock s).partialBase
    ((c.attachmentBlock s).cellsBefore q))

/-- The object immediately after an actual cell, under the original source. -/
abbrev postCellObj (a : c.Cells) : Under X :=
  c.blockObj ⟨a.j, a.hj⟩ (c.postCellCut a)

/-- The map from a block cut to the next coarse stage through the block's top. -/
def blockToNext (s : Stage) (q : WithTop (c.attachmentBlock s).ι) :
    (c.blockObj s q).right ⟶ c.F.obj (Order.succ s.val) :=
  (c.attachmentBlock s).wellOrderedDiagram.map (homOfLE (le_top : q ≤ ⊤)) ≫
    (c.attachmentBlock s).wellOrderedDiagramTopIso.hom

/-- The base-to-top composite recovers the original coarse successor map. -/
@[reassoc (attr := simp)]
lemma partialBase_blockToNext (s : Stage) (q : WithTop (c.attachmentBlock s).ι) :
    (c.attachmentBlock s).partialBase ((c.attachmentBlock s).cellsBefore q) ≫
      c.blockToNext s q = c.F.map (homOfLE (Order.le_succ s.val)) := by
  rw [blockToNext, AttachCells.wellOrderedDiagram_map]
  exact ((c.attachmentBlock s).partialBase_transition_assoc _ _).trans
    (c.attachmentBlock s).partialBase_comp_wellOrderedDiagramTopIso

/-- Lift a block transition to the category under the original source. -/
def blockMap (s : Stage) {p q : WithTop (c.attachmentBlock s).ι} (h : p ≤ q) :
    c.blockObj s p ⟶ c.blockObj s q :=
  Under.homMk ((c.attachmentBlock s).wellOrderedDiagram.map (homOfLE h)) (by
    simp only [blockObj, Under.mk_hom, Category.assoc, AttachCells.wellOrderedDiagram_map,
      AttachCells.partialBase_transition])

@[simp]
lemma blockMap_right (s : Stage) {p q : WithTop (c.attachmentBlock s).ι} (h : p ≤ q) :
    (c.blockMap s h).right = (c.attachmentBlock s).wellOrderedDiagram.map (homOfLE h) := rfl

/-- The cross-block transition goes to the end of the earlier block, along the
original coarse diagram, then into the specified later partial attachment. -/
def acrossBlocks (s t' : Stage) (h : s.val < t'.val)
    (p : WithTop (c.attachmentBlock s).ι) (q : WithTop (c.attachmentBlock t').ι) :
    c.blockObj s p ⟶ c.blockObj t' q :=
  Under.homMk (c.blockToNext s p ≫ c.F.map (homOfLE (Order.succ_le_of_lt h)) ≫
    (c.attachmentBlock t').partialBase ((c.attachmentBlock t').cellsBefore q)) (by
    simp only [blockObj, Under.mk_hom, Category.assoc, partialBase_blockToNext_assoc,
      coarseBase_map_assoc])

@[simp]
lemma acrossBlocks_right (s t' : Stage) (h : s.val < t'.val)
    (p : WithTop (c.attachmentBlock s).ι) (q : WithTop (c.attachmentBlock t').ι) :
    (c.acrossBlocks s t' h p q).right = c.blockToNext s p ≫
      c.F.map (homOfLE (Order.succ_le_of_lt h)) ≫
        (c.attachmentBlock t').partialBase ((c.attachmentBlock t').cellsBefore q) := rfl

/-- The specified transition between two post-cell vertices. -/
def postCellMap {a b : c.Cells} (h : a ≤ b) : c.postCellObj a ⟶ c.postCellObj b := by
  if hab : a.j < b.j then
    exact c.acrossBlocks _ _ hab (c.postCellCut a) (c.postCellCut b)
  else
    have heq := c.cells_stage_eq_of_le_of_not_lt h hab
    rcases a with ⟨i, hi, a⟩
    rcases b with ⟨j, hj, b⟩
    change i = j at heq
    subst j
    have hle := c.within_le_of_cells_le (s := ⟨i, hi⟩) h
    exact c.blockMap ⟨i, hi⟩ (Order.succ_mono (WithTop.coe_le_coe.mpr hle))

lemma postCellMap_across {a b : c.Cells} (h : a.j < b.j) :
    c.postCellMap (c.cells_le_of_stage_lt h) =
      c.acrossBlocks _ _ h (c.postCellCut a) (c.postCellCut b) :=
  dite_eq_left h

lemma postCellMap_within {s : Stage} {a b : (c.attachmentBlock s).ι} (h : a ≤ b) :
    c.postCellMap (c.cells_le_same_stage h) =
      c.blockMap s (Order.succ_mono (WithTop.coe_le_coe.mpr h)) :=
  dite_eq_right (lt_irrefl _)

@[reassoc (attr := simp)]
lemma blockMap_right_blockToNext (s : Stage) {p q : WithTop (c.attachmentBlock s).ι}
    (h : p ≤ q) : (c.blockMap s h).right ≫ c.blockToNext s q = c.blockToNext s p := by
  rw [blockMap_right]
  exact ((c.attachmentBlock s).wellOrderedDiagram.map_comp_assoc
    (homOfLE h) (homOfLE (le_top : q ≤ ⊤)) _).symm

@[reassoc (attr := simp)]
lemma partialBase_blockMap_right (s : Stage) {p q : WithTop (c.attachmentBlock s).ι}
    (h : p ≤ q) : (c.attachmentBlock s).partialBase ((c.attachmentBlock s).cellsBefore p) ≫
      (c.blockMap s h).right = (c.attachmentBlock s).partialBase
        ((c.attachmentBlock s).cellsBefore q) := by
  simp only [blockMap_right, AttachCells.wellOrderedDiagram_map,
    AttachCells.partialBase_transition]

lemma postCellMap_id (a : c.Cells) : c.postCellMap (le_refl a) = 𝟙 _ := by
  rcases a with ⟨j, hj, a⟩
  rw [c.postCellMap_within (s := ⟨j, hj⟩) (le_refl a)]
  apply Under.UnderMorphism.ext
  simp only [blockMap_right, homOfLE_refl, Under.id_right]
  exact (c.attachmentBlock ⟨j, hj⟩).wellOrderedDiagram.map_id _

lemma postCellMap_comp {a b d : c.Cells} (hab : a ≤ b) (hbd : b ≤ d) :
    c.postCellMap (hab.trans hbd) = c.postCellMap hab ≫ c.postCellMap hbd := by
  by_cases hab' : a.j < b.j
  · by_cases hbd' : b.j < d.j
    · rw [c.postCellMap_across hab', c.postCellMap_across hbd',
        c.postCellMap_across (hab'.trans hbd')]
      apply Under.UnderMorphism.ext
      simp only [acrossBlocks_right, Under.comp_right, Category.assoc,
        partialBase_blockToNext_assoc, ← c.F.map_comp_assoc, homOfLE_comp]
    · have heq := c.cells_stage_eq_of_le_of_not_lt hbd hbd'
      rcases b with ⟨j, hj, b⟩
      rcases d with ⟨k, hk, d⟩
      change j = k at heq
      subst k
      rw [c.postCellMap_across hab', c.postCellMap_across (b := ⟨j, hj, d⟩) hab',
        c.postCellMap_within (c.within_le_of_cells_le (s := ⟨j, hj⟩) hbd)]
      apply Under.UnderMorphism.ext
      simp only [acrossBlocks_right, Under.comp_right, Category.assoc,
        partialBase_blockMap_right]
  · have heq := c.cells_stage_eq_of_le_of_not_lt hab hab'
    rcases a with ⟨i, hi, a⟩
    rcases b with ⟨j, hj, b⟩
    change i = j at heq
    subst j
    have hab₀ := c.within_le_of_cells_le (s := ⟨i, hi⟩) hab
    by_cases hbd' : i < d.j
    · rw [c.postCellMap_within (s := ⟨i, hi⟩) hab₀, c.postCellMap_across (a := ⟨i, hi, b⟩) hbd',
        c.postCellMap_across (a := ⟨i, hi, a⟩) hbd']
      apply Under.UnderMorphism.ext
      simp only [acrossBlocks_right, Under.comp_right, blockMap_right_blockToNext_assoc]
    · have heq := c.cells_stage_eq_of_le_of_not_lt hbd hbd'
      rcases d with ⟨k, hk, d⟩
      change i = k at heq
      subst k
      have hbd₀ := c.within_le_of_cells_le (s := ⟨i, hi⟩) hbd
      rw [c.postCellMap_within (s := ⟨i, hi⟩) hab₀, c.postCellMap_within (s := ⟨i, hi⟩) hbd₀,
        c.postCellMap_within (s := ⟨i, hi⟩) (hab₀.trans hbd₀)]
      apply Under.UnderMorphism.ext
      simp only [blockMap_right, Under.comp_right]
      exact (c.attachmentBlock ⟨i, hi⟩).wellOrderedDiagram.map_comp
        (homOfLE (Order.succ_mono (WithTop.coe_le_coe.mpr hab₀)))
        (homOfLE (Order.succ_mono (WithTop.coe_le_coe.mpr hbd₀)))

/-- The lexicographic diagram of the stages immediately after the actual cells.
A block with an empty cell index contributes no objects. -/
def postCellDiagram : c.Cells ⥤ Under X where
  obj := c.postCellObj
  map h := c.postCellMap (leOfHom h)
  map_id := postCellMap_id c
  map_comp h k := postCellMap_comp c (leOfHom h) (leOfHom k)

@[simp]
lemma postCellDiagram_map_homOfLE {a b : c.Cells} (h : a ≤ b) :
    c.postCellDiagram.map (homOfLE h) = c.postCellMap h := rfl

/-- The map from a cut to the original target of the complex. -/
def blockToTarget (s : Stage) (q : WithTop (c.attachmentBlock s).ι) :
    c.blockObj s q ⟶ Under.mk f :=
  Under.homMk (c.blockToNext s q ≫ c.incl.app (Order.succ s.val)) (by
    simp only [blockObj, Under.mk_hom, Category.assoc, partialBase_blockToNext_assoc,
      coarseBase_map_assoc, coarseBase_incl])

@[simp]
lemma blockToTarget_right (s : Stage) (q : WithTop (c.attachmentBlock s).ι) :
    (c.blockToTarget s q).right = c.blockToNext s q ≫ c.incl.app (Order.succ s.val) := rfl

omit [HasCoproducts.{w} C] [HasPushouts C] in
private lemma coarseMap_incl {i j : J} (h : i ≤ j) :
    c.F.map (homOfLE h) ≫ c.incl.app j = c.incl.app i := by
  simp

lemma postCellMap_toTarget {a b : c.Cells} (h : a ≤ b) :
    c.postCellMap h ≫ c.blockToTarget ⟨b.j, b.hj⟩ (c.postCellCut b) =
      c.blockToTarget ⟨a.j, a.hj⟩ (c.postCellCut a) := by
  refine c.cells_le_cases h (fun a b => ∀ h : a ≤ b,
    c.postCellMap h ≫ c.blockToTarget ⟨b.j, b.hj⟩ (c.postCellCut b) =
      c.blockToTarget ⟨a.j, a.hj⟩ (c.postCellCut a)) ?_ ?_ h
  · intro a b hab h
    rw [c.postCellMap_across hab]
    apply Under.UnderMorphism.ext
    simp only [blockToTarget_right, acrossBlocks_right, Under.comp_right, Category.assoc,
      partialBase_blockToNext_assoc, coarseMap_incl]
  · intro s a b hab h
    rw [c.postCellMap_within hab]
    apply Under.UnderMorphism.ext
    simp only [blockToTarget_right, Under.comp_right, blockMap_right_blockToNext_assoc]

/-- The specified whole cocone in `Under X`, with point the original arrow. -/
def postCellCocone : Cocone c.postCellDiagram where
  pt := Under.mk f
  ι :=
    { app := fun a => c.blockToTarget ⟨a.j, a.hj⟩ (c.postCellCut a)
      naturality := fun _ _ h => (postCellMap_toTarget c (leOfHom h)).trans (Category.comp_id _).symm }

@[simp]
lemma postCellCocone_ι_right (a : c.Cells) :
    (c.postCellCocone.ι.app a).right =
      c.blockToNext ⟨a.j, a.hj⟩ (c.postCellCut a) ≫ c.incl.app (Order.succ a.j) := rfl

/-- The actual generator leg into its post-cell vertex. -/
def postCellInclusion (a : c.Cells) : B a.j a.i ⟶ (c.postCellDiagram.obj a).right :=
  let b := c.attachmentBlock ⟨a.j, a.hj⟩
  b.partialCell (b.cellsBefore (c.postCellCut a)) ⟨a.k, b.coe_mem_cellsBefore_succ a.k⟩

/-- The generator leg followed by the block endpoint map is the original
inclusion of the cell into the coarse successor. -/
@[reassoc]
lemma postCellInclusion_blockToNext (a : c.Cells) :
    c.postCellInclusion a ≫ c.blockToNext ⟨a.j, a.hj⟩ (c.postCellCut a) =
      (c.attachCells a.j a.hj).cell a.k := by
  rw [postCellInclusion, blockToNext, AttachCells.wellOrderedDiagram_map]
  exact ((c.attachmentBlock ⟨a.j, a.hj⟩).partialCell_transition_assoc _ _ _).trans
    ((c.attachmentBlock ⟨a.j, a.hj⟩).partialCell_comp_wellOrderedDiagramTopIso a.k)

/-- The original cell inclusion is the specified generator leg followed by the
specified cocone leg. -/
@[reassoc (attr := simp)]
lemma postCellInclusion_comp_cocone (a : c.Cells) :
    c.postCellInclusion a ≫ (c.postCellCocone.ι.app a).right = a.ι := by
  rw [postCellCocone_ι_right]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ c.incl.app (Order.succ a.j)) (c.postCellInclusion_blockToNext a))

end

end HomotopicalAlgebra.RelativeCellComplex
