module

public import HigherToposTheory.Chapter3.MarkedAnodyne
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.WithTerminal.Cone
public import Mathlib.Order.Extension.Well

/-!
# Cell trees and weak saturation

For HTT Lemma A.1.5.6 (April 9, 2017, printed pp. 800–801,
[PDF pp. 818–819](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=818)), colimits
of the restricted tree are computed under its root. Extending the order on the difference
of two lower sets to a well-order gives a transfinite filtration of the canonical inclusion.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HigherToposTheory
namespace CellTree

variable {A : Type w} [PartialOrder A] {D : Type u} [Category.{v} D]

/-- The full subdiagram on a set of vertices. -/
abbrev restrict (F : A ⥤ D) (B : Set A) : B ⥤ D :=
  (show Monotone ((↑) : B → A) from fun _ _ h ↦ h).functor ⋙ F

variable [HasColimitsOfSize.{w,w} D]

/-- The map of colimits induced by inclusion of sets of vertices. -/
noncomputable def inclusion (F : A ⥤ D) {B E : Set A} (h : B ⊆ E) :
    colimit (restrict F B) ⟶ colimit (restrict F E) :=
  colimit.desc (restrict F B) (Cocone.mk _ {
    app := fun a ↦ colimit.ι (restrict F E) ⟨a, h a.property⟩
    naturality := fun a b f ↦ by
      have hle : a.val ≤ b.val := leOfHom f
      change F.map (homOfLE hle) ≫ colimit.ι (restrict F E) ⟨b, h b.property⟩ =
        colimit.ι (restrict F E) ⟨a, h a.property⟩ ≫ 𝟙 _
      rw [Category.comp_id]
      exact colimit.w (restrict F E) (homOfLE hle :
        (⟨a.val, h a.property⟩ : E) ⟶ ⟨b.val, h b.property⟩)
  })

@[reassoc (attr := simp)]
theorem ι_inclusion (F : A ⥤ D) {B E : Set A} (h : B ⊆ E) (a : B) :
    colimit.ι (restrict F B) a ≫ inclusion F h =
      colimit.ι (restrict F E) ⟨a, h a.property⟩ :=
  by unfold inclusion; exact colimit.ι_desc _ _

@[simp]
theorem inclusion_refl (F : A ⥤ D) (B : Set A) :
    inclusion F (Set.Subset.rfl : B ⊆ B) = 𝟙 _ :=
  colimit.hom_ext fun a ↦ by simp

@[reassoc (attr := simp)]
theorem inclusion_comp (F : A ⥤ D) {B E G : Set A} (h : B ⊆ E) (h' : E ⊆ G) :
    inclusion F h ≫ inclusion F h' = inclusion F (h.trans h') :=
  colimit.hom_ext fun a ↦ by simp

/-- The colimit over the strict predecessors maps to the corresponding tree vertex. -/
noncomputable def latchingMap (F : A ⥤ D) (a : A) :
    colimit (restrict F (Set.Iio a)) ⟶ F.obj a :=
  colimit.desc (restrict F (Set.Iio a)) (Cocone.mk _ {
    app := fun b ↦ F.map (homOfLE b.property.le)
    naturality := fun b c f ↦ by
      have hbc : b.val ≤ c.val := leOfHom f
      change F.map (homOfLE hbc) ≫ F.map (homOfLE c.property.le) =
        F.map (homOfLE b.property.le) ≫ 𝟙 _
      rw [Category.comp_id, ← F.map_comp]
      rfl
  })

@[reassoc (attr := simp)]
theorem ι_latchingMap (F : A ⥤ D) (a : A) (b : Set.Iio a) :
    colimit.ι (restrict F (Set.Iio a)) b ≫ latchingMap F a =
      F.map (homOfLE b.property.le) :=
  by unfold latchingMap; exact colimit.ι_desc _ _

end CellTree

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
  {A : Type w} [PartialOrder A] [WellFoundedLT A]

/-- A cell tree indexed by a well-founded poset, with generating arrows in S.
Each vertex is attached by a pushout from the colimit of its strict predecessors
computed under the root. -/
structure CellTree (S : MorphismProperty C) (X : C) (A : Type w)
    [PartialOrder A] [WellFoundedLT A] where
  diagram : A ⥤ Under X
  cellSource (a : A) : C
  cellTarget (a : A) : C
  cell (a : A) : cellSource a ⟶ cellTarget a
  cell_mem (a : A) : S (cell a)
  attach (a : A) : cellSource a ⟶ (colimit (CellTree.restrict diagram (Set.Iio a))).right
  cellMap (a : A) : cellTarget a ⟶ (diagram.obj a).right
  isPushout (a : A) : IsPushout (cell a) (attach a) (cellMap a) (CellTree.latchingMap diagram a).right

namespace CellTree

section AdjoinVertex

variable {D : Type u} [Category.{v} D] [HasColimitsOfSize.{w,w} D]
  (F : A ⥤ D) {B : Set A} (hB : IsLowerSet B) {a : A} (ha : a ∉ B)
  (hpred : Set.Iio a ⊆ B)

omit [WellFoundedLT A] in
include hB ha in
private theorem isPushout_adjoin :
    IsPushout (latchingMap F a) (inclusion F hpred)
      (colimit.ι (restrict F (insert a B)) ⟨a, Set.mem_insert a B⟩)
      (inclusion F (Set.subset_insert a B)) := by
  classical
  have comm :
      latchingMap F a ≫ colimit.ι (restrict F (insert a B)) ⟨a, Set.mem_insert a B⟩ =
      inclusion F hpred ≫ inclusion F (Set.subset_insert a B) := by
    apply colimit.hom_ext
    intro b
    simp only [ι_latchingMap_assoc, ι_inclusion_assoc, ι_inclusion]
    exact colimit.w (restrict F (insert a B)) (homOfLE b.property.le :
      (⟨b.val, Set.mem_insert_of_mem a (hpred b.property)⟩ : (insert a B : Set A)) ⟶
        ⟨a, Set.mem_insert a B⟩)
  let leg (s : PushoutCocone (latchingMap F a) (inclusion F hpred))
      (b : (insert a B : Set A)) : F.obj b.val ⟶ s.pt :=
    if h : b.val = a then eqToHom (congrArg F.obj h) ≫ s.inl
    else colimit.ι (restrict F B) ⟨b, b.property.resolve_left h⟩ ≫ s.inr
  have leg_new (s) : leg s ⟨a, Set.mem_insert a B⟩ = s.inl := by simp [leg]
  have leg_old (s) (b : B) :
      leg s ⟨b, Set.mem_insert_of_mem a b.property⟩ =
        colimit.ι (restrict F B) b ≫ s.inr := by
    have hne : b.val ≠ a := fun h ↦ ha (h ▸ b.property)
    simp only [leg, dite_eq_right hne]
  have pred_compat (s : PushoutCocone (latchingMap F a) (inclusion F hpred))
      (b : Set.Iio a) : F.map (homOfLE b.property.le) ≫ s.inl =
        colimit.ι (restrict F B) ⟨b, hpred b.property⟩ ≫ s.inr := by
    simpa only [ι_latchingMap_assoc, ι_inclusion_assoc] using
      congrArg (colimit.ι (restrict F (Set.Iio a)) b ≫ ·) s.condition
  let desc (s : PushoutCocone (latchingMap F a) (inclusion F hpred)) :
      colimit (restrict F (insert a B)) ⟶ s.pt :=
    colimit.desc (restrict F (insert a B)) (Cocone.mk _ {
      app := leg s
      naturality := fun i j f ↦ by
        have hij : i.val ≤ j.val := leOfHom f
        change F.map (homOfLE hij) ≫ leg s j = leg s i ≫ 𝟙 _
        rw [Category.comp_id]
        rcases Set.mem_insert_iff.mp j.property with hj | hj
        · obtain ⟨i, _⟩ := i
          obtain ⟨j, _⟩ := j
          change j = a at hj
          subst j
          rw [leg_new]
          by_cases h : i = a
          · subst i
            rw [leg_new]
            change F.map (𝟙 a) ≫ s.inl = s.inl
            simp
          · have hip : i ∈ Set.Iio a := lt_of_le_of_ne hij h
            rw [leg_old s ⟨i, hpred hip⟩]
            exact pred_compat s ⟨i, hip⟩
        · have hi := hB hij hj
          rw [leg_old s ⟨i, hi⟩, leg_old s ⟨j, hj⟩]
          exact colimit.w_assoc (restrict F B)
            (homOfLE hij : (⟨i.val, hi⟩ : B) ⟶ ⟨j.val, hj⟩) s.inr
    })
  have ι_desc (s) (b : (insert a B : Set A)) :
      colimit.ι (restrict F (insert a B)) b ≫ desc s = leg s b :=
    colimit.ι_desc _ _
  refine IsPushout.of_isColimit' ⟨comm⟩
    (PushoutCocone.IsColimit.mk _ desc (fun s ↦ (ι_desc s _).trans (leg_new s))
      (fun s ↦ ?_) ?_)
  · apply colimit.hom_ext
    intro b
    rw [ι_inclusion_assoc, ι_desc, leg_old]
  · intro s g hnew hold
    apply colimit.hom_ext
    intro b
    rw [ι_desc]
    rcases Set.mem_insert_iff.mp b.property with hb | hb
    · obtain ⟨b, hb'⟩ := b
      change b = a at hb
      subst b
      rw [leg_new]
      exact hnew
    · rw [leg_old s ⟨b, hb⟩, ← hold, ι_inclusion_assoc]

end AdjoinVertex

section Union

variable {D : Type u} [Category.{v} D] [HasColimitsOfSize.{w,w} D] (F : A ⥤ D)
  {J : Type w} [PartialOrder J] (stage : J → Set A) (hstage : Monotone stage)

private noncomputable def stageDiagram : J ⥤ D where
  obj j := colimit (restrict F (stage j))
  map f := inclusion F (hstage (leOfHom f))
  map_id j := inclusion_refl F (stage j)
  map_comp f g := (inclusion_comp F (hstage (leOfHom f)) (hstage (leOfHom g))).symm

private noncomputable abbrev stageCocone {B : Set A} (h : ∀ j, stage j ⊆ B) :
    Cocone (stageDiagram F stage hstage) where
  pt := colimit (restrict F B)
  ι := {
    app := fun j ↦ inclusion F (h j)
    naturality := fun i j f ↦ by
      change inclusion F (hstage (leOfHom f)) ≫ inclusion F (h j) =
        inclusion F (h i) ≫ 𝟙 _
      simp
  }

private noncomputable def isColimit_stageCocone [IsDirectedOrder J] {B : Set A}
    (h : ∀ j, stage j ⊆ B) (cover : ∀ b : B, ∃ j, b.val ∈ stage j) :
    IsColimit (stageCocone F stage hstage h) := by
  classical
  let index (b : B) := (cover b).choose
  have mem_index (b : B) : b.val ∈ stage (index b) := (cover b).choose_spec
  let leg (s : Cocone (stageDiagram F stage hstage)) {b : A} (j : J)
      (hb : b ∈ stage j) : F.obj b ⟶ s.pt :=
    colimit.ι (restrict F (stage j)) ⟨b, hb⟩ ≫ s.ι.app j
  have leg_eq (s : Cocone (stageDiagram F stage hstage)) {b : A}
      (i j : J) (hi : b ∈ stage i) (hj : b ∈ stage j) : leg s i hi = leg s j hj := by
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have step {l : J} (hl : l ≤ k) (hb : b ∈ stage l) :
        leg s l hb = leg s k (hstage hl hb) := by
      have hw := s.w (homOfLE hl)
      change inclusion F (hstage hl) ≫ s.ι.app k = s.ι.app l at hw
      dsimp only [leg]
      rw [← hw]
      exact ι_inclusion_assoc F (hstage hl) ⟨b, hb⟩ (s.ι.app k)
    exact (step hik hi).trans (step hjk hj).symm
  let desc (s : Cocone (stageDiagram F stage hstage)) :
      colimit (restrict F B) ⟶ s.pt :=
    colimit.desc (restrict F B) (Cocone.mk _ {
      app := fun b ↦ leg s (index b) (mem_index b)
      naturality := fun b c f ↦ by
        have hbc : b.val ≤ c.val := leOfHom f
        change F.map (homOfLE hbc) ≫ leg s (index c) (mem_index c) =
          leg s (index b) (mem_index b) ≫ 𝟙 _
        rw [Category.comp_id]
        obtain ⟨k, hbk, hck⟩ := exists_ge_ge (index b) (index c)
        rw [leg_eq s _ k _ (hstage hbk (mem_index b)),
          leg_eq s _ k _ (hstage hck (mem_index c))]
        exact colimit.w_assoc (restrict F (stage k)) (homOfLE hbc :
          (⟨b.val, hstage hbk (mem_index b)⟩ : stage k) ⟶
            ⟨c.val, hstage hck (mem_index c)⟩) _
    })
  have ι_desc (s : Cocone (stageDiagram F stage hstage)) (b : B) :
      colimit.ι (restrict F B) b ≫ desc s = leg s (index b) (mem_index b) :=
    colimit.ι_desc _ _
  refine IsColimit.mk desc (fun s j ↦ ?_) (fun s f hf ↦ ?_)
  · change inclusion F (h j) ≫ desc s = s.ι.app j
    apply colimit.hom_ext
    intro b
    rw [ι_inclusion_assoc, ι_desc, leg_eq s _ j _ b.property]
  · apply colimit.hom_ext (F := restrict F B)
    intro b
    have hb := hf (index b)
    change inclusion F (h (index b)) ≫ f = s.ι.app (index b) at hb
    rw [ι_desc]
    dsimp only [leg]
    exact (ι_inclusion_assoc F (h (index b)) ⟨b.val, mem_index b⟩ f).symm.trans
      (congrArg (colimit.ι (restrict F (stage (index b))) ⟨b.val, mem_index b⟩ ≫ ·) hb)

end Union

section Filtration

variable (B E : Set A)

private abbrev Stage := WithTop (WellOrderExtension ↥(E \ B))

private instance wellFoundedLT_extension :
    WellFoundedLT (WellOrderExtension ↥(E \ B)) :=
  WellFounded.wellOrderExtension.wellFounded_lt (fun a b : ↥(E \ B) ↦ a < b)

private def position (a : (E \ B : Set A)) : Stage B E :=
  (toWellOrderExtension a : WellOrderExtension ↥(E \ B))

omit [PartialOrder A] [WellFoundedLT A] in
private theorem position_injective : Function.Injective (position B E) :=
  fun _ _ h ↦ toWellOrderExtension.injective (WithTop.coe_injective h)

private theorem position_lt {a b : (E \ B : Set A)} (h : a.val < b.val) :
    position B E a < position B E b :=
  WithTop.coe_lt_coe.mpr (toWellOrderExtension_strictMono h)

private def vertexPrefix (j : Stage B E) : Set A :=
  B ∪ {a | ∃ b : (E \ B : Set A), b.val = a ∧ position B E b < j}

private theorem prefix_mono : Monotone (vertexPrefix B E) := by
  rintro i j hij a (ha | ⟨b, rfl, hb⟩)
  · exact Or.inl ha
  · exact Or.inr ⟨b, rfl, hb.trans_le hij⟩

private theorem prefix_bot [OrderBot (Stage B E)] : vertexPrefix B E ⊥ = B := by
  ext a
  change (a ∈ B ∨ ∃ b : (E \ B : Set A), b.val = a ∧ position B E b < ⊥) ↔ a ∈ B
  simp

private theorem prefix_top (hBE : B ⊆ E) : vertexPrefix B E ⊤ = E := by
  ext a
  constructor
  · rintro (ha | ⟨b, rfl, _⟩)
    · exact hBE ha
    · exact b.property.1
  · intro ha
    by_cases hb : a ∈ B
    · exact Or.inl hb
    · exact Or.inr ⟨⟨a, ha, hb⟩, rfl, WithTop.coe_lt_top _⟩

private theorem predecessors_prefix (hE : IsLowerSet E) (a : (E \ B : Set A)) :
    Set.Iio a.val ⊆ vertexPrefix B E (position B E a) := by
  intro b hb
  by_cases hB : b ∈ B
  · exact Or.inl hB
  · exact Or.inr ⟨⟨b, hE hb.le a.property.1, hB⟩, rfl, position_lt B E hb⟩

private theorem prefix_isLowerSet (hB : IsLowerSet B) (hE : IsLowerSet E) (j : Stage B E) :
    IsLowerSet (vertexPrefix B E j) := by
  intro a b hba ha
  rcases ha with ha | ⟨c, rfl, hc⟩
  · exact Or.inl (hB hba ha)
  · rcases eq_or_lt_of_le hba with rfl | hb
    · exact Or.inr ⟨c, rfl, hc⟩
    · exact prefix_mono B E hc.le (predecessors_prefix B E hE c hb)

private theorem not_mem_prefix (a : (E \ B : Set A)) :
    a.val ∉ vertexPrefix B E (position B E a) := by
  rintro (h | ⟨b, hb, hlt⟩)
  · exact a.property.2 h
  · obtain rfl : b = a := Subtype.ext hb
    exact (lt_irrefl _) hlt

private theorem prefix_succ [SuccOrder (Stage B E)] (a : (E \ B : Set A)) :
    vertexPrefix B E (Order.succ (position B E a)) = insert a.val (vertexPrefix B E (position B E a)) := by
  have ha : ¬ IsMax (position B E a) := not_isMax_of_lt (WithTop.coe_lt_top _)
  ext b
  constructor
  · rintro (hb | ⟨c, rfl, hc⟩)
    · exact Set.mem_insert_of_mem _ (Or.inl hb)
    · have hle := (Order.lt_succ_iff_of_not_isMax ha).mp hc
      rcases eq_or_lt_of_le hle with heq | hlt
      · obtain rfl := position_injective B E heq
        exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Or.inr ⟨c, rfl, hlt⟩)
  · rw [Set.mem_insert_iff]
    rintro (rfl | hb)
    · exact Or.inr ⟨a, rfl, Order.lt_succ_of_not_isMax ha⟩
    · exact prefix_mono B E (Order.le_succ _) hb

private theorem prefix_cover [OrderBot (Stage B E)] [SuccOrder (Stage B E)]
    {m : Stage B E} (hm : Order.IsSuccLimit m) (b : vertexPrefix B E m) :
    ∃ j : Set.Iio m, b.val ∈ vertexPrefix B E j.val := by
  rcases b.property with hb | ⟨a, heq, ha⟩
  · exact ⟨⟨⊥, hm.bot_lt⟩, Or.inl hb⟩
  · exact ⟨⟨Order.succ (position B E a), hm.succ_lt ha⟩,
      Or.inr ⟨a, heq, Order.lt_succ_of_not_isMax (not_isMax_of_lt ha)⟩⟩

end Filtration

variable {S : MorphismProperty C} {X : C} (T : CellTree S X A)

private theorem inclusion_congr {B E B' E' : Set A} (hBE : B ⊆ E) (hBE' : B' ⊆ E')
    (hB : B = B') (hE : E = E') :
    weakSaturation.{w} S (inclusion T.diagram hBE).right ↔
      weakSaturation.{w} S (inclusion T.diagram hBE').right := by
  subst B'
  subst E'
  rfl

private theorem step_mem {B : Set A} (hB : IsLowerSet B) {a : A} (ha : a ∉ B)
    (hpred : Set.Iio a ⊆ B) :
    weakSaturation.{w} S (inclusion T.diagram (Set.subset_insert a B)).right := by
  have hpush := (isPushout_adjoin T.diagram hB ha hpred).map (Under.forget X)
  exact (weakSaturation S).of_isPushout ((T.isPushout a).paste_vert hpush).flip
    (le_weakSaturation S _ (T.cell_mem a))

private theorem stageStep_mem {B E : Set A} [SuccOrder (Stage B E)] (hB : IsLowerSet B)
    (hE : IsLowerSet E) (j : Stage B E) (hj : ¬ IsMax j) :
    weakSaturation.{w} S
      (inclusion T.diagram (prefix_mono B E (Order.le_succ j))).right := by
  have hne : j ≠ ⊤ := fun h ↦ hj (h.symm ▸ isMax_top)
  obtain ⟨a, rfl⟩ := WithTop.ne_top_iff_exists.mp hne
  obtain ⟨a, rfl⟩ := toWellOrderExtension.surjective a
  change weakSaturation.{w} S
    (inclusion T.diagram (E := vertexPrefix B E (Order.succ (position B E a))) _).right
  apply (T.inclusion_congr _ (Set.subset_insert a.val _) rfl (prefix_succ B E a)).2
  exact T.step_mem (prefix_isLowerSet B E hB hE _) (not_mem_prefix B E a)
    (predecessors_prefix B E hE a)

private theorem stageContinuous (B E : Set A) [OrderBot (Stage B E)] [SuccOrder (Stage B E)] :
    (stageDiagram T.diagram (vertexPrefix B E) (prefix_mono B E) ⋙
      Under.forget X).IsWellOrderContinuous where
  nonempty_isColimit m hm := by
    have : Nonempty (Set.Iio m) := ⟨⟨⊥, hm.bot_lt⟩⟩
    have : IsConnected (Set.Iio m) := IsFiltered.isConnected _
    let h :
        ∀ j : Set.Iio m, vertexPrefix B E j.val ⊆ vertexPrefix B E m := fun j ↦ prefix_mono B E j.property.le
    let hmono : Monotone (fun j : Set.Iio m ↦ vertexPrefix B E j.val) :=
      fun _ _ h ↦ prefix_mono B E h
    exact ⟨isColimitOfPreserves (Under.forget X)
      (isColimit_stageCocone T.diagram _ hmono h (prefix_cover B E hm))⟩

/-- HTT Lemma A.1.5.6. The canonical colimit map for an inclusion of lower sets
of the indexing poset belongs to the weak saturation of the generating arrows. -/
theorem inclusion_mem_weakSaturation {B E : Set A} (hB : IsLowerSet B) (hE : IsLowerSet E)
    (hBE : B ⊆ E) :
    weakSaturation.{w} S (inclusion T.diagram hBE).right := by
  let := WellFoundedLT.toOrderBot (Stage B E)
  let := SuccOrder.ofLinearWellFoundedLT (Stage B E)
  let F := stageDiagram T.diagram (vertexPrefix B E) (prefix_mono B E) ⋙ Under.forget X
  have h :
      (weakSaturation.{w} S).TransfiniteCompositionOfShape (Stage B E)
        (F.map (homOfLE (bot_le : (⊥ : Stage B E) ≤ ⊤))) := {
    F := F
    isoBot := Iso.refl _
    isWellOrderContinuous := T.stageContinuous B E
    incl := (coconeOfDiagramTerminal isTerminalTop F).ι
    isColimit := colimitOfDiagramTerminal isTerminalTop F
    fac := by
      dsimp [coconeOfDiagramTerminal]
      rw [Category.id_comp]
      rfl
    map_mem := T.stageStep_mem hB hE
  }
  have hm := (weakSaturation.{w} S).transfiniteCompositionsOfShape_le _ _ (h.mem _)
  change weakSaturation.{w} S
    (inclusion T.diagram (prefix_mono B E (bot_le : (⊥ : Stage B E) ≤ ⊤))).right at hm
  exact (T.inclusion_congr _ hBE (prefix_bot B E) (prefix_top B E hBE)).1 hm

/-- The root map to the colimit of the whole tree belongs to the weak saturation. -/
theorem root_mem_weakSaturation :
    weakSaturation.{w} S (colimit (restrict T.diagram Set.univ)).hom := by
  have hm := T.inclusion_mem_weakSaturation (B := ∅) (E := Set.univ)
    (by simp [IsLowerSet]) (by simp [IsLowerSet]) (Set.empty_subset _)
  let E := colimit (restrict T.diagram ∅)
  let p : Under.mk (𝟙 X) ⟶ E := Under.mkIdInitial.to _
  have hp : IsIso p := by
    have hE : IsInitial E := by
      refine IsInitial.ofUniqueHom
        (fun Q ↦ colimit.desc (restrict T.diagram ∅) ⟨Q, {
          app := fun a ↦ a.property.elim
          naturality := fun {a} _ ↦ a.property.elim
        }⟩) (fun Q g ↦ ?_)
      exact colimit.hom_ext fun a ↦ a.property.elim
    have he : p = (Under.mkIdInitial.uniqueUpToIso hE).hom :=
      Under.mkIdInitial.hom_ext _ _
    rw [he]
    infer_instance
  have hp' : IsIso p.right := (Under.forget X).map_isIso p
  have he : p.right ≫ (inclusion T.diagram (Set.empty_subset Set.univ)).right =
      (colimit (restrict T.diagram Set.univ)).hom := by
    rw [Under.mkIdInitial_to_right]
    exact Under.w _
  rw [← he]
  exact ((weakSaturation.{w} S).cancel_left_of_respectsIso p.right _).2 hm

end CellTree
end HigherToposTheory
