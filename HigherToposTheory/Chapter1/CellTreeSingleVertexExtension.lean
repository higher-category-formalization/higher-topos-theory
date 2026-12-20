module

public import HigherToposTheory.Chapter1.CellTreeSaturation

/-!
# Adjoining a vertex to a cell tree

The successor step of HTT Lemma A.1.5.7 (April 9, 2017, printed pp. 801–802,
[PDF pp. 819–820](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=819)).
The chosen lower support and the factorization of the attaching map are inputs.
-/

@[expose] public section

open CategoryTheory Limits

universe w v u

namespace HigherToposTheory.CellTree

variable {A : Type w} [PartialOrder A]

/-- The old vertices together with a new vertex whose strict predecessors are the lower set K. -/
inductive ExtensionVertex (K : LowerSet A)
  | old (a : A)
  | new

namespace ExtensionVertex

variable {K : LowerSet A}

instance : PartialOrder (ExtensionVertex K) where
  le
    | .old a, .old b => a ≤ b
    | .old a, .new => a ∈ K.carrier
    | .new, .old _ => False
    | .new, .new => True
  le_refl
    | .old a => le_refl a
    | .new => trivial
  le_trans
    | .old _, .old _, .old _, h, h' => h.trans h'
    | .old _, .old _, .new, h, h' => K.lower' h h'
    | .old _, .new, .new, h, _ => h
    | .new, .new, .new, _, _ => trivial
  le_antisymm
    | .old _, .old _, h, h' => congrArg old (le_antisymm h h')
    | .new, .new, _, _ => rfl

@[simp] theorem old_le_old {a b : A} :
    (old a : ExtensionVertex K) ≤ old b ↔ a ≤ b := Iff.rfl

@[simp] theorem old_lt_old {a b : A} :
    (old a : ExtensionVertex K) < old b ↔ a < b := by
  simp only [lt_iff_le_not_ge, old_le_old]

@[simp] theorem old_le_new {a : A} :
    (old a : ExtensionVertex K) ≤ new ↔ a ∈ K.carrier := Iff.rfl

@[simp] theorem not_new_le_old (a : A) : ¬ (new : ExtensionVertex K) ≤ old a := id

@[simp] theorem old_lt_new {a : A} :
    (old a : ExtensionVertex K) < new ↔ a ∈ K.carrier :=
  lt_iff_le_not_ge.trans (and_iff_left_of_imp fun _ ↦ not_new_le_old a)

private theorem old_acc {a : A} (h : Acc (· < ·) a) :
    Acc (· < ·) (old a : ExtensionVertex K) := by
  induction h with
  | intro a _ ih =>
    refine ⟨_, fun b hb ↦ ?_⟩
    cases b with
    | old b => exact ih b (old_lt_old.mp hb)
    | new => exact (not_new_le_old (K := K) a hb.le).elim

instance [WellFoundedLT A] : WellFoundedLT (ExtensionVertex K) :=
  ⟨fun
    | .old a => old_acc (wellFounded_lt.apply a)
    | .new => ⟨_, fun
      | .old a, _ => old_acc (wellFounded_lt.apply a)
      | .new, h => (lt_irrefl _ h).elim⟩⟩

/-- The order of the strict predecessors of the new vertex is exactly the support order. -/
def newPredecessors (K : LowerSet A) :
    K.carrier ≃o Set.Iio (new : ExtensionVertex K) where
  toFun a := ⟨old a, old_lt_new.mpr a.property⟩
  invFun
    | ⟨.old a, ha⟩ => ⟨a, old_lt_new.mp ha⟩
    | ⟨.new, ha⟩ => (lt_irrefl (new : ExtensionVertex K) ha).elim
  left_inv _ := rfl
  right_inv
    | ⟨.old _, _⟩ => rfl
    | ⟨.new, ha⟩ => (lt_irrefl (new : ExtensionVertex K) ha).elim
  map_rel_iff' := Iff.rfl

private def oldPredecessors (K : LowerSet A) (a : A) :
    Set.Iio a ≃o Set.Iio (old (K := K) a) where
  toFun b := ⟨old (K := K) b, (old_lt_old (K := K)).mpr b.property⟩
  invFun
    | ⟨.old b, hb⟩ => ⟨b, (old_lt_old (K := K)).mp hb⟩
    | ⟨.new, hb⟩ => (not_new_le_old (K := K) a hb.le).elim
  left_inv _ := rfl
  right_inv
    | ⟨.old _, _⟩ => rfl
    | ⟨.new, hb⟩ => (not_new_le_old (K := K) a hb.le).elim
  map_rel_iff' := Iff.rfl

end ExtensionVertex

open ExtensionVertex

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
  {X U V : C} {S : MorphismProperty C} {f : U ⟶ V}

section Diagram

variable (K : LowerSet A) (F : A ⥤ Under X) (i : U ⟶ (colimit (restrict F K.carrier)).right)
  [HasPushout f i]

/-- The extended diagram with the old maps and the pushout legs on arrows into the new vertex. -/
noncomputable def extendDiagram : ExtensionVertex K ⥤ Under X := by
  let obj : ExtensionVertex K → Under X
    | .old a => F.obj a
    | .new => Under.mk ((colimit (restrict F K.carrier)).hom ≫ pushout.inr f i)
  let map : ∀ {a b : ExtensionVertex K}, a ≤ b → (obj a ⟶ obj b)
    | .old _, .old _, h => F.map (homOfLE h)
    | .old a, .new, h =>
      colimit.ι (restrict F K.carrier) ⟨a, h⟩ ≫ Under.homMk (pushout.inr f i)
    | .new, .old _, h => h.elim
    | .new, .new, _ => 𝟙 _
  refine { obj := obj, map := fun g ↦ map (leOfHom g), map_id := ?_, map_comp := ?_ }
  · intro a
    cases a with
    | old a => exact F.map_id a
    | new => rfl
  · intro a b c g h
    cases a <;> cases b <;> cases c
    · exact F.map_comp _ _
    · rename_i a b
      have hb : b ∈ K.carrier := leOfHom h
      have hab : a ≤ b := leOfHom g
      exact (colimit.w_assoc (restrict F K.carrier)
        (homOfLE hab : (⟨a, K.lower' hab hb⟩ : K.carrier) ⟶ ⟨b, hb⟩) _).symm
    · exact (not_new_le_old _ (leOfHom h)).elim
    · exact (Category.comp_id _).symm
    · exact (not_new_le_old _ (leOfHom g)).elim
    · exact (not_new_le_old _ (leOfHom g)).elim
    · exact (not_new_le_old _ (leOfHom h)).elim
    · exact (Category.comp_id _).symm

/-- The old latching object is canonically preserved by the extension. -/
@[no_expose] noncomputable def oldLatchingIso (a : A) :
    colimit (restrict F (Set.Iio a)) ≅
      colimit (restrict (extendDiagram K F (f := f) i) (Set.Iio (.old a))) :=
  HasColimit.isoOfEquivalence (oldPredecessors K a).equivalence
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
      exact (Category.comp_id _).trans (Category.id_comp _).symm))

/-- The actual colimit over the support identifies with the new latching object. -/
@[no_expose] noncomputable def extensionSupportIso :
    colimit (restrict F K.carrier) ≅
      colimit (restrict (extendDiagram K F (f := f) i) (Set.Iio .new)) :=
  HasColimit.isoOfEquivalence (newPredecessors K).equivalence
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
      exact (Category.comp_id _).trans (Category.id_comp _).symm))

@[reassoc (attr := simp)]
theorem ι_extensionSupportIso_hom (b : K.carrier) :
    colimit.ι (restrict F K.carrier) b ≫ (extensionSupportIso K F (f := f) i).hom =
      colimit.ι (restrict (extendDiagram K F (f := f) i) (Set.Iio .new))
        (newPredecessors K b) := by
  rw [extensionSupportIso, HasColimit.ι_isoOfEquivalence_hom]
  exact Category.id_comp _

/-- The reindexing of the old latching object respects the actual latching map. -/
@[reassoc (attr := simp)]
theorem oldLatchingIso_hom_comp (a : A) :
    (oldLatchingIso K F (f := f) i a).hom ≫ latchingMap (extendDiagram K F (f := f) i) (.old a) =
      latchingMap F a := by
  apply colimit.hom_ext
  intro b
  rw [← Category.assoc, oldLatchingIso, HasColimit.ι_isoOfEquivalence_hom]
  change (𝟙 _ ≫ colimit.ι _ (oldPredecessors K a b)) ≫ latchingMap _ _ = _
  rw [Category.id_comp]
  exact (ι_latchingMap (extendDiagram K F (f := f) i) (.old a) (oldPredecessors K a b)).trans
    (ι_latchingMap F a b).symm

private theorem extensionSupportIso_hom_comp :
    (extensionSupportIso K F (f := f) i).hom ≫ latchingMap (extendDiagram K F (f := f) i) .new =
      Under.homMk (pushout.inr f i) := by
  apply colimit.hom_ext
  intro a
  exact (ι_extensionSupportIso_hom_assoc K F i a _).trans
    (ι_latchingMap (extendDiagram K F (f := f) i) .new (newPredecessors K a))

@[reassoc (attr := simp)]
theorem extensionSupportIso_hom_latchingMap_right :
    (extensionSupportIso K F (f := f) i).hom.right ≫
      (latchingMap (extendDiagram K F (f := f) i) .new).right = pushout.inr f i :=
  congrArg Under.Hom.right (extensionSupportIso_hom_comp K F (f := f) i)

end Diagram

section Extension

variable [WellFoundedLT A] (T : CellTree S X A) (K : LowerSet A)
  (f : U ⟶ V) (hf : S f) (i : U ⟶ (colimit (restrict T.diagram K.carrier)).right)
  [HasPushout f i]

/-- Adjoin a vertex with support K by pushing out the chosen generator along i. -/
noncomputable def extendVertex : CellTree S X (ExtensionVertex K) where
  diagram := extendDiagram K T.diagram (f := f) i
  cellSource
    | .old a => T.cellSource a
    | .new => U
  cellTarget
    | .old a => T.cellTarget a
    | .new => V
  cell
    | .old a => T.cell a
    | .new => f
  cell_mem
    | .old a => T.cell_mem a
    | .new => hf
  attach
    | .old a => T.attach a ≫ (oldLatchingIso K T.diagram (f := f) i a).hom.right
    | .new => i ≫ (extensionSupportIso K T.diagram (f := f) i).hom.right
  cellMap
    | .old a => T.cellMap a
    | .new => pushout.inl f i
  isPushout
    | .old a =>
      (T.isPushout a).of_iso (Iso.refl _) (Iso.refl _)
        ((Under.forget X).mapIso (oldLatchingIso K T.diagram (f := f) i a)) (Iso.refl _)
        (by simp) (by simp)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans
          (congrArg Under.Hom.right (oldLatchingIso_hom_comp K T.diagram (f := f) i a)).symm)
    | .new =>
      (IsPushout.of_hasPushout f i).of_iso (Iso.refl _) (Iso.refl _)
        ((Under.forget X).mapIso (extensionSupportIso K T.diagram (f := f) i)) (Iso.refl _)
        (by simp) (by simp)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans
          (extensionSupportIso_hom_latchingMap_right K T.diagram (f := f) i).symm)

section Comparison

variable {B : Type w} [PartialOrder B] [WellFoundedLT B] (original : CellTree S X B) (a : B)

-- The new cell uses the original generator, so both sides of the comparison use the same arrow.
variable (j : original.cellSource a ⟶ (colimit (restrict T.diagram K.carrier)).right)
  [HasPushout (original.cell a) j]
  (c : colimit (restrict T.diagram K.carrier) ⟶
    colimit (restrict original.diagram (Set.Iio a)))
  (factor : j ≫ c.right = original.attach a)

local notation "E₊" => T.extendVertex K (original.cell a) (original.cell_mem a) j
local notation "e₊" => extensionSupportIso K T.diagram (f := original.cell a) j

include factor in
private theorem extension_factor :
    (E₊).attach .new ≫ ((e₊).inv ≫ c).right = original.attach a := by
  change (j ≫ (e₊).hom.right) ≫ (e₊).inv.right ≫ c.right = _
  rw [Category.assoc, Under.hom_right_inv_right_assoc, factor]

include factor in
private theorem extension_desc_condition :
    (E₊).cell .new ≫ original.cellMap a =
      (E₊).attach .new ≫ ((e₊).inv ≫ c).right ≫
        (latchingMap original.diagram a).right := by
  calc
    original.cell a ≫ original.cellMap a =
        original.attach a ≫ (latchingMap original.diagram a).right := (original.isPushout a).w
    _ = _ := (congrArg (· ≫ (latchingMap original.diagram a).right)
      (extension_factor T K original a j c factor).symm).trans (Category.assoc _ _ _)

/-- The map to the original vertex induced by the supplied attaching-map factorization. -/
@[no_expose] noncomputable def extensionComparison :
    (E₊).diagram.obj .new ⟶ original.diagram.obj a := by
  let latchingComparison := (e₊).inv ≫ c
  let desc := ((E₊).isPushout .new).desc (original.cellMap a)
    (latchingComparison.right ≫ (latchingMap original.diagram a).right)
    (extension_desc_condition T K original a j c factor)
  refine Under.homMk desc ?_
  rw [← Under.w (latchingMap (E₊).diagram .new), Category.assoc]
  exact (congrArg (_ ≫ ·) (((E₊).isPushout .new).inr_desc _ _ _)).trans
    (Under.w (latchingComparison ≫ latchingMap original.diagram a))

@[reassoc (attr := simp)]
theorem cellMap_extensionComparison_right :
    (E₊).cellMap .new ≫ (T.extensionComparison K original a j c factor).right =
      original.cellMap a :=
  ((E₊).isPushout .new).inl_desc _ _ _

/-- The comparison square on the actual latching maps is a pushout. -/
theorem isPushout_extensionComparison :
    IsPushout (latchingMap (E₊).diagram .new) ((e₊).inv ≫ c)
      (T.extensionComparison K original a j c factor) (latchingMap original.diagram a) := by
  apply IsPushout.of_map_of_faithful (Under.forget X)
  change IsPushout (latchingMap (E₊).diagram .new).right ((e₊).inv ≫ c).right
    (T.extensionComparison K original a j c factor).right (latchingMap original.diagram a).right
  refine IsPushout.of_top ?_ (((E₊).isPushout .new).inr_desc _ _ _) ((E₊).isPushout .new)
  rw [extension_factor T K original a j c factor, cellMap_extensionComparison_right]
  exact original.isPushout a

end Comparison

end Extension

end HigherToposTheory.CellTree
