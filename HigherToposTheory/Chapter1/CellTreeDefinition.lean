module

public import HigherToposTheory.Chapter1.LinearCellTrees
public import Mathlib.Order.Minimal

/-!
# The definition of a tree of cells

[HTT Definition A.1.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=817)
(April 9, 2017, printed pp. 799–800).

`CellTree S X A` has the root `X` and the well-founded index `A` as parameters. Its fields are the
diagram `A ⥤ Under X` and, for each vertex, a pushout square attaching a member of `S` to the
colimit of the strict predecessors. That colimit is formed under the root, as in
[Notation A.1.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=818). In particular it is
the root itself at a minimal vertex, and not the initial object.

The structure uses chosen colimits. Below we pass between it and the squares over any
colimits of the strict predecessors. The κ-good trees of printed p. 800 are
`CellTree.IsKappaGood`.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HigherToposTheory

/-- Clause (2) of HTT A.1.5.1: the order is well-founded exactly when every nonempty subset
has a minimal element. -/
theorem wellFoundedLT_iff_exists_minimal {A : Type*} [PartialOrder A] :
    WellFoundedLT A ↔ ∀ B : Set A, B.Nonempty → ∃ a, Minimal (· ∈ B) a := by
  rw [WellFoundedLT, WellFounded.wellFounded_iff_has_min]
  refine forall₂_congr fun B _ ↦ exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  exact forall₂_congr fun b _ ↦ ⟨fun h hb ↦ by_contra fun hab ↦ h (lt_of_le_not_ge hb hab),
    fun h hb ↦ hb.not_ge (h hb.le)⟩

namespace CellTree

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C]
  {A : Type w} [PartialOrder A] {S : MorphismProperty C} {X : C}

/-- The chosen colimit of the strict predecessors, compared with any other colimit. -/
noncomputable def predecessorIso (F : A ⥤ Under X) (a : A)
    {s : Cocone (earlierStages F a)} (hs : IsColimit s) :
    colimit (restrict F (Set.Iio a)) ≅ s.pt :=
  (colimit.isColimit (earlierStages F a)).coconePointUniqueUpToIso hs

@[reassoc]
theorem predecessorIso_hom_desc (F : A ⥤ Under X) (a : A)
    {s : Cocone (earlierStages F a)} (hs : IsColimit s) :
    (predecessorIso F a hs).hom ≫ hs.desc ((Set.principalSegIio a).cocone F) =
      latchingMap F a := by
  refine ((colimit.isColimit (earlierStages F a)).coconePointUniqueUpToIso_hom_desc hs).trans ?_
  apply colimit.hom_ext
  intro b
  simp [Set.principalSegIio]

variable [WellFoundedLT A]

/-- Clause (4) of HTT A.1.5.1 for a tree and any colimit of the strict predecessors of a
vertex under the root: the vertex is the pushout of the cell along its attaching map. -/
theorem isPushout_of_isColimit (T : CellTree S X A) (a : A)
    {s : Cocone (earlierStages T.diagram a)} (hs : IsColimit s) :
    IsPushout (T.cell a) (T.attach a ≫ (predecessorIso T.diagram a hs).hom.right) (T.cellMap a)
      (hs.desc ((Set.principalSegIio a).cocone T.diagram)).right := by
  refine (T.isPushout a).of_iso (Iso.refl _) (Iso.refl _)
    ((Under.forget X).mapIso (predecessorIso T.diagram a hs)) (Iso.refl _) (by simp) (by simp)
    (by simp) ?_
  exact (Category.comp_id _).trans
    (congrArg CommaMorphism.right (predecessorIso_hom_desc T.diagram a hs)).symm

/-- A tree from the data of HTT A.1.5.1, with the pushout squares given over any colimits of the
strict predecessors under the root. -/
noncomputable def ofSquares (F : A ⥤ Under X) (s : ∀ a, Cocone (earlierStages F a))
    (hs : ∀ a, IsColimit (s a)) {B D : A → C} (f : ∀ a, B a ⟶ D a) (hf : ∀ a, S (f a))
    (b : ∀ a, B a ⟶ (s a).pt.right) (d : ∀ a, D a ⟶ (F.obj a).right)
    (sq : ∀ a, IsPushout (f a) (b a) (d a)
      ((hs a).desc ((Set.principalSegIio a).cocone F)).right) : CellTree S X A where
  diagram := F
  cellSource := B
  cellTarget := D
  cell := f
  cell_mem := hf
  attach a := b a ≫ (predecessorIso F a (hs a)).inv.right
  cellMap := d
  isPushout a := by
    refine (sq a).of_iso (Iso.refl _) (Iso.refl _)
      ((Under.forget X).mapIso (predecessorIso F a (hs a)).symm) (Iso.refl _) (by simp) (by simp)
      (by simp) ?_
    refine (Category.comp_id _).trans ?_
    exact congrArg CommaMorphism.right
      ((Iso.eq_inv_comp _).2 (predecessorIso_hom_desc F a (hs a)))

/-- The attaching maps of the constructed tree are the given ones. -/
@[reassoc]
theorem ofSquares_attach (F : A ⥤ Under X) (s : ∀ a, Cocone (earlierStages F a))
    (hs : ∀ a, IsColimit (s a)) {B D : A → C} (f : ∀ a, B a ⟶ D a) (hf : ∀ a, S (f a))
    (b : ∀ a, B a ⟶ (s a).pt.right) (d : ∀ a, D a ⟶ (F.obj a).right)
    (sq : ∀ a, IsPushout (f a) (b a) (d a)
      ((hs a).desc ((Set.principalSegIio a).cocone F)).right) (a : A) :
    (ofSquares F s hs f hf b d sq).attach a ≫ (predecessorIso F a (hs a)).hom.right = b a := by
  change (b a ≫ (predecessorIso F a (hs a)).inv.right) ≫ (predecessorIso F a (hs a)).hom.right = _
  rw [Category.assoc, ← Under.comp_right, Iso.inv_hom_id]
  exact Category.comp_id _

/-- At a minimal vertex the colimit of the strict predecessors is the root, so the cell is
attached to the root. -/
theorem exists_isPushout_of_isMin (T : CellTree S X A) {a : A} (ha : IsMin a) :
    ∃ b : T.cellSource a ⟶ X, IsPushout (T.cell a) b (T.cellMap a) (T.diagram.obj a).hom := by
  have : IsEmpty (Set.Iio a) := ⟨fun b ↦ ha.not_lt b.property⟩
  let s : Cocone (earlierStages T.diagram a) :=
    { pt := Under.mk (𝟙 X)
      ι.app b := isEmptyElim b
      ι.naturality b := isEmptyElim b }
  let hs : IsColimit s :=
    { desc t := Under.mkIdInitial.to t.pt
      fac _ b := isEmptyElim b
      uniq _ _ _ := Under.mkIdInitial.hom_ext _ _ }
  have h := T.isPushout_of_isColimit a hs
  have hd : (hs.desc ((Set.principalSegIio a).cocone T.diagram)).right =
      (T.diagram.obj a).hom := by
    simpa [s] using Under.w (hs.desc ((Set.principalSegIio a).cocone T.diagram))
  exact ⟨_, hd ▸ h⟩

end CellTree

end HigherToposTheory
