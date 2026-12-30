module
public import HigherToposTheory.Chapter1.WalkingCellPresentation
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGenerators

/-! # Walking-arrow pushouts and finite cell presentations

The square is a pushout in the actual ordinary category of enriched
categories, using the Book's existing maps, including when a source is initial.
This does not assert that an arbitrary presentation of a category can be
normalized to a finite one, or that every strict pushout is a homotopy pushout. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel
open HigherToposTheory.EnrichedModel.WalkingArrow

namespace HigherToposTheory.WalkingCellPresentation
universe o v u
variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasInitial V]
  [∀ A : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft A)]
  [∀ A : V, PreservesColimit (Functor.empty.{0} V) (tensorRight A)]
attribute [local instance] enrichedCategory

/-- The walking-arrow construction preserves and reflects an actual pushout;
the corners and legs on the right are exactly the Book declarations. -/
theorem isPushout_iff {S A B P : V} (i : S ⟶ A) (j : S ⟶ B)
    (l : A ⟶ P) (r : B ⟶ P) :
    IsPushout i j l r ↔ IsPushout (walkingArrowMap.{o} i) (walkingArrowMap j)
      (walkingArrowMap l) (walkingArrowMap r) := by
  constructor
  · intro h
    have filler (c : PushoutCocone (walkingArrowMap.{o} i) (walkingArrowMap j)) :
        ∃! f : walkingArrow P ⟶ c.pt, walkingArrowMap l ≫ f = c.inl ∧
          walkingArrowMap r ≫ f = c.inr :=
      universal h c.inl c.inr c.condition
    exact ⟨⟨map_square h.w⟩, ⟨PushoutCocone.IsColimit.mk _
      (fun c ↦ (filler c).exists.choose)
      (fun c ↦ (filler c).exists.choose_spec.1)
      (fun c ↦ (filler c).exists.choose_spec.2)
      (fun c f hl hr ↦ (filler c).unique ⟨hl,hr⟩ (filler c).exists.choose_spec)⟩⟩
  · intro h
    apply reflects.{o} h.w
    intro T a b e
    have c : walkingArrowMap.{o} i ≫ walkingArrowMap a =
        walkingArrowMap j ≫ walkingArrowMap b := map_square e
    refine ⟨h.desc (walkingArrowMap a) (walkingArrowMap b) c, ⟨h.inl_desc .., h.inr_desc ..⟩, ?_⟩
    rintro f ⟨hf,hg⟩
    let fq : walkingArrow.{o} P ⟶ walkingArrow T := f
    change walkingArrowMap l ≫ fq = walkingArrowMap a at hf
    change walkingArrowMap r ≫ fq = walkingArrowMap b at hg
    change fq = h.desc (walkingArrowMap a) (walkingArrowMap b) c
    exact h.hom_ext (hf.trans (h.inl_desc _ _ c).symm) (hg.trans (h.inr_desc _ _ c).symm)

/-- A finite sequence of specified parameter-attachment squares (length zero
is allowed). The parameter at stage i+1 is the indicated target, not a replacement
by an abstractly isomorphic colimit. -/
structure CellDiagram (V : Type u) [Category.{v} V] (n : ℕ) where
  stage : Fin (n+1) → V
  boundary : Fin n → V
  cell : Fin n → V
  attach : ∀ a : Fin n, boundary a ⟶ stage a.castSucc
  inclusion : ∀ a : Fin n, boundary a ⟶ cell a
  old : ∀ a : Fin n, stage a.castSucc ⟶ stage a.succ
  newCell : ∀ a : Fin n, cell a ⟶ stage a.succ

/-- The whole specified diagram is a cell presentation exactly when its
two-object enrichment is. This includes the first/last stages and imposes
no inclusivity/cofibrancy hypothesis on the parameter maps. -/
theorem finite_cell_diagram_iff {n : ℕ} (D : CellDiagram V n) :
    (∀ a, IsPushout (D.attach a) (D.inclusion a) (D.old a) (D.newCell a)) ↔
    (∀ a, IsPushout (walkingArrowMap.{o} (D.attach a)) (walkingArrowMap (D.inclusion a))
      (walkingArrowMap (D.old a)) (walkingArrowMap (D.newCell a))) :=
  forall_congr' fun _ ↦ isPushout_iff _ _ _ _

end HigherToposTheory.WalkingCellPresentation
