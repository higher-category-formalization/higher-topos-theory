module

public import HigherToposTheory.Chapter1.SimplicialEnrichedEquivalenceCore
public import HigherToposTheory.Chapter5.OrdinarySiftedCategories
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Products.Basic

/-!
# A moving witness for the simplicial-enriched equivalence core

The hom simplicial monoid is the nerve of the groupoid of pairs `(m, b)` of a natural number and
a Boolean value, with a unique arrow between pairs of the same rank. This is the nerve of
`Discrete ℕ × Codiscrete Bool`. The multiplication is `(m, b) (n, c) = (m + n, b && c)` with unit
`(0, true)`, applied degreewise. Its components are the ranks, and only rank `0` is invertible.

* The vertex `(0, false)` has no strict inverse, but it lies in the core, together with the
  nondegenerate edge from `(0, false)` to `(0, true)`.
* The vertex `(1, true)` is not in the core.
* In the nerve, the edge of `(0, false)` is an equivalence, but `(0, false)` is not an isomorphism
  of the underlying ordinary category.

Adapted from [Yonoha's checked moving fixture](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4109#issuecomment-8027980598)
on Hub #4109.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.SimplicialEnrichedEquivalenceCore
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

namespace SimplicialEnrichedEquivalenceCoreExamples

/-- A natural rank with a Boolean tag. -/
structure Label where
  rank : ℕ
  tag : Bool
  deriving DecidableEq

/-- The groupoid with a unique arrow between labels of the same rank. -/
instance : Groupoid Label where
  Hom a b := PLift (a.rank = b.rank)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp := by intros; apply Subsingleton.elim
  comp_id := by intros; apply Subsingleton.elim
  assoc := by intros; apply Subsingleton.elim
  inv f := ⟨f.down.symm⟩
  inv_comp := by intros; apply Subsingleton.elim
  comp_inv := by intros; apply Subsingleton.elim

instance : Quiver.IsThin Label := fun _ _ => inferInstanceAs (Subsingleton (PLift (_ = _)))

/-- The unit label. -/
def oneLabel : Label := ⟨0, true⟩

/-- The product of labels. -/
def prodLabel (a b : Label) : Label := ⟨a.rank + b.rank, a.tag && b.tag⟩

theorem prodLabel_one (a : Label) : prodLabel a oneLabel = a := by
  cases a
  simp [prodLabel, oneLabel]

theorem one_prodLabel (a : Label) : prodLabel oneLabel a = a := by
  cases a
  simp [prodLabel, oneLabel]

theorem prodLabel_assoc (a b c : Label) :
    prodLabel (prodLabel a b) c = prodLabel a (prodLabel b c) := by
  cases a; cases b; cases c
  simp [prodLabel, Nat.add_assoc, Bool.and_assoc]

/-- The product of labels as a functor. -/
def prodFunctor : Label × Label ⥤ Label where
  obj p := prodLabel p.1 p.2
  map f := ⟨congrArg₂ Nat.add f.1.down f.2.down⟩
  map_id := by intros; apply Subsingleton.elim
  map_comp := by intros; apply Subsingleton.elim

/-- The hom simplicial monoid. -/
abbrev M : SSet.{0} := nerve Label

/-- The vertex of a label. -/
def vertex (a : Label) : M _⦋0⦌ := nerveEquiv.symm a

/-- The unit of the simplicial monoid. -/
def eta : 𝟙_ SSet ⟶ M := SSet.const (vertex oneLabel)

/-- The degreewise multiplication of the simplicial monoid. -/
def mul : M ⊗ M ⟶ M where
  app _ := ↾fun p => (p.1.prod' p.2) ⋙ prodFunctor
  naturality := by
    intro Δ Δ' f
    apply ConcreteCategory.hom_ext
    intro p
    apply nerve.ext_of_isThin
    funext i
    rfl

/-- The one-object simplicial category with hom simplicial monoid `M`. -/
instance enrichment : EnrichedCategory SSet.{0} PUnit.{1} where
  Hom _ _ := M
  id _ := eta
  comp _ _ _ := mul
  id_comp := by
    intro X Y
    apply SSet.hom_ext
    intro Δ
    apply ConcreteCategory.hom_ext
    intro a
    apply nerve.ext_of_isThin
    funext i
    change prodLabel oneLabel (a.obj i) = a.obj i
    exact one_prodLabel _
  comp_id := by
    intro X Y
    apply SSet.hom_ext
    intro Δ
    apply ConcreteCategory.hom_ext
    intro a
    apply nerve.ext_of_isThin
    funext i
    change prodLabel (a.obj i) oneLabel = a.obj i
    exact prodLabel_one _
  assoc := by
    intro W X Y Z
    apply SSet.hom_ext
    intro Δ
    apply ConcreteCategory.hom_ext
    intro a
    apply nerve.ext_of_isThin
    funext i
    change prodLabel (prodLabel (a.1.obj i) (a.2.1.obj i)) (a.2.2.obj i) =
      prodLabel (a.1.obj i) (prodLabel (a.2.1.obj i) (a.2.2.obj i))
    exact prodLabel_assoc _ _ _

/-- The one object. -/
abbrev star : PUnit.{1} := PUnit.unit

theorem eComp_vertex (a b : Label) :
    (eComp SSet star star star).app (op ⦋0⦌) (vertex a, vertex b) = vertex (prodLabel a b) :=
  ComposableArrows.ext₀ rfl

theorem eId_vertex : (eId SSet star).app (op ⦋0⦌) PUnit.unit = vertex oneLabel :=
  ComposableArrows.ext₀ rfl

/-- The rank of a component. -/
def componentRank : π₀ M → ℕ :=
  π₀.lift (fun x => (nerveEquiv x).rank) (fun _ _ e => (nerve.homEquiv e).down)

/-- The class of a label in the component category. -/
abbrev cls (a : Label) : of.{0} star ⟶ of.{0} star :=
  homMk (C := PUnit.{1}) (x := star) (y := star) (vertex a)

/-- The rank of an arrow of the component category. -/
def classRank (f : of.{0} star ⟶ of.{0} star) : ℕ := componentRank f

theorem classRank_cls (a : Label) : classRank (cls a) = a.rank := rfl

theorem cls_surjective (f : of.{0} star ⟶ of.{0} star) : ∃ a, cls a = f := by
  obtain ⟨v, rfl⟩ := homMk_surjective _ _ f
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
  exact ⟨a, rfl⟩

theorem cls_comp (a b : Label) : cls a ≫ cls b = cls (prodLabel a b) := by
  rw [homMk_comp]
  exact congrArg π₀.mk (eComp_vertex a b)

theorem cls_one : cls oneLabel = 𝟙 _ := by
  rw [← homMk_id]
  exact congrArg π₀.mk eId_vertex.symm

theorem classRank_comp (f g : of.{0} star ⟶ of.{0} star) :
    classRank (f ≫ g) = classRank f + classRank g := by
  obtain ⟨a, rfl⟩ := cls_surjective f
  obtain ⟨b, rfl⟩ := cls_surjective g
  rw [cls_comp]
  rfl

theorem classRank_id : classRank (𝟙 (of.{0} star)) = 0 := by
  rw [← cls_one]
  rfl

/-- Labels of the same rank have the same class. -/
theorem cls_eq (a b : Label) (h : a.rank = b.rank) : cls a = cls b :=
  π₀.sound (nerve.edgeMk (show a ⟶ b from ⟨h⟩))

/-- A class is an isomorphism exactly when its rank is zero. -/
theorem isIso_iff_classRank_eq_zero (f : of.{0} star ⟶ of.{0} star) :
    IsIso f ↔ classRank f = 0 := by
  constructor
  · intro _
    have h := congrArg classRank (IsIso.hom_inv_id f)
    rw [classRank_comp, classRank_id] at h
    omega
  · intro h
    obtain ⟨a, rfl⟩ := cls_surjective f
    rw [cls_eq a oneLabel h, cls_one]
    infer_instance

/-- The vertex `(0, false)` has no strict inverse. -/
theorem zero_false_not_strictly_invertible (b : Label) :
    (eComp SSet star star star).app (op ⦋0⦌) (vertex ⟨0, false⟩, vertex b) ≠ vertex oneLabel := by
  rw [eComp_vertex]
  intro h
  have := congrArg (fun x => (nerveEquiv x).tag) h
  simp [prodLabel, oneLabel, vertex] at this

/-- The vertex `(0, false)` is in the core. -/
theorem zero_false_mem_selected :
    vertex ⟨0, false⟩ ∈ (selected star star).obj (op ⦋0⦌) := by
  rw [mem_selected_obj_zero_iff]
  exact (isIso_iff_classRank_eq_zero (cls _)).2 rfl

/-- The vertex `(1, true)` is not in the core. -/
theorem one_true_not_mem_selected :
    vertex ⟨1, true⟩ ∉ (selected star star).obj (op ⦋0⦌) := by
  rw [mem_selected_obj_zero_iff]
  exact fun h => Nat.one_ne_zero ((isIso_iff_classRank_eq_zero (cls _)).1 h)

/-- The edge from `(0, false)` to `(0, true)`. -/
def movingEdge : M _⦋1⦌ := (nerve.edgeMk (show (⟨0, false⟩ : Label) ⟶ ⟨0, true⟩ from ⟨rfl⟩)).edge

theorem movingEdge_mem_selected : movingEdge ∈ (selected star star).obj (op ⦋1⦌) := by
  refine (mem_selected_iff (x := star) (y := star) (n := ⦋1⦌) movingEdge (SimplexCategory.δ 1)).2 ?_
  exact (isIso_iff_classRank_eq_zero _).2 rfl

/-- The moving edge as a 1-simplex of the mapping simplicial set of the core. -/
def coreMovingEdge : ((Core.of star : Core PUnit.{1}) ⟶[SSet] Core.of star) _⦋1⦌ :=
  ⟨movingEdge, movingEdge_mem_selected⟩

/-- The moving edge in the core is not degenerate. -/
theorem coreMovingEdge_not_degenerate
    (x : ((Core.of star : Core PUnit.{1}) ⟶[SSet] Core.of star) _⦋0⦌) :
    ((Core.of star : Core PUnit.{1}) ⟶[SSet] Core.of star).σ 0 x ≠ coreMovingEdge := by
  intro h
  have h' : M.σ 0 x.val = movingEdge := congrArg Subtype.val h
  have e₀ := M.δ_comp_σ_self_apply 0 x.val
  have e₁ := M.δ_comp_σ_succ_apply 0 x.val
  rw [h'] at e₀ e₁
  have e := (nerve.edgeMk (show (⟨0, false⟩ : Label) ⟶ ⟨0, true⟩ from ⟨rfl⟩)).tgt_eq.symm.trans
    (e₀.trans (e₁.symm.trans
      (nerve.edgeMk (show (⟨0, false⟩ : Label) ⟶ ⟨0, true⟩ from ⟨rfl⟩)).src_eq))
  have := congrArg (fun s : M _⦋0⦌ => (nerveEquiv s).tag) e
  exact absurd this (by decide)

/-- In the core, `(0, false)` composed with itself is `(0, false)`. -/
theorem core_comp_zero_false :
    ((eComp SSet (Core.of star : Core PUnit.{1}) (Core.of star) (Core.of star)).app (op ⦋0⦌)
      (⟨vertex ⟨0, false⟩, zero_false_mem_selected⟩,
        ⟨vertex ⟨0, false⟩, zero_false_mem_selected⟩)).val = vertex ⟨0, false⟩ :=
  eComp_vertex _ _

/-! ### The nerve comparison -/

/-- The underlying ordinary simplicial category. -/
abbrev OneObject : Type := ForgetEnrichment SSet.{0} PUnit.{1}

instance (x y : OneObject) : (x ⟶[SSet.{0}] y).KanComplex :=
  kanComplex_nerve_of_isGroupoid Label

example : IsIso (nerveToEquivalenceCore OneObject) := inferInstance

/-- The object of the underlying ordinary category. -/
abbrev pt : OneObject := ForgetEnrichment.of SSet.{0} star

/-- The morphism `(0, false)` of the underlying ordinary category. -/
def zeroFalse : pt ⟶ pt :=
  ForgetEnrichment.homOf SSet.{0}
    (SSet.const (vertex ⟨0, false⟩) : 𝟙_ SSet.{0} ⟶ (star ⟶[SSet.{0}] star))

/-- The edge of `(0, false)` in the nerve is an equivalence. -/
theorem zeroFalse_edge_mem_equivalenceCore :
    (simplicialNerveEdge zeroFalse).edge ∈
      (equivalenceCore (SimplicialNerve OneObject)).obj (op ⦋1⦌) := by
  rw [simplicialNerveEdge_mem_equivalenceCore_iff]
  exact (isIso_iff_classRank_eq_zero (cls ⟨0, false⟩)).2 rfl

/-- `(0, false)` is not an isomorphism of the underlying ordinary category. -/
theorem zeroFalse_not_isIso : ¬ IsIso zeroFalse := by
  intro h
  have e := eHomEquiv_comp (V := SSet.{0}) zeroFalse (inv zeroFalse)
  rw [IsIso.hom_inv_id, eHomEquiv_id] at e
  have e' := ConcreteCategory.congr_hom (congr_app e (op ⦋0⦌)) PUnit.unit
  change (eId SSet.{0} pt).app (op ⦋0⦌) PUnit.unit =
    (eComp SSet.{0} pt pt pt).app (op ⦋0⦌)
      (vertex ⟨0, false⟩, (eHomEquiv SSet.{0} (inv zeroFalse)).app (op ⦋0⦌) PUnit.unit) at e'
  obtain ⟨b, hb⟩ := nerveEquiv.symm.surjective
    ((eHomEquiv SSet.{0} (inv zeroFalse)).app (op ⦋0⦌) PUnit.unit)
  rw [← hb] at e'
  exact zero_false_not_strictly_invertible b (e'.symm.trans eId_vertex)

end SimplicialEnrichedEquivalenceCoreExamples
