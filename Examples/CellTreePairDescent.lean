module

import HigherToposTheory.Chapter1.CellTreePairDescent
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Presentable.Type

/-!
A three-vertex tree consists of the inclusions between `Fin 2`, `Fin 3`,
and `Fin 4`. Collapse each to its zero point. The seed consists of the
middle vertex, so a lower support must also include the first vertex.
-/

open CategoryTheory Limits HigherToposTheory

namespace CellTreePairDescentExample

private noncomputable abbrev κ : Cardinal.{0} := Cardinal.aleph 1

local instance : Fact (κ : Cardinal.{0}).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩

private def emptyInitial : IsInitial (Empty : Type) :=
  IsInitial.ofUniqueHom (fun _ ↦ ↾Empty.elim) (fun _ _ ↦ by ext x; exact x.elim)

private abbrev points (a : Fin 3) := Fin (a.val + 2)

private def diagram : Fin 3 ⥤ Under (Empty : Type) where
  obj a := Under.mk (emptyInitial.to (points a))
  map {a b} f := Under.homMk (↾Fin.castLE (Nat.add_le_add_right (leOfHom f : a.val ≤ b.val) 2))
    (emptyInitial.hom_ext _ _)
  map_id _ := Under.UnderMorphism.ext (by ext x; rfl)
  map_comp _ _ := Under.UnderMorphism.ext (by ext x; rfl)

private noncomputable def tree : CellTree (⊤ : MorphismProperty (Type 0)) (Empty : Type) (Fin 3) where
  diagram := diagram
  cellSource a := (colimit (CellTree.restrict diagram (Set.Iio a))).right
  cellTarget a := (diagram.obj a).right
  cell a := (CellTree.latchingMap diagram a).right
  cell_mem _ := trivial
  attach _ := 𝟙 _
  cellMap _ := 𝟙 _
  isPushout _ := IsPushout.of_vert_isIso ⟨by simp⟩

private theorem smallFinite (V : Type) [Finite V] : HasCardinalLT V κ :=
  hasCardinalLT_of_finite _ _ Cardinal.aleph0_lt_aleph_one.le

private theorem good : tree.IsKappaGood κ where
  cellSource a := by
    let F := CellTree.restrict diagram (Set.Iio a)
    let e := Under.equivalenceOfIsInitial emptyInitial
    let : e.functor.IsEquivalence := e.isEquivalence_functor
    let (b : Set.Iio a) : IsCardinalPresentable ((F ⋙ e.functor).obj b) κ :=
      (smallFinite (points b.val)).isCardinalPresentable
    exact isCardinalPresentable_of_isColimit _ (isColimitOfPreserves e.functor (colimit.isColimit F))
      κ ((hasCardinalLT_arrow_iff_of_isThin _ κ Cardinal.aleph0_lt_aleph_one.le).2 (smallFinite _))
  cellTarget a := (smallFinite (points a)).isCardinalPresentable
  predecessors _ := smallFinite _

private def collapse : diagram ⟶ diagram where
  app a := Under.homMk (↾fun _ ↦ (0 : points a)) (emptyInitial.hom_ext _ _)
  naturality _ _ _ := Under.UnderMorphism.ext (by ext x; rfl)

private noncomputable def collapseOn (K : Set (Fin 3)) :
    colimit (CellTree.restrict diagram K) ⟶ colimit (CellTree.restrict diagram K) :=
  colimit.desc _ {
    pt := _
    ι.app a := collapse.app a.val ≫ colimit.ι (CellTree.restrict diagram K) a
    ι.naturality a b f := by
      change diagram.map (homOfLE (leOfHom f) : a.val ⟶ b.val) ≫
        (collapse.app b.val ≫ colimit.ι (CellTree.restrict diagram K) b) =
          (collapse.app a.val ≫ colimit.ι (CellTree.restrict diagram K) a) ≫ 𝟙 _
      rw [Category.comp_id, ← Category.assoc, collapse.naturality, Category.assoc]
      exact congrArg (collapse.app a.val ≫ ·) (colimit.w (CellTree.restrict diagram K) f)
  }

@[reassoc]
private theorem leg_collapseOn {K : Set (Fin 3)} (a : K) :
    colimit.ι (CellTree.restrict diagram K) a ≫ collapseOn K =
      collapse.app a.val ≫ colimit.ι (CellTree.restrict diagram K) a :=
  colimit.ι_desc _ _

private theorem collapseOn_idempotent (K : Set (Fin 3)) :
    collapseOn K ≫ collapseOn K = collapseOn K := by
  apply colimit.hom_ext
  intro a
  have happ : collapse.app a.val ≫ collapse.app a.val = collapse.app a.val :=
    Under.UnderMorphism.ext (by ext x; rfl)
  rw [leg_collapseOn_assoc, leg_collapseOn, ← Category.assoc, happ]

private theorem collapseOn_compatible {K L : Set (Fin 3)} (h : K ⊆ L) :
    collapseOn K ≫ CellTree.inclusion diagram h =
      CellTree.inclusion diagram h ≫ collapseOn L := by
  apply colimit.hom_ext
  intro a
  simp only [leg_collapseOn_assoc, CellTree.ι_inclusion_assoc, leg_collapseOn, CellTree.ι_inclusion]

/-- The leg of the first vertex distinguishes its two points in every restriction containing it. -/
private theorem moves_first_point {L : Set (Fin 3)} (h₀ : (0 : Fin 3) ∈ L) :
    colimit.ι (CellTree.restrict diagram L) ⟨0, h₀⟩ ≫ collapseOn L ≠
      colimit.ι (CellTree.restrict diagram L) ⟨0, h₀⟩ := by
  let toLast : Cocone (CellTree.restrict diagram L) := {
    pt := diagram.obj 2
    ι.app a := diagram.map (homOfLE (show a.val ≤ 2 from Fin.le_last _))
    ι.naturality a b f := by
      change diagram.map (homOfLE (leOfHom f) : a.val ⟶ b.val) ≫
        diagram.map (homOfLE (Fin.le_last b.val)) =
          diagram.map (homOfLE (Fin.le_last a.val)) ≫ 𝟙 (diagram.obj 2)
      exact (diagram.map_comp (homOfLE (leOfHom f) : a.val ⟶ b.val)
        (homOfLE (Fin.le_last b.val))).symm.trans (Category.comp_id _).symm
  }
  intro h
  have h' := congrArg (· ≫ colimit.desc _ toLast) h
  simp only [Category.assoc, leg_collapseOn_assoc, colimit.ι_desc] at h'
  have hpoint := ConcreteCategory.congr_hom (congrArg (fun f ↦ Under.Hom.right f) h')
    (1 : points 0)
  have : (0 : ℕ) = 1 := congrArg Fin.val hpoint
  exact Nat.zero_ne_one this

private theorem descended_nonidentity {K L : Set (Fin 3)} (h : K ⊆ L) (h₀ : (0 : Fin 3) ∈ K)
    {t : colimit (CellTree.restrict diagram K) ⟶ colimit (CellTree.restrict diagram K)}
    (ht : t ≫ CellTree.inclusion diagram h = CellTree.inclusion diagram h ≫ collapseOn L) :
    t ≠ 𝟙 _ := by
  intro he
  rw [he, Category.id_comp] at ht
  have hw := congrArg (colimit.ι (CellTree.restrict diagram K) ⟨0, h₀⟩ ≫ ·) ht
  rw [CellTree.ι_inclusion, CellTree.ι_inclusion_assoc] at hw
  exact moves_first_point (h h₀) hw.symm

private abbrev B : LowerSet (Fin 3) := LowerSet.Iic 0
private abbrev seed : Set (Fin 3) := {1}

/-- A nonidentity pair descends to nonidentity maps on a support that adds the seed's predecessor. -/
example : collapseOn B ≠ 𝟙 _ ∧ collapseOn Set.univ ≠ 𝟙 _ ∧ (0 : Fin 3) ∉ seed ∧
    ∃ (E : Set (Fin 3)), IsLowerSet E ∧ seed ⊆ E ∧ (0 : Fin 3) ∈ E ∧ HasCardinalLT E κ ∧
      ∃ (tBE : colimit (CellTree.restrict diagram ((B : Set (Fin 3)) ∩ E)) ⟶
          colimit (CellTree.restrict diagram ((B : Set (Fin 3)) ∩ E)))
        (tE : colimit (CellTree.restrict diagram E) ⟶ colimit (CellTree.restrict diagram E)),
        tBE ≫ tBE = tBE ∧ tE ≫ tE = tE ∧ tBE ≠ 𝟙 _ ∧ tE ≠ 𝟙 _ ∧
        tBE ≫ CellTree.inclusion diagram (Set.inter_subset_left : (B : Set (Fin 3)) ∩ E ⊆ B) =
          CellTree.inclusion diagram Set.inter_subset_left ≫ collapseOn B ∧
        tBE ≫ CellTree.inclusion diagram (Set.inter_subset_right : (B : Set (Fin 3)) ∩ E ⊆ E) =
          CellTree.inclusion diagram Set.inter_subset_right ≫ tE ∧
        tE ≫ CellTree.inclusion diagram (Set.subset_univ E) =
          CellTree.inclusion diagram (Set.subset_univ E) ≫ collapseOn Set.univ := by
  obtain ⟨E, hLower, hSeed, hSmall, tBE, tE, htBE, htE, hB, hMiddle, hA⟩ :=
    good.exists_idempotent_pair_descent Cardinal.aleph0_lt_aleph_one B (smallFinite seed)
      (collapseOn_idempotent B) (collapseOn_idempotent Set.univ)
      (collapseOn_compatible (Set.subset_univ (B : Set (Fin 3))))
  have h₀ : (0 : Fin 3) ∈ E := hLower (by decide : (0 : Fin 3) ≤ 1) (hSeed rfl)
  have h₀B : (0 : Fin 3) ∈ B := show (0 : Fin 3) ≤ 0 from le_rfl
  refine ⟨?_, ?_, by decide, E, hLower, hSeed, h₀, hSmall, tBE, tE, htBE, htE,
    descended_nonidentity Set.inter_subset_left ⟨h₀B, h₀⟩ hB,
    descended_nonidentity (Set.subset_univ E) h₀ hA, hB, hMiddle, hA⟩
  · intro h
    exact moves_first_point h₀B (by rw [h, Category.comp_id])
  · intro h
    exact moves_first_point (Set.mem_univ _) (by rw [h, Category.comp_id])

end CellTreePairDescentExample
