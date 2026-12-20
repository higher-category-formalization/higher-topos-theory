module

import HigherToposTheory.Chapter1.CellTreeIdempotentDescent
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Tactic.FinCases

/-!
The second vertex adds a point to a one-point root. The total idempotent
sends the new point back to the root. A seed containing only the second
vertex forces the descended support to include its strict predecessor.
-/

open CategoryTheory CategoryTheory.Limits HigherToposTheory
open scoped Cardinal

private def root : Under (Unit : Type) := Under.mk (𝟙 _)

private def vertex : Under (Unit : Type) := Under.mk (↾fun _ ↦ false : Unit ⟶ Bool)

private def step : root ⟶ vertex := Under.homMk vertex.hom (Category.id_comp _)

private def diagram : Fin 2 ⥤ Under (Unit : Type) := ComposableArrows.mk₁ step

private noncomputable def predecessorInitial (a : Fin 2) (b : Set.Iio a) :
    IsInitial ((CellTree.restrict diagram (Set.Iio a)).obj b) := by
  have h : b.val.val < a.val := b.property
  have ha := a.isLt
  have hb : b.val = 0 := Fin.ext (by omega)
  change IsInitial (diagram.obj b.val)
  rw [hb]
  exact Under.mkIdInitial

private noncomputable def latchInitial (a : Fin 2) :
    IsInitial (colimit (CellTree.restrict diagram (Set.Iio a))) :=
  IsInitial.ofUniqueHom
    (fun Y ↦ colimit.desc _ {
      pt := Y
      ι.app b := (predecessorInitial a b).to Y
      ι.naturality b _ _ := (predecessorInitial a b).hom_ext _ _ })
    (fun _ _ ↦ colimit.hom_ext fun b ↦ (predecessorInitial a b).hom_ext _ _)

private noncomputable def tree :
    CellTree (⊤ : MorphismProperty (Type 0)) (Unit : Type) (Fin 2) where
  diagram := diagram
  cellSource _ := Unit
  cellTarget a := (diagram.obj a).right
  cell a := (diagram.obj a).hom
  cell_mem _ := trivial
  attach a := (colimit (CellTree.restrict diagram (Set.Iio a))).hom
  cellMap _ := 𝟙 _
  isPushout a := by
    let iso : root ≅ colimit (CellTree.restrict diagram (Set.Iio a)) :=
      Under.mkIdInitial.uniqueUpToIso (latchInitial a)
    let underlying := (Under.forget (Unit : Type)).mapIso iso
    have h : underlying.hom = (colimit (CellTree.restrict diagram (Set.Iio a))).hom := by
      change iso.hom.right = (colimit (CellTree.restrict diagram (Set.Iio a))).hom
      simpa only [root, Under.mk_hom, Category.id_comp] using Under.w iso.hom
    let : IsIso (colimit (CellTree.restrict diagram (Set.Iio a))).hom :=
      h ▸ inferInstanceAs (IsIso underlying.hom)
    exact IsPushout.of_vert_isIso ⟨by rw [Category.comp_id, Under.w]⟩

local instance : Fact (ℵ₁ : Cardinal.{0}).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩

private theorem good : tree.IsKappaGood ℵ₁ := by
  have hκ := Cardinal.aleph0_lt_aleph_one.le
  refine ⟨fun _ ↦ (hasCardinalLT_of_finite Unit _ hκ).isCardinalPresentable, ?_,
    fun a ↦ hasCardinalLT_of_finite (Set.Iio a) _ hκ⟩
  intro a
  have : Finite (diagram.obj a).right := by
    fin_cases a
    · exact inferInstanceAs (Finite Unit)
    · exact inferInstanceAs (Finite Bool)
  exact (hasCardinalLT_of_finite (diagram.obj a).right _ hκ).isCardinalPresentable

private noncomputable def totalIso :
    colimit (CellTree.restrict tree.diagram Set.univ) ≅ vertex :=
  let last : (Set.univ : Set (Fin 2)) := ⟨1, trivial⟩
  have hlast : IsTerminal last :=
    IsTerminal.ofUniqueHom (fun a ↦ homOfLE (show a.val ≤ 1 from by omega))
      (fun _ _ ↦ Subsingleton.elim _ _)
  (colimit.isColimit _).coconePointUniqueUpToIso (colimitOfDiagramTerminal hlast _)

private def collapse : vertex ⟶ vertex := Under.homMk (↾fun _ ↦ false) rfl

private noncomputable def ambient :
    colimit (CellTree.restrict tree.diagram Set.univ) ⟶
      colimit (CellTree.restrict tree.diagram Set.univ) :=
  totalIso.hom ≫ collapse ≫ totalIso.inv

example : ambient ≠ 𝟙 _ ∧
    ∃ B : Set (Fin 2), IsLowerSet B ∧ HasCardinalLT B (ℵ₁ : Cardinal.{0}) ∧
      ({1} : Set (Fin 2)) ⊂ B ∧
      ∃ t : colimit (CellTree.restrict tree.diagram B) ⟶
          colimit (CellTree.restrict tree.diagram B),
        t ≫ t = t ∧
        t ≫ CellTree.inclusion tree.diagram (Set.subset_univ B) =
          CellTree.inclusion tree.diagram (Set.subset_univ B) ≫ ambient := by
  have hcollapse : collapse ≫ collapse = collapse := rfl
  have he : ambient ≫ ambient = ambient := by
    simp [ambient, Category.assoc, ← Category.assoc collapse collapse totalIso.inv, hcollapse]
  constructor
  · intro h
    have h' : collapse = 𝟙 vertex := by
      simpa [ambient, Category.assoc] using congrArg (fun k ↦ totalIso.inv ≫ k ≫ totalIso.hom) h
    have hf := ConcreteCategory.congr_hom (congrArg Under.Hom.right h') true
    exact Bool.false_ne_true hf
  · have hseed : HasCardinalLT ({1} : Set (Fin 2)) (ℵ₁ : Cardinal.{0}) :=
      hasCardinalLT_of_finite _ _ Cardinal.aleph0_lt_aleph_one.le
    obtain ⟨B, hlower, hB, hsub, t, ht, hcomm⟩ :=
      good.exists_idempotent_descent Cardinal.aleph0_lt_aleph_one hseed he
    have hzero : (0 : Fin 2) ∈ B := hlower (Fin.zero_le 1) (hsub (by simp))
    refine ⟨B, hlower, hB, lt_of_le_not_ge hsub ?_, t, ht, hcomm⟩
    intro h
    simpa using h hzero
