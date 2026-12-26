module

public import HigherToposTheory.Chapter6.SliceProducts
public import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import all HigherToposTheory.Chapter6.SliceProducts
public import HigherToposTheory.Chapter6.UniversalArrows
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Lifts to a slice of objects and morphisms over a final object

Let `z : s ⟶ x` be a morphism of a quasicategory whose source `s` is final. The objects of the
slice over `x` which admit a morphism to `z` have structure maps which factor through `s`, so that
every morphism between their sources commutes with the structure maps up to homotopy.

- `exists_overcategoryVertex_over_final`: every object is the source of an object over `z`.
- `exists_map_projection_eq_of_isFinal`: every morphism between the sources of two objects over `z`
  comes from the slice.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

variable {C : SSet.{u}} [C.Quasicategory] {x s : C _⦋0⦌}

private theorem nonempty_isTerminal_of_isFinal
    (hs : IsFinal C s) : Nonempty (IsTerminal (HomotopyCategory.mk s)) :=
  ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hs)).isTerminal_homotopyCategory

/-- Let `z : s ⟶ x` be a morphism with final source. Every object `t` is the source of an object of
the slice over `x` which admits a morphism to `z`. -/
theorem exists_overcategoryVertex_over_final (hs : IsFinal C s) (z : Edge s x) (t : C _⦋0⦌) :
    ∃ f : Edge t x, Nonempty (HomotopyCategory.mk (overcategoryVertex f) ⟶
      HomotopyCategory.mk (overcategoryVertex z)) := by
  obtain ⟨ht⟩ := nonempty_isTerminal_of_isFinal hs
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom (ht.from (HomotopyCategory.mk t))
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom (homMk e ≫ homMk z)
  obtain ⟨c⟩ := compStruct_of_homMk_comp_eq hf.symm
  obtain ⟨l, -⟩ := exists_edge_overcategoryVertex_of_compStruct c
  exact ⟨f, ⟨homMk l⟩⟩

/-- Let `z : s ⟶ x` be a morphism with final source. Let `d` and `y` be objects of the slice over
`x` with morphisms to `z`. Every morphism between their sources is the image of a morphism of the
slice. -/
theorem exists_map_projection_eq_of_isFinal (hs : IsFinal C s) {z : Edge s x}
    {d y : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (o : HomotopyCategory.mk d ⟶ HomotopyCategory.mk (overcategoryVertex z))
    (o' : HomotopyCategory.mk y ⟶ HomotopyCategory.mk (overcategoryVertex z))
    (h : (mapHomotopyCategory (simplicialOvercategoryProjection _)).obj (.mk d) ⟶
      (mapHomotopyCategory (simplicialOvercategoryProjection _)).obj (.mk y)) :
    ∃ h' : HomotopyCategory.mk d ⟶ HomotopyCategory.mk y,
      (mapHomotopyCategory (simplicialOvercategoryProjection _)).map h' = h := by
  obtain ⟨a, f, rfl⟩ : ∃ (a : C _⦋0⦌) (f : Edge a x), d = overcategoryVertex f :=
    ⟨_, _, (overcategoryVertex_overVertexEdgeStruct x d).symm⟩
  obtain ⟨b, g, rfl⟩ : ∃ (b : C _⦋0⦌) (g : Edge b x), y = overcategoryVertex g :=
    ⟨_, _, (overcategoryVertex_overVertexEdgeStruct x y).symm⟩
  obtain ⟨ht⟩ := nonempty_isTerminal_of_isFinal hs
  let k : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b :=
    eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex f).symm) ≫ h ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex g))
  obtain ⟨l, hl⟩ := exists_sliceSourceHom_eq (f := f) (g := g) k (by
    rw [← sliceSourceHom_comp_homMk o', ← Category.assoc,
      ht.hom_ext (k ≫ sliceSourceHom o') (sliceSourceHom o), sliceSourceHom_comp_homMk])
  refine ⟨l, ?_⟩
  have key {T : Type u} [Category.{u} T] {A A' B B' : T} (e : A' = A) (e' : B = B') {m n : A ⟶ B}
      (h : eqToHom e ≫ m ≫ eqToHom e' = eqToHom e ≫ n ≫ eqToHom e') : m = n := by
    subst e e'
    simpa using h
  exact key _ _ hl

end HigherToposTheory
