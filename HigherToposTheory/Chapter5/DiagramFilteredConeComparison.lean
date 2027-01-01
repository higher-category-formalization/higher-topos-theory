module

public import HigherToposTheory.Chapter5.FilteredFibrationalPullbacks
public import HigherToposTheory.Chapter1.HomotopyPullback
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import Mathlib.CategoryTheory.WithTerminal.Basic
import HigherToposTheory.Chapter5.FilteredHomotopyPullbackColimits

/-! The filtered comparison at the original apex of an ordinary cocone,
using the pointwise Kan cospan calculation of HTT 5.4.5.6.

The cocone below has the same legs by definition as the one in
`FilteredHomotopyPullbackColimits`. This lets us use its strict comparison and
coherent replacement directly, while testing the given square at each vertex. -/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet
open scoped SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory
namespace CompactDiagramComparison

noncomputable section

variable {J : Type u} [SmallCategory J]

/-- The given cocone of a diagram on the ordinary category with a new terminal object. -/
@[expose] def withTerminalCocone (F : WithTerminal J ⥤ SSet.{u}) :
    Cocone (WithTerminal.incl ⋙ F) where
  pt := F.obj WithTerminal.star
  ι :=
    { app j := F.map (WithTerminal.homFrom j)
      naturality i j f := by
        change F.map (WithTerminal.incl.map f) ≫ F.map (WithTerminal.homFrom j) =
          F.map (WithTerminal.homFrom i) ≫ 𝟙 _
        rw [Category.comp_id, ← F.map_comp]
        rfl }

/-- The actual colimit of the restriction mapped to the given apex. -/
@[expose] def withTerminalComparison (F : WithTerminal J ⥤ SSet.{u}) :
    colimit (WithTerminal.incl ⋙ F) ⟶ F.obj WithTerminal.star :=
  colimit.desc _ (withTerminalCocone F)

@[reassoc (attr := simp)]
theorem ι_withTerminalComparison (F : WithTerminal J ⥤ SSet.{u}) (j : J) :
    colimit.ι (WithTerminal.incl ⋙ F) j ≫ withTerminalComparison F =
      F.map (WithTerminal.homFrom j) :=
  colimit.ι_desc _ _

/-- Naturality on the original cone legs, including the arrow at the apex. -/
@[reassoc]
theorem withTerminalComparison_naturality {F G : WithTerminal J ⥤ SSet.{u}} (η : F ⟶ G) :
    colimMap (Functor.whiskerLeft WithTerminal.incl η) ≫ withTerminalComparison G =
      withTerminalComparison F ≫ η.app WithTerminal.star :=
  HigherToposTheory.withTerminalComparison_naturality η

/-- The original comparison is a weak equivalence exactly when the comparison
of a pointwise weakly equivalent cone is. -/
theorem withTerminalComparison_weakEquivalence_iff [IsFiltered J]
    {F G : WithTerminal J ⥤ SSet.{u}} (η : F ⟶ G)
    (hη : ∀ j, simplicialGeometricWeakEquivalences (η.app j)) :
    simplicialGeometricWeakEquivalences (withTerminalComparison F) ↔
      simplicialGeometricWeakEquivalences (withTerminalComparison G) :=
  HigherToposTheory.withTerminalComparison_weakEquivalence_iff η hη

/-- For a strict pullback of cone diagrams of Kan complexes along a pointwise
Kan fibration, the fourth comparison follows from the other three. -/
theorem withTerminalComparison_weakEquivalence_of_isPullback [IsFiltered J]
    {P A B S : WithTerminal J ⥤ SSet.{u}}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S} (pb : IsPullback a b f g)
    (hA : ∀ j, (A.obj j).KanComplex) (hB : ∀ j, (B.obj j).KanComplex)
    (hS : ∀ j, (S.obj j).KanComplex) (hf : ∀ j, Fibration (f.app j))
    (hAc : simplicialGeometricWeakEquivalences (withTerminalComparison A))
    (hBc : simplicialGeometricWeakEquivalences (withTerminalComparison B))
    (hSc : simplicialGeometricWeakEquivalences (withTerminalComparison S)) :
    simplicialGeometricWeakEquivalences (withTerminalComparison P) :=
  HigherToposTheory.withTerminalComparison_weakEquivalence_of_isPullback pb hA hB hS hf hAc hBc hSc

/-- The base model for the projective morphism classes. -/
abbrev simplicialGeometricModelCategory : ModelCategory SSet.{u} := kanQuillenModelCategory

attribute [local instance] simplicialGeometricModelCategory

section Diagram

variable {I : Type u} [SmallCategory I]
variable {P A B S : I ⥤ SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}

/-- A weakly equivalent cospan of diagrams whose base is pointwise Kan and whose
legs are pointwise Kan fibrations. These are the fibrancy conditions for the
projective calculation of the homotopy pullback. -/
structure KanDiagramCospanReplacement (f : A ⟶ S) (g : B ⟶ S) where
  left : I ⥤ SSet.{u}
  right : I ⥤ SSet.{u}
  base : I ⥤ SSet.{u}
  leftLeg : left ⟶ base
  rightLeg : right ⟶ base
  leftUnit : A ⟶ left
  rightUnit : B ⟶ right
  baseUnit : S ⟶ base
  left_comm : leftUnit ≫ leftLeg = f ≫ baseUnit
  right_comm : rightUnit ≫ rightLeg = g ≫ baseUnit
  kan_base : ∀ i, (base.obj i).KanComplex
  fibration_left : ∀ i, Fibration (leftLeg.app i)
  fibration_right : ∀ i, Fibration (rightLeg.app i)
  weak_left : ∀ i, simplicialGeometricWeakEquivalences (leftUnit.app i)
  weak_right : ∀ i, simplicialGeometricWeakEquivalences (rightUnit.app i)
  weak_base : ∀ i, simplicialGeometricWeakEquivalences (baseUnit.app i)

namespace KanDiagramCospanReplacement

variable (D : KanDiagramCospanReplacement f g)

/-- The original square's induced map into the actual strict pullback of the
replacement cospan, as a map of diagrams. -/
@[expose] def gap (sq : CommSq a b f g) : P ⟶ pullback D.leftLeg D.rightLeg :=
  pullback.lift (a ≫ D.leftUnit) (b ≫ D.rightUnit)
    (by simp only [Category.assoc, D.left_comm, D.right_comm]; rw [← Category.assoc, sq.w, Category.assoc])

theorem kan_left (i : I) : (D.left.obj i).KanComplex := by
  let := D.kan_base i
  let := D.fibration_left i
  exact isFibrant_of_fibration (D.leftLeg.app i)

theorem kan_right (i : I) : (D.right.obj i).KanComplex := by
  let := D.kan_base i
  let := D.fibration_right i
  exact isFibrant_of_fibration (D.rightLeg.app i)

/-- A coherent replacement exists, with anodyne units at all three corners. -/
theorem exists_anodyne (f : A ⟶ S) (g : B ⟶ S) :
    ∃ D : KanDiagramCospanReplacement f g, ∀ i,
      anodyneExtensions (D.leftUnit.app i) ∧ anodyneExtensions (D.rightUnit.app i) ∧
        anodyneExtensions (D.baseUnit.app i) := by
  obtain ⟨D, hD⟩ := HigherToposTheory.KanDiagramCospanReplacement.exists_anodyne f g
  -- Copy the same cospan, including all three units and both commutativities.
  exact ⟨{ __ := D }, hD⟩

end KanDiagramCospanReplacement
end Diagram

/-- Filtered colimits preserve these comparisons when the original square
at every stage is a Kan–Quillen homotopy pullback. -/
theorem withTerminalComparison_weakEquivalence_of_homotopyPullback [IsFiltered J]
    {P A B S : WithTerminal J ⥤ SSet.{u}}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S} (sq : CommSq a b f g)
    (h : ∀ i, IsHomotopyPullback (sq.map ((evaluation (WithTerminal J) SSet.{u}).obj i)))
    (hA : simplicialGeometricWeakEquivalences (withTerminalComparison A))
    (hB : simplicialGeometricWeakEquivalences (withTerminalComparison B))
    (hS : simplicialGeometricWeakEquivalences (withTerminalComparison S)) :
    simplicialGeometricWeakEquivalences (withTerminalComparison P) := by
  obtain ⟨D, _⟩ := KanDiagramCospanReplacement.exists_anodyne f g
  have hD (i : WithTerminal J) : simplicialGeometricWeakEquivalences ((D.gap sq).app i) := by
    let R : FibrantCospanResolution (f.app i) (g.app i) :=
      { base := D.base.obj i
        left := D.left.obj i
        right := D.right.obj i
        f := D.leftLeg.app i
        g := D.rightLeg.app i
        k := D.baseUnit.app i
        i := D.leftUnit.app i
        j := D.rightUnit.app i
        i_f := NatTrans.congr_app D.left_comm i
        j_g := NatTrans.congr_app D.right_comm i
        fibrant_base := D.kan_base i
        fibration_f := D.fibration_left i
        fibration_g := D.fibration_right i
        weakEquivalence_k := (weakEquivalence_iff _).2 (D.weak_base i)
        weakEquivalence_i := (weakEquivalence_iff _).2 (D.weak_left i)
        weakEquivalence_j := (weakEquivalence_iff _).2 (D.weak_right i) }
    let ev := (evaluation (WithTerminal J) SSet.{u}).obj i
    let e := (IsPullback.of_hasPullback D.leftLeg D.rightLeg).map ev
    have eq : (D.gap sq).app i ≫ e.isoPullback.hom = R.comparison (sq.map ev) := by
      apply pullback.hom_ext
      · rw [Category.assoc, e.isoPullback_hom_fst]
        exact (NatTrans.congr_app (pullback.lift_fst _ _ _) i).trans
          (R.comparison_fst (sq.map ev)).symm
      · rw [Category.assoc, e.isoPullback_hom_snd]
        exact (NatTrans.congr_app (pullback.lift_snd _ _ _) i).trans
          (R.comparison_snd (sq.map ev)).symm
    have hw := (isHomotopyPullback_iff (sq.map ev) R).1 (h i)
    have hcomp : WeakEquivalence ((D.gap sq).app i ≫ e.isoPullback.hom) := eq ▸ hw
    have hgap : WeakEquivalence ((D.gap sq).app i) :=
      weakEquivalence_of_postcomp ((D.gap sq).app i) e.isoPullback.hom
    exact (weakEquivalence_iff _).1 hgap
  apply (withTerminalComparison_weakEquivalence_iff (D.gap sq) hD).2
  exact withTerminalComparison_weakEquivalence_of_isPullback
    (IsPullback.of_hasPullback D.leftLeg D.rightLeg) D.kan_left D.kan_right
    D.kan_base D.fibration_left
    ((withTerminalComparison_weakEquivalence_iff D.leftUnit D.weak_left).1 hA)
    ((withTerminalComparison_weakEquivalence_iff D.rightUnit D.weak_right).1 hB)
    ((withTerminalComparison_weakEquivalence_iff D.baseUnit D.weak_base).1 hS)


end
end CompactDiagramComparison
end HigherToposTheory
