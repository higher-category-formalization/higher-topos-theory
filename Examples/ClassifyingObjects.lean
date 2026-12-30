module

public import LeanFormalizations.Quasicategories.FinalObjects

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter6.ClassifyingObjects

/-!
# Examples for classifying objects

The one-point ∞-category `Δ[0]` has a subobject classifier in the sense of HTT
Definition 6.1.6.1: its unique object, through the identity arrow. Every simplex set of the
arrow simplicial set of `Δ[0]` has at most one element, so the unique vertex of `O^(mono)` is
strongly final. The identity arrow is a monomorphism because its homotopy class is invertible.

The predicates also fail where they should. In the discrete space on two points, every edge
is an identity, so a final object of `O_X^(S)` admits a map from every object of `O_X^(S)`, and
the target projection forces all arrows of `S` to share one target. Hence the identity at
`true` does not classify the class of all arrows, and this space has no subobject classifier.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.ClassifyingObjects

/-- Every simplex of the arrow simplicial set of the point is the same. -/
theorem subsingleton_arrowPoint (k : ℕ) :
    Subsingleton (((ihom (Δ[1] : SSet.{u})).obj Δ[0]) _⦋k⦌) := by
  refine ⟨fun s t ↦ SSet.yonedaEquiv.symm.injective ?_⟩
  apply MonoidalClosed.uncurry_injective
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A vertex of a simplicial set whose simplex sets have at most one element is final. -/
public theorem isFinal_of_subsingleton {B : SSet.{u}} (hB : ∀ k : ℕ, Subsingleton (B _⦋k⦌))
    (b : B _⦋0⦌) : LeanFormalizations.Quasicategories.IsFinal B b := by
  intro n f _
  refine ⟨stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm b, ?_⟩
  refine NatTrans.ext (funext fun m ↦ ?_)
  induction m using Opposite.rec with | op m =>
  ext x
  exact (hB m.len).elim _ _

/-- The identity arrow of the point. -/
noncomputable abbrev pointArrow : (Δ[1] : SSet.{u}) ⟶ Δ[0] :=
  stdSimplex.isTerminalObj₀.from _

/-- Every simplex of the point is the same. -/
theorem subsingleton_point (k : ℕ) : Subsingleton ((Δ[0] : SSet.{u}) _⦋k⦌) :=
  ⟨fun _ _ ↦ SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- Every edge of the point is a monomorphism: it is the identity, whose class is invertible. -/
theorem isMonomorphism_point {a b : (Δ[0] : SSet.{u}) _⦋0⦌} (e : Edge a b) : IsMonomorphism e := by
  obtain rfl : b = a := (subsingleton_point 0).elim _ _
  obtain rfl : e = Edge.id _ := Edge.ext ((subsingleton_point 1).elim _ _)
  refine IsTruncatedMorphism.mono (by norm_num) ((isTruncatedMorphism_neg_two_iff_isIso _).2 ?_)
  rw [HomotopyCategory.homMk_id]
  infer_instance

/-- The identity arrow of the point is a monomorphism. -/
theorem pointArrow_mem : pointArrow.{u} ∈ monomorphismArrows (Δ[0] : SSet.{u}) :=
  isMonomorphism_point _

/-- The one-point ∞-category has a subobject classifier, its unique object. -/
example : IsSubobjectClassifier (stdSimplex.obj₀Equiv.{u}.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) := by
  refine ⟨pointArrow, (subsingleton_point 0).elim _ _, ?_⟩
  rw [classifiesArrowClass_iff pointArrow_mem]
  apply SimplicialMap.isHFinal_of_isFinal
  apply isFinal_of_subsingleton
  intro k
  exact ⟨fun s t ↦ Subtype.ext (Subtype.ext ((subsingleton_arrowPoint k).elim _ _))⟩

/-! ### A discrete space on two points -/

/-- The discrete simplicial set on two points. -/
abbrev twoPoints : SSet.{0} := (discreteKan Bool).obj

/-- The homotopy category of `twoPoints` maps to the discrete category on its points. -/
noncomputable def twoPointsComponents : twoPoints.HomotopyCategory ⥤ Discrete Bool :=
  SSet.Truncated.HomotopyCategory.lift (fun x ↦ ⟨x⟩)
    (fun {x y} e ↦ eqToHom (by
      have h0 := e.src_eq
      have h1 := e.tgt_eq
      congr 1
      exact h0.symm.trans h1))
    (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)

/-- If an arrow classifies a class of arrows of `twoPoints`, every arrow of the class has
the same target. -/
theorem target_eq_of_classifiesArrowClass {S : Set ((Δ[1] : SSet.{0}) ⟶ twoPoints)}
    {f g : (Δ[1] : SSet.{0}) ⟶ twoPoints} (hf : ClassifiesArrowClass S f) (hg : g ∈ S) :
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ g) =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) := by
  obtain ⟨v, rfl, hfin⟩ := hf
  obtain ⟨ht⟩ := hfin.isTerminal_homotopyCategory
  let w := arrowClassPullbackVertex hg
  have hm := Discrete.eq_of_hom ((mapHomotopyCategory (arrowClassPullbackTarget S) ⋙
    twoPointsComponents).map (ht.from (HomotopyCategory.mk w)))
  change (arrowClassPullbackTarget S).app (op ⦋0⦌) w =
    (arrowClassPullbackTarget S).app (op ⦋0⦌) v at hm
  rwa [arrowClassPullbackTarget_app_zero, arrowClassPullbackTarget_app_zero,
    arrowVertexEquiv_arrowClassPullbackVertex] at hm

/-- The constant arrow at a point has that point as its target. -/
theorem target_const (b : Bool) :
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.const (X := Δ[1]) (Y := twoPoints) b) =
      b := by
  rw [SSet.comp_const, SSet.yonedaEquiv_const]

/-- The identity at `true` lies in the class of all arrows but does not classify it. -/
example : ¬ ClassifiesArrowClass (Set.univ : Set ((Δ[1] : SSet.{0}) ⟶ twoPoints))
    (SSet.const true) := fun h ↦ by
  have := target_eq_of_classifiesArrowClass h (Set.mem_univ (SSet.const false))
  rw [target_const, target_const] at this
  exact Bool.false_ne_true this

/-- Every edge of `twoPoints` is a monomorphism: it is an identity. -/
theorem isMonomorphism_twoPoints {a b : twoPoints _⦋0⦌} (e : Edge a b) : IsMonomorphism e := by
  have ha : e.edge = a := e.src_eq
  have hb : e.edge = b := e.tgt_eq
  obtain rfl : b = a := hb.symm.trans ha
  obtain rfl : e = Edge.id _ := Edge.ext ha
  refine IsTruncatedMorphism.mono (by norm_num) ((isTruncatedMorphism_neg_two_iff_isIso _).2 ?_)
  rw [HomotopyCategory.homMk_id]
  infer_instance

/-- The discrete space on two points has no subobject classifier. -/
example (y : twoPoints _⦋0⦌) : ¬ IsSubobjectClassifier y := by
  rintro ⟨f, rfl, hf⟩
  have hg : SSet.const (X := Δ[1]) (!SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) :
      twoPoints _⦋0⦌) ∈ monomorphismArrows twoPoints := isMonomorphism_twoPoints _
  have := target_eq_of_classifiesArrowClass hf hg
  rw [target_const] at this
  exact Bool.not_ne_self _ this

end HigherToposTheory.Examples.ClassifyingObjects
