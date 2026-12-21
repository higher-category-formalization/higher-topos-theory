module

import HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse
import HigherToposTheory.Chapter1.DiscreteSimplicialCategory
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin
import Mathlib.Data.Fintype.Order

/-!
The chain of three objects carries the trivial model structure and the
discrete simplicial enrichment. The comparison sends each slice object to its original leg.

The underlying preorder equivalence follows the construction in
`Examples.DerivedQuillenAdjunction`.
-/

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits
open MonoidalCategory Opposite SSet HigherToposTheory.DerivedQuillenAdjunction
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev Disc (P : Type) [Preorder P] := discreteSimplicialCategory (Cat.of P)
private abbrev Underlying (P : Type) [Preorder P] := ForgetEnrichment SSet.{0} (Disc P)

private def original (P : Type) [Preorder P] : Underlying P ⥤ P where
  obj x := ForgetEnrichment.to (C := Disc P) SSet.{0} x
  map {x y} f := SSet.unitHomEquiv
    (ForgetEnrichment.to SSet.{0} x ⟶[SSet.{0}] ForgetEnrichment.to SSet.{0} y)
    (ForgetEnrichment.homTo SSet.{0} f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private instance originalHomSubsingleton (P : Type) [Preorder P] (x y : Underlying P) :
    Subsingleton (x ⟶ y) := by
  constructor
  intro f g
  apply (SSet.unitHomEquiv (ForgetEnrichment.to SSet.{0} x ⟶[SSet.{0}]
    ForgetEnrichment.to SSet.{0} y)).injective
  change (original P).map f = (original P).map g
  exact Subsingleton.elim _ _

private def originalInverse (P : Type) [Preorder P] : P ⥤ Underlying P where
  obj x := ForgetEnrichment.of (C := Disc P) SSet.{0} x
  map f := ForgetEnrichment.homOf SSet.{0} ((SSet.unitHomEquiv _).symm f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def originalEquivalence (P : Type) [Preorder P] : Underlying P ≌ P where
  functor := original P
  inverse := originalInverse P
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)

private instance (P : Type) [CompleteLattice P] : HasFiniteLimits (Underlying P) where
  out _ _ _ := by
    let e := originalEquivalence P
    let := e.isEquivalence_functor
    exact Adjunction.hasLimitsOfShape_of_equivalence e.functor

private instance (P : Type) [CompleteLattice P] : HasFiniteColimits (Underlying P) where
  out _ _ _ := by
    let e := originalEquivalence P
    let := e.isEquivalence_functor
    exact Adjunction.hasColimitsOfShape_of_equivalence e.functor

private def homTerminal {P : Type} [Preorder P] (x y : Disc P)
    (h : (show P from x) ≤ (show P from y)) : IsTerminal (x ⟶[SSet.{0}] y) :=
  IsTerminal.ofUniqueHom (fun _ ↦ SSet.const (Y := x ⟶[SSet.{0}] y) (@homOfLE P _ _ _ h))
    (fun _ _ ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro a
      exact Subsingleton.elim (α := (show P from x) ⟶ (show P from y)) _ _)

private theorem homExt {P : Type} [Preorder P] (x y : Disc P)
    {K : SSet.{0}} (f g : K ⟶ (x ⟶[SSet.{0}] y)) : f = g := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro a
  exact Subsingleton.elim (α := (show P from x) ⟶ (show P from y)) _ _

private theorem gapFibration {P : Type} [CompleteLattice P] [ModelCategory (Underlying P)]
    {a b x y : Underlying P} (i : a ⟶ b) (p : x ⟶ y) :
    Fibration (simplicialModelHomGap i p) := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  constructor
  intro f g w
  obtain ⟨l, hl⟩ := exists_ne k
  let d := SSet.yonedaEquiv (SSet.horn.ι k l hl ≫ f)
  let h : (original P).obj b ≤ (original P).obj x := leOfHom d
  let m := (homTerminal (ForgetEnrichment.to SSet.{0} b)
    (ForgetEnrichment.to SSet.{0} x) h).from (Δ[n + 1] : SSet.{0})
  exact ⟨⟨m, homExt _ _ _ _, pullback.hom_ext (homExt _ _ _ _) (homExt _ _ _ _)⟩⟩

private local instance (P : Type) [CompleteLattice P] : ModelCategory (Underlying P) :=
  trivialModelStructure _

private def homAxiom {P : Type} [CompleteLattice P] : SimplicialModelHomAxiom (Disc P) where
  homTerminal x := homTerminal (P := P) (ForgetEnrichment.to SSet.{0} x) (ForgetEnrichment.to SSet.{0} (⊤_ (Underlying P)))
    (leOfHom ((original P).map (terminal.from x)))
  initialHom y := homTerminal (P := P) (ForgetEnrichment.to SSet.{0} (⊥_ (Underlying P))) (ForgetEnrichment.to SSet.{0} y)
    (leOfHom ((original P).map (initial.to y)))
  homGap {a b x y} i p ci fp := by
    refine ⟨gapFibration i p, fun h ↦ ?_⟩
    have hg : IsIso (simplicialModelHomGap i p) := by
      rcases h with hi | hp
      · let hi := (trivialModelStructure_weakEquivalence_iff (Underlying P) i).mp hi
        let : IsIso (eHomWhiskerRight SSet.{0} i y) :=
          inferInstanceAs (IsIso (((eHomFunctor SSet.{0} (Underlying P)).flip.obj y).map i.op))
        let : IsIso (eHomWhiskerRight SSet.{0} i x) :=
          inferInstanceAs (IsIso (((eHomFunctor SSet.{0} (Underlying P)).flip.obj x).map i.op))
        apply (isIso_comp_right_iff _ (pullback.fst (eHomWhiskerLeft _ a p) (eHomWhiskerRight _ i y))).1
        rw [simplicialModelHomGap, pullback.lift_fst]
        infer_instance
      · let hp := (trivialModelStructure_weakEquivalence_iff (Underlying P) p).mp hp
        let : IsIso (eHomWhiskerLeft SSet.{0} a p) :=
          inferInstanceAs (IsIso (((eHomFunctor SSet.{0} (Underlying P)).obj (op a)).map p))
        let : IsIso (eHomWhiskerLeft SSet.{0} b p) :=
          inferInstanceAs (IsIso (((eHomFunctor SSet.{0} (Underlying P)).obj (op b)).map p))
        apply (isIso_comp_right_iff _ (pullback.snd (eHomWhiskerLeft _ a p) (eHomWhiskerRight _ i y))).1
        rw [simplicialModelHomGap, pullback.lift_snd]
        infer_instance
    exact fun _ _ ↦ inferInstance

private abbrev Chain := Disc (Fin 3)

private def bifibrantObject (n : Fin 3) : bifibrant Chain :=
  ⟨n, ⟨⟨by trivial⟩, ⟨by trivial⟩⟩⟩

private def chainArrow {a b : Fin 3} (h : a ≤ b) :
    ForgetEnrichment.of SSet.{0} (bifibrantObject a) ⟶
      ForgetEnrichment.of SSet.{0} (bifibrantObject b) :=
  ForgetEnrichment.homOf SSet.{0} (ForgetEnrichment.homTo SSet.{0}
    ((originalInverse (Fin 3)).map (homOfLE h)))

private theorem chainArrow_triangle :
    chainArrow (show (0 : Fin 3) ≤ 1 by decide) ≫ chainArrow (show (1 : Fin 3) ≤ 2 by decide) =
      chainArrow (show (0 : Fin 3) ≤ 2 by decide) := by
  apply (SSet.unitHomEquiv _).injective
  exact Subsingleton.elim (α := (0 : Fin 3) ⟶ 2) _ _

example :
    ¬ IsIso (chainArrow (show (1 : Fin 3) ≤ 2 by decide)) := by
  intro h
  have := leOfHom ((original (Fin 3)).map ((bifibrantInclusion Chain).forget.map
    (inv (chainArrow (show (1 : Fin 3) ≤ 2 by decide)))))
  exact (by decide : ¬ (2 : Fin 3) ≤ 1) this


open HigherToposTheory.BifibrantSliceNerve

private def z : bifibrant Chain := bifibrantObject 2

private def a : fibratingSlice z :=
  ofFibration (chainArrow (show (0 : Fin 3) ≤ 2 by decide)) ⟨by trivial⟩

private def b : fibratingSlice z :=
  ofFibration (chainArrow (show (1 : Fin 3) ≤ 2 by decide)) ⟨by trivial⟩

example : SimplicialMap.IsCategoricalEquivalence (comparison z) :=
  categoricalEquivalence (homAxiom (P := Fin 3)) z

example :
    LeanFormalizations.Quasicategories.overcategoryConeDiagram
      (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint (ForgetEnrichment.of SSet.{0} z))
      ((comparison z).app (op ⦋0⦌) ((coherentNerveVertexEquiv (fibratingSlice z)).symm a)) =
    (simplicialJoinStdIso 0 0).hom ≫
      (coherentNerveEdgeOfPoint (C := bifibrant Chain)
        (eHomEquiv SSet.{0} (chainArrow (show (0 : Fin 3) ≤ 2 by decide)))).val :=
  comparison_ofFibration _ _

example :
    LeanFormalizations.Quasicategories.overcategoryConeDiagram
      (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint (ForgetEnrichment.of SSet.{0} z))
      ((comparison z).app (op ⦋0⦌) ((coherentNerveVertexEquiv (fibratingSlice z)).symm b)) =
    (simplicialJoinStdIso 0 0).hom ≫
      (coherentNerveEdgeOfPoint (C := bifibrant Chain)
        (eHomEquiv SSet.{0} (chainArrow (show (1 : Fin 3) ≤ 2 by decide)))).val :=
  comparison_ofFibration _ _

example :
    (coherentNerveEdgeOfPoint (C := fibratingSlice z)
      (pointOfTriangle (f := chainArrow (show (0 : Fin 3) ≤ 2 by decide))
        (g := chainArrow (show (1 : Fin 3) ≤ 2 by decide))
        ⟨by trivial⟩ ⟨by trivial⟩ (chainArrow (show (0 : Fin 3) ≤ 1 by decide))
        chainArrow_triangle)).val ≫ comparison z ≫
      LeanFormalizations.Quasicategories.leftJoinExtensionsProjection
        (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint (ForgetEnrichment.of SSet.{0} z)) =
    (coherentNerveEdgeOfPoint (C := bifibrant Chain)
      (eHomEquiv SSet.{0} (chainArrow (show (0 : Fin 3) ≤ 1 by decide)))).val :=
  comparison_ofTriangle _ _ _ _

section MixedUniverse

variable {D : Type 1} [Category.{0} D] [ModelCategory D]
  [EnrichedOrdinaryCategory SSet.{0} D]

example (M : IsSimplicialModelCategory.{0} D) (Z : D)
    (hZ : IsCofibrant Z ∧ IsFibrant Z) :
    SimplicialMap.IsCategoricalEquivalence (comparisonInObjectUniverse D Z hZ) :=
  categoricalEquivalenceInObjectUniverse D M Z hZ

end MixedUniverse
