module

import HigherToposTheory.Chapter5.PresheafLeftAdjoint
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Witnesses for HTT Remark 5.5.3.7 (`PresheafLeftAdjoint`)

1. **Positive non-discrete witness**: `presheafReflectorChoiceSpace.{0}` is a contractible Kan
   complex, `presheafToPrL.{0}` evaluates on the non-discrete `∞`-category `nerve (Fin 2)` to an
   object isomorphic in `h(Pr^L)` (and categorically equivalent) to `printedPresheaves (nerve (Fin 2))`,
   and admits a natural unit transformation into `largeCatInfinity.{0}`.
2. **Non-constancy witness**: `presheafToPrL.{0}` is non-constant on objects — its values on
   `nerve (Fin 2)` and on the empty `∞`-category `nerve PEmpty` are not isomorphic in `h(Pr^L)`,
   because `printedPresheaves (nerve (Fin 2))` contains two non-isomorphic representables
   `j(0) ≇ j(1)` whereas `printedPresheaves (nerve PEmpty)` has a unique vertex.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.PresheafLeftAdjoint
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.PresheafLeftAdjoint

noncomputable section

private abbrev fin2Cat : SmallQuasicategory.{0} := ⟨nerve (Fin 2), inferInstance⟩

private abbrev emptyCat : SmallQuasicategory.{0} := ⟨nerve PEmpty.{1}, inferInstance⟩

/-- The presheaf left adjoint has a contractible Kan complex of choices, sends `nerve (Fin 2)` to
`printedPresheaves (nerve (Fin 2))` up to equivalence in `Pr^L` and categorical equivalence, and
carries a natural unit transformation into `largeCatInfinity.{0}`. -/
theorem fin2_presheafLeftAdjoint_witness :
    (presheafReflectorChoiceSpace.{0}.KanComplex ∧
      IsWeaklyContractible presheafReflectorChoiceSpace.{0}) ∧
    Nonempty
      (HomotopyCategory.mk (presheafToPrL.{0}.app (op ⦋0⦌)
          (ULift.up (catInfinity.vertexEquiv.symm fin2Cat))) ≅
        HomotopyCategory.mk (prLSubToPrL.{0}.app (op ⦋0⦌)
          (prLSubVertex (printedPresheavesPrL fin2Cat.1)))) ∧
    (∃ e : (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{0}
        ((presheafFunctor.{0}.app (op ⦋0⦌)
          (ULift.up (catInfinity.vertexEquiv.symm fin2Cat))).val)).cat.1 ⟶
      printedPresheaves fin2Cat.1,
      categoricalEquivalences e) ∧
    Nonempty (SSet.Homotopy
      (AccessibleLocalization.uliftCatInfinityToEssSmall.{0} ≫ essSmallToAdjunction.{0} ≫
        presheafAdjunctionToLargeCat.{0})
      (presheafToPrL.{0} ≫ HigherToposTheory.prL.{0}.ι)) :=
  ⟨⟨kanComplex_presheafReflectorChoiceSpace.{0},
      isWeaklyContractible_presheafReflectorChoiceSpace.{0}⟩,
    presheafToPrL_obj_iso_printedPresheaves fin2Cat,
    exists_categoricalEquivalence_presheafFunctor_obj_printedPresheaves fin2Cat,
    exists_natural_unit_to_largeCatInfinity.{0}⟩

/-- Every two vertices of `printedPresheaves emptyCat.1` are equal. -/
private theorem subsingleton_printedPresheaves_empty :
    Subsingleton ((printedPresheaves emptyCat.1) _⦋0⦌) := by
  refine ⟨fun x y ↦ ?_⟩
  apply (functionSpaceVertexEquiv _ _).symm.injective
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  exact (s.down.obj 0).elim

/-- In `printedPresheaves (nerve (Fin 2))`, the representables of `0` and `1` are not isomorphic. -/
private theorem fin2_printedPresheaves_representables_not_iso :
    IsEmpty
      (HomotopyCategory.mk ((printedYonedaEmbedding fin2Cat.1).app (op ⦋0⦌)
          (ULift.up (nerveEquiv.symm (0 : Fin 2)))) ≅
        HomotopyCategory.mk ((printedYonedaEmbedding fin2Cat.1).app (op ⦋0⦌)
          (ULift.up (nerveEquiv.symm (1 : Fin 2))))) := by
  have hjFF := (printedYonedaEmbedding_isFullyFaithful (A := fin2Cat.1)).ordinary.some
  let : ((SSet.uliftFunctor.{1, 0}).obj fin2Cat.1).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  refine ⟨fun iso ↦ ?_⟩
  let u0 : ((SSet.uliftFunctor.{1, 0}).obj fin2Cat.1) _⦋0⦌ :=
    ULift.up (nerveEquiv.symm (0 : Fin 2))
  let u1 : ((SSet.uliftFunctor.{1, 0}).obj fin2Cat.1) _⦋0⦌ :=
    ULift.up (nerveEquiv.symm (1 : Fin 2))
  let e10 : HomotopyCategory.mk u1 ⟶ HomotopyCategory.mk u0 :=
    hjFF.preimage (X := HomotopyCategory.mk u1) (Y := HomotopyCategory.mk u0) iso.inv
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom e10
  have hEdge : (fin2Cat.1).δ 1 e.edge.down = nerveEquiv.symm (1 : Fin 2) ∧
      (fin2Cat.1).δ 0 e.edge.down = nerveEquiv.symm (0 : Fin 2) :=
    ⟨congrArg ULift.down e.src_eq, congrArg ULift.down e.tgt_eq⟩
  have hLe : (1 : Fin 2) ≤ (0 : Fin 2) := by
    let c : ComposableArrows (Fin 2) 1 := e.edge.down
    have hc0 : c.obj 0 = 1 := congrArg (fun a : ComposableArrows (Fin 2) 0 ↦ a.obj 0) hEdge.1
    have hc1 : c.obj 1 = 0 := congrArg (fun a : ComposableArrows (Fin 2) 0 ↦ a.obj 0) hEdge.2
    exact leOfHom (eqToHom hc0.symm ≫ c.hom ≫ eqToHom hc1)
  exact absurd hLe (by decide)

/-- Non-constancy witness: `presheafToPrL.{0}` sends `nerve (Fin 2)` and the empty `∞`-category
to non-isomorphic objects of `h(Pr^L)`. -/
theorem presheafToPrL_fin2_not_iso_empty :
    IsEmpty
      (HomotopyCategory.mk (presheafToPrL.{0}.app (op ⦋0⦌)
          (ULift.up (catInfinity.vertexEquiv.symm fin2Cat))) ≅
        HomotopyCategory.mk (presheafToPrL.{0}.app (op ⦋0⦌)
          (ULift.up (catInfinity.vertexEquiv.symm emptyCat)))) := by
  refine ⟨fun iso ↦ ?_⟩
  obtain ⟨e1, he1⟩ := exists_categoricalEquivalence_presheafFunctor_obj_printedPresheaves fin2Cat
  obtain ⟨e2, he2⟩ := exists_categoricalEquivalence_presheafFunctor_obj_printedPresheaves emptyCat
  let isoLarge := (SSet.mapHomotopyCategory HigherToposTheory.prL.{0}.ι).mapIso iso
  obtain ⟨eEdge, heEdge⟩ := exists_edge_of_homotopyCategory_hom isoLarge.hom
  have hIso : IsIso (HomotopyCategory.homMk eEdge) := by
    rw [heEdge]
    exact isoLarge.isIso_hom
  have hCat := (catInfinity.isIso_homMk_iff_categoricalEquivalences eEdge).1 hIso
  have hVertex (C₀ : SmallQuasicategory.{0}) :
      catInfinity.vertexEquiv
        ((HigherToposTheory.prL.{0}.ι.app (op ⦋0⦌))
          (presheafToPrL.{0}.app (op ⦋0⦌) (ULift.up (catInfinity.vertexEquiv.symm C₀)))) =
      (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{0}
        ((presheafFunctor.{0}.app (op ⦋0⦌)
          (ULift.up (catInfinity.vertexEquiv.symm C₀))).val)).cat := by
    have hComp : (HigherToposTheory.prL.{0}.ι.app (op ⦋0⦌))
          (presheafToPrL.{0}.app (op ⦋0⦌) (ULift.up (catInfinity.vertexEquiv.symm C₀))) =
        presheafAdjunctionToLargeCat.{0}.app (op ⦋0⦌)
          ((presheafFunctor.{0}.app (op ⦋0⦌)
            (ULift.up (catInfinity.vertexEquiv.symm C₀))).val) :=
      congrArg (fun φ : (SSet.uliftFunctor.{2, 1}).obj catInfinity.{0} ⟶ largeCatInfinity.{0} ↦
          φ.app (op ⦋0⦌) (ULift.up (catInfinity.vertexEquiv.symm C₀)))
        presheafToPrL_comp_ι.{0}
    exact (congrArg catInfinity.vertexEquiv hComp).trans (presheafAdjunctionToLargeCat_vertex _)
  have hx := hVertex fin2Cat
  have hy := hVertex emptyCat
  let : (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{0}
      ((presheafFunctor.{0}.app (op ⦋0⦌)
        (ULift.up (catInfinity.vertexEquiv.symm fin2Cat))).val)).cat.1.Quasicategory :=
    (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{0} _).cat.2
  obtain ⟨e1Inv, h1, h2⟩ := (categoricalEquivalences_iff_exists_inverse e1).1 he1
  have he1Inv : categoricalEquivalences e1Inv :=
    (categoricalEquivalences_iff_exists_inverse e1Inv).2 ⟨e1, h2, h1⟩
  let eqv : printedPresheaves fin2Cat.1 ⟶ printedPresheaves emptyCat.1 :=
    e1Inv ≫ eqToHom (congrArg (fun C : SmallQuasicategory.{1} ↦ C.1) hx).symm ≫
      catInfinity.edgeFunctor eEdge ≫
      eqToHom (congrArg (fun C : SmallQuasicategory.{1} ↦ C.1) hy) ≫ e2
  have heqv : categoricalEquivalences eqv :=
    categoricalEquivalences.comp_mem _ _ he1Inv
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences.comp_mem _ _ hCat
          (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) he2)))
  have hFF := (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences heqv).ordinary.some
  let x0 := (printedYonedaEmbedding fin2Cat.1).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm (0 : Fin 2)))
  let x1 := (printedYonedaEmbedding fin2Cat.1).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm (1 : Fin 2)))
  have hEqImg : eqv.app (op ⦋0⦌) x0 = eqv.app (op ⦋0⦌) x1 :=
    subsingleton_printedPresheaves_empty.elim _ _
  let isoImg : (SSet.mapHomotopyCategory eqv).obj (HomotopyCategory.mk x0) ≅
      (SSet.mapHomotopyCategory eqv).obj (HomotopyCategory.mk x1) :=
    eqToIso (congrArg HomotopyCategory.mk hEqImg)
  exact fin2_printedPresheaves_representables_not_iso.false (hFF.preimageIso isoImg)

end

end HigherToposTheory.Examples.PresheafLeftAdjoint
