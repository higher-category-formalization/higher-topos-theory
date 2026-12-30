module

import HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter5.IndKappaCanonicalChoice
import all HigherToposTheory.Chapter5.IndSmallColimitCocompletion
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Witnesses for HTT Remark 5.4.2.18 (`IndKappaCanonicalChoice`)

Instantiates the global contractible-choice and canonical-representative results for
`Ind_κ : Cat_∞ ⟶ Acc_κ` at `κ = ℵ₀` on the non-discrete, finite-colimit-admitting
`∞`-category `C = nerve (Fin 2)`:

1. `indKappaChoiceSpace ℵ₀` is a contractible Kan complex, and every vertex carries a localization
   functor `ulift(catInfinity.{0}) ⟶ Acc_{ℵ₀}` homotopic to `indKappaFunctor ℵ₀`.
2. `nerve (Fin 2)` admits finite colimits (`IsKappaClosed`), so for *every* choice of `Ind_{ℵ₀}`,
   its image on `nerve (Fin 2)` is equivalent in `Acc_{ℵ₀}` (and categorically equivalent) to the
   canonical HTT Definition 5.3.5.1 representative `indObjects (nerve (Fin 2)) ℵ₀`, whose Yoneda
   embedding preserves all finite colimits.
3. Non-degeneracy: the representables `j(0)` and `j(1)` inside `indObjects (nerve (Fin 2)) ℵ₀`
   are not isomorphic, witnessing that the canonical representative retains the non-invertible
   arrow structure of `nerve (Fin 2)`.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.AccessibleLocalization
open HigherToposTheory.IndCanonicalRepresentative
open HigherToposTheory.IndKappaCanonicalChoice
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.IndKappaCanonicalChoice

noncomputable section

private abbrev κ₀ : Cardinal.{0} := Cardinal.aleph0.{0}
private lemma hκ₀ : κ₀.IsRegular := Cardinal.isRegular_aleph0

private abbrev fin2Cat : SmallQuasicategory.{0} := ⟨nerve (Fin 2), inferInstance⟩

private def fin2Cocone {P : Type} [SmallCategory P] [Fintype P] (F : P ⥤ Fin 2) :
    Cocone F where
  pt := Finset.univ.sup F.obj
  ι :=
    { app := fun p ↦ homOfLE (Finset.le_sup (f := F.obj) (Finset.mem_univ p))
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private def fin2IsColimit {P : Type} [SmallCategory P] [Fintype P] (F : P ⥤ Fin 2) :
    IsColimit (fin2Cocone F) where
  desc s := homOfLE (Finset.sup_le fun p _ ↦ leOfHom (s.ι.app p))
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

private theorem isKappaClosed_fin2 :
    IsKappaClosed fin2Cat.1 κ₀ := by
  refine ⟨inferInstance, hκ₀, fun {K} hK p ↦ ?_⟩
  have : K.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1 hK
  obtain ⟨P, _, _, _, f, hf⟩ := exists_isCofinal_nerve_finite_poset K
  obtain ⟨F, hF⟩ : ∃ F : P ⥤ Fin 2, nerveMap F = f ≫ p := by
    obtain ⟨F, hF⟩ := (nerveFunctor.{0, 0}).map_surjective (X := Cat.of P) (Y := Cat.of (Fin 2)) (f ≫ p)
    exact ⟨F.toFunctor, hF⟩
  have := Fintype.ofFinite P
  obtain ⟨c, hc, hcc⟩ := exists_colimit_of_isCofinal hf p ⟨nerveCoconeDiagram (fin2Cocone F),
    (nerveCoconeDiagram_inl _).trans hF,
    (isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨fin2IsColimit F⟩⟩
  exact ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c, hc⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩

/-- The global space of choices for `Ind_{ℵ₀} : Cat_∞ ⟶ Acc_{ℵ₀}` is a contractible Kan complex,
and every choice evaluates on the non-discrete finite-colimit-admitting `∞`-category `nerve (Fin 2)`
to an object equivalent to the canonical Definition 5.3.5.1 representative
`indObjects (nerve (Fin 2)) ℵ₀`. -/
theorem fin2_indKappa_canonical_witness :
    ((indKappaChoiceSpace.{0} κ₀ hκ₀).KanComplex ∧
      IsWeaklyContractible (indKappaChoiceSpace.{0} κ₀ hκ₀)) ∧
    (∀ {F : (SSet.uliftFunctor.{2, 1}).obj catInfinity.{0} ⟶
        AccessibleLocalization.accKappa.{0} κ₀},
      IsQuasicategoryLeftAdjoint F (accKappaCompactToUliftCatInfinity.{0} κ₀) →
      Nonempty
        (HomotopyCategory.mk (F.app (op ⦋0⦌) (ULift.up (catInfinity.vertexEquiv.symm fin2Cat))) ≅
          HomotopyCategory.mk ((coherentNerveVertexEquiv (accKappaSimplicial.{0} κ₀)).symm
            (indObjectsAccKappa fin2Cat.1 hκ₀))) ∧
      ∃ e : (coherentNerveVertexEquiv (accKappaSimplicial.{0} κ₀)
          (F.app (op ⦋0⦌) (ULift.up (catInfinity.vertexEquiv.symm fin2Cat)))).1.1 ⟶
        (indObjects fin2Cat.1 κ₀ : SSet.{1}),
        categoricalEquivalences e) := by
  have h := indKappa_finiteColimits_canonicalRepresentative.{0} κ₀ hκ₀ fin2Cat isKappaClosed_fin2
  exact ⟨h.1, h.2.1⟩

/-- Non-degeneracy witness: in the canonical representative `indObjects (nerve (Fin 2)) ℵ₀`, the
representables of `0` and `1` are not isomorphic in the homotopy category. -/
theorem fin2_indObjects_representables_not_iso :
    IsEmpty
      (HomotopyCategory.mk ((indYonedaEmbedding fin2Cat.1 κ₀ hκ₀).app (op ⦋0⦌)
          (ULift.up (nerveEquiv.symm (0 : Fin 2)))) ≅
        HomotopyCategory.mk ((indYonedaEmbedding fin2Cat.1 κ₀ hκ₀).app (op ⦋0⦌)
          (ULift.up (nerveEquiv.symm (1 : Fin 2))))) := by
  let j := indYonedaEmbedding fin2Cat.1 κ₀ hκ₀
  have hjFF := (indYonedaEmbedding_isFullyFaithful fin2Cat.1 κ₀ hκ₀).ordinary.some
  refine ⟨fun iso ↦ ?_⟩
  let u0 : ((SSet.uliftFunctor.{1, 0}).obj fin2Cat.1) _⦋0⦌ :=
    ULift.up (nerveEquiv.symm (0 : Fin 2))
  let u1 : ((SSet.uliftFunctor.{1, 0}).obj fin2Cat.1) _⦋0⦌ :=
    ULift.up (nerveEquiv.symm (1 : Fin 2))
  let : ((SSet.uliftFunctor.{1, 0}).obj fin2Cat.1).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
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

end

end HigherToposTheory.Examples.IndKappaCanonicalChoice
