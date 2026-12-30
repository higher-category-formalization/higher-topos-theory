module

import HigherToposTheory.Chapter6.ToposSectionSpaces
import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.FullyFaithfulPresheafFunctors
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Moving examples for HTT Lemma 6.3.3.2

Let `Y := printedPresheaves Δ[1]`, the ∞-topos of presheaves of spaces on `Δ[1]`, and let
`prodProj : Y ⊗ Δ[1] ⟶ Δ[1]` be the product projection.  Lemma 6.3.3.2 (in the trivialized
form `isInfinityTopos_sectionSpace_of_trivialization`) shows unconditionally that the section
spaces of `prodProj` over `𝟙 Δ[1]` and over the non-constant collapse `Δ[2] ⟶ Δ[1]` are
∞-topoi.  We exhibit a genuinely moving section `movingSectionVertex` (the Yoneda embedding
of `Δ[1]`), whose evaluations at the two endpoints of `Δ[1]` are the distinct representable
presheaves.  Finally we instantiate the general theorem
`isInfinityTopos_sectionSpace_of_pullbackTopos` for any topos fibration over `Δ[1]` and the
non-constant diagram `Δ[2] ⟶ Δ[1]`, modulo the explicit hypothesis
`PullbackToposHypothesis`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
  (sectionSpace sectionSpaceHomEquiv sectionSpaceRestriction
   quasicategory_ulift_iff exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

namespace HigherToposTheoryExamples.ToposSectionSpaces

noncomputable section

/-! ### Non-trivial fiber ∞-topos `Y := printedPresheaves Δ[1]` -/

private abbrev I : SSet.{0} := Δ[1]
private abbrev i0 : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev i1 : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private abbrev Y : SSet.{1} := printedPresheaves I

private theorem adjunction_of_iso {A B : SSet.{1}} [B.Quasicategory] (e : A ≅ B) :
    IsQuasicategoryLeftAdjoint e.hom e.inv := by
  have : InnerFibration e.hom := (isCartesianFibration_of_isIso e.hom).innerFibration
  have : A.Quasicategory := SSet.quasicategory_of_innerFibration e.hom
  exact isQuasicategoryLeftAdjoint_section_trivial
    (trivialKanFibrations.of_isIso e.inv) e.hom e.hom_inv_id

private theorem leftExact_of_iso {A B : SSet.{1}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) [IsIso f] : IsLeftExact f := by
  have : A.op.Quasicategory := quasicategory_op
  have : B.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2
    (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map f))

/-- `Y = printedPresheaves Δ[1]` is an ∞-topos. -/
private theorem isInfinityTopos_Y : IsInfinityTopos.{0, 1} Y := by
  have : I.Quasicategory := quasicategory_stdSimplex 1
  let e : PresheafAmbient.presheaves.{0, 1} I ≅ Y := uliftFunctorSelfIso.{1} Y
  refine ⟨I, inferInstance, e.hom, e.inv, adjunction_of_iso e, ?_,
    leftExact_of_iso e.hom, Cardinal.aleph0, ?_⟩
  · exact ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1
  · rw [e.hom_inv_id]
    refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
    · intro K _ _ d
      obtain ⟨c, hc, hCol⟩ := exists_colimitDiagram_functorSpaces (d ≫ e.hom)
      change simplicialRightCone K ⟶ Y at c
      change simplicialRightConeDiagram.app K ≫ c = d ≫ e.hom at hc
      refine ⟨c ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hCol⟩
      rw [← Category.assoc, hc, Category.assoc, e.hom_inv_id, Category.comp_id]
    · intro K _ _ c hc
      exact (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc

/-- The two representable vertices of `Y = printedPresheaves Δ[1]` are distinct. -/
private theorem representables_ne : printedYonedaVertex i0 ≠ printedYonedaVertex i1 := by
  intro h
  have : I.Quasicategory := quasicategory_stdSimplex 1
  let j := printedYonedaEmbedding I
  have : (SSet.uliftFunctor.{1, 0}.obj I).Quasicategory := (quasicategory_ulift_iff I).2 inferInstance
  obtain ⟨hj⟩ := (printedYonedaEmbedding_isFullyFaithful I).ordinary
  have he : (mapHomotopyCategory j).obj (HomotopyCategory.mk (ULift.up i1)) =
      (mapHomotopyCategory j).obj (HomotopyCategory.mk (ULift.up i0)) :=
    congrArg HomotopyCategory.mk h.symm
  obtain ⟨g, _⟩ := exists_edge_of_homotopyCategory_hom (hj.preimage (eqToHom he))
  have hsrc : g.edge.down 0 = 1 :=
    congrArg (fun v : (SSet.uliftFunctor.{1, 0}.obj I) _⦋0⦌ ↦ v.down 0) g.src_eq
  have htgt : g.edge.down 1 = 0 :=
    congrArg (fun v : (SSet.uliftFunctor.{1, 0}.obj I) _⦋0⦌ ↦ v.down 0) g.tgt_eq
  have hle := stdSimplex.monotone_apply g.edge.down (show (0 : Fin 2) ≤ 1 by decide)
  change (g.edge.down 0 : Fin 2) ≤ g.edge.down 1 at hle
  rw [hsrc, htgt] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle


/-! ### Example 2: Non-discrete base `Δ[1]` with a genuinely moving section -/

private abbrev prodProj : Y ⊗ (Δ[1] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}) :=
  snd Y (Δ[1] : SSet.{1})

private def collapse2 : (Δ[2] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}) :=
  stdSimplex.map (SimplexCategory.mkHom ⟨fun i ↦ if i = 0 then 0 else 1, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩)

/-- Canonical isomorphism between `Δ[1]` in `SSet.{1}` and `uliftFunctor.obj (Δ[1] : SSet.{0})`. -/
private def stdSimplexUliftIso : (Δ[1] : SSet.{1}) ≅ SSet.uliftFunctor.{1, 0}.obj I where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ ULift.up (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x))
      naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.down)
      naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
  hom_inv_id := by
    ext d x
    exact stdSimplex.objEquiv.injective (Equiv.apply_symm_apply _ _)
  inv_hom_id := by
    ext d x
    cases x
    apply ULift.ext
    exact stdSimplex.objEquiv.injective (Equiv.apply_symm_apply _ _)

/-- A genuinely non-constant section `Δ[1] ⟶ Y` of `prodProj`, obtained from
the Yoneda embedding of `Δ[1]`. Its evaluations at the two endpoints `0` and `1` of `Δ[1]`
are `printedYonedaVertex 0 ≠ printedYonedaVertex 1`. -/
private def movingSectionMap : (Δ[1] : SSet.{1}) ⟶ Y :=
  stdSimplexUliftIso.hom ≫ printedYonedaEmbedding I

private def movingSectionVertex : (sectionSpace prodProj (𝟙 (Δ[1] : SSet.{1}))) _⦋0⦌ :=
  SSet.yonedaEquiv
    ((sectionSpaceHomEquiv prodProj (𝟙 (Δ[1] : SSet.{1})) (Δ[0] : SSet.{1})).symm
      ⟨lift (fst (Δ[1] : SSet.{1}) (Δ[0] : SSet.{1}) ≫ movingSectionMap)
          (fst (Δ[1] : SSet.{1}) (Δ[0] : SSet.{1})),
       by simp [prodProj]⟩)

/-- **Moving witness (non-discrete base `Δ[1]`):** the section spaces of the product
projection `prodProj : P(Δ[1]) ⊗ Δ[1] ⟶ Δ[1]` over `𝟙 Δ[1]` and over the non-constant
diagram `collapse2 : Δ[2] ⟶ Δ[1]` are ∞-topoi, and `movingSectionVertex` evaluates to the
distinct representables at the two endpoints of `Δ[1]`. -/
example :
    IsInfinityTopos.{0, 1} (sectionSpace prodProj (𝟙 (Δ[1] : SSet.{1}))) ∧
    IsInfinityTopos.{0, 1} (sectionSpace prodProj collapse2) ∧
    (sectionEvaluation prodProj (𝟙 (Δ[1] : SSet.{1})) (stdSimplex.obj₀Equiv.symm 0) ≫
      pullback.fst prodProj _ ≫ fst Y (Δ[1] : SSet.{1})).app (op ⦋0⦌) movingSectionVertex ≠
    (sectionEvaluation prodProj (𝟙 (Δ[1] : SSet.{1})) (stdSimplex.obj₀Equiv.symm 1) ≫
      pullback.fst prodProj _ ≫ fst Y (Δ[1] : SSet.{1})).app (op ⦋0⦌) movingSectionVertex := by
  have : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := small_of_finite.{0, 1} Δ[1] inferInstance
  have : FunctorToTypes.Small.{0} (Δ[2] : SSet.{1}) := small_of_finite.{0, 1} Δ[2] inferInstance
  refine ⟨
    isInfinityTopos_sectionSpace_of_trivialization isInfinityTopos_Y (Iso.refl _)
      (Category.id_comp _) (𝟙 Δ[1]),
    isInfinityTopos_sectionSpace_of_trivialization isInfinityTopos_Y (Iso.refl _)
      (Category.id_comp _) collapse2, ?_⟩
  -- Compute the two endpoint evaluations of `movingSectionVertex`.
  have heval (k : (Δ[1] : SSet.{1}) _⦋0⦌) :
      (sectionEvaluation prodProj (𝟙 (Δ[1] : SSet.{1})) k ≫
        pullback.fst prodProj _ ≫ fst Y (Δ[1] : SSet.{1})).app (op ⦋0⦌) movingSectionVertex =
      movingSectionMap.app (op ⦋0⦌) k := by
    let secPt : (Δ[0] : SSet.{1}) ⟶ sectionSpace prodProj (𝟙 (Δ[1] : SSet.{1})) :=
      SSet.const movingSectionVertex
    have hcomp : secPt ≫ sectionEvaluation prodProj (𝟙 (Δ[1] : SSet.{1})) k ≫
        pullback.fst prodProj (SSet.const k) ≫ fst Y (Δ[1] : SSet.{1}) =
        SSet.const k ≫ movingSectionMap := by
      refine (comp_sectionEvaluation_fst_assoc prodProj (𝟙 Δ[1]) k secPt
        (fst Y (Δ[1] : SSet.{1}))).trans ?_
      dsimp only [secPt, movingSectionVertex]
      rw [← SSet.yonedaEquiv_symm_zero (SSet.yonedaEquiv _), Equiv.symm_apply_apply,
        Equiv.apply_symm_apply]
      simp
    have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    have hL : secPt.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = movingSectionVertex :=
      SSet.yonedaEquiv_const movingSectionVertex
    have hR : (SSet.const k : (Δ[0] : SSet.{1}) ⟶ Δ[1]).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = k :=
      SSet.yonedaEquiv_const k
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, hL, hR] at hpt
    exact hpt
  rw [heval, heval]
  exact representables_ne

/-- **General theorem on a non-constant diagram:** for every topos fibration over `Δ[1]`, the
section space over the non-constant collapse `Δ[2] ⟶ Δ[1]` is an ∞-topos, and evaluation at
each vertex and restriction along a face are `LTop`-morphisms (the topos statements modulo
`PullbackToposHypothesis`). -/
example (hPull : PullbackToposHypothesis.{0}) {X : SSet.{1}}
    {p : X ⟶ (Δ[1] : SSet.{1})} (hp : IsToposFibration.{0, 1} p) :
    IsInfinityTopos.{0, 1} (sectionSpace p collapse2) ∧
    IsInfinityTopos.{0, 1} (sectionSpace p (𝟙 (Δ[1] : SSet.{1}))) ∧
    (∀ k : (Δ[2] : SSet.{1}) _⦋0⦌, IsLTopMorphism.{0} (sectionEvaluation p collapse2 k)) ∧
    IsLTopMorphism.{0} (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2)) p
      (𝟙 (Δ[1] : SSet.{1}))) := by
  have : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := small_of_finite.{0, 1} Δ[1] inferInstance
  have : FunctorToTypes.Small.{0} (Δ[2] : SSet.{1}) := small_of_finite.{0, 1} Δ[2] inferInstance
  exact ⟨isInfinityTopos_sectionSpace_of_pullbackTopos hPull hp collapse2,
    isInfinityTopos_sectionSpace_id_of_pullbackTopos hPull hp,
    isLTopMorphism_sectionEvaluation hp collapse2,
    isLTopMorphism_sectionSpaceRestriction hp (𝟙 Δ[1]) (stdSimplex.δ (1 : Fin 2))⟩

end

end HigherToposTheoryExamples.ToposSectionSpaces
