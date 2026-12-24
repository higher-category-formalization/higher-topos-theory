module

import HigherToposTheory.Chapter6.GiraudFiniteSite
import all HigherToposTheory.Chapter5.SimpsonPresentability
import all HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.GiraudPresheafPresentation
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

/-! HTT 6.1.5.3 on the original presheaves over the walking arrow. The
presheaf value and size bound are 0 and the target ambient is 2. The
actual compact model carries the limiting cone on the nonconstant diagram
and its image through the literal Yoneda restriction of the reflector. -/

namespace HigherToposTheory.Examples.GiraudPresheafPresentation

noncomputable section

private abbrev A : SSet.{0} := Δ[1]
private abbrev X : SSet.{2} := PresheafAmbient.presheaves.{0,2} A
private abbrev T : SSet.{2} := IndAmbient.ambientSource.{0,2} A

private instance : A.Quasicategory := quasicategory_stdSimplex 1
private instance : X.Quasicategory :=
  (quasicategory_ulift_iff (printedPresheaves A)).2 (functorSimplicialSet_quasicategory _ _)
private instance : T.Quasicategory :=
  (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff A).2 inferInstance)

private theorem presentablePresheaves : IsIndPresentableQuasicategory.{0,2} X := by
  have hFF := categoricalEquivalences.fullyFaithful (categoricalEquivalences.id_mem X)
  have hAdj : IsQuasicategoryLeftAdjoint (𝟙 X) (𝟙 X) :=
    adjunction_of_equivalence_and_inverse hFF
      (by rw [Category.id_comp]; exact AreHomotopic.refl _)
  apply ((simpsonPresentability_tfae.{0,2} X).out 5 1).1
  exact ⟨A, inferInstance, 𝟙 X, 𝟙 X, hAdj, hFF, Cardinal.aleph0, Cardinal.isRegular_aleph0,
    fun _ c hc ↦ by
      have h : c ≫ ((𝟙 X) ≫ 𝟙 X) = c := by simp
      exact h.symm ▸ hc⟩

private abbrev vertex (i : Fin 2) : T _⦋0⦌ :=
  ULift.up (ULift.up (SSet.stdSimplex.obj₀Equiv.symm i))

private abbrev j : T ⟶ X := PresheafAmbient.yoneda.{0,2} A

private theorem yonedaFullyFaithful : SimplicialMap.IsFullyFaithful j := by
  let Q := fullVertexImage j
  let : Q.toSSet.Quasicategory := fullSubcategory_quasicategory _
  rw [← toFullVertexImage_ι j]
  exact SimplicialMap.IsFullyFaithful.comp_of_quasicategories
    (categoricalEquivalences.fullyFaithful (PresheafAmbient.categoricalEquivalences_yonedaCorestriction A))
    (isFullyFaithful_fullSubcategory_ι _)

private abbrev originalVertex (k : Fin 2) : X _⦋0⦌ := j.app (op ⦋0⦌) (vertex k)

private theorem originalCompact (k : Fin 2) (τ : Cardinal.{0}) (hτ : τ.IsRegular) :
    IsKappaCompactObject.{2,0,0} τ (originalVertex k) :=
  (isKappaCompactObject_iff τ _).2
    ⟨⟨inferInstance, hτ, fun _ d ↦ presentablePresheaves.2 d⟩,
      isSmallKappaCompact_ambientYonedaVertex (vertex k) τ⟩

private theorem noReverseEdge (e : T.Edge (vertex 1) (vertex 0)) : False := by
  have e0 : e.edge.down.down (0 : Fin 2) = 1 := by
    have h := congrArg (fun z ↦ SSet.stdSimplex.obj₀Equiv.{0} z.down.down) e.src_eq
    change e.edge.down.down (0 : Fin 2) = 1 at h
    exact h
  have e1 : e.edge.down.down (1 : Fin 2) = 0 := by
    have h := congrArg (fun z ↦ SSet.stdSimplex.obj₀Equiv.{0} z.down.down) e.tgt_eq
    change e.edge.down.down (1 : Fin 2) = 0 at h
    exact h
  have h : e.edge.down.down (0 : Fin 2) ≤ e.edge.down.down (1 : Fin 2) :=
    e.edge.down.down.down.toOrderHom.monotone (by decide)
  rw [e0, e1] at h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem noReverseHom
    (f : HomotopyCategory.mk (originalVertex 1) ⟶ HomotopyCategory.mk (originalVertex 0)) : False := by
  obtain ⟨ff⟩ := yonedaFullyFaithful.ordinary
  let g : HomotopyCategory.mk (vertex 1) ⟶ HomotopyCategory.mk (vertex 0) :=
    ff.preimage (X := HomotopyCategory.mk (vertex 1)) (Y := HomotopyCategory.mk (vertex 0)) f
  obtain ⟨e, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
  exact noReverseEdge e

private def forwardEdge : T.Edge (vertex 0) (vertex 1) :=
  SSet.Edge.mk (ULift.up (ULift.up (stdSimplex.edge 1 0 1 (by decide))))
    (congrArg (fun z : A _⦋0⦌ ↦ ULift.up (ULift.up z)) (by decide))
    (congrArg (fun z : A _⦋0⦌ ↦ ULift.up (ULift.up z)) (by decide))

set_option backward.isDefEq.respectTransparency false in
example : ∃ (τ : Cardinal.{0}) (_ : τ.IsRegular), Cardinal.aleph0 < τ ∧
    ∃ (B : SSet.{0}) (_ : B.Quasicategory) (L : PresheafAmbient.presheaves.{0,2} B ⟶ X)
      (i : IndAmbient.ambientSource.{0,2} B ⟶ X)
      (a b : (IndAmbient.ambientSource.{0,2} B) _⦋0⦌)
      (e : (IndAmbient.ambientSource.{0,2} B).Edge a b)
      (q : IndAmbient.ambientSource.{0,2} B ⟶
        (TauCompactSmallLimits.kappaCompactFullSubcategory.{2,0,0} X τ).toSSet)
      (ea : HomotopyCategory.mk (i.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk (originalVertex 0))
      (eb : HomotopyCategory.mk (i.app (op ⦋0⦌) b) ≅ HomotopyCategory.mk (originalVertex 1))
      (p : simplicialLeftCone (Δ[1] : SSet.{2}) ⟶ IndAmbient.ambientSource.{0,2} B),
        a ≠ b ∧
        (mapHomotopyCategory i).map (HomotopyCategory.homMk e) =
          ea.hom ≫ HomotopyCategory.homMk (forwardEdge.map j) ≫ eb.inv ∧
        simplicialLeftConeDiagram.app Δ[1] ≫ p = SSet.yonedaEquiv.symm e.edge ∧
        IsLimitDiagram p ∧
        IsLimitDiagram (p ≫ q) ∧
        (p ≫ q) ≫ (TauCompactSmallLimits.kappaCompactFullSubcategory.{2,0,0} X τ).ι = p ≫ i ∧
        IsLimitDiagram (p ≫ i) ∧
          IsLimitDiagram (p ≫ (PresheafAmbient.yoneda.{0,2} B ≫ L)) := by
  obtain ⟨τ, hτ, hUncountable, _, B, hB, hFinite, F, hF, i, hFi, hi, hFull, hCover,
    hSource, ⟨q, hqCat, hq⟩, g, L, _, _, _, _, hYoneda⟩ :=
    exists_finiteSiteReflection_withCompactModel_above presentablePresheaves Cardinal.aleph0
  let : B.Quasicategory := hB
  let S := IndAmbient.ambientSource.{0,2} B
  let : S.Quasicategory := (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff B).2 hB)
  obtain ⟨a, ⟨ea⟩⟩ := hCover _ (originalCompact 0 τ hτ)
  obtain ⟨b, ⟨eb⟩⟩ := hCover _ (originalCompact 1 τ hτ)
  have hNe : a ≠ b := fun h ↦ noReverseHom (eb.inv ≫ eqToHom (congrArg (fun c ↦
    HomotopyCategory.mk (i.app (op ⦋0⦌) c)) h.symm) ≫ ea.hom)
  obtain ⟨ff⟩ := hFull.ordinary
  let θ := ea.hom ≫ HomotopyCategory.homMk (forwardEdge.map j) ≫ eb.inv
  let m : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b :=
    ff.preimage (X := HomotopyCategory.mk a) (Y := HomotopyCategory.mk b) θ
  obtain ⟨z, hz⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom m
  have hzImage : (mapHomotopyCategory i).map (HomotopyCategory.homMk z) = θ :=
    (congrArg ((mapHomotopyCategory i).map (X := HomotopyCategory.mk a) (Y := HomotopyCategory.mk b)) hz).trans
      (ff.map_preimage (X := HomotopyCategory.mk a) (Y := HomotopyCategory.mk b) θ)
  let d : (Δ[1] : SSet.{2}) ⟶ S := SSet.yonedaEquiv.symm z.edge
  let Q := TauCompactSmallLimits.kappaCompactFullSubcategory.{2,0,0} X τ
  let : Q.toSSet.Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨v, hv⟩ := (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hSource) Δ[1] d
  let p := simplicialOvercategoryVertexEquiv d v
  have hp := (isInfinityLimit_iff_isLimitDiagram _ _).1 hv
  exact ⟨τ, hτ, hUncountable, B, hB, L, i, a, b, z, q, ea, eb, p.val, hNe, hzImage,
    p.property, hp, (isLimitDiagram_comp_iff_of_categoricalEquivalences hqCat p.val).2 hp,
    by rw [Category.assoc, hq], (isLeftExact_iff_preservesFiniteLimitDiagrams hSource i).1 hi Δ[1] p.val hp,
    (isLeftExact_iff_preservesFiniteLimitDiagrams hSource _).1 hYoneda Δ[1] p.val hp⟩

end
end HigherToposTheory.Examples.GiraudPresheafPresentation
