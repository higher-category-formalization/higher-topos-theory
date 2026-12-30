module

import all HigherToposTheory.Chapter5.IndPrintedEquivalenceCriterion
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import all HigherToposTheory.Chapter5.AccessibleJoyalHomotopyPullbacks
public import HigherToposTheory.Chapter5.SaturatedArrowRetracts
public import HigherToposTheory.Chapter5.SaturatedClosure
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import all HigherToposTheory.Chapter5.AccessibleFunctorIndExtension
import all HigherToposTheory.Chapter5.CompactColimits
import all HigherToposTheory.Chapter5.LocalizationColimits
import all HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import HigherToposTheory.Chapter4.FullKappaSmallColimitPreservation
import all HigherToposTheory.Chapter5.IndAmbientEquivalenceCriterion
import all HigherToposTheory.Chapter5.IndAmbientUniversalProperty
import all HigherToposTheory.Chapter5.IndUniversalProperty
import all HigherToposTheory.Chapter5.IndUniversalPropertyFixedAmbient
import HigherToposTheory.Chapter5.KappaAccessibleQuasicategories
public import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import all HigherToposTheory.Chapter5.SimpsonIndSmallColimits
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import all HigherToposTheory.Chapter5.SimpsonPresentability
import all HigherToposTheory.Chapter5.StronglySaturatedUndercategories
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.CompactIndIdempotentCompletion
import HigherToposTheory.Chapter5.IndDegreewiseSmallMappingSpaces
import all HigherToposTheory.Chapter5.CompactDiagramClosure
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks

/-!
# Saturated arrow subcategories

Proof pieces for [HTT Lemma 5.5.5.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=505),
April 2017, pp. 487–488. The arrows and cocones throughout are in the original
quasicategory and its literal internal hom out of `Δ[1]`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom
  simplicialJoinInl simplicialJoinInr)
open scoped Simplicial

universe u w

namespace HigherToposTheory

noncomputable section

private abbrev Edge (C : SSet.{u}) := (Δ[1] : SSet.{u}) ⟶ C
private abbrev Arrows (C : SSet.{u}) := (ihom (Δ[1] : SSet.{u})).obj C

private abbrev arrowAt {C K : SSet.{u}} (d : K ⟶ Arrows C) (x : K _⦋0⦌) :
    Edge C :=
  edgeOfArrowVertex (d.app (op ⦋0⦌) x)

private abbrev arrowProperty {C : SSet.{u}} (S : Set (Edge C)) :
    ObjectProperty (Arrows C).HomotopyCategory :=
  fun x ↦ edgeOfArrowVertex (HomotopyCategory.objEquiv x) ∈ S

private abbrev arrowsOf {C : SSet.{u}} (S : Set (Edge C)) :=
  fullSubcategory (Arrows C) (arrowProperty S)

private abbrev ArrowColimitClosure {C : SSet.{u}} (S : Set (Edge C)) : Prop :=
  ∀ {K : SSet.{u}} {q : simplicialRightCone K ⟶ Arrows C},
    FunctorToTypes.Small.{w} K → IsColimitDiagram q →
    (∀ x : K _⦋0⦌, arrowAt (simplicialRightConeDiagram.app K ≫ q) x ∈ S) →
    arrowAt q (simplicialRightConeVertex K) ∈ S

private abbrev SaturationAxioms {C : SSet.{u}} (S : Set (Edge C)) : Prop :=
  IsSaturated.{u,w} S

/-- Small generation is stated by a family of actual edges and the least
saturated class containing it. The family lives in the smallness universe. -/
private def SmallGeneration {C : SSet.{u}} (S : Set (Edge C)) : Prop :=
  ∃ (I : Type w) (g : I → Edge C), (∀ i, g i ∈ S) ∧
    ∀ T : Set (Edge C), SaturationAxioms.{u,w} T → (∀ i, g i ∈ T) → S ⊆ T

private theorem edgeOfArrowVertex_in_arrowsOf {C : SSet.{u}} {S : Set (Edge C)}
    (x : (arrowsOf S : SSet.{u}) _⦋0⦌) :
    edgeOfArrowVertex x.val ∈ S :=
  (mem_fullSubcategory_obj_zero (arrowProperty S) x.val).1 x.property

open LeanFormalizations.Quasicategories.ArrowHomotopyComparison in
set_option backward.isDefEq.respectTransparency false in
private theorem yonedaEquiv_symm_evaluatedEdge {C : SSet.{u}} (x : (Arrows C) _⦋0⦌) :
    SSet.yonedaEquiv.symm (evaluatedEdge x).edge = edgeOfArrowVertex x := by
  let J := (Δ[1] : SSet.{u})
  let t : (𝟙_ SSet.{u}) ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
  have ht : (SSet.unitHomEquiv (Arrows C)).symm x = t ≫ SSet.yonedaEquiv.symm x := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    have h : t.app (op ⦋0⦌) PUnit.unit = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    change x = (SSet.yonedaEquiv.symm x).app (op ⦋0⦌) (t.app (op ⦋0⦌) PUnit.unit)
    rw [h, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hρ : (ρ_ J).inv ≫ (J ◁ t) =
      CartesianMonoidalCategory.lift (𝟙 J) (stdSimplex.isTerminalObj₀.from J) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [J]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [evaluatedEdge_edge_uncurry, Equiv.symm_apply_apply, ht, uncurry',
    uncurry_natural_left, ← Category.assoc, hρ]
  rfl

private theorem mem_of_compStruct {C : SSet.{u}} {S : Set (Edge C)}
    (hS : SaturationAxioms.{u,w} S) {x y z : C _⦋0⦌}
    {a : C.Edge x y} {b : C.Edge y z} {c : C.Edge x z} (σ : SSet.Edge.CompStruct a b c)
    (ha : SSet.yonedaEquiv.symm a.edge ∈ S) (hb : SSet.yonedaEquiv.symm b.edge ∈ S) :
    SSet.yonedaEquiv.symm c.edge ∈ S := by
  have h := hS.comp (SSet.yonedaEquiv.symm σ.simplex)
  simp only [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂, σ.d₀, σ.d₁] at h
  exact h ha hb

private theorem isEquivalenceEdge_of_isIso_homMk {C : SSet.{u}} {x y : C _⦋0⦌}
    (a : C.Edge x y) (ha : IsIso (HomotopyCategory.homMk a)) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm a.edge) := by
  unfold IsEquivalenceEdge
  rw [Equiv.apply_symm_apply]
  obtain ⟨edge, rfl, rfl⟩ := a
  exact ha

open LeanFormalizations.Quasicategories.ArrowHomotopyComparison in
set_option backward.isDefEq.respectTransparency false in
/-- Equivalences of arrows preserve membership using only composition and
membership of equivalences. In particular no cancellation axiom is needed. -/
private theorem saturatedArrow_replete {C : SSet.{u}} [C.Quasicategory]
    {S : Set (Edge C)} (hS : SaturationAxioms.{u,w} S)
    {x y : (Arrows C) _⦋0⦌} (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    (hx : edgeOfArrowVertex x ∈ S) : edgeOfArrowVertex y ∈ S := by
  let Q := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison C
  let s := Q.mapIso e
  have h : s.inv.left ≫ (Q.obj (HomotopyCategory.mk x)).hom ≫ s.hom.right =
      (Q.obj (HomotopyCategory.mk y)).hom := by
    rw [← s.hom.w, ← Category.assoc]
    have hInv : s.inv.left ≫ s.hom.left = 𝟙 _ :=
      congrArg (fun f ↦ CategoryTheory.Arrow.Hom.left f) s.inv_hom_id
    rw [hInv, Category.id_comp]
  obtain ⟨a, ha⟩ := exists_edge_of_homotopyCategory_hom s.inv.left
  obtain ⟨b, hb⟩ := exists_edge_of_homotopyCategory_hom s.hom.right
  obtain ⟨d, hd⟩ := exists_edge_of_homotopyCategory_hom
    (s.inv.left ≫ (Q.obj (HomotopyCategory.mk x)).hom)
  have h₁ : HomotopyCategory.homMk a ≫ HomotopyCategory.homMk (evaluatedEdge x) =
      HomotopyCategory.homMk d := by
    rw [ha, hd]
    rfl
  have h₂ : HomotopyCategory.homMk d ≫ HomotopyCategory.homMk b =
      HomotopyCategory.homMk (evaluatedEdge y) := by
    rw [hd, hb, Category.assoc]
    exact h
  obtain ⟨σ⟩ := compStruct_of_homMk_comp_eq h₁
  obtain ⟨τ⟩ := compStruct_of_homMk_comp_eq h₂
  have hua : IsIso (HomotopyCategory.homMk a) := ha.symm ▸ inferInstance
  have hub : IsIso (HomotopyCategory.homMk b) := hb.symm ▸ inferInstance
  rw [← yonedaEquiv_symm_evaluatedEdge] at hx ⊢
  exact mem_of_compStruct hS τ
    (mem_of_compStruct hS σ (hS.equivalence (isEquivalenceEdge_of_isIso_homMk a hua)) hx)
    (hS.equivalence (isEquivalenceEdge_of_isIso_homMk b hub))

private theorem range_colimitCone_arrowsOf {C K : SSet.{u}} {S : Set (Edge C)}
    {c : simplicialRightCone K ⟶ Arrows C}
    (hK : ∀ x : K _⦋0⦌, arrowAt (simplicialRightConeDiagram.app K ≫ c) x ∈ S)
    (hTip : arrowAt c (simplicialRightConeVertex K) ∈ S) :
    Subcomplex.range c ≤ arrowsOf S := by
  apply simplicialJoin_range_le_fullSubcategory (arrowProperty S)
  · exact range_le_fullSubcategory_of_vertices (arrowProperty S) _ hK
  · apply range_le_fullSubcategory_of_vertices (arrowProperty S)
    intro x
    have hx : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    rw [hx]
    change edgeOfArrowVertex ((simplicialRightConePoint.app K ≫ c).app (op ⦋0⦌) _) ∈ S
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_comp]
    exact hTip

private theorem isColimitDiagram_of_arrowsOf {C K : SSet.{u}} {S : Set (Edge C)}
    (c : simplicialRightCone K ⟶ (arrowsOf S : SSet.{u}))
    (h : IsColimitDiagram (c ≫ (arrowsOf S).ι)) : IsColimitDiagram c := by
  let p := simplicialRightConeDiagram.app K ≫ c
  let x := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have hx : (simplicialUndercategoryVertexEquiv p x).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  rw [← hx, ← isInfinityColimit_iff_isColimitDiagram]
  apply isInfinityColimit_of_fullSubcategory (arrowProperty S) p
  rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp, hx]
  exact h

/-- A saturated edge class admits the original ambient small colimit cones
in its actual full subcategory, with strict equality after inclusion. -/
private theorem liftSmallColimit_arrowsOf {C K : SSet.{u}} {S : Set (Edge C)}
    (hS : ArrowColimitClosure.{u,w} S) (hK : FunctorToTypes.Small.{w} K)
    (d : K ⟶ (arrowsOf S : SSet.{u})) {c : simplicialRightCone K ⟶ Arrows C}
    (hc : IsColimitDiagram c)
    (hbase : simplicialRightConeDiagram.app K ≫ c = d ≫ (arrowsOf S).ι) :
    ∃ c' : simplicialRightCone K ⟶ (arrowsOf S : SSet.{u}),
      simplicialRightConeDiagram.app K ≫ c' = d ∧
      c' ≫ (arrowsOf S).ι = c ∧ IsColimitDiagram c' := by
  have hInput (x : K _⦋0⦌) :
      arrowAt (simplicialRightConeDiagram.app K ≫ c) x ∈ S := by
    rw [hbase]
    exact edgeOfArrowVertex_in_arrowsOf (d.app (op ⦋0⦌) x)
  have hRange := range_colimitCone_arrowsOf hInput (hS hK hc hInput)
  let c' := Subcomplex.lift c hRange
  have hc' : c' ≫ (arrowsOf S).ι = c := Subcomplex.lift_ι _ _
  refine ⟨c', (cancel_mono (arrowsOf S).ι).1 ?_, hc', isColimitDiagram_of_arrowsOf c' ?_⟩
  · rwa [Category.assoc, hc']
  · exact (congrArg (fun q : simplicialRightCone K ⟶ Arrows C ↦ IsColimitDiagram q) hc').mpr hc

private theorem admitsSmallColimits_arrows {C : SSet.{u}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w} C) :
    PresheafAmbient.AdmitsSmallColimits.{w} (Arrows C) := by
  intro K _ p
  obtain ⟨c, hbase, hc⟩ :=
    exists_colimitDiagram_functorSimplicialSet p (fun s ↦ hC (p ≫ evalAtVertex s C))
  exact ⟨c, hbase, hc⟩

private theorem admitsSmallColimits_arrowsOf {C : SSet.{u}} [C.Quasicategory] {S : Set (Edge C)}
    (hC : PresheafAmbient.AdmitsSmallColimits.{w} C) (hS : ArrowColimitClosure.{u,w} S) :
    PresheafAmbient.AdmitsSmallColimits.{w} (arrowsOf S : SSet.{u}) := by
  intro K hK d
  obtain ⟨c, hbase, hc⟩ := admitsSmallColimits_arrows hC (d ≫ (arrowsOf S).ι)
  obtain ⟨c', hbase', _, hc'⟩ := liftSmallColimit_arrowsOf hS hK d hc hbase
  exact ⟨c', hbase', hc'⟩

set_option backward.isDefEq.respectTransparency false in
/-- If the full subcategory contains an ambient colimit for a diagram, every
colimit of that same diagram in the full subcategory is an ambient colimit.
The comparison is made in the undercategory of the given diagram. -/
private theorem isColimitDiagram_comp_arrowsOf_ι {C K : SSet.{u}} [C.Quasicategory]
    {S : Set (Edge C)} (hC : PresheafAmbient.AdmitsSmallColimits.{w} C)
    (hS : ArrowColimitClosure.{u,w} S) [FunctorToTypes.Small.{w} K]
    (c : simplicialRightCone K ⟶ (arrowsOf S : SSet.{u}))
    (hc : IsColimitDiagram c) : IsColimitDiagram (c ≫ (arrowsOf S).ι) := by
  let D := arrowsOf S
  let : (Arrows C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let p := simplicialRightConeDiagram.app K ≫ c
  obtain ⟨q, hbase, hq⟩ := admitsSmallColimits_arrows hC (K := K) (p ≫ D.ι)
  obtain ⟨d, hd, hdi, hcol⟩ := liftSmallColimit_arrowsOf hS ‹_› p hq hbase
  let x := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  let y := (simplicialUndercategoryVertexEquiv p).symm ⟨d, hd⟩
  have hx : (simplicialUndercategoryVertexEquiv p x).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hy : (simplicialUndercategoryVertexEquiv p y).val = d :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hix : IsInfinityColimit p x := (isInfinityColimit_iff_isColimitDiagram p x).2 (by rwa [hx])
  have hiy : IsInfinityColimit p y := (isInfinityColimit_iff_isColimitDiagram p y).2 (by rwa [hy])
  obtain ⟨ix⟩ := hix.isHInitial.isInitial_homotopyCategory
  obtain ⟨iy⟩ := hiy.isHInitial.isInitial_homotopyCategory
  let m := simplicialUndercategoryPostcomp p D.ι
  let : (simplicialUndercategory (p ≫ D.ι)).Quasicategory := quasicategory_simplicialUndercategory _
  have hmy : IsInfinityColimit (p ≫ D.ι) (m.app (op ⦋0⦌) y) := by
    rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp, hy]
    exact (congrArg (fun t : simplicialRightCone K ⟶ Arrows C ↦ IsColimitDiagram t) hdi).mpr hq
  have hmx : IsInfinityColimit (p ≫ D.ι) (m.app (op ⦋0⦌) x) := by
    apply (isInfinityColimit_iff_isHInitial _ _).2
    let e : HomotopyCategory.mk (m.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (m.app (op ⦋0⦌) y) :=
      (mapHomotopyCategory m).mapIso (ix.uniqueUpToIso iy)
    exact (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e).2 hmy.isHInitial
  rwa [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp, hx] at hmx

/-- The chosen small family generates by literal colimit cones in the actual
full subcategory. The apex condition retains each original edge. -/
private def ArrowColimitGeneratingFamily {C : SSet.{u}} {I : Type w} (S : Set (Edge C))
    (g : I → (arrowsOf S : SSet.{u}) _⦋0⦌) : Prop :=
  ∀ a : (arrowsOf S : SSet.{u}) _⦋0⦌,
    ∃ (K : SSet.{u}) (c : simplicialRightCone K ⟶ (arrowsOf S : SSet.{u})),
      FunctorToTypes.Small.{w} K ∧ IsColimitDiagram c ∧
      c.app (op ⦋0⦌) (simplicialRightConeVertex K) = a ∧
      ∀ k : K _⦋0⦌, (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k ∈ Set.range g

set_option backward.isDefEq.respectTransparency false in
/-- The colimit-generating family in the converse of Lemma 5.5.5.9 generates
the original class. The proof uses the original colimit cone of each arrow
after its inclusion into the arrow quasicategory. -/
private theorem smallGeneration_of_arrowColimitGeneratingFamily {C : SSet.{u}}
    [C.Quasicategory] {S : Set (Edge C)} {I : Type w}
    (hC : PresheafAmbient.AdmitsSmallColimits.{w} C) (hS : ArrowColimitClosure.{u,w} S)
    (g : I → (arrowsOf S : SSet.{u}) _⦋0⦌)
    (hG : ArrowColimitGeneratingFamily S g) : SmallGeneration.{u,w} S := by
  refine ⟨I, fun i ↦ edgeOfArrowVertex (g i).val, fun i ↦ edgeOfArrowVertex_in_arrowsOf (g i), ?_⟩
  intro T hT hgen f hf
  have ha : arrowProperty S (HomotopyCategory.mk (arrowVertex f)) := by
    change edgeOfArrowVertex (arrowVertex f) ∈ S
    rwa [edgeOfArrowVertex_arrowVertex]
  let a : (arrowsOf S : SSet.{u}) _⦋0⦌ :=
    ⟨arrowVertex f, (mem_fullSubcategory_obj_zero (arrowProperty S) _).2 ha⟩
  obtain ⟨K, c, hK, hc, hTip, hDiag⟩ := hG a
  let : FunctorToTypes.Small.{w} K := hK
  have hAmbient := isColimitDiagram_comp_arrowsOf_ι hC hS c hc
  have hz := hT.colimit hK hAmbient (fun k ↦ by
    obtain ⟨i, hi⟩ := hDiag k
    rw [← Category.assoc (simplicialRightConeDiagram.app K) c (arrowsOf S).ι]
    change edgeOfArrowVertex (((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k).val) ∈ T
    rw [← hi]
    exact hgen i)
  change edgeOfArrowVertex ((c.app (op ⦋0⦌) (simplicialRightConeVertex K)).val) ∈ T at hz
  rw [hTip] at hz
  exact (edgeOfArrowVertex_arrowVertex f) ▸ hz


/-! The following private phase uses the exact reviewed #3041 and #2964 leaves. -/

universe s v b

open MorphismProperty
open LeanFormalizations.Quasicategories
  (IsKappaSmall arrowEndpoint isKappaSmall_aleph0_iff quasicategory_ulift_iff)
open IndAmbient

private abbrev endpoint {C : SSet.{b}} (i : Fin 2) (x : (Arrows C) _⦋0⦌) : C _⦋0⦌ :=
  (arrowEndpoint C i).app (op ⦋0⦌) x

private abbrev compactEndpoints {C : SSet.{b}} (κ : Cardinal.{v})
    (x : (Arrows C) _⦋0⦌) : Prop :=
  ∀ i : Fin 2, IsSmallKappaCompact.{b,v,s} (SSet.const (endpoint i x)) κ

private abbrev compactArrowProperty {C : SSet.{b}} (S : Set (Edge C)) (κ : Cardinal.{v}) :
    ObjectProperty (Arrows C).HomotopyCategory :=
  fun x ↦ arrowProperty S x ∧ compactEndpoints.{s,v,b} κ (HomotopyCategory.objEquiv x)

private abbrev compactArrows {C : SSet.{b}} (S : Set (Edge C)) (κ : Cardinal.{v}) :=
  fullSubcategory (Arrows C) (compactArrowProperty.{s,v,b} S κ)

private def compactArrowInclusion {C : SSet.{b}} (S : Set (Edge C)) (κ : Cardinal.{v}) :
    (compactArrows.{s,v,b} S κ : SSet.{b}) ⟶ (arrowsOf S : SSet.{b}) :=
  Subcomplex.homOfLE fun _ _ h vertex ↦ (h vertex).1

@[reassoc]
private theorem compactArrowInclusion_ι {C : SSet.{b}} (S : Set (Edge C)) (κ : Cardinal.{v}) :
    compactArrowInclusion.{s,v,b} S κ ≫ (arrowsOf S).ι = (compactArrows.{s,v,b} S κ).ι :=
  rfl

/-- The source and target of the actual arrow are precisely the two
evaluations in the original arrow quasicategory. -/
private theorem arrow_endpoint_eq {C : SSet.{b}} (f : Edge C) (i : Fin 2) :
    endpoint i (arrowVertex f) = f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) := by
  have h := diagramPoint_arrowEndpoint_vertex f i
  have hpt : diagramPoint f = SSet.const (arrowVertex f) := by
    exact SSet.yonedaEquiv_symm_zero (arrowVertex f) |>.symm
  rw [hpt, SSet.const_comp, SSet.const_comp] at h
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h

set_option backward.isDefEq.respectTransparency false in
private theorem isSmallKappaCompact_arrow {C : SSet.{b}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{b,v,s} C κ)
    (x : (Arrows C) _⦋0⦌) (h : compactEndpoints.{s,v,b} κ x) :
    IsSmallKappaCompact.{b,v,s} (SSet.const x) κ := by
  let f := edgeOfArrowVertex x
  have hx : diagramPoint f = SSet.const x := by
    rw [← arrowVertex_edgeOfArrowVertex x]
    exact (SSet.yonedaEquiv_symm_zero (arrowVertex f)).symm
  rw [← hx]
  have hsmall : IsKappaSmall (Δ[1] : SSet.{b}) κ :=
    ((isKappaSmall_aleph0_iff _).2 inferInstance).of_le hκ.aleph0_le
  refine @isSmallKappaCompact_diagramPoint_of_vertexwise_spaces.{b,v,s} (Δ[1] : SSet.{b}) C _ κ hκ hC hsmall f (fun z ↦ ?_)
  let i := stdSimplex.obj₀Equiv z
  have hzi : stdSimplex.obj₀Equiv.symm i = z := Equiv.symm_apply_apply _ _
  rw [SSet.const_comp, ← hzi, ← arrow_endpoint_eq, arrowVertex_edgeOfArrowVertex]
  exact @h i

set_option backward.isDefEq.respectTransparency false in
/-- A member of the full compact arrow subcategory is compact in the
original saturated arrow subcategory. The comparison applies to the
original filtered cone after the literal inclusion. -/
private theorem isKappaCompactVertex_compactArrow {C : SSet.{b}} [C.Quasicategory]
    {S : Set (Edge C)} {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hC : PresheafAmbient.AdmitsSmallColimits.{s} C) (hS : ArrowColimitClosure.{b,s} S)
    (x : (arrowsOf S : SSet.{b}) _⦋0⦌) (hx : compactEndpoints.{s,v,b} κ x.val) :
    IsKappaCompactVertex.{s,v,b} κ x := by
  let D := arrowsOf S
  let : (Arrows C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (D : SSet.{b}).Quasicategory := fullSubcategory_quasicategory _
  have hCκ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{b,v,s} C κ := fun {_} [_] _ p ↦ hC p
  have ha : IsSmallKappaCompact.{b,v,s} (SSet.const x.val) κ :=
    isSmallKappaCompact_arrow hκ hCκ x.val hx
  intro I _ hI c hc
  let : I.Quasicategory := hI.1
  apply (geometric_restriction_iff _ _ _).1
  apply (compact_test_iff_of_fullyFaithful D.ι (isFullyFaithful_fullSubcategory_ι _) x c).2
  apply (geometric_restriction_iff _ _ _).2
  exact (isColimitDiagram_corepresentingSpaces_iff _ _).1
    (ha hI (c ≫ D.ι) (isColimitDiagram_comp_arrowsOf_ι hC hS c hc))


private theorem isFullyFaithful_of_comp {A B D : SSet.{b}}
    [A.Quasicategory] [B.Quasicategory] [D.Quasicategory]
    (a : A ⟶ B) (j : B ⟶ D) (hj : SimplicialMap.IsFullyFaithful j)
    (haj : SimplicialMap.IsFullyFaithful (a ≫ j)) : SimplicialMap.IsFullyFaithful a := by
  apply (fullyFaithful_iff_geometric a).2
  intro x y
  have h := (fullyFaithful_iff_geometric (a ≫ j)).1 haj x y
  rw [rightMappingSpaceMap_comp_book] at h
  exact simplicialGeometricWeakEquivalences.of_postcomp _ _
    ((fullyFaithful_iff_geometric j).1 hj _ _) h

private theorem isFullyFaithful_comp_maps {A B D : SSet.{b}}
    [A.Quasicategory] [B.Quasicategory] [D.Quasicategory]
    (a : A ⟶ B) (j : B ⟶ D) (ha : SimplicialMap.IsFullyFaithful a)
    (hj : SimplicialMap.IsFullyFaithful j) : SimplicialMap.IsFullyFaithful (a ≫ j) := by
  apply (fullyFaithful_iff_geometric _).2
  intro x y
  rw [rightMappingSpaceMap_comp_book]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    ((fullyFaithful_iff_geometric a).1 ha x y)
    ((fullyFaithful_iff_geometric j).1 hj _ _)

private theorem compactArrow_replete {C : SSet.{b}} [C.Quasicategory]
    {S : Set (Edge C)} (hS : SaturationAxioms.{b,s} S) (κ : Cardinal.{v})
    {x y : (Arrows C).HomotopyCategory} (e : x ≅ y)
    (hx : compactArrowProperty.{s,v,b} S κ x) : compactArrowProperty.{s,v,b} S κ y := by
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  exact ⟨saturatedArrow_replete hS e hx.1,
    fun i ↦ isSmallKappaCompact_of_retract ((mapHomotopyCategory (arrowEndpoint C i)).mapIso e).symm.retract (hx.2 i)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem essentiallySmall_of_fullSubcategory_on_model {A D : SSet.{b}}
    [A.Quasicategory] [D.Quasicategory] [FunctorToTypes.Small.{s} A]
    (f : A ⟶ D) (hf : SimplicialMap.IsFullyFaithful f)
    (P : ObjectProperty D.HomotopyCategory)
    (hreplete : ∀ {x y}, (x ≅ y) → P x → P y)
    (hrep : ∀ y, P y → (mapHomotopyCategory f).essImage y) :
    IsEssentiallySmallQuasicategory.{s} (fullSubcategory D P : SSet.{b}) := by
  let R := fullSubcategory A (fun x ↦ P ((mapHomotopyCategory f).obj x))
  let Q := fullSubcategory D P
  let : (R : SSet.{b}).Quasicategory := fullSubcategory_quasicategory _
  let : (Q : SSet.{b}).Quasicategory := fullSubcategory_quasicategory _
  let : FunctorToTypes.Small.{s} (R : SSet.{b}) := fun d ↦
    small_of_injective (f := Subtype.val) Subtype.val_injective
  let g := Subcomplex.lift (R.ι ≫ f) (range_le_fullSubcategory_of_vertices P _ fun x ↦
    (mem_fullSubcategory_obj_zero _ x.val).1 x.property)
  have hg : g ≫ Q.ι = R.ι ≫ f := Subcomplex.lift_ι _ _
  have hff : SimplicialMap.IsFullyFaithful g :=
    isFullyFaithful_of_comp g Q.ι (isFullyFaithful_fullSubcategory_ι _) (hg ▸
      isFullyFaithful_comp_maps R.ι f (isFullyFaithful_fullSubcategory_ι _) hf)
  refine ⟨R, inferInstance, inferInstance, g, ?_⟩
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  apply (isCategoricalEquivalence_iff_ff_essSurj g).2
  refine ⟨hff, ⟨fun y ↦ ?_⟩⟩
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  obtain ⟨x, ⟨e⟩⟩ := hrep _ ((mem_fullSubcategory_obj_zero P _).1 y.property)
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  let x' : (R : SSet.{b}) _⦋0⦌ :=
    ⟨x, (mem_fullSubcategory_obj_zero _ _).2
      (hreplete e.symm ((mem_fullSubcategory_obj_zero P _).1 y.property))⟩
  let J := mapHomotopyCategory Q.ι
  obtain ⟨hj⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  let := hj.full
  let := hj.faithful
  have he : J.obj ((mapHomotopyCategory g).obj (HomotopyCategory.mk x')) =
      (mapHomotopyCategory f).obj (HomotopyCategory.mk x) := by
    have eq := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) x'
    exact congrArg HomotopyCategory.mk eq
  exact ⟨HomotopyCategory.mk x', ⟨J.preimageIso (eqToIso he ≪≫ e)⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The small model of the compact S-arrows covers the full subcategory
whose vertices are exactly the S-arrows with both endpoints compact. -/
private theorem essentiallySmall_compactArrows {C : SSet.{b}} [C.Quasicategory]
    {S : Set (Edge C)} (hS : SaturationAxioms.{b,s} S) (κ : Cardinal.{v})
    (hCompact : IsEssentiallySmallQuasicategory.{s}
      (smallKappaCompactObjects.{b,v,s} C κ : SSet.{b})) :
    IsEssentiallySmallQuasicategory.{s} (compactArrows.{s,v,b} S κ : SSet.{b}) := by
  let Q := smallKappaCompactObjects.{b,v,s} C κ
  obtain ⟨A, hA, hAq, e, he⟩ := hCompact
  let : FunctorToTypes.Small.{s} A := hA
  let : A.Quasicategory := hAq
  let : (Q : SSet.{b}).Quasicategory := fullSubcategory_quasicategory _
  let : (Arrows A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (Arrows (Q : SSet.{b})).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (Arrows C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : FunctorToTypes.Small.{s} (Δ[1] : SSet.{b}) := fun d ↦
    small_of_injective (f := (stdSimplex.objEquiv (n := ⦋1⦌)).toFun) (stdSimplex.objEquiv (n := ⦋1⦌)).injective
  let : FunctorToTypes.Small.{s} (Arrows A) :=
    FunctorAccessibility.degreewiseSmall_functorSimplicialSet (Δ[1] : SSet.{b}) A
  let L := ihom (Δ[1] : SSet.{b})
  let j := L.map Q.ι
  let g := L.map e
  have hg := he.ihom_map (Δ[1] : SSet.{b})
  have hj : SimplicialMap.IsFullyFaithful j :=
    FunctorAccessibility.isFullyFaithful_ihom_map_fullSubcategory Δ[1] C
      (fun x ↦ IsSmallKappaCompact.{b,v,s} (SSet.const (HomotopyCategory.objEquiv x)) κ)
  have hgf := ((isCategoricalEquivalence_iff_ff_essSurj g).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hg)).1
  apply essentiallySmall_of_fullSubcategory_on_model (g ≫ j)
    (isFullyFaithful_comp_maps g j hgf hj) (compactArrowProperty.{s,v,b} S κ)
    (fun e ↦ compactArrow_replete hS κ e)
  intro y hy
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  let f := edgeOfArrowVertex y
  have hy' (i : Fin 2) : IsSmallKappaCompact.{b,v,s}
      (SSet.const (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) κ := by
    rw [← arrow_endpoint_eq, arrowVertex_edgeOfArrowVertex]
    exact hy.2 i
  let f' := Subcomplex.lift f (range_le_fullSubcategory_of_vertices
    (fun x ↦ IsSmallKappaCompact.{b,v,s} (SSet.const (HomotopyCategory.objEquiv x)) κ) f
    (fun x ↦ by
      change IsSmallKappaCompact.{b,v,s} (SSet.const (f.app (op ⦋0⦌) x)) κ
      have h := @hy' (stdSimplex.obj₀Equiv x)
      rw [stdSimplex.obj₀Equiv.symm_apply_apply] at h
      exact @h))
  have hf' : f' ≫ Q.ι = f := Subcomplex.lift_ι _ _
  have ht : j.app (op ⦋0⦌) (arrowVertex f') = y := by
    unfold arrowVertex
    rw [← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc, hf']
    exact arrowVertex_edgeOfArrowVertex y
  let : (mapHomotopyCategory g).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hg
  obtain ⟨x, ⟨iso⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory g)
    (HomotopyCategory.mk (arrowVertex f'))
  exact ⟨x, ⟨(mapHomotopyCategory j).mapIso iso ≪≫ eqToIso (congrArg HomotopyCategory.mk ht)⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The literal Ind extension of the inclusion of compact S-arrows, via a
small model of the whole original compact subcategory. The Yoneda equation
is an equality of maps into the actual saturated arrow subcategory. -/
private theorem exists_compactArrow_indExtension {C : SSet.{max (u+1) w}} [C.Quasicategory]
    {S : Set (Edge C)} {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hC : PresheafAmbient.AdmitsSmallColimits.{u} C)
    (hS : SaturationAxioms.{max (u+1) w,u} S)
    (hSmall : IsEssentiallySmallQuasicategory.{u} (compactArrows.{u,v,max (u+1) w} S κ : SSet.{max (u+1) w})) :
    ∃ (A : SSet.{u}) (_ : A.Quasicategory)
      (g : ambientSource.{u,w} A ⟶ (compactArrows.{u,v,max (u+1) w} S κ : SSet.{max (u+1) w}))
      (F : ambientInd.{u,v,w} A κ ⟶ (arrowsOf S : SSet.{max (u+1) w})),
      categoricalEquivalences g ∧
        ambientYoneda hκ ≫ F = g ≫ compactArrowInclusion.{u,v,max (u+1) w} S κ ∧
        PreservesSmallKappaFilteredColimits.{max (u+1) w,v,u} F κ ∧
        SimplicialMap.IsFullyFaithful F := by
  let D := arrowsOf S
  let K := compactArrows.{u,v,max (u+1) w} S κ
  let i := compactArrowInclusion.{u,v,max (u+1) w} S κ
  let : (Arrows C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (D : SSet.{max (u+1) w}).Quasicategory := fullSubcategory_quasicategory _
  let : (K : SSet.{max (u+1) w}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨M, hMsmall, hMq, m, hm⟩ := hSmall
  let : FunctorToTypes.Small.{u} M := hMsmall
  let : M.Quasicategory := hMq
  let A : SSet.{u} := FunctorToTypes.shrink.{u} M
  let E := FunctorAccessibility.liftedSmallShapeIso.{u,w} M
  let : InnerFibration E.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  let : (ambientSource.{u,w} A).Quasicategory := quasicategory_of_innerFibration E.hom
  let : A.Quasicategory := (quasicategory_ulift_iff A).1
    ((quasicategory_ulift_iff _).1 ‹(ambientSource.{u,w} A).Quasicategory›)
  let : (ambientInd.{u,v,w} A κ).Quasicategory := ambientInd_quasicategory
  let R := ambientRepresentables.{u,v,w} (A := A) hκ
  let : (R : SSet.{max (u+1) w}).Quasicategory := fullSubcategory_quasicategory _
  let y := ambientToRepresentables.{u,v,w} (A := A) hκ
  have hy := categoricalEquivalences_ambientToRepresentables.{u,v,w} (A := A) hκ
  obtain ⟨k, hyk, hky⟩ := (categoricalEquivalences_iff_exists_inverse y).1 hy
  have hk := (categoricalEquivalences_iff_exists_inverse k).2 ⟨y, hky, hyk⟩
  let g := y ≫ k ≫ E.hom ≫ m
  have hg : categoricalEquivalences g :=
    categoricalEquivalences.comp_mem _ _ hy (categoricalEquivalences.comp_mem _ _ hk
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso E.hom) hm))
  have hD : IndAmbient.AdmitsColimits.{u,v,max (u+1) w} (D : SSet.{max (u+1) w}) κ :=
    fun {_} [_] _ p ↦ admitsSmallColimits_arrowsOf hC hS.colimit p
  obtain ⟨F, hF, hKan⟩ :=
    IndAmbient.exists_isPointwiseLeftKan hκ hD (k ≫ E.hom ≫ m ≫ i)
  have hCont : PreservesSmallKappaFilteredColimits.{max (u+1) w,v,u} F κ :=
    IndAmbient.preservesColimits_of_isPointwiseLeftKan.{u,v,w} (D := D) (f := F) hκ hKan
  have hEq : ambientYoneda hκ ≫ F = g ≫ i := by
    rw [← ambientToRepresentables_inclusion, Category.assoc, hF]
    simp only [g, Category.assoc]
    rfl
  refine ⟨A, inferInstance, g, F, hg, hEq, hCont, ?_⟩
  have hffg : SimplicialMap.IsFullyFaithful g :=
    ((isCategoricalEquivalence_iff_ff_essSurj g).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hg)).1
  have hffi : SimplicialMap.IsFullyFaithful i := by
    apply isFullyFaithful_of_comp i D.ι (isFullyFaithful_fullSubcategory_ι _)
    rw [compactArrowInclusion_ι]
    exact isFullyFaithful_fullSubcategory_ι _
  apply (printedInd_equivalenceCriterion_in_ambient hκ F hD hCont).1
  · rw [hEq]
    exact isFullyFaithful_comp_maps g i hffg hffi
  · rw [hEq]
    intro x
    let z := g.app (op ⦋0⦌) x
    have hz := (mem_fullSubcategory_obj_zero (compactArrowProperty.{u,v,max (u+1) w} S κ) z.val).1 z.property
    change IsKappaCompactVertex.{u,v,max (u+1) w} κ (i.app (op ⦋0⦌) z)
    exact @isKappaCompactVertex_compactArrow.{u,v,max (u+1) w} C _ S κ hκ hC hS.colimit
      (i.app (op ⦋0⦌) z) hz.2

set_option backward.isDefEq.respectTransparency false in
/-- One uncountable regular rank bounds the actual domains and codomains
of the given generators and presents the original ambient category. -/
private theorem exists_uniform_compactEndpoint_rank {C : SSet.{max (u+1) w}} [C.Quasicategory]
    {κ₀ : Cardinal.{u}} (h₀ : κ₀.IsRegular)
    (hC : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} C κ₀)
    {I : Type u} (g : I → Edge C) :
    ∃ κ : Cardinal.{u}, Cardinal.aleph0 < κ ∧ κ.IsRegular ∧
      HasSharpCardinalBound κ₀ κ ∧ IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} C κ ∧
      ∀ i, compactEndpoints.{u,u,max (u+1) w} κ (arrowVertex (g i)) := by
  obtain ⟨bound, hb⟩ := small_family_compact_above_bound h₀ hC
    (fun a : I × Fin 2 ↦ (g a.1).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a.2))
  obtain ⟨κ, hκ, hlt, hbound, hsharp⟩ := higher_rank_with_size_bound κ₀ h₀ bound
  refine ⟨κ, h₀.aleph0_le.trans_lt hlt, hκ, hsharp,
    accessibilityInAmbient_sharpRank hC h₀ hκ hlt hsharp, fun i j ↦ ?_⟩
  rw [arrow_endpoint_eq]
  exact @hb κ hκ hlt.le hbound (i, j)

set_option backward.isDefEq.respectTransparency false in
/-- The given literal Ind presentation produces an actual small generating
family, with each colimit cone ending at its specified original arrow. -/
private theorem exists_arrowColimitGeneratingFamily_of_accessible
    {C : SSet.{max (u+1) w}} [C.Quasicategory] {S : Set (Edge C)}
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hD : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w}
      (arrowsOf S : SSet.{max (u+1) w}) κ) :
    ∃ (I : Type u) (g : I → (arrowsOf S : SSet.{max (u+1) w}) _⦋0⦌),
      ArrowColimitGeneratingFamily.{max (u+1) w,u} S g := by
  let D := (arrowsOf S : SSet.{max (u+1) w})
  let : (Arrows C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : D.Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨A, hA, e, he⟩ := hD
  let : A.Quasicategory := hA
  let : (ambientInd.{u,u,w} A κ).Quasicategory := ambientInd_quasicategory
  let : (mapHomotopyCategory e).IsEquivalence := SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences he
  let j := ambientYoneda.{u,u,w} (A := A) hκ
  let g (i : A _⦋0⦌) := (j ≫ e).app (op ⦋0⦌) (ULift.up (ULift.up i))
  refine ⟨A _⦋0⦌, g, ?_⟩
  intro x
  obtain ⟨z, ⟨iso⟩⟩ :=
    Functor.EssSurj.mem_essImage (F := mapHomotopyCategory e) (HomotopyCategory.mk x)
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
  obtain ⟨J, hJ, _, d, c, hbase, hc, htip⟩ := ambientInd_hasSmallKappaFilteredPresentation hκ y
  have htip' : colimitConeApex (c ≫ e) = e.app (op ⦋0⦌) y := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ c ≫ e) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg (e.app (op ⦋0⦌)) htip
  obtain ⟨c', hb, ht, hcolim⟩ := retarget_colimit_to_original_vertex (c ≫ e)
    ((isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc) x (htip'.symm ▸ iso)
  refine ⟨J, c', hJ, hcolim, ?_, fun k ↦ ?_⟩
  · change c'.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialRightConePoint.app J)) = x
    rw [← SSet.yonedaEquiv_comp, ht, SSet.yonedaEquiv_const]
  · rw [hb, ← Category.assoc, hbase, Category.assoc]
    let a := d.app (op ⦋0⦌) k
    exact ⟨a.down.down, rfl⟩

private theorem smallGeneration_of_accessible_arrowSubcategory
    {C : SSet.{max (u+1) w}} [C.Quasicategory] {S : Set (Edge C)}
    (hC : PresheafAmbient.AdmitsSmallColimits.{u} C)
    (hS : SaturationAxioms.{max (u+1) w,u} S)
    (hD : IsIndAccessibleQuasicategory.{u,w} (arrowsOf S : SSet.{max (u+1) w})) :
    SmallGeneration.{max (u+1) w,u} S := by
  obtain ⟨κ, hκ, hD⟩ := hD
  obtain ⟨I, g, hG⟩ := exists_arrowColimitGeneratingFamily_of_accessible hκ hD
  exact smallGeneration_of_arrowColimitGeneratingFamily hC hS.colimit g hG

open DiagramDecomposition in
set_option backward.isDefEq.respectTransparency false in
/-- If chosen colimits on the original κ-small subcomplexes are preserved,
κ-continuity suffices to preserve the original small colimit. This is the
decomposition step for the density cones in HTT 5.5.1.9. -/
private theorem preserves_colimit_of_preserved_smallSubcomplexes
    {B D K : SSet.{b}} [B.Quasicategory] [D.Quasicategory] [FunctorToTypes.Small.{s} K]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (F : B ⟶ D)
    (hF : PreservesSmallKappaFilteredColimits.{b,v,s} F κ)
    (c : simplicialRightCone K ⟶ B) (hc : IsColimitDiagram c)
    (hstage : ∀ A : SmallSubcomplex K κ, ∃ q : simplicialRightCone A.val.toSSet ⟶ B,
      simplicialRightConeDiagram.app A.val.toSSet ≫ q = A.val.ι ≫ simplicialRightConeDiagram.app K ≫ c ∧
        IsColimitDiagram q ∧ IsColimitDiagram (q ≫ F)) :
    IsColimitDiagram (c ≫ F) := by
  let T := subcomplexDiagram (smallSubcomplexFamily K κ)
  let p := simplicialRightConeDiagram.app K ≫ c
  choose q hq hqCol hqImage using hstage
  obtain ⟨r, hr, hcones⟩ := exists_decomposition_extension T p q hq hqCol
  have hR (a : SmallSubcomplex K κ) : IsColimitDiagram (coneMap T a ≫ r) :=
    (hcones a).symm ▸ hqCol a
  have hRImage (a : SmallSubcomplex K κ) : IsColimitDiagram (coneMap T a ≫ (r ≫ F)) := by
    rw [← Category.assoc, hcones a]
    exact hqImage a
  obtain ⟨b, hb, hbPrefix⟩ := exists_cone_over_prefix T r hR c hr
  obtain ⟨h₀, h₁⟩ := smallSubcomplexFamily_simplexLiftConditions K hκ
  have hNerve := isRightAnodyne_nerveInclusion T h₀ h₁
  have hbNerve := (isColimitDiagram_prefix_iff_nerve T r hR hNerve b hb).1 (hbPrefix.symm ▸ hc)
  let : FunctorToTypes.Small.{s} (nerve (SmallSubcomplex K κ)) := small_nerve_smallSimplicialSubsets K κ
  have hImage := hF (SmallSubcomplex.isKappaFiltered_nerve hκ) _ hbNerve
  rw [Category.assoc] at hImage
  have hi := (isColimitDiagram_prefix_iff_nerve T (r ≫ F) hRImage hNerve (b ≫ F)
    (by rw [← Category.assoc, hb])).2 hImage
  rwa [← Category.assoc, hbPrefix] at hi

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_comp_of_same_diagram {B D K : SSet.{b}}
    [B.Quasicategory] [D.Quasicategory] (F : B ⟶ D)
    {c d : simplicialRightCone K ⟶ B} (hc : IsColimitDiagram c) (hd : IsColimitDiagram d)
    (h : simplicialRightConeDiagram.app K ≫ c = simplicialRightConeDiagram.app K ≫ d)
    (hF : IsColimitDiagram (d ≫ F)) : IsColimitDiagram (c ≫ F) := by
  let p := simplicialRightConeDiagram.app K ≫ c
  let x := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  let y := (simplicialUndercategoryVertexEquiv p).symm ⟨d, h.symm⟩
  have hx : (simplicialUndercategoryVertexEquiv p x).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hy : (simplicialUndercategoryVertexEquiv p y).val = d :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hix : IsInfinityColimit p x := (isInfinityColimit_iff_isColimitDiagram p x).2 (by rwa [hx])
  have hiy : IsInfinityColimit p y := (isInfinityColimit_iff_isColimitDiagram p y).2 (by rwa [hy])
  obtain ⟨ix⟩ := hix.isHInitial.isInitial_homotopyCategory
  obtain ⟨iy⟩ := hiy.isHInitial.isInitial_homotopyCategory
  let m := simplicialUndercategoryPostcomp p F
  let : (simplicialUndercategory (p ≫ F)).Quasicategory := quasicategory_simplicialUndercategory _
  have hmy : IsInfinityColimit (p ≫ F) (m.app (op ⦋0⦌) y) := by
    rwa [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp, hy]
  have hmx : IsInfinityColimit (p ≫ F) (m.app (op ⦋0⦌) x) := by
    apply (isInfinityColimit_iff_isHInitial _ _).2
    let e : HomotopyCategory.mk (m.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (m.app (op ⦋0⦌) y) :=
      (mapHomotopyCategory m).mapIso (ix.uniqueUpToIso iy)
    exact (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e).2 hmy.isHInitial
  rwa [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp, hx] at hmx

private theorem isColimitDiagram_iff_of_coneHomotopy {D K : SSet.{b}} [D.Quasicategory]
    {c d : simplicialRightCone K ⟶ D} (h : AreHomotopic c d) :
    IsColimitDiagram c ↔ IsColimitDiagram d := by
  let t := stdSimplex.isTerminalObj₀.from D
  let : InnerFibration t := (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
  exact (isRelativeColimitDiagram_stdSimplexZero_iff c).symm.trans
    ((isRelativeColimitDiagram_iff_of_functionSpaceIsoClass_eq t
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)).trans
      (isRelativeColimitDiagram_stdSimplexZero_iff d))

open EquivalenceCylinderBoundaryReduction (IsEquivalenceCylinder isEquivalenceCylinder_iff)

private abbrev indPresheafInclusion (A : SSet.{u}) (κ : Cardinal.{v}) :
    ambientInd.{u,v,w} A κ ⟶ PresheafAmbient.presheaves.{u,w} A :=
  IndAmbient.lift.{u+1,w}.map (indObjects A κ).ι

private theorem ambientYoneda_indPresheafInclusion (A : SSet.{u}) [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    ambientYoneda.{u,v,w} (A := A) hκ ≫ indPresheafInclusion.{u,w,v} A κ =
      PresheafAmbient.yoneda.{u,w} A := by
  rw [indPresheafInclusion, ambientYoneda, ← Functor.map_comp, printedIndYoneda_ι]

set_option backward.isDefEq.respectTransparency false in
/-- The colimit-preservation step of 5.5.1.9 for the literal Ind extension.
The hypotheses are the Simpson reflector and simultaneous colimits of the
κ-small diagrams of original Yoneda objects. -/
private theorem preservesSmallColimits_of_indYonedaStages {A : SSet.{u}} [A.Quasicategory]
    {D : SSet.{max (u+1) w}} [D.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (F : ambientInd.{u,v,w} A κ ⟶ D)
    (hF : PreservesSmallKappaFilteredColimits.{max (u+1) w,v,u} F κ)
    (L : PresheafAmbient.presheaves.{u,w} A ⟶ ambientInd.{u,v,w} A κ)
    (hL : IsQuasicategoryLeftAdjoint L (indPresheafInclusion A κ))
    (hG : SimplicialMap.IsFullyFaithful (indPresheafInclusion.{u,w,v} A κ))
    (hP : PresheafAmbient.AdmitsSmallColimits.{u} (PresheafAmbient.presheaves.{u,w} A))
    (hsmall : ∀ {K : SSet.{max (u+1) w}} [FunctorToTypes.Small.{u} K],
      IsKappaSmall K κ → ∀ p : K ⟶ ambientSource.{u,w} A,
      ∃ q : simplicialRightCone K ⟶ ambientInd.{u,v,w} A κ,
        simplicialRightConeDiagram.app K ≫ q = p ≫ ambientYoneda hκ ∧
          IsColimitDiagram q ∧ IsColimitDiagram (q ≫ F)) :
    PresheafAmbient.PreservesSmallColimits.{u} F := by
  let P := PresheafAmbient.presheaves.{u,w} A
  let B := ambientInd.{u,v,w} A κ
  let G := indPresheafInclusion.{u,w,v} A κ
  let : P.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : B.Quasicategory := ambientInd_quasicategory
  have preserveYoneda {K : SSet.{max (u+1) w}} [FunctorToTypes.Small.{u} K]
      (p : K ⟶ ambientSource.{u,w} A) (c : simplicialRightCone K ⟶ B)
      (hc : IsColimitDiagram c) (hbase : simplicialRightConeDiagram.app K ≫ c = p ≫ ambientYoneda hκ) :
      IsColimitDiagram (c ≫ F) := by
    apply preserves_colimit_of_preserved_smallSubcomplexes hκ F hF c hc
    intro V
    let : FunctorToTypes.Small.{u} V.val.toSSet := fun n ↦
      small_of_injective (f := (Subtype.val : V.val.obj n → K.obj n)) Subtype.val_injective
    simpa only [hbase, Category.assoc] using hsmall (K := V.val.toSSet) V.property (V.val.ι ≫ p)
  have hCylinder {K : SSet.{max (u+1) w}} {H : simplicialRightCone K ⊗ (Δ[1] : SSet.{max (u+1) w}) ⟶ B}
      (hH : IsEquivalenceCylinder H) :
      IsColimitDiagram ((SSet.ι₀ ≫ H) ≫ F) ↔ IsColimitDiagram ((SSet.ι₁ ≫ H) ≫ F) := by
    have hIso := functionSpaceIsoClass_eq_of_cylinder H fun t ↦
      (isIso_homMk_iff_nonempty_invStruct _).1 ((isEquivalenceCylinder_iff H).1 hH t)
    exact isColimitDiagram_iff_of_coneHomotopy
      (((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hIso).comp_right F)
  have hLF : PresheafAmbient.PreservesSmallColimits.{u} (L ≫ F) := by
    apply PresheafAmbient.preservesSmallColimits_of_isPointwiseLeftKan A
    intro x
    let p := PointwiseKanExtension.linkProjection (PresheafAmbient.yoneda.{u,w} A)
      (SSet.const x : (Δ[0] : SSet.{max (u+1) w}) ⟶ P)
    let c := PresheafAmbient.densityCone.{u,w} A x
    let : FunctorToTypes.Small.{u} (PresheafAmbient.densityIndex.{u,w} A x) :=
      PresheafAmbient.densityIndex_small A x
    have hbase : simplicialRightConeDiagram.app _ ≫ c = (p ≫ ambientYoneda hκ) ≫ G := by
      rw [Category.assoc, ambientYoneda_indPresheafInclusion]
      exact PointwiseKanExtension.linkEvaluation_inl ..
    obtain ⟨_, _, _, E, hE, h₀, _, h₁, hCol⟩ :=
      hL.localizationColimit hG (p ≫ ambientYoneda hκ) c hbase (PresheafAmbient.isColimitDiagram_densityCone A x)
    have hDense : IsColimitDiagram (c ≫ (L ≫ F)) := by
      rw [← Category.assoc, ← h₀]
      exact (hCylinder hE).2 (preserveYoneda p _ hCol h₁)
    let i := (PresheafAmbient.representables.{u,w} A).ι
    change IsColimitDiagram (PointwiseKanExtension.linkEvaluation i (SSet.yonedaEquiv.symm x) ≫ (L ≫ F))
    rw [SSet.yonedaEquiv_symm_zero]
    apply (isColimitDiagram_restrict_iff (PresheafAmbient.isCofinal_densityToRepresentables A x) _).2
    change IsColimitDiagram (simplicialRightConeFunctor.map
      (PresheafAmbient.densityToRepresentables A x) ≫
        PointwiseKanExtension.linkEvaluation (PresheafAmbient.representables A).ι (SSet.const x) ≫ (L ≫ F))
    rw [← Category.assoc, PresheafAmbient.densityToRepresentables_evaluation]
    exact hDense
  intro K _ c hc
  let p := simplicialRightConeDiagram.app K ≫ c
  obtain ⟨q, hq, hCol⟩ := hP (K := K) (p ≫ G)
  obtain ⟨_, _, _, E, hE, h₀, _, h₁, hCol'⟩ := hL.localizationColimit hG p q hq hCol
  apply isColimitDiagram_comp_of_same_diagram F hc hCol' h₁.symm
  apply (hCylinder hE).1
  rw [h₀, Category.assoc]
  exact hLF (K := K) q hCol

private theorem degreewiseSmall_of_rankSmall {K : SSet.{b}} {κ : Cardinal.{u}}
    (hK : IsKappaSmall K κ) : FunctorToTypes.Small.{u} K := by
  let : Small.{u} K.N := (show HasCardinalLT K.N κ from hK).small
  intro d
  let f : (Σ x : K.N, d.unop ⟶ ⦋x.dim⦌) → K.obj d := fun ⟨x, a⟩ ↦ K.map a.op x.simplex
  apply small_of_surjective (f := f)
  obtain ⟨⟨n⟩⟩ := d
  intro x
  obtain ⟨m, a, _, y, hy⟩ := K.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk y.val y.property, a⟩, hy.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The whole κ-small colimit cone in the original arrow category lands in
the compact S-arrows if its base does. Compactness is checked after both
literal endpoint evaluations. -/
private theorem range_compactArrows_of_small_colimit {C K : SSet.{b}} [C.Quasicategory]
    {S : Set (Edge C)} {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hC : PresheafAmbient.AdmitsSmallColimits.{u} C) (hS : SaturationAxioms.{b,u} S)
    (hK : IsKappaSmall K κ) (c : simplicialRightCone K ⟶ Arrows C) (hc : IsColimitDiagram c)
    (hbase : Subcomplex.range (simplicialRightConeDiagram.app K ≫ c) ≤ compactArrows.{u,u,b} S κ) :
    Subcomplex.range c ≤ compactArrows.{u,u,b} S κ := by
  let : FunctorToTypes.Small.{u} K := degreewiseSmall_of_rankSmall hK
  let P := compactArrowProperty.{u,u,b} S κ
  apply simplicialJoin_range_le_fullSubcategory P c hbase
  have hInput (z : K _⦋0⦌) :
      P (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) z)) :=
    (mem_fullSubcategory_obj_zero _ _).1 (hbase _ ⟨z, rfl⟩)
  have hSCol : arrowAt c (simplicialRightConeVertex K) ∈ S :=
    hS.colimit ‹FunctorToTypes.Small.{u} K› hc (fun z ↦ (hInput z).1)
  have hCκ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{b,u,u} C κ := fun {_} [_] _ p ↦ hC p
  have hEndpoint (i : Fin 2) : IsColimitDiagram (c ≫ arrowEndpoint C i) :=
    (isColimitDiagram_functorSimplicialSet_iff c (fun s ↦ hC _)).1 hc (stdSimplex.obj₀Equiv.symm i)
  apply range_le_fullSubcategory_of_vertices P
  intro x
  have hx : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{b})) :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rw [hx]
  change P (HomotopyCategory.mk (SSet.yonedaEquiv
    ((𝟙 (Δ[0] : SSet.{b})) ≫ simplicialRightConePoint.app K ≫ c)))
  rw [Category.id_comp, SSet.yonedaEquiv_comp]
  refine ⟨hSCol, fun i ↦ ?_⟩
  have h : IsSmallKappaCompact.{b,u,u} (simplicialRightConePoint.app K ≫ (c ≫ arrowEndpoint C i)) κ :=
    @isSmallKappaCompact_colimitConePoint.{b,u,u} K C _ κ hκ hCκ hK (c ≫ arrowEndpoint C i) (hEndpoint i)
    (fun z ↦ by
      rw [← Category.assoc (simplicialRightConeDiagram.app K) c, ← Category.assoc, SSet.const_comp]
      rw [SSet.const_comp]
      exact @(hInput z).2 i)
  have hTip : simplicialRightConePoint.app K ≫ (c ≫ arrowEndpoint C i) =
      SSet.const (endpoint i (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
    apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  rw [hTip] at h
  exact @h

set_option backward.isDefEq.respectTransparency false in
private theorem lift_rankSmall_colimit_compactArrows {C K : SSet.{b}} [C.Quasicategory]
    {S : Set (Edge C)} {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hC : PresheafAmbient.AdmitsSmallColimits.{u} C) (hS : SaturationAxioms.{b,u} S)
    (hK : IsKappaSmall K κ) (d : K ⟶ (compactArrows.{u,u,b} S κ : SSet.{b})) :
    ∃ q : simplicialRightCone K ⟶ (compactArrows.{u,u,b} S κ : SSet.{b}),
      simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q ∧
        IsColimitDiagram (q ≫ (compactArrows.{u,u,b} S κ).ι) := by
  let P := compactArrowProperty.{u,u,b} S κ
  let E := compactArrows.{u,u,b} S κ
  let : FunctorToTypes.Small.{u} K := degreewiseSmall_of_rankSmall hK
  obtain ⟨c, hbase, hc⟩ := admitsSmallColimits_arrows hC (d ≫ E.ι)
  have hr : Subcomplex.range (simplicialRightConeDiagram.app K ≫ c) ≤ E := by
    rw [hbase]
    exact (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
  let q := Subcomplex.lift c (range_compactArrows_of_small_colimit hκ hC hS hK c hc hr)
  have hq : q ≫ E.ι = c := Subcomplex.lift_ι _ _
  have hqBase : simplicialRightConeDiagram.app K ≫ q = d := (cancel_mono E.ι).1 (by rwa [Category.assoc, hq])
  have hqCol : IsColimitDiagram (q ≫ E.ι) :=
    (congrArg (fun r : simplicialRightCone K ⟶ Arrows C ↦ IsColimitDiagram r) hq).mpr hc
  exact ⟨q, hqBase, IndUniversalProperty.reflectsColimit_fullSubcategory P q hqCol, hqCol⟩

private theorem isKappaClosed_compactArrows {C : SSet.{b}} [C.Quasicategory]
    {S : Set (Edge C)} {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hC : PresheafAmbient.AdmitsSmallColimits.{u} C) (hS : SaturationAxioms.{b,u} S) :
    IsKappaClosed (compactArrows.{u,u,b} S κ : SSet.{b}) κ := by
  let : (Arrows C).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine ⟨fullSubcategory_quasicategory _, hκ, fun hK d ↦ ?_⟩
  obtain ⟨q, hq, hqCol, _⟩ := lift_rankSmall_colimit_compactArrows hκ hC hS hK d
  let a := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩
  refine ⟨a, (isInfinityColimit_iff_isColimitDiagram d a).2 ?_⟩
  simpa only [a, Equiv.apply_symm_apply] using hqCol

set_option backward.isDefEq.respectTransparency false in
private theorem preserves_rankSmall_colimit_compactArrowInclusion {C K : SSet.{b}} [C.Quasicategory]
    {S : Set (Edge C)} {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hC : PresheafAmbient.AdmitsSmallColimits.{u} C) (hS : SaturationAxioms.{b,u} S)
    (hK : IsKappaSmall K κ) (c : simplicialRightCone K ⟶ (compactArrows.{u,u,b} S κ : SSet.{b}))
    (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ compactArrowInclusion.{u,u,b} S κ) := by
  let : (Arrows C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (compactArrows.{u,u,b} S κ : SSet.{b}).Quasicategory := fullSubcategory_quasicategory _
  have h := lift_rankSmall_colimit_compactArrows hκ hC hS hK (simplicialRightConeDiagram.app K ≫ c)
  obtain ⟨q, hq, hqCol, hqAmbient⟩ := h
  apply isColimitDiagram_of_arrowsOf
  rw [Category.assoc, compactArrowInclusion_ι]
  exact isColimitDiagram_comp_of_same_diagram _ hc hqCol hq.symm hqAmbient

/-- The essential image of a map into the original arrow category, written
as a class of original edges. -/
private def arrowEssentialImage {C B : SSet.{b}} (F : B ⟶ Arrows C) : Set (Edge C) :=
  Set.ofPred (fun f : Edge C ↦ (mapHomotopyCategory F).essImage (HomotopyCategory.mk (arrowVertex f)))

private theorem mem_arrowEssentialImage_of_iso {C B : SSet.{b}} (F : B ⟶ Arrows C)
    {f g : Edge C} (e : HomotopyCategory.mk (arrowVertex f) ≅ HomotopyCategory.mk (arrowVertex g))
    (h : f ∈ arrowEssentialImage F) : g ∈ arrowEssentialImage F := by
  obtain ⟨y, ⟨i⟩⟩ := h
  exact ⟨y, ⟨i ≪≫ e⟩⟩

private theorem arrowEssentialImage_subset {C B : SSet.{b}} [C.Quasicategory]
    {S : Set (Edge C)} (hS : SaturationAxioms.{b,s} S) (F : B ⟶ (arrowsOf S : SSet.{b})) :
    arrowEssentialImage (F ≫ (arrowsOf S).ι) ⊆ S := by
  intro f hf
  obtain ⟨x, ⟨iso⟩⟩ := hf
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  have h := saturatedArrow_replete hS iso (edgeOfArrowVertex_in_arrowsOf (F.app (op ⦋0⦌) x))
  exact (edgeOfArrowVertex_arrowVertex f) ▸ h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem mem_arrowEssentialImage_of_compactEndpoints
    {C : SSet.{max (u+1) w}} [C.Quasicategory] {S : Set (Edge C)} {A : SSet.{u}} [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (g : ambientSource.{u,w} A ⟶ (compactArrows.{u,v,max (u+1) w} S κ : SSet.{max (u+1) w}))
    (hg : categoricalEquivalences g)
    (F : ambientInd.{u,v,w} A κ ⟶ (arrowsOf S : SSet.{max (u+1) w}))
    (hF : ambientYoneda hκ ≫ F = g ≫ compactArrowInclusion.{u,v,max (u+1) w} S κ) {f : Edge C}
    (hf : f ∈ S) (hc : compactEndpoints.{u,v,max (u+1) w} κ (arrowVertex f)) :
    f ∈ arrowEssentialImage (F ≫ (arrowsOf S).ι) := by
  let P := compactArrowProperty.{u,v,max (u+1) w} S κ
  let K := compactArrows.{u,v,max (u+1) w} S κ
  let i := compactArrowInclusion.{u,v,max (u+1) w} S κ
  have hx : P (HomotopyCategory.mk (arrowVertex f)) := by
    refine ⟨?_, hc⟩
    change edgeOfArrowVertex (arrowVertex f) ∈ S
    rwa [edgeOfArrowVertex_arrowVertex]
  let x : (K : SSet.{max (u+1) w}) _⦋0⦌ :=
    ⟨arrowVertex f, (mem_fullSubcategory_obj_zero _ _).2 hx⟩
  let : (ambientSource.{u,w} A).Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff A).2 inferInstance)
  let : (Arrows C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (K : SSet.{max (u+1) w}).Quasicategory := fullSubcategory_quasicategory _
  let : (mapHomotopyCategory g).IsEquivalence := SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hg
  obtain ⟨y, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory g) (HomotopyCategory.mk x)
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  let j := ambientYoneda.{u,v,w} (A := A) hκ
  have he : (j ≫ F ≫ (arrowsOf S).ι).app (op ⦋0⦌) y = (g ≫ K.ι).app (op ⦋0⦌) y := by
    have h : j ≫ F ≫ (arrowsOf S).ι = g ≫ K.ι := by
      rw [← Category.assoc, hF, Category.assoc, compactArrowInclusion_ι]
    exact congrArg (fun a : ambientSource.{u,w} A ⟶ Arrows C ↦ a.app (op ⦋0⦌) y) h
  exact ⟨HomotopyCategory.mk (j.app (op ⦋0⦌) y),
    ⟨eqToIso (congrArg HomotopyCategory.mk he) ≪≫ (mapHomotopyCategory K.ι).mapIso e⟩⟩

private theorem categoricalEquivalence_of_arrowEssentialImage {C B : SSet.{b}}
    [C.Quasicategory] [B.Quasicategory] {S : Set (Edge C)}
    (F : B ⟶ (arrowsOf S : SSet.{b})) (hff : SimplicialMap.IsFullyFaithful F)
    (h : S ⊆ arrowEssentialImage (F ≫ (arrowsOf S).ι)) : categoricalEquivalences F := by
  let : (Arrows C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (arrowsOf S : SSet.{b}).Quasicategory := fullSubcategory_quasicategory _
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  apply (isCategoricalEquivalence_iff_ff_essSurj F).2
  refine ⟨hff, ⟨fun y ↦ ?_⟩⟩
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  obtain ⟨x, ⟨e⟩⟩ := h (edgeOfArrowVertex_in_arrowsOf y)
  let J := mapHomotopyCategory (arrowsOf S).ι
  obtain ⟨hJ⟩ := (isFullyFaithful_fullSubcategory_ι (arrowProperty S)).ordinary
  let := hJ.full
  let := hJ.faithful
  have hTarget := arrowVertex_edgeOfArrowVertex y.val
  rw [hTarget] at e
  exact ⟨x, ⟨J.preimageIso e⟩⟩

private def identityArrowMap (C : SSet.{b}) : C ⟶ Arrows C :=
  curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{b}) C)

private theorem identityArrowMap_endpoint (C : SSet.{b}) (i : Fin 2) :
    identityArrowMap C ≫ arrowEndpoint C i = 𝟙 C := by
  rw [identityArrowMap, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  exact CartesianMonoidalCategory.lift_snd _ _

set_option backward.isDefEq.respectTransparency false in
private theorem identityArrowMap_vertex {C : SSet.{b}} (x : C _⦋0⦌) :
    (identityArrowMap C).app (op ⦋0⦌) x = arrowVertex (SSet.const x) := by
  have h : (Δ[1] : SSet.{b}) ◁ (SSet.const x : Δ[0] ⟶ C) ≫
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{b}) C =
      CartesianMonoidalCategory.fst (Δ[1] : SSet.{b}) (Δ[0] : SSet.{b}) ≫ SSet.const x := by
    rw [CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const, SSet.comp_const]
  rw [identityArrowMap, ← SSet.yonedaEquiv_const x, ← SSet.yonedaEquiv_comp]
  change SSet.yonedaEquiv ((SSet.const x : (Δ[0] : SSet.{b}) ⟶ C) ≫
    curry (CartesianMonoidalCategory.snd _ C)) = _
  rw [← curry_natural_left, h, arrowVertex]
  simp only [SSet.comp_const, SSet.yonedaEquiv_const]

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_comp_identityArrowMap {C K : SSet.{b}} [C.Quasicategory]
    (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ identityArrowMap C) := by
  have hEval (s : (Δ[1] : SSet.{b}) _⦋0⦌) :
      ((c ≫ identityArrowMap C) ≫ evalAtVertex s C) = c := by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    change c ≫ identityArrowMap C ≫ arrowEndpoint C i = c
    rw [identityArrowMap_endpoint, Category.comp_id]
  apply (isColimitDiagram_functorSimplicialSet_iff (c ≫ identityArrowMap C) _).2
  · intro s
    rwa [hEval s]
  · intro s
    refine ⟨c, ?_, hc⟩
    rw [Category.assoc, hEval s]

set_option backward.isDefEq.respectTransparency false in
private theorem arrowIso_of_equivalenceEdge {C : SSet.{b}} [C.Quasicategory]
    {f : Edge C} (hf : IsEquivalenceEdge f) :
    Nonempty (HomotopyCategory.mk (arrowVertex (SSet.const (edgeSource f))) ≅
      HomotopyCategory.mk (arrowVertex f)) := by
  have h := leftFactor_iso_long_of_rightEquivalence (stdSimplex.σ (0 : Fin 2) ≫ f)
    ((degeneracy_zero_edges f).2.symm ▸ hf)
  rw [← Category.assoc (stdSimplex.δ (2 : Fin 3)), ← Category.assoc (stdSimplex.δ (1 : Fin 3)),
    show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{b}) from
      stdSimplex.δ_comp_σ_succ (i := (0 : Fin 2)), Category.id_comp,
    Category.assoc, (degeneracy_zero_edges f).1] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- All equivalences belong to the Ind image once it contains the compact
S-arrows and is closed under κ-filtered colimits. Identity arrows use the
same colimit cone as their original objects. -/
private theorem equivalences_mem_of_filteredArrowClosure
    {C : SSet.{max (u+1) w}} [C.Quasicategory]
    {S T : Set (Edge C)} {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hC : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} C κ)
    (hS : SaturationAxioms.{max (u+1) w,u} S)
    (hCompact : ∀ f ∈ S, compactEndpoints.{u,u,max (u+1) w} κ (arrowVertex f) → f ∈ T)
    (hT : ∀ {K : SSet.{max (u+1) w}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
      ∀ c : simplicialRightCone K ⟶ Arrows C, IsColimitDiagram c →
      (∀ x : K _⦋0⦌, arrowAt (simplicialRightConeDiagram.app K ≫ c) x ∈ T) →
      arrowAt c (simplicialRightConeVertex K) ∈ T)
    (hReplete : ∀ {f g : Edge C}, Nonempty (HomotopyCategory.mk (arrowVertex f) ≅
      HomotopyCategory.mk (arrowVertex g)) → f ∈ T → g ∈ T)
    {f : Edge C} (hf : IsEquivalenceEdge f) : f ∈ T := by
  apply hReplete (arrowIso_of_equivalenceEdge hf)
  let x := edgeSource f
  obtain ⟨J, hJ, d, c, hJκ, hcol, hbase, htip⟩ := ambient_accessible_presentations hκ hC x
  let : FunctorToTypes.Small.{u} J := hJ
  let q := c ≫ identityArrowMap C
  have hgen (z : J _⦋0⦌) : arrowAt (simplicialRightConeDiagram.app J ≫ q) z ∈ T := by
    let y := (simplicialRightConeDiagram.app J ≫ c).app (op ⦋0⦌) z
    have hy : IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const y) κ := by
      dsimp only [y]
      rw [hbase]
      exact (mem_fullSubcategory_obj_zero _ _).1 (d.app (op ⦋0⦌) z).property
    rw [show simplicialRightConeDiagram.app J ≫ q =
      (simplicialRightConeDiagram.app J ≫ c) ≫ identityArrowMap C from (Category.assoc ..).symm]
    change edgeOfArrowVertex ((identityArrowMap C).app (op ⦋0⦌) y) ∈ T
    rw [identityArrowMap_vertex, edgeOfArrowVertex_arrowVertex]
    refine hCompact _ (hS.equivalence (isEquivalenceEdge_const _)) (fun i ↦ ?_)
    rw [arrow_endpoint_eq]
    have hConst : (SSet.const y : (Δ[1] : SSet.{max (u+1) w}) ⟶ C).app
        (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = y := by
      change SSet.yonedaEquiv
        (SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ (SSet.const y : Δ[1] ⟶ C)) = y
      rw [SSet.comp_const, SSet.yonedaEquiv_const]
    rw [hConst]
    exact @hy
  have hx := hT hJκ q (isColimitDiagram_comp_identityArrowMap c hcol) hgen
  have hx' : c.app (op ⦋0⦌) (simplicialRightConeVertex J) = x := by
    change c.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialRightConePoint.app J)) = x
    rw [← SSet.yonedaEquiv_comp, htip, SSet.yonedaEquiv_const]
  change edgeOfArrowVertex ((identityArrowMap C).app (op ⦋0⦌)
    (c.app (op ⦋0⦌) (simplicialRightConeVertex J))) ∈ T at hx
  rwa [hx', identityArrowMap_vertex, edgeOfArrowVertex_arrowVertex] at hx

set_option backward.isDefEq.respectTransparency false in
/-- The shape-wise essential image argument from `IndPrintedEquivalenceCriterion`,
with admission and preservation of colimits for this particular shape. -/
private theorem essImage_closed_of_preserving_colimits {B D I : SSet.{b}}
    [B.Quasicategory] [D.Quasicategory] (F : B ⟶ D) (hff : SimplicialMap.IsFullyFaithful F)
    (hB : ∀ d : I ⟶ B, ∃ c : simplicialRightCone I ⟶ B,
      simplicialRightConeDiagram.app I ≫ c = d ∧ IsColimitDiagram c)
    (hF : ∀ c : simplicialRightCone I ⟶ B, IsColimitDiagram c → IsColimitDiagram (c ≫ F))
    (c : simplicialRightCone I ⟶ D) (hc : IsColimitDiagram c)
    (hd : ∀ i : I _⦋0⦌, (mapHomotopyCategory F).essImage
      (HomotopyCategory.mk ((simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) i))) :
    (mapHomotopyCategory F).essImage (HomotopyCategory.mk (colimitConeApex c)) := by
  let P := (mapHomotopyCategory F).essImage
  let E := fullSubcategory D P
  let d := simplicialRightConeDiagram.app I ≫ c
  let d' := Subcomplex.lift d (range_le_fullSubcategory_of_vertices P d hd)
  let G := Subcomplex.lift F (range_le_fullSubcategory_of_vertices P F
    (fun x ↦ ⟨HomotopyCategory.mk x, ⟨Iso.refl _⟩⟩))
  have hg : G ≫ E.ι = F := Subcomplex.lift_ι _ _
  have hffG : SimplicialMap.IsFullyFaithful G := by
    apply (fullyFaithful_iff_geometric G).2
    intro x y
    have hh := (fullyFaithful_iff_geometric _).1 hff x y
    rw [← hg, rightMappingSpaceMap_comp_book] at hh
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _ ((fullyFaithful_iff_geometric E.ι).1 (isFullyFaithful_fullSubcategory_ι P) _ _) hh
  have hEssG : (mapHomotopyCategory G).EssSurj := ⟨by
    intro z
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    obtain ⟨x, ⟨e⟩⟩ := (essImage_vertex F y.val).1 ((mem_fullSubcategory_obj_zero P _).1 y.property)
    let J := mapHomotopyCategory E.ι
    obtain ⟨hj⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
    let := hj.full
    let := hj.faithful
    exact ⟨HomotopyCategory.mk x, ⟨J.preimageIso e⟩⟩⟩
  have heG := (isCategoricalEquivalence_iff_ff_essSurj G).2 ⟨hffG, hEssG⟩
  obtain ⟨J, _, hJ⟩ := (SSet.categoricalEquivalences_iff_exists_inverse G).1 heG.categoricalEquivalences
  have hdF := (((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hJ).comp_left d').comp_right E.ι
  have hd' : d' ≫ E.ι = d := Subcomplex.lift_ι _ _
  rw [Category.comp_id, hd', ← Category.assoc, Category.assoc (d' ≫ J), hg] at hdF
  obtain ⟨c', hbase, hc'⟩ := hB (d' ≫ J)
  have h : AreHomotopic (simplicialRightConeDiagram.app I ≫ (c' ≫ F)) d := by
    rw [← Category.assoc, hbase]
    exact hdF
  obtain ⟨e⟩ := colimitApex_iso_of_baseHomotopy (c' ≫ F) c (hF c' hc') hc h
  have hApex : colimitConeApex (c' ≫ F) = F.app (op ⦋0⦌) (colimitConeApex c') := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c' ≫ F) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  exact (essImage_vertex F _).2 ⟨colimitConeApex c', ⟨hApex ▸ e⟩⟩

private theorem arrowEssentialImage_colimitClosure {C B : SSet.{b}} [C.Quasicategory] [B.Quasicategory]
    (F : B ⟶ Arrows C) (hff : SimplicialMap.IsFullyFaithful F)
    (hB : PresheafAmbient.AdmitsSmallColimits.{s} B)
    (hF : PresheafAmbient.PreservesSmallColimits.{s} F) : ArrowColimitClosure.{b,s} (arrowEssentialImage F) := by
  let : (Arrows C).Quasicategory := functorSimplicialSet_quasicategory _ _
  intro K c hK hc h
  let : FunctorToTypes.Small.{s} K := hK
  have hd (x : K _⦋0⦌) : (mapHomotopyCategory F).essImage
      (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) x)) := by
    have hx := h x
    change (mapHomotopyCategory F).essImage
      (HomotopyCategory.mk (arrowVertex (edgeOfArrowVertex
        ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) x)))) at hx
    rwa [arrowVertex_edgeOfArrowVertex] at hx
  have hTip := essImage_closed_of_preserving_colimits F hff (hB (K := K)) (hF (K := K)) c hc hd
  change (mapHomotopyCategory F).essImage
    (HomotopyCategory.mk (arrowVertex (edgeOfArrowVertex (c.app (op ⦋0⦌) (simplicialRightConeVertex K)))))
  rwa [arrowVertex_edgeOfArrowVertex]

open LeanFormalizations.Quasicategories
  (oppositeUnderJoinSimplexIso oppositeUnderJoinSimplexIso_fixed oppositeUnderJoinSimplexIso_free
    uliftJoinStdIso uliftJoinStdIso_inl uliftJoinIso_inl uliftJoinIso_inr uliftStdIso
    simplicialJoinInl_naturality simplicialJoinInr_naturality simplicialJoin_endomorphism_eq_id
    fullyFaithfulSSetULift isKappaSmall_ulift_iff)

open scoped CategoryTheory.Prod

private theorem smallGeneration_of_presentable_arrowSubcategory
    {C : SSet.{max (u+1) w}} [C.Quasicategory] {S : Set (Edge C)}
    (hC : PresheafAmbient.AdmitsSmallColimits.{u} C)
    (hS : SaturationAxioms.{max (u+1) w,u} S)
    (hD : IsIndPresentableQuasicategory.{u,w} (arrowsOf S : SSet.{max (u+1) w})) :
    SmallGeneration.{max (u+1) w,u} S :=
  smallGeneration_of_accessible_arrowSubcategory hC hS hD.1

set_option backward.isDefEq.respectTransparency false in
private theorem printedLiftedRightCone_point (K : SSet.{u}) :
    (IndAmbient.lift.{u,u+1}).map (simplicialJoinInr K (Δ[0] : SSet.{u})) ≫
      (uliftJoinStdIso.{u,u+1} K ⦋0⦌).hom =
    (uliftStdIso.{u,u+1} ⦋0⦌).hom ≫
      simplicialJoinInr ((IndAmbient.lift.{u,u+1}).obj K) (Δ[0] : SSet.{u+1}) := by
  erw [uliftJoinStdIso, Iso.trans_hom, ← Category.assoc, uliftJoinIso_inr]
  exact simplicialJoinInr_naturality (𝟙 _) (uliftStdIso ⦋0⦌).hom

set_option backward.isDefEq.respectTransparency false in
private theorem printedLiftedLeftCone_point (K : SSet.{u}) :
    (IndAmbient.lift.{u,u+1}).map (simplicialJoinInl (Δ[0] : SSet.{u}) K) ≫
      (printedYonedaLiftedConeIso K).hom =
    (uliftStdIso.{u,u+1} ⦋0⦌).hom ≫
      simplicialJoinInl (Δ[0] : SSet.{u+1}) ((IndAmbient.lift.{u,u+1}).obj K) := by
  exact LeanFormalizations.Quasicategories.uliftStdJoinIso_inl ⦋0⦌ K

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Universe lift and reversal of a right cone commute as maps, including the
mixed simplices of the coherent cone. -/
private theorem printedLiftedCone_oppositeIso (K : SSet.{u}) :
    opFunctor.map (uliftJoinStdIso.{u,u+1} K ⦋0⦌).hom ≫
      (oppositeUnderJoinSimplexIso ((IndAmbient.lift.{u,u+1}).obj K) ⦋0⦌).hom =
    (IndAmbient.lift.{u,u+1}).map (oppositeUnderJoinSimplexIso K ⦋0⦌).hom ≫
      (printedYonedaLiftedConeIso K.op).hom := by
  let U := IndAmbient.lift.{u,u+1}
  let B := U.obj K
  let r := uliftJoinStdIso.{u,u+1} K ⦋0⦌
  let s := oppositeUnderJoinSimplexIso B ⦋0⦌
  let t := oppositeUnderJoinSimplexIso K ⦋0⦌
  let l := printedYonedaLiftedConeIso K.op
  let e := opFunctor.mapIso r ≪≫ s
  let e' : (U.obj (simplicialRightCone K)).op ≅ simplicialLeftCone B.op := U.mapIso t ≪≫ l
  change e.hom = e'.hom
  let i := opFunctor.map (U.map (simplicialJoinInl K (Δ[0] : SSet.{u})))
  let j := opFunctor.map (U.map (simplicialJoinInr K (Δ[0] : SSet.{u})))
  let l' := simplicialJoinInl (Δ[0] : SSet.{u+1}) B.op
  let r' := simplicialJoinInr (Δ[0] : SSet.{u+1}) B.op
  have hi : i ≫ e.hom = r' := by
    have hh := congrArg (fun f : B ⟶ simplicialRightCone B ↦ opFunctor.map f ≫ s.hom)
      (uliftJoinStdIso_inl.{u,u+1} K ⦋0⦌)
    simp only [Functor.map_comp, Category.assoc] at hh
    exact hh.trans (oppositeUnderJoinSimplexIso_fixed B ⦋0⦌)
  have hi' : i ≫ e'.hom = r' := by
    have hh := congrArg (fun f : K.op ⟶ simplicialLeftCone K.op ↦ U.map f ≫ l.hom)
      (oppositeUnderJoinSimplexIso_fixed K ⦋0⦌)
    simp only [Functor.map_comp, Category.assoc] at hh
    have hl : r' ≫ l.inv = U.map (simplicialJoinInr (Δ[0] : SSet.{u}) K.op) :=
      printedYonedaLiftedConeIso_diagram K.op
    exact hh.trans ((Iso.comp_inv_eq l).1 hl).symm
  let a : (U.obj (Δ[0] : SSet.{u})).op ⟶ (Δ[0] : SSet.{u+1}) :=
    opFunctor.map (uliftStdIso.{u,u+1} ⦋0⦌).hom ≫ (stdSimplex.opIso ⦋0⦌).hom
  have hj : j ≫ e.hom = a ≫ l' := by
    have hh := congrArg
      (fun f : U.obj (Δ[0] : SSet.{u}) ⟶ simplicialRightCone B ↦ opFunctor.map f ≫ s.hom)
      (printedLiftedRightCone_point K)
    simp only [Functor.map_comp, Category.assoc] at hh
    exact hh.trans ((congrArg (opFunctor.map (uliftStdIso.{u,u+1} ⦋0⦌).hom ≫ ·)
      (oppositeUnderJoinSimplexIso_free B ⦋0⦌)).trans (Category.assoc ..).symm)
  have hj' : j ≫ e'.hom = a ≫ l' := by
    have hh := congrArg (fun f : ((Δ[0] : SSet.{u})).op ⟶ simplicialLeftCone K.op ↦ U.map f ≫ l.hom)
      (oppositeUnderJoinSimplexIso_free K ⦋0⦌)
    simp only [Functor.map_comp, Category.assoc] at hh
    refine hh.trans ((congrArg (U.map (stdSimplex.opIso ⦋0⦌).hom ≫ ·)
      (printedLiftedLeftCone_point K.op)).trans ((Category.assoc ..).symm.trans ?_))
    exact congrArg (· ≫ l') (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hz : e.inv ≫ e'.hom = 𝟙 _ := by
    apply simplicialJoin_endomorphism_eq_id
    · change l' ≫ e.inv ≫ e'.hom = l'
      let : IsIso a := by dsimp [a]; infer_instance
      apply (cancel_epi a).1
      rw [← Category.assoc, ← hj, Category.assoc, Iso.hom_inv_id_assoc, hj']
      exact hj.symm
    · change r' ≫ e.inv ≫ e'.hom = r'
      rw [← hi, Category.assoc, Iso.hom_inv_id_assoc, hi']
      exact hi.symm
  simpa only [Iso.hom_inv_id_assoc, Category.comp_id] using congrArg (e.hom ≫ ·) hz |>.symm

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_liftCone_comp_indYoneda
    {A K : SSet.{u}} {κ : Cardinal.{u}} (hA : IsKappaClosed A κ) (hK : IsKappaSmall K κ)
    (q : simplicialRightCone K ⟶ A) (hq : IsColimitDiagram q) :
    letI := hA.quasicategory
    IsColimitDiagram (IndAmbient.liftCone.{u,u+1} q ≫ printedIndYoneda A hA.isRegular) := by
  let : A.Quasicategory := hA.quasicategory
  let B := (indObjects A κ).toSSet
  let j := printedIndYoneda A hA.isRegular
  let U := IndAmbient.lift.{u,u+1}
  have hh := isLimitDiagram_opIndYoneda_of_lifted hA (isKappaSmall_op hK)
    (oppositeCoconeDiagram q) ((isColimitDiagram_iff_isLimitDiagram_opposite q).1 hq)
  apply (isColimitDiagram_iff_isLimitDiagram_opposite (IndAmbient.liftCone.{u,u+1} q ≫ j)).2
  unfold oppositeCoconeDiagram IndAmbient.liftCone at *
  simp only [Functor.map_comp, Category.assoc]
  have h := printedLiftedCone_oppositeIso K
  let e := opFunctor.mapIso (uliftJoinStdIso.{u,u+1} K ⦋0⦌) ≪≫
    oppositeUnderJoinSimplexIso (U.obj K) ⦋0⦌
  let e' : (U.obj (simplicialRightCone K)).op ≅ simplicialLeftCone (U.obj K).op :=
    U.mapIso (oppositeUnderJoinSimplexIso K ⦋0⦌) ≪≫ printedYonedaLiftedConeIso K.op
  have hInv : e.inv = e'.inv := by
    have hEq : e.hom = e'.hom := h
    rw [← cancel_mono e.hom, Iso.inv_hom_id, hEq, Iso.inv_hom_id]
  have hInv' : (oppositeUnderJoinSimplexIso (U.obj K) ⦋0⦌).inv ≫
      opFunctor.map (uliftJoinStdIso.{u,u+1} K ⦋0⦌).inv =
      (printedYonedaLiftedConeIso K.op).inv ≫ U.map (oppositeUnderJoinSimplexIso K ⦋0⦌).inv := hInv
  change IsLimitDiagram ((oppositeUnderJoinSimplexIso (U.obj K) ⦋0⦌).inv ≫
    opFunctor.map (uliftJoinStdIso.{u,u+1} K ⦋0⦌).inv ≫ opFunctor.map (U.map q) ≫ opFunctor.map j)
  rw [← Category.assoc (oppositeUnderJoinSimplexIso (U.obj K) ⦋0⦌).inv, hInv']
  simp only [Functor.map_comp, Category.assoc] at hh
  exact hh

open IndAmbient (descendCone liftCone_descendCone
  isColimitDiagram_liftCone_iff liftCone_diagram)

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem simultaneous_colimit_on_small_ambientYoneda
    {C : SSet.{max (u+1) w}} [C.Quasicategory] {S : Set (Edge C)}
    {A : SSet.{u}} {κ : Cardinal.{u}} (hA : IsKappaClosed A κ)
    (hC : PresheafAmbient.AdmitsSmallColimits.{u} C)
    (hS : SaturationAxioms.{max (u+1) w,u} S)
    (g : ambientSource.{u,w} A ⟶ (compactArrows.{u,u,max (u+1) w} S κ : SSet.{max (u+1) w}))
    (hg : categoricalEquivalences g)
    (F : ambientInd.{u,u,w} A κ ⟶ (arrowsOf S : SSet.{max (u+1) w}))
    (hF : letI := hA.quasicategory
      ambientYoneda hA.isRegular ≫ F = g ≫ compactArrowInclusion.{u,u,max (u+1) w} S κ)
    {K : SSet.{max (u+1) w}} [FunctorToTypes.Small.{u} K]
    (hK : IsKappaSmall K κ) (p : K ⟶ ambientSource.{u,w} A) :
    letI := hA.quasicategory
    ∃ q : simplicialRightCone K ⟶ ambientInd.{u,u,w} A κ,
      simplicialRightConeDiagram.app K ≫ q = p ≫ ambientYoneda hA.isRegular ∧
      IsColimitDiagram q ∧ IsColimitDiagram (q ≫ F) := by
  let : A.Quasicategory := hA.quasicategory
  let : (ambientSource.{u,w} A).Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff A).2 inferInstance)
  let : (Arrows C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (compactArrows.{u,u,max (u+1) w} S κ : SSet.{max (u+1) w}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (ambientInd.{u,u,w} A κ).Quasicategory := ambientInd_quasicategory
  let U := IndAmbient.lift.{u,u+1}
  let V := IndAmbient.lift.{u+1,w}
  let J := FunctorToTypes.shrink.{u} K
  let e := FunctorAccessibility.liftedSmallShapeIso.{u,w} K
  let ff := (fullyFaithfulSSetULift.{u,u+1}).comp (fullyFaithfulSSetULift.{u+1,w})
  let f : J ⟶ A := ff.preimage (e.hom ≫ p)
  have hf : V.map (U.map f) = e.hom ≫ p := ff.map_preimage _
  have hJ₂ := hK.of_mono e.hom
  have hJ₁ := (isKappaSmall_ulift_iff (U.obj J) κ).1 hJ₂
  have hJ := (isKappaSmall_ulift_iff J κ).1 hJ₁
  obtain ⟨a, ha, hcol⟩ := hA.exists_colimitDiagram hJ f
  have ha' : simplicialRightConeDiagram.app J ≫ a = f := ha
  let r := liftCone.{u+1,w} (liftCone.{u,u+1} a)
  let t := simplicialRightConeFunctor.map e.inv ≫ r
  have htip : simplicialRightConeDiagram.app K ≫ t = p := by
    change simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map e.inv ≫ r = p
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
      Category.assoc, show r = liftCone.{u+1,w} (liftCone.{u,u+1} a) from rfl,
      liftCone_diagram, liftCone_diagram]
    change e.inv ≫ V.map (U.map (simplicialRightConeDiagram.app J ≫ a)) = p
    rw [ha', hf, Iso.inv_hom_id_assoc]
  let j := ambientYoneda.{u,u,w} (A := A) hA.isRegular
  have ht : IsColimitDiagram t :=
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) r).1
      ((isColimitDiagram_liftCone_iff _).2 ((isColimitDiagram_liftCone_iff _).2 hcol))
  have htj : IsColimitDiagram (t ≫ j) := by
    change IsColimitDiagram ((simplicialRightConeFunctor.map e.inv ≫ r) ≫ j)
    rw [Category.assoc]
    apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) (r ≫ j)).1
    have hr : r ≫ j = liftCone.{u+1,w} (liftCone.{u,u+1} a ≫ printedIndYoneda A hA.isRegular) := by
      change (LeanFormalizations.Quasicategories.uliftJoinStdIso.{u+1,w} _ ⦋0⦌).inv ≫
        V.map (liftCone.{u,u+1} a) ≫ V.map (printedIndYoneda A hA.isRegular) = _
      exact congrArg ((LeanFormalizations.Quasicategories.uliftJoinStdIso.{u+1,w} (U.obj J) ⦋0⦌).inv ≫ ·)
        (V.map_comp (liftCone.{u,u+1} a) (printedIndYoneda A hA.isRegular)).symm
    rw [hr]
    exact (isColimitDiagram_liftCone_iff _).2 (isColimitDiagram_liftCone_comp_indYoneda hA hJ a hcol)
  refine ⟨t ≫ j, by rw [← Category.assoc, htip], htj, ?_⟩
  rw [Category.assoc, hF, ← Category.assoc]
  exact preserves_rankSmall_colimit_compactArrowInclusion hA.isRegular hC hS hK (t ≫ g)
    ((isColimitDiagram_comp_iff_of_categoricalEquivalences hg t).2 ht)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem ambientInd_preservesSmallColimits_of_compactArrowRestriction
    {C : SSet.{max (u+1) w}} [C.Quasicategory] {S : Set (Edge C)}
    {A : SSet.{u}} {κ : Cardinal.{u}} (hA : IsKappaClosed A κ)
    (hC : PresheafAmbient.AdmitsSmallColimits.{u} C)
    (hS : SaturationAxioms.{max (u+1) w,u} S)
    (g : ambientSource.{u,w} A ⟶ (compactArrows.{u,u,max (u+1) w} S κ : SSet.{max (u+1) w}))
    (hg : categoricalEquivalences g)
    (F : ambientInd.{u,u,w} A κ ⟶ (arrowsOf S : SSet.{max (u+1) w}))
    (hF : letI := hA.quasicategory
      ambientYoneda hA.isRegular ≫ F = g ≫ compactArrowInclusion.{u,u,max (u+1) w} S κ)
    (hCont : PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} F κ) :
    PresheafAmbient.AdmitsSmallColimits.{u} (ambientInd.{u,u,w} A κ) ∧
      PresheafAmbient.PreservesSmallColimits.{u} (F ≫ (arrowsOf S).ι) := by
  let : A.Quasicategory := hA.quasicategory
  let : (Arrows C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (arrowsOf S : SSet.{max (u+1) w}).Quasicategory := fullSubcategory_quasicategory _
  have hP : PresheafAmbient.AdmitsSmallColimits.{u} (PresheafAmbient.presheaves.{u,w} A) :=
    admitsSmallColimits_lift.{u,w} (B := printedPresheaves A)
      (fun d ↦ exists_colimitDiagram_functorSpaces d)
  obtain ⟨L, hL, hG, _⟩ := hA.exists_indPresheafReflector.{u,w}
  let B := ambientInd.{u,u,w} A κ
  let D := (arrowsOf S : SSet.{max (u+1) w})
  let j := ambientYoneda.{u,u,w} (A := A) hA.isRegular
  have hStages {K : SSet.{max (u+1) w}} [FunctorToTypes.Small.{u} K]
      (hK : IsKappaSmall K κ) (p : K ⟶ ambientSource.{u,w} A) :
      ∃ q : simplicialRightCone K ⟶ B, simplicialRightConeDiagram.app K ≫ q = p ≫ j ∧
        IsColimitDiagram q ∧ IsColimitDiagram (q ≫ F) :=
    simultaneous_colimit_on_small_ambientYoneda hA hC hS g hg F hF hK p
  have hPres : PresheafAmbient.PreservesSmallColimits.{u} F :=
    preservesSmallColimits_of_indYonedaStages (A := A) (D := D) hA.isRegular F hCont L hL hG hP
      (fun {_} [_] ↦ hStages)
  have hLoc : IsLocalizationFunctor L := ⟨_, hL, hG⟩
  have hB {K : SSet.{max (u+1) w}} [FunctorToTypes.Small.{u} K] (d : K ⟶ B) :
      ∃ q : simplicialRightCone K ⟶ B, simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q :=
    hLoc.hasColimitsOfShape (fun p ↦ hP (K := K) p) d
  refine ⟨fun {_} [_] ↦ hB, ?_⟩
  intro K _ c hc
  rw [← Category.assoc]
  exact isColimitDiagram_comp_arrowsOf_ι hC hS.colimit (c ≫ F) (hPres (K := K) c hc)

open LeanFormalizations.Quasicategories
  (curry_arrowEndpoint leftCylinderEndpoint fiberCofiberSquareShapeIso
    fiberCofiberSquareShapeIso_first_triangle fiberCofiberSquareShapeIso_second_triangle
    spanCoconeTriangle cospanConeTriangle simplicialJoinStdIso simplicialJoinBifunctor
    isPushout_spanCocone)
open CartesianMonoidalCategory

private abbrev IntervalShape := (Δ[1] : SSet.{b})
private abbrev PushoutSpan := (Λ[2, 0] : SSet.{b})
private abbrev SquareShape := IntervalShape.{b} ⊗ IntervalShape.{b}

private abbrev spanToSquare : simplicialRightCone PushoutSpan.{b} ⟶ SquareShape.{b} :=
  fiberCofiberSquareShapeIso.inv ≫ cospanConeProductIso.hom

private theorem intervalMin_zero_left :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 IntervalShape.{b}) ≫ intervalMin =
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : IntervalShape.{b} ⟶ IntervalShape.{b}) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

private theorem intervalMin_one_left :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 IntervalShape.{b}) ≫ intervalMin =
      𝟙 IntervalShape.{b} := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

private theorem intervalMin_zero_right :
    lift (𝟙 IntervalShape.{b}) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ intervalMin =
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : IntervalShape.{b} ⟶ IntervalShape.{b}) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

private theorem intervalMin_one_right :
    lift (𝟙 IntervalShape.{b}) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ intervalMin =
      𝟙 IntervalShape.{b} := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

private def pushoutArrowConeMap :
    IntervalShape.{b} ⊗ simplicialRightCone PushoutSpan.{b} ⟶ SquareShape.{b} :=
  let p := snd IntervalShape (simplicialRightCone PushoutSpan) ≫ spanToSquare
  lift (lift (fst _ _) (p ≫ snd _ _) ≫ intervalMin) (p ≫ fst _ _)

private def pushoutArrowCone {C : SSet.{b}} (s : IntervalShape.{b} ⟶ Arrows C) :
    simplicialRightCone PushoutSpan.{b} ⟶ Arrows C :=
  curry (pushoutArrowConeMap ≫ uncurry s)

private theorem pushoutArrowConeMap_at_zero :
    leftCylinderEndpoint 0 (simplicialRightCone PushoutSpan.{b}) ≫ pushoutArrowConeMap =
      spanToSquare ≫ fst IntervalShape IntervalShape ≫
        leftCylinderEndpoint 0 IntervalShape := by
  dsimp only [pushoutArrowConeMap, leftCylinderEndpoint]
  simp only [Category.assoc, comp_lift, comp_lift_assoc, lift_snd_assoc, lift_fst,
    Category.id_comp, Category.comp_id, SSet.comp_const]
  rw [show lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
      (spanToSquare ≫ snd IntervalShape IntervalShape) =
      (spanToSquare ≫ snd IntervalShape IntervalShape) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 IntervalShape.{b}) by
    simp only [comp_lift, SSet.comp_const, Category.comp_id]]
  rw [Category.assoc, intervalMin_zero_left, SSet.comp_const]

private theorem pushoutArrowConeMap_at_one :
    leftCylinderEndpoint 1 (simplicialRightCone PushoutSpan.{b}) ≫ pushoutArrowConeMap =
      spanToSquare ≫ (β_ IntervalShape IntervalShape).hom := by
  dsimp only [pushoutArrowConeMap, leftCylinderEndpoint]
  simp only [Category.assoc, comp_lift, comp_lift_assoc, lift_snd_assoc, lift_fst,
    Category.id_comp]
  rw [show lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
      (spanToSquare ≫ snd IntervalShape IntervalShape) =
      (spanToSquare ≫ snd IntervalShape IntervalShape) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 IntervalShape.{b}) by
    simp only [comp_lift, SSet.comp_const, Category.comp_id]]
  rw [Category.assoc, intervalMin_one_left, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext <;> simp

set_option backward.isDefEq.respectTransparency false in
/-- The pushed-out arrow is the apex of a coherent colimit of a span of
arrows whose base consists of the original arrow and two identities. -/
private theorem isColimitDiagram_pushoutArrowCone {C : SSet.{b}} [C.Quasicategory]
    (s : IntervalShape.{b} ⟶ Arrows C) (hs : IsColimitDiagram (arrowCoherentPushoutSquare s)) :
    IsColimitDiagram (pushoutArrowCone s) := by
  have hEval (i : Fin 2) : IsColimitDiagram (pushoutArrowCone s ≫ arrowEndpoint C i) := by
    rw [pushoutArrowCone, curry_arrowEndpoint, ← Category.assoc]
    fin_cases i
    · change IsColimitDiagram ((leftCylinderEndpoint 0 (simplicialRightCone PushoutSpan.{b}) ≫
        pushoutArrowConeMap) ≫ uncurry s)
      have he : leftCylinderEndpoint 0 (IntervalShape.{b}) ≫ uncurry s = s ≫ arrowEndpoint C 0 := by
        rw [← curry_arrowEndpoint, curry_uncurry]
      have hCol : IsColimitDiagram ((fiberCofiberSquareShapeIso.inv ≫ cospanConeProductIso.hom ≫
          fst IntervalShape IntervalShape) ≫ (s ≫ arrowEndpoint C 0)) := by
        rw [LocalEquivalences.identitySquare_projection, Category.assoc]
        exact (isColimitDiagram_restrict_iff LocalEquivalences.spanCollapse_cofinal _).1
          (LocalEquivalences.intervalCocone_isColimit _)
      rw [pushoutArrowConeMap_at_zero]
      have hcomp := congrArg ((spanToSquare ≫ fst IntervalShape IntervalShape) ≫ ·) he
      simpa only [spanToSquare, ← Category.assoc] using hcomp.symm ▸ hCol
    · change IsColimitDiagram ((leftCylinderEndpoint 1 (simplicialRightCone PushoutSpan.{b}) ≫
        pushoutArrowConeMap) ≫ uncurry s)
      erw [pushoutArrowConeMap_at_one]
      rw [arrowCoherentPushoutSquare, arrowCoherentSquare_eq] at hs
      simpa only [spanToSquare, Category.assoc] using hs
  refine (isColimitDiagram_functorSimplicialSet_iff (pushoutArrowCone s) ?_).2 ?_
  · intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    exact ⟨_, rfl, hEval i⟩
  · intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    exact hEval i

open FunctorAccessibility (joinComma joinCommaCone)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Keep the actual joint compact cone from the proof of HTT 5.4.6.6 in
`AccessibleJoyalHomotopyPullbacks`. The composition argument needs the
two compact projections and the literal apex of this cone. -/
private theorem exists_jointCompactCone_at_common_rank
    {P X B Y : SSet.{max (u+1) w}} [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hlt : κ < τ)
    (hX : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} X τ)
    (hB : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} B τ)
    (hY : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} Y τ)
    (hp : PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} p κ)
    (hq : PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} q κ)
    (hXκ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} X κ)
    (hBκ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} B κ)
    (hYκ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} Y κ)
    (hp' : compactMapCondition p τ) (hq' : compactMapCondition q τ)
    (z₀ : P _⦋0⦌) :
    ∃ (J : SSet.{max (u+1) w}) (_ : FunctorToTypes.Small.{u} J)
      (c : simplicialRightCone J ⟶ P),
      IsKappaFiltered J τ ∧ IsColimitDiagram c ∧
      simplicialRightConePoint.app J ≫ c = SSet.const z₀ ∧
      (∀ i : J _⦋0⦌,
        IsSmallKappaCompact.{max (u+1) w,u,u}
          (SSet.const ((simplicialRightConeDiagram.app J ≫ c ≫ a).app (op ⦋0⦌) i)) τ ∧
        IsSmallKappaCompact.{max (u+1) w,u,u}
          (SSet.const ((simplicialRightConeDiagram.app J ≫ c ≫ b).app (op ⦋0⦌) i)) τ) := by
  obtain ⟨hXlocal, hXτ, hXsmall, _⟩ := ((isKappaAccessibleQuasicategory_tfae_in_ambient.{u,u,w} X hτ).out 1 2).1 hX
  obtain ⟨hBlocal, hBτ, hBsmall, _⟩ := ((isKappaAccessibleQuasicategory_tfae_in_ambient.{u,u,w} B hτ).out 1 2).1 hB
  obtain ⟨hYlocal, hYτ, hYsmall, _⟩ := ((isKappaAccessibleQuasicategory_tfae_in_ambient.{u,u,w} Y hτ).out 1 2).1 hY
  have hpτ : PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} p τ :=
    fun {_} [_] hK c hc ↦ preservesSmallColimitsOfLargerRank hp hκ hlt.le hK c hc
  have hqτ : PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} q τ :=
    fun {_} [_] hK c hc ↦ preservesSmallColimitsOfLargerRank hq hκ hlt.le hK c hc
  let QX := relativeCompactProperty X τ
  let QB := relativeCompactProperty B τ
  let QY := relativeCompactProperty Y τ
  let QP := jointFullProperty a b QX QB
  let U := fullSubcategory P QP
  let j := U.ι
  have hpx : ∀ x, QX x → QY ((mapHomotopyCategory p).obj x) := relativeCompactProperty_map hp'
  have hqb : ∀ x, QB x → QY ((mapHomotopyCategory q).obj x) := relativeCompactProperty_map hq'
  let z : (Δ[0] : SSet.{max (u+1) w}) ⟶ P := SSet.const z₀
  let x := z ≫ a
  let y := z ≫ b
  let w₀ := x ≫ p
  have hy : y ≫ q = w₀ := by dsimp [x, y, w₀]; rw [Category.assoc, ← sq.w, Category.assoc]
  let a' := fullSliceMap QP QX z a rfl (fun _ h ↦ h.1)
  let b' := fullSliceMap QP QB z b rfl (fun _ h ↦ h.2)
  let p' := fullSliceMap QX QY x p rfl hpx
  let q' := fullSliceMap QB QY y q hy hqb
  have sq' : IsJoyalHomotopyCartesian a' b' p' q' :=
    joyalPullback_fullSlice sq QX QB QY (relativeCompactProperty_replete τ)
      (relativeCompactProperty_replete τ) (relativeCompactProperty_replete τ) hpx hqb z
  have hXs := essentiallySmall_compactSlice hXlocal hXsmall x
  have hBs := essentiallySmall_compactSlice hBlocal hBsmall y
  have hYs := essentiallySmall_compactSlice hYlocal hYsmall w₀
  obtain ⟨Ix, hIx, dx, cx, hIxκ, hcx, hbX, htX⟩ :=
    ambient_accessible_presentations hτ hX (SSet.yonedaEquiv x)
  obtain ⟨Ib, hIb, db, cb, hIbκ, hcb, hbB, htB⟩ :=
    ambient_accessible_presentations hτ hB (SSet.yonedaEquiv y)
  obtain ⟨Iy, hIy, dy, cy, hIyκ, hcy, hbY, htY⟩ :=
    ambient_accessible_presentations hτ hY (SSet.yonedaEquiv w₀)
  let : FunctorToTypes.Small.{u} Ix := hIx
  let : FunctorToTypes.Small.{u} Ib := hIb
  let : FunctorToTypes.Small.{u} Iy := hIy
  have point {T : SSet.{max (u+1) w}} (t : (Δ[0] : SSet.{max (u+1) w}) ⟶ T) :
      SSet.const (SSet.yonedaEquiv t) = t :=
    (SSet.yonedaEquiv_symm_zero _).symm.trans (SSet.yonedaEquiv.symm_apply_apply _)
  obtain ⟨hXF, hXCol⟩ := compactSlice_filtered_and_colimit hτ hXτ hIxκ x dx cx hbX (htX.trans (point x)) hcx
  obtain ⟨hBF, hBCol⟩ := compactSlice_filtered_and_colimit hτ hBτ hIbκ y db cb hbB (htB.trans (point y)) hcb
  obtain ⟨hYF, _⟩ := compactSlice_filtered_and_colimit hτ hYτ hIyκ w₀ dy cy hbY (htY.trans (point w₀)) hcy
  obtain ⟨hpBelow, hpCofinal⟩ :=
    fullSliceMap_compact_properties hp' hτ hlt.le hXκ hXτ hYτ hp hpτ x rfl hXF hXs hXCol
  obtain ⟨hqBelow, hqCofinal⟩ :=
    fullSliceMap_compact_properties hq' hτ hlt.le hBκ hBτ hYτ hq hqτ y hy hBF hBs hBCol
  let r : Cardinal.{max (u+1) w} := Cardinal.lift.{max (u+1) w,u} κ
  have hr : r.IsRegular := (Cardinal.isRegular_lift_iff.{max (u+1) w,u}).2 hκ
  have hrt : Cardinal.lift.{u} r < Cardinal.lift.{max (u+1) w} τ := by
    simpa only [r, Cardinal.lift_lift, Cardinal.lift_lt] using hlt
  have liftBelow {D : SSet.{max (u+1) w}} (h : HasKappaFilteredColimitsBelow D κ τ) :
      HasKappaFilteredColimitsBelow D r τ := by
    intro K hk hK d
    exact h hk ((isKappaFiltered_lift_iff.{max (u+1) w,u,max (u+1) w} K κ).1 hK) d
  have liftPreserves {D E : SSet.{max (u+1) w}} {G : D ⟶ E} (h : PreservesKappaFilteredColimitsBelow G κ τ) :
      PreservesKappaFilteredColimitsBelow G r τ := by
    intro K hk hK c hc
    exact h hk ((isKappaFiltered_lift_iff.{max (u+1) w,u,max (u+1) w} K κ).1 hK) c hc
  have liftCofinal {D E : SSet.{max (u+1) w}} {G : D ⟶ E} (h : IsKappaCofinal G κ) : IsKappaCofinal G r := by
    intro T hT hTc t
    exact h ((hasCardinalLT_lift_iff.{u,max (u+1) w,max (u+1) w} T.N κ).1 hT) hTc t
  let : (U : SSet.{max (u+1) w}).Quasicategory := fullSubcategory_quasicategory QP
  let : (joinComma j z).Quasicategory :=
    (quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (quasicategoryIsofibrations_of_isRightFibration
        (isRightFibration_simplicialOvercategoryProjection z))).1
  obtain ⟨J, hJ, d, c, hJτ, hc, hbase, htip⟩ :=
    exists_jointPresentation_of_compactSlice_square sq hr hτ hrt hXτ hBτ hpτ hqτ j z
      hXs hBs hYs a' b' p' q' sq' hXF hBF hYF
      (liftBelow (compactSlice_hasColimitsBelow hτ hXκ hXτ x))
      (liftBelow (compactSlice_hasColimitsBelow hτ hBκ hBτ y))
      (liftBelow (compactSlice_hasColimitsBelow hτ hYκ hYτ w₀))
      (liftPreserves hpBelow) (liftPreserves hqBelow) (liftCofinal hpCofinal) (liftCofinal hqCofinal)
      (joinCommaMapTo_cone j (compactCoreInclusion τ) z _ a _ rfl)
      (joinCommaMapTo_cone j (compactCoreInclusion τ) z _ b _ rfl) hXCol hBCol
  refine ⟨J, hJ, c, hJτ, hc, htip, fun i ↦ ?_⟩
  simp only [← Category.assoc, hbase]
  exact (mem_fullSubcategory_obj_zero QP _).1 (d.app (op ⦋0⦌) i).property

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem compactMapCondition_of_sameRank_Yoneda
    {A : SSet.{u}} [A.Quasicategory] {D C : SSet.{max (u+1) w}}
    [D.Quasicategory] [C.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (e : ambientInd.{u,u,w} A κ ⟶ D) (he : categoricalEquivalences e) (F : D ⟶ C)
    (h : ∀ a : (ambientSource.{u,w} A) _⦋0⦌, IsSmallKappaCompact.{max (u+1) w,u,u}
      (SSet.const ((ambientYoneda.{u,u,w} hκ ≫ e ≫ F).app (op ⦋0⦌) a)) κ) :
    compactMapCondition F κ := by
  let : (ambientInd.{u,u,w} A κ).Quasicategory := ambientInd_quasicategory
  let : (mapHomotopyCategory e).IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences he
  intro t ht
  let x := SSet.yonedaEquiv t
  have hx : t = SSet.const x :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  obtain ⟨z, ⟨iso⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory e) (HomotopyCategory.mk x)
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
  obtain ⟨J, hJ, hK, d, c, hbase, hc, htip⟩ := ambientInd_hasSmallKappaFilteredPresentation hκ y
  let : FunctorToTypes.Small.{u} J := hJ
  have htip' : colimitConeApex (c ≫ e) = e.app (op ⦋0⦌) y := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ c ≫ e) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg (e.app (op ⦋0⦌)) htip
  obtain ⟨q, hb, hqtip, hqcol⟩ := retarget_colimit_to_original_vertex (c ≫ e)
    ((isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc) x (htip'.symm ▸ iso)
  have hx' : colimitConeApex q = x := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ q) = x
    rw [hqtip, SSet.yonedaEquiv_const]
  have hCompact : IsSmallKappaCompact.{max (u+1) w,u,u}
      (SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ q))) κ := by
    change IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const (colimitConeApex q)) κ
    rw [hx', ← hx]
    exact @ht
  obtain ⟨i, k, hk⟩ := exists_factor_identity_of_isSmallKappaCompact hK q hqcol hCompact
  let r : Retract (HomotopyCategory.mk (colimitConeApex q))
      (HomotopyCategory.mk ((simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) i)) :=
    ⟨HomotopyCategory.homMk k, HomotopyCategory.homMk (rightConeLegEdge q i), hk⟩
  have hv : IsSmallKappaCompact.{max (u+1) w,u,u}
      (SSet.const (F.app (op ⦋0⦌) ((simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) i))) κ := by
    rw [hb, ← Category.assoc, hbase, Category.assoc]
    exact h (d.app (op ⦋0⦌) i)
  rw [hx, SSet.const_comp, ← hx']
  have r' : Retract (HomotopyCategory.mk (F.app (op ⦋0⦌) (colimitConeApex q)))
      (HomotopyCategory.mk (F.app (op ⦋0⦌)
        ((simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) i))) :=
    r.map (mapHomotopyCategory F)
  exact @isSmallKappaCompact_of_retract.{max (u+1) w,u,u} C _ _ _ κ r' hv

open LeanFormalizations.Quasicategories (simplicialJoinStdIso_inl simplicialJoinStdIso_inr)

private abbrev spanLeg (k : Fin 2) : IntervalShape.{b} ⟶ PushoutSpan.{b} :=
  if k = 0 then horn₂₀.ι₀₁ else horn₂₀.ι₀₂

set_option backward.isDefEq.respectTransparency false in
private theorem spanCoconeTriangle_base (leg : IntervalShape.{b} ⟶ PushoutSpan.{b}) :
    stdSimplex.δ 2 ≫ spanCoconeTriangle leg =
      leg ≫ simplicialRightConeDiagram.app PushoutSpan.{b} := by
  let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{b} 1 0
  let i := LeanFormalizations.Quasicategories.simplicialJoinInl IntervalShape (Δ[0] : SSet.{b})
  let F := LeanFormalizations.Quasicategories.simplicialJoinUnderRight (Δ[0] : SSet.{b}) ⋙ Under.forget Δ[0]
  have h : (stdSimplex.δ (2 : Fin 3) : IntervalShape.{b} ⟶ Δ[2]) = i ≫ e.hom := by
    have hd : SimplexCategory.δ (2 : Fin 3) = AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ := by decide
    exact (congrArg (stdSimplex.{b}).map hd).trans
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl.{b} 1 0).symm
  have hh : (stdSimplex.δ 2 : IntervalShape.{b} ⟶ Δ[2]) ≫ e.inv = i :=
    (Iso.comp_inv_eq e).2 h
  calc
    _ = (stdSimplex.δ 2 ≫ e.inv) ≫ F.map leg := (Category.assoc ..).symm
    _ = i ≫ F.map leg := congrArg (· ≫ F.map leg) hh
    _ = _ := simplicialJoinInl_naturality leg (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
private theorem spanCoconeTriangle_tip (leg : IntervalShape.{b} ⟶ PushoutSpan.{b}) :
    (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{b}) ⟶ Δ[2]) ≫
      spanCoconeTriangle leg = simplicialRightConePoint.app PushoutSpan.{b} := by
  let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{b} 1 0
  let i := LeanFormalizations.Quasicategories.simplicialJoinInr IntervalShape (Δ[0] : SSet.{b})
  let F := LeanFormalizations.Quasicategories.simplicialJoinUnderRight (Δ[0] : SSet.{b}) ⋙ Under.forget Δ[0]
  let t : (Δ[0] : SSet.{b}) ⟶ Δ[2] := SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3))
  have he : i ≫ e.hom = (stdSimplex.{b}).map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{b} 1 0
  have hm : (stdSimplex.{b}).map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) = t := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌)) =
      SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)))
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_map]
    apply stdSimplex.ext
    intro k
    fin_cases k
    rfl
  have hh : t ≫ e.inv = i := (Iso.comp_inv_eq e).2 (he.trans hm).symm
  calc
    _ = (t ≫ e.inv) ≫ F.map leg := (Category.assoc ..).symm
    _ = i ≫ F.map leg := congrArg (· ≫ F.map leg) hh
    _ = _ := (simplicialJoinInr_naturality leg (𝟙 _)).trans (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
private theorem spanCoconeTriangle_comp_spanToSquare (k : Fin 2) :
    spanCoconeTriangle (spanLeg.{b} k) ≫ spanToSquare = squareTriangle k := by
  fin_cases k
  · change spanCoconeTriangle horn₂₀.ι₀₁ ≫ fiberCofiberSquareShapeIso.inv ≫ cospanConeProductIso.hom = _
    rw [← fiberCofiberSquareShapeIso_first_triangle, Category.assoc, Iso.hom_inv_id_assoc]
    exact cospanConeProductIso_triangleZero
  · change spanCoconeTriangle horn₂₀.ι₀₂ ≫ fiberCofiberSquareShapeIso.inv ≫ cospanConeProductIso.hom = _
    rw [← fiberCofiberSquareShapeIso_second_triangle, Category.assoc, Iso.hom_inv_id_assoc]
    exact cospanConeProductIso_triangleOne

private theorem spanLeg_covers_vertices (v : PushoutSpan.{b} _⦋0⦌) :
    ∃ k i : Fin 2, (spanLeg.{b} k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = v := by
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective v.val
  fin_cases i
  · refine ⟨0, 0, Subtype.ext ?_⟩
    exact hi
  · refine ⟨0, 1, Subtype.ext ?_⟩
    exact hi
  · refine ⟨1, 1, Subtype.ext ?_⟩
    exact hi

set_option backward.isDefEq.respectTransparency false in
private theorem spanToSquare_base_vertex (k i : Fin 2) :
    (simplicialRightConeDiagram.app PushoutSpan.{b} ≫ spanToSquare).app (op ⦋0⦌)
      ((spanLeg.{b} k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
      (stdSimplex.obj₀Equiv.symm (if k = 0 then 0 else i),
        stdSimplex.obj₀Equiv.symm (if k = 0 then i else 0)) := by
  have h : spanLeg.{b} k ≫ simplicialRightConeDiagram.app PushoutSpan.{b} ≫ spanToSquare =
      stdSimplex.δ 2 ≫ squareTriangle k := by
    rw [← Category.assoc, ← spanCoconeTriangle_base, Category.assoc, spanCoconeTriangle_comp_spanToSquare]
  change (spanLeg.{b} k ≫ simplicialRightConeDiagram.app PushoutSpan.{b} ≫ spanToSquare).app
    (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = _
  rw [h]
  fin_cases k <;> fin_cases i <;> (with_unfolding_all rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem spanToSquare_apex_vertex :
    spanToSquare.{b}.app (op ⦋0⦌) (simplicialRightConeVertex PushoutSpan.{b}) =
      (stdSimplex.obj₀Equiv.symm (1 : Fin 2), stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  change SSet.yonedaEquiv (simplicialRightConePoint.app PushoutSpan.{b} ≫ spanToSquare) = _
  rw [← spanCoconeTriangle_tip (spanLeg 0), Category.assoc, spanCoconeTriangle_comp_spanToSquare]
  with_unfolding_all rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pushoutArrowCone_at_vertex {C : SSet.{b}} (s : IntervalShape.{b} ⟶ Arrows C)
    (x : (simplicialRightCone PushoutSpan.{b}) _⦋0⦌) (i j : Fin 2)
    (hx : spanToSquare.{b}.app (op ⦋0⦌) x =
      (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)) :
    arrowAt (pushoutArrowCone s) x =
      if j = 0 then SSet.const ((s ≫ arrowEndpoint C 0).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))
      else arrowAt s (stdSimplex.obj₀Equiv.symm i) := by
  have h : (SSet.const x : IntervalShape.{b} ⟶ simplicialRightCone PushoutSpan.{b}) ≫ spanToSquare =
      SSet.const (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) := by
    rw [SSet.const_comp, hx]
  change edgeOfArrowVertex ((curry (pushoutArrowConeMap ≫ uncurry s)).app (op ⦋0⦌) x) = _
  rw [LocalEquivalences.edgeAt_curry, ← Category.assoc]
  have hFst : (SSet.const x : IntervalShape.{b} ⟶ _) ≫ spanToSquare ≫ fst IntervalShape IntervalShape =
      SSet.const (stdSimplex.obj₀Equiv.symm i) := by
    rw [← Category.assoc, h, SSet.const_comp]
    rfl
  have hSnd : (SSet.const x : IntervalShape.{b} ⟶ _) ≫ spanToSquare ≫ snd IntervalShape IntervalShape =
      SSet.const (stdSimplex.obj₀Equiv.symm j) := by
    rw [← Category.assoc, h, SSet.const_comp]
    rfl
  have hg : lift (𝟙 IntervalShape.{b}) (SSet.const x) ≫ pushoutArrowConeMap =
      lift (lift (𝟙 IntervalShape.{b}) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ intervalMin)
        (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
    dsimp only [pushoutArrowConeMap]
    rw [comp_lift, comp_lift_assoc, lift_fst]
    change lift (lift (𝟙 IntervalShape.{b}) (lift (𝟙 IntervalShape.{b}) (SSet.const x) ≫
      (snd _ _ ≫ spanToSquare) ≫ snd _ _) ≫ intervalMin)
      (lift (𝟙 IntervalShape.{b}) (SSet.const x) ≫ (snd _ _ ≫ spanToSquare) ≫ fst _ _) = _
    simp only [Category.assoc, lift_snd_assoc]
    exact congrArg₂ (fun a b ↦ lift (lift (𝟙 IntervalShape.{b}) a ≫ intervalMin) b) hSnd hFst
  rw [hg]
  fin_cases j
  · simp only [Fin.zero_eta, ite_true, intervalMin_zero_right]
    have hleft : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
        (SSet.const (stdSimplex.obj₀Equiv.symm i)) =
        (SSet.const (stdSimplex.obj₀Equiv.symm i) : IntervalShape.{b} ⟶ IntervalShape.{b}) ≫
          leftCylinderEndpoint 0 IntervalShape := by
      simp [leftCylinderEndpoint]
    have he : leftCylinderEndpoint 0 IntervalShape.{b} ≫ uncurry s = s ≫ arrowEndpoint C 0 := by
      rw [← curry_arrowEndpoint, curry_uncurry]
    rw [hleft, Category.assoc, he, SSet.const_comp]
  · have h := LocalEquivalences.edgeAt_curry (uncurry s) (stdSimplex.obj₀Equiv.symm i)
    rw [curry_uncurry] at h
    change lift (lift (𝟙 IntervalShape.{b}) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
      intervalMin) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry s =
      (if (1 : Fin 2) = 0 then _ else _)
    rw [intervalMin_one_right, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    exact h.symm

private theorem pushouts_mem_of_arrowColimitClosure {C : SSet.{b}} [C.Quasicategory]
    {T : Set (Edge C)} (hT : ArrowColimitClosure.{b,s} T)
    (hId : ∀ {f : Edge C}, IsEquivalenceEdge f → f ∈ T)
    (s : IntervalShape.{b} ⟶ Arrows C) (hs : IsColimitDiagram (arrowCoherentPushoutSquare s))
    (hf : arrowAt s (stdSimplex.obj₀Equiv.symm 0) ∈ T) :
    arrowAt s (stdSimplex.obj₀Equiv.symm 1) ∈ T := by
  have hSmall : FunctorToTypes.Small.{s} PushoutSpan.{b} := fun n ↦
    small_of_injective (f := fun v : PushoutSpan.{b}.obj n ↦ v.val.down) (ULift.down_injective.comp Subtype.val_injective)
  have hq := hT hSmall (isColimitDiagram_pushoutArrowCone s hs) (fun x ↦ by
    obtain ⟨k, i, rfl⟩ := spanLeg_covers_vertices x
    have hh := spanToSquare_base_vertex k i
    change (arrowAt (pushoutArrowCone s)
      ((simplicialRightConeDiagram.app PushoutSpan).app (op ⦋0⦌)
        ((spanLeg k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))) ∈ T
    refine (congrArg (· ∈ T) (pushoutArrowCone_at_vertex s _ _ _ hh)).mpr ?_
    fin_cases k
    · fin_cases i
      · exact hId (isEquivalenceEdge_const _)
      · exact hf
    · exact hId (isEquivalenceEdge_const _))
  rwa [pushoutArrowCone_at_vertex s _ 1 1 spanToSquare_apex_vertex, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at hq

open LeanFormalizations.Quasicategories (isPullback_pre_of_isPushout pointCotensorNatIso
  pointCotensorNatIso_hom_app)

set_option backward.isDefEq.respectTransparency false in
private theorem endpoint_eq_pre_pointCotensor {C : SSet.{b}} (i : Fin 2) :
    (MonoidalClosed.pre (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{b}) ⟶ Δ[1])).app C ≫
      pointCotensorNatIso.hom.app C = arrowEndpoint C i := by
  have h : pointCotensorNatIso.hom.app C =
      evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) C :=
    pointCotensorNatIso_hom_app C
  rw [h]
  let f : (Δ[0] : SSet.{b}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
  change (MonoidalClosed.pre f).app C ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) C = _
  erw [diagramRestriction_eval]
  have hx : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{b}) ⟶ Δ[1]).app
      (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) = stdSimplex.obj₀Equiv.symm i := by
    change SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm i)) = _
    exact SSet.yonedaEquiv_const _
  change evalAtVertex ((SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{b}) ⟶ Δ[1]).app
    (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) C = _
  rw [hx]
  rfl

private theorem arrowAt_of_point_eq {C K : SSet.{b}} (c : K ⟶ Arrows C) (x : K _⦋0⦌)
    {f : Edge C} (h : SSet.const x ≫ c = diagramPoint f) : arrowAt c x = f := by
  have he := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at he
  change c.app (op ⦋0⦌) x = arrowVertex f at he
  change edgeOfArrowVertex (c.app (op ⦋0⦌) x) = f
  rw [he, edgeOfArrowVertex_arrowVertex]

private abbrev twoSimplexRestriction {C : SSet.{b}} (i : Fin 3) :
    (ihom (Δ[2] : SSet.{b})).obj C ⟶ Arrows C :=
  (MonoidalClosed.pre (stdSimplex.δ i)).app C

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Matching short sides determine a coherent family of triangles with
the prescribed original triangle at its apex. The long side is a colimit
cone, by pointwise colimits. -/
private theorem exists_compactLongArrowCone_of_matching
    {C J : SSet.{b}} [C.Quasicategory] [FunctorToTypes.Small.{u} J]
    (hC : PresheafAmbient.AdmitsSmallColimits.{u} C)
    (σ : (Δ[2] : SSet.{b}) ⟶ C)
    (l r : simplicialRightCone J ⟶ Arrows C)
    (hl : IsColimitDiagram l) (hr : IsColimitDiagram r)
    (hm : l ≫ arrowEndpoint C 1 = r ≫ arrowEndpoint C 0)
    (hlTip : simplicialRightConePoint.app J ≫ l = diagramPoint (stdSimplex.δ 2 ≫ σ))
    (hrTip : simplicialRightConePoint.app J ≫ r = diagramPoint (stdSimplex.δ 0 ≫ σ)) :
    ∃ c : simplicialRightCone J ⟶ (ihom (Δ[2] : SSet.{b})).obj C,
      c ≫ twoSimplexRestriction 2 = l ∧ c ≫ twoSimplexRestriction 0 = r ∧
      simplicialRightConePoint.app J ≫ c = diagramPoint σ ∧
      IsColimitDiagram (c ≫ twoSimplexRestriction 1) := by
  let H := (Λ[2, 1] : SSet.{b})
  let i := (Λ[2, 1] : (Δ[2] : SSet.{b}).Subcomplex).ι
  let i₁ := (MonoidalClosed.pre (horn₂₁.ι₀₁ : IntervalShape.{b} ⟶ H)).app C
  let i₂ := (MonoidalClosed.pre (horn₂₁.ι₁₂ : IntervalShape.{b} ⟶ H)).app C
  let iH := (MonoidalClosed.pre i).app C
  let point := pointCotensorNatIso.hom.app C
  have hmid : l ≫ (MonoidalClosed.pre (stdSimplex.δ (0 : Fin 2))).app C =
      r ≫ (MonoidalClosed.pre (stdSimplex.δ (1 : Fin 2))).app C := by
    apply (cancel_mono point).1
    rw [Category.assoc, Category.assoc, stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const,
      endpoint_eq_pre_pointCotensor, endpoint_eq_pre_pointCotensor]
    exact hm
  have hP := isPullback_pre_of_isPushout horn₂₁.isPushout C
  let h := hP.lift l r hmid
  have hh₁ : h ≫ i₁ = l := hP.lift_fst l r hmid
  have hh₂ : h ≫ i₂ = r := hP.lift_snd l r hmid
  have hi₁ : iH ≫ i₁ = twoSimplexRestriction (C := C) 2 := by
    change (MonoidalClosed.pre i ≫ MonoidalClosed.pre horn₂₁.ι₀₁).app C = _
    rw [← pre_map]
    rfl
  have hi₂ : iH ≫ i₂ = twoSimplexRestriction (C := C) 0 := by
    change (MonoidalClosed.pre i ≫ MonoidalClosed.pre horn₂₁.ι₁₂).app C = _
    rw [← pre_map]
    rfl
  let pt := simplicialRightConePoint.app J
  let sq : CommSq (diagramPoint σ) pt iH h := ⟨by
    apply hP.hom_ext
    · change (diagramPoint σ ≫ iH) ≫ i₁ = (pt ≫ h) ≫ i₁
      rw [Category.assoc, hi₁, Category.assoc, hh₁, hlTip]
      exact diagramPoint_pre _ _
    · change (diagramPoint σ ≫ iH) ≫ i₂ = (pt ≫ h) ≫ i₂
      rw [Category.assoc, hi₂, Category.assoc, hh₂, hrTip]
      exact diagramPoint_pre _ _⟩
  have hTriv : trivialKanFibrations iH := by
    change SSet.modelCategoryQuillen.I.rlp _
    rw [← SSet.rlp_monomorphisms]
    have hi : innerAnodyneExtensions i :=
      innerAnodyneExtensions.horn_ι (by decide) (by decide)
    exact hi.rlp_pre
  have hpt : Mono pt := ⟨fun g g' _ ↦ stdSimplex.isTerminalObj₀.hom_ext g g'⟩
  have hLift : HasLiftingProperty pt iH := (trivialKanFibrations_eq_rlp_monomorphisms ▸ hTriv) pt hpt
  have : sq.HasLift := hLift.sq_hasLift sq
  let c := sq.lift
  have h₁ : c ≫ twoSimplexRestriction (C := C) 2 = l := by
    rw [← hi₁, ← Category.assoc, sq.fac_right, hh₁]
  have h₂ : c ≫ twoSimplexRestriction (C := C) 0 = r := by
    rw [← hi₂, ← Category.assoc, sq.fac_right, hh₂]
  have hShapes (d : J ⟶ C) : ∃ q : simplicialRightCone J ⟶ C,
      simplicialRightConeDiagram.app J ≫ q = d ∧ IsColimitDiagram q := hC (K := J) d
  have hEval (v : (Δ[2] : SSet.{b}) _⦋0⦌) : IsColimitDiagram (c ≫ evalAtVertex v C) := by
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have hE (a : simplicialRightCone J ⟶ Arrows C) (ha : IsColimitDiagram a) (j : Fin 2) :
        IsColimitDiagram (a ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm j) C) :=
      (isColimitDiagram_functorSimplicialSet_iff a
        (fun v ↦ hShapes ((simplicialRightConeDiagram.app J ≫ a) ≫ evalAtVertex v C))).1 ha _
    fin_cases k
    · have hh := hE l hl 0
      rw [← h₁, Category.assoc, twoSimplexRestriction, diagramRestriction_eval] at hh
      exact hh
    · have hh := hE l hl 1
      rw [← h₁, Category.assoc, twoSimplexRestriction, diagramRestriction_eval] at hh
      exact hh
    · have hh := hE r hr 1
      rw [← h₂, Category.assoc, twoSimplexRestriction, diagramRestriction_eval] at hh
      exact hh
  have hc : IsColimitDiagram c :=
    (isColimitDiagram_functorSimplicialSet_iff c (fun v ↦ hShapes
      ((simplicialRightConeDiagram.app J ≫ c) ≫ evalAtVertex v C))).2 hEval
  exact ⟨c, h₁, h₂, sq.fac_left, isColimitDiagram_diagramRestriction _ c hc hShapes⟩

set_option backward.isDefEq.respectTransparency false in
private theorem arrowAt_face_of_point_eq {C K : SSet.{b}}
    (c : K ⟶ (ihom (Δ[2] : SSet.{b})).obj C) (x : K _⦋0⦌)
    {σ : (Δ[2] : SSet.{b}) ⟶ C} (h : SSet.const x ≫ c = diagramPoint σ) (i : Fin 3) :
    arrowAt (c ≫ twoSimplexRestriction i) x = stdSimplex.δ i ≫ σ := by
  apply arrowAt_of_point_eq
  rw [← Category.assoc, h, twoSimplexRestriction, diagramPoint_pre]

set_option backward.isDefEq.respectTransparency false in
private theorem preservesSmallColimits_arrowSubcategory_endpoint
    {C : SSet.{b}} [C.Quasicategory] {T : Set (Edge C)}
    (hC : PresheafAmbient.AdmitsSmallColimits.{u} C) (hT : ArrowColimitClosure.{b,u} T) (i : Fin 2) :
    PresheafAmbient.PreservesSmallColimits.{u} ((arrowsOf T).ι ≫ arrowEndpoint C i) := by
  intro K hK c hc
  let : FunctorToTypes.Small.{u} K := hK
  have hcol := isColimitDiagram_comp_arrowsOf_ι hC hT (K := K) c hc
  rw [← Category.assoc]
  have hShapes (d : K ⟶ C) : ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q := hC (K := K) d
  exact (isColimitDiagram_functorSimplicialSet_iff _ (fun v ↦ hShapes
    ((simplicialRightConeDiagram.app K ≫ (c ≫ (arrowsOf T).ι)) ≫ evalAtVertex v C))).1 hcol
    (stdSimplex.obj₀Equiv.symm i)

set_option backward.isDefEq.respectTransparency false in
private theorem categoricalFibrations_arrowSubcategory_endpoint
    {C : SSet.{b}} [C.Quasicategory] {T : Set (Edge C)}
    (hreplete : ∀ {x y : (Arrows C).HomotopyCategory}, (x ≅ y) → arrowProperty T x → arrowProperty T y)
    (i : Fin 2) :
    categoricalFibrations ((arrowsOf T).ι ≫ arrowEndpoint C i) := by
  let : (Arrows C).Quasicategory := functorSimplicialSet_quasicategory _ _
  apply categoricalFibrations.comp_mem
  · exact HigherToposTheory.categoricalFibrations_fullSubcategory _ (fun e h ↦
      hreplete e h)
  · have h : arrowEndpoint C i =
        (MonoidalClosed.pre (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{b}) ⟶ Δ[1])).app C ≫
        pointCotensorNatIso.hom.app C := (endpoint_eq_pre_pointCotensor i).symm
    rw [h]
    apply categoricalFibrations.comp_mem
    · let f : (Δ[0] : SSet.{b}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
      let : Mono f := ⟨fun g g' _ ↦ stdSimplex.isTerminalObj₀.hom_ext g g'⟩
      exact categoricalFibrations_diagramRestriction (C := C) f
    · exact categoricalFibrations.of_isIso _

set_option backward.isDefEq.respectTransparency false in
private theorem comp_mem_of_compactLongArrowCone
    {C J : SSet.{b}} [C.Quasicategory] [FunctorToTypes.Small.{u} J] {κ : Cardinal.{u}}
    {S T : Set (Edge C)} (hS : SaturationAxioms.{b,u} S) (hTS : T ⊆ S)
    (hCompact : ∀ f ∈ S, compactEndpoints.{u,u,b} κ (arrowVertex f) → f ∈ T)
    (hT : ArrowColimitClosure.{b,u} T)
    (σ : (Δ[2] : SSet.{b}) ⟶ C)
    (c : simplicialRightCone J ⟶ (ihom (Δ[2] : SSet.{b})).obj C)
    (htip : simplicialRightConePoint.app J ≫ c = diagramPoint σ)
    (hcol : IsColimitDiagram (c ≫ twoSimplexRestriction 1))
    (hStages : ∀ x : J _⦋0⦌, ∀ i : Fin 2,
      ∃ f ∈ T, arrowAt (simplicialRightConeDiagram.app J ≫ c ≫
        twoSimplexRestriction (if i = 0 then 2 else 0)) x = f ∧
        compactEndpoints.{u,u,b} κ (arrowVertex f)) :
    stdSimplex.δ 1 ≫ σ ∈ T := by
  have h := hT ‹_› hcol (fun x ↦ by
    let d := simplicialRightConeDiagram.app J ≫ c
    obtain ⟨ρ, hρ⟩ := exists_diagramPoint_eq (SSet.const (d.app (op ⦋0⦌) x))
    have he : SSet.const x ≫ d = diagramPoint ρ := (SSet.const_comp x d).trans hρ.symm
    have hFace (i : Fin 3) :
        arrowAt (simplicialRightConeDiagram.app J ≫ c ≫ twoSimplexRestriction i) x = stdSimplex.δ i ≫ ρ := by
      rw [← Category.assoc]
      exact arrowAt_face_of_point_eq d x he i
    obtain ⟨l, hl, hlEq, hlK⟩ := hStages x 0
    obtain ⟨r, hr, hrEq, hrK⟩ := hStages x 1
    have hL : stdSimplex.δ 2 ≫ ρ = l := (hFace 2).symm.trans hlEq
    have hR : stdSimplex.δ 0 ≫ ρ = r := (hFace 0).symm.trans hrEq
    rw [hFace 1]
    refine hCompact _ (hS.comp ρ (hL.symm ▸ hTS hl) (hR.symm ▸ hTS hr)) (fun i ↦ ?_)
    fin_cases i
    · have hh := @hlK 0
      rw [← hL, arrow_endpoint_eq] at hh
      rw [arrow_endpoint_eq]
      exact @hh
    · have hh := @hrK 1
      rw [← hR, arrow_endpoint_eq] at hh
      rw [arrow_endpoint_eq]
      exact @hh)
  have hTipEq : SSet.const (simplicialRightConeVertex J) ≫ c = diagramPoint σ := by
    rw [← SSet.yonedaEquiv_symm_zero]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (simplicialRightConePoint.app J)) ≫ c = _
    rwa [Equiv.symm_apply_apply]
  rw [arrowAt_face_of_point_eq c _ hTipEq 1] at h
  exact h

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem comp_mem_of_compactArrowSubcategory
    {C : SSet.{max (u+1) w}} [C.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hUncountable : Cardinal.aleph0 < κ)
    (hC : PresheafAmbient.AdmitsSmallColimits.{u} C)
    (hCκ : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} C κ)
    {S T : Set (Edge C)} (hS : SaturationAxioms.{max (u+1) w,u} S) (hTS : T ⊆ S)
    (hCompact : ∀ f ∈ S, compactEndpoints.{u,u,max (u+1) w} κ (arrowVertex f) → f ∈ T)
    (hT : ArrowColimitClosure.{max (u+1) w,u} T)
    (hEq : ∀ {x y : (Arrows C).HomotopyCategory}, (x ≅ y) → arrowProperty T x → arrowProperty T y)
    (hTκ : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} (arrowsOf T : SSet.{max (u+1) w}) κ)
    (hEndpoint : ∀ i : Fin 2, compactMapCondition ((arrowsOf T).ι ≫ arrowEndpoint C i) κ)
    (σ : (Δ[2] : SSet.{max (u+1) w}) ⟶ C)
    (hl : stdSimplex.δ 2 ≫ σ ∈ T) (hr : stdSimplex.δ 0 ≫ σ ∈ T) :
    stdSimplex.δ 1 ≫ σ ∈ T := by
  let E := arrowsOf T
  let : (Arrows C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (E : SSet.{max (u+1) w}).Quasicategory := fullSubcategory_quasicategory _
  let p := E.ι ≫ arrowEndpoint C 1
  let q := E.ι ≫ arrowEndpoint C 0
  let P := pullback p q
  let a : P ⟶ (E : SSet.{max (u+1) w}) := pullback.fst _ _
  let b : P ⟶ (E : SSet.{max (u+1) w}) := pullback.snd _ _
  have hpF : categoricalFibrations p := categoricalFibrations_arrowSubcategory_endpoint hEq 1
  have hSq : IsPullback a b p q := IsPullback.of_hasPullback p q
  let : P.Quasicategory := (quasicategory_and_isofibration_of_isPullback hSq
    ((categoricalFibrations_iff_quasicategoryIsofibrations p).1 hpF)).1
  have sq : IsJoyalHomotopyCartesian a b p q := .of_isPullback hSq hpF
  have pCol : PresheafAmbient.PreservesSmallColimits.{u} p :=
    preservesSmallColimits_arrowSubcategory_endpoint hC hT 1
  have qCol : PresheafAmbient.PreservesSmallColimits.{u} q :=
    preservesSmallColimits_arrowSubcategory_endpoint hC hT 0
  have ECol : PresheafAmbient.AdmitsSmallColimits.{u} (E : SSet.{max (u+1) w}) :=
    admitsSmallColimits_arrowsOf hC hT
  let left : (Δ[0] : SSet.{max (u+1) w}) ⟶ (E : SSet.{max (u+1) w}) :=
    SSet.const ⟨arrowVertex (stdSimplex.δ 2 ≫ σ), (mem_fullSubcategory_obj_zero (arrowProperty T) _).2
      (by change edgeOfArrowVertex (arrowVertex (stdSimplex.δ 2 ≫ σ)) ∈ T; simpa using hl)⟩
  let right : (Δ[0] : SSet.{max (u+1) w}) ⟶ (E : SSet.{max (u+1) w}) :=
    SSet.const ⟨arrowVertex (stdSimplex.δ 0 ≫ σ), (mem_fullSubcategory_obj_zero (arrowProperty T) _).2
      (by change edgeOfArrowVertex (arrowVertex (stdSimplex.δ 0 ≫ σ)) ∈ T; simpa using hr)⟩
  have hLeft : left ≫ E.ι = diagramPoint (stdSimplex.δ 2 ≫ σ) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  have hRight : right ≫ E.ι = diagramPoint (stdSimplex.δ 0 ≫ σ) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  have hmatch : left ≫ p = right ≫ q := by
    change left ≫ E.ι ≫ arrowEndpoint C 1 = right ≫ E.ι ≫ arrowEndpoint C 0
    rw [← Category.assoc, ← Category.assoc, hLeft, hRight, diagramPoint_arrowEndpoint_vertex,
      diagramPoint_arrowEndpoint_vertex, ← stdSimplex.δ_zero_eq_const, ← stdSimplex.δ_one_eq_const,
      ← Category.assoc, ← Category.assoc]
    have hv : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by decide
    have hw := congrArg (stdSimplex.{max (u+1) w}).map hv
    simp only [Functor.map_comp] at hw
    exact congrArg (· ≫ σ) hw
  let z := pullback.lift left right hmatch
  let x := SSet.yonedaEquiv z
  have hx : SSet.const x = z :=
    (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
  obtain ⟨J, hJ, c, hJκ, hc, hTip, hStages⟩ :=
    exists_jointCompactCone_at_common_rank sq Cardinal.isRegular_aleph0 hκ hUncountable hTκ hTκ hCκ
      (fun {_} [_] _ r hr ↦ pCol r hr) (fun {_} [_] _ r hr ↦ qCol r hr)
      (fun {_} [_] _ d ↦ ECol d) (fun {_} [_] _ d ↦ ECol d) (fun {_} [_] _ d ↦ hC d)
      (hEndpoint 1) (hEndpoint 0) x
  let : FunctorToTypes.Small.{u} J := hJ
  obtain ⟨_, ha, hb⟩ := smallColimitsAndProjectionPreservation sq
    (fun {_} [_] _ d ↦ ECol d) (fun {_} [_] _ d ↦ ECol d)
    (fun {_} [_] _ r hr ↦ pCol r hr) (fun {_} [_] _ r hr ↦ qCol r hr)
  let L := (c ≫ a) ≫ E.ι
  let R := (c ≫ b) ≫ E.ι
  have hL := isColimitDiagram_comp_arrowsOf_ι hC hT _ (ha hJκ c hc)
  have hR := isColimitDiagram_comp_arrowsOf_ι hC hT _ (hb hJκ c hc)
  have hm : L ≫ arrowEndpoint C 1 = R ≫ arrowEndpoint C 0 := by
    simp only [L, R, Category.assoc]
    change c ≫ a ≫ p = c ≫ b ≫ q
    rw [sq.w]
  have hlt : simplicialRightConePoint.app J ≫ L = diagramPoint (stdSimplex.δ 2 ≫ σ) := by
    change _ ≫ (c ≫ a) ≫ E.ι = _
    rw [← Category.assoc, ← Category.assoc, hTip, hx, pullback.lift_fst, hLeft]
  have hrt : simplicialRightConePoint.app J ≫ R = diagramPoint (stdSimplex.δ 0 ≫ σ) := by
    change _ ≫ (c ≫ b) ≫ E.ι = _
    rw [← Category.assoc, ← Category.assoc, hTip, hx, pullback.lift_snd, hRight]
  obtain ⟨d, hdL, hdR, hdt, hd⟩ := exists_compactLongArrowCone_of_matching hC σ L R hL hR hm hlt hrt
  apply comp_mem_of_compactLongArrowCone hS hTS hCompact hT σ d hdt hd
  intro i j
  have endpts (v : (E : SSet.{max (u+1) w}) _⦋0⦌)
      (h : IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const v) κ) :
      compactEndpoints.{u,u,max (u+1) w} κ (arrowVertex (edgeOfArrowVertex v.val)) := by
    rw [arrowVertex_edgeOfArrowVertex]
    intro k
    have hh : IsSmallKappaCompact.{max (u+1) w,u,u}
        (SSet.const v ≫ (E.ι ≫ arrowEndpoint C k)) κ := fun {_} [_] ↦ hEndpoint k (SSet.const v) h
    rw [SSet.const_comp] at hh
    exact @hh
  fin_cases j
  · change ∃ f ∈ T, arrowAt (simplicialRightConeDiagram.app J ≫ d ≫ twoSimplexRestriction 2) i = f ∧ _
    rw [hdL]
    let v := (simplicialRightConeDiagram.app J ≫ c ≫ a).app (op ⦋0⦌) i
    exact ⟨edgeOfArrowVertex v.val, edgeOfArrowVertex_in_arrowsOf v, rfl, endpts v (hStages i).1⟩
  · change ∃ f ∈ T, arrowAt (simplicialRightConeDiagram.app J ≫ d ≫ twoSimplexRestriction 0) i = f ∧ _
    rw [hdR]
    let v := (simplicialRightConeDiagram.app J ≫ c ≫ b).app (op ⦋0⦌) i
    exact ⟨edgeOfArrowVertex v.val, edgeOfArrowVertex_in_arrowsOf v, rfl, endpts v (hStages i).2⟩

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original full subcategory of a small-generated saturated class is
presented by the literal Ind extension from the compact S-arrows. Record
the rank, original generator endpoints, and strict restriction equation. -/
private theorem exists_literalIndEquivalence_of_smallGeneration
    {C : SSet.{max (u+1) w}} [C.Quasicategory] (hC : IsIndPresentableQuasicategory.{u,w} C)
    {S : Set (Edge C)} (hS : SaturationAxioms.{max (u+1) w,u} S)
    {I : Type u} (generators : I → Edge C) (hGen : ∀ i, generators i ∈ S)
    (hLeast : ∀ T : Set (Edge C), SaturationAxioms.{max (u+1) w,u} T →
      (∀ i, generators i ∈ T) → S ⊆ T) :
    ∃ (κ : Cardinal.{u}) (hκ : κ.IsRegular) (A : SSet.{u}) (hA : A.Quasicategory)
      (g : ambientSource.{u,w} A ⟶ (compactArrows.{u,u,max (u+1) w} S κ : SSet.{max (u+1) w}))
      (F : ambientInd.{u,u,w} A κ ⟶ (arrowsOf S : SSet.{max (u+1) w})),
      Cardinal.aleph0 < κ ∧ IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} C κ ∧
        (∀ i, compactEndpoints.{u,u,max (u+1) w} κ (arrowVertex (generators i))) ∧
        categoricalEquivalences g ∧
        (letI := hA; ambientYoneda hκ ≫ F = g ≫ compactArrowInclusion.{u,u,max (u+1) w} S κ) ∧
        PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} F κ ∧
        SimplicialMap.IsFullyFaithful F ∧ categoricalEquivalences F ∧
        (∀ x : (arrowsOf S : SSet.{max (u+1) w}) _⦋0⦌,
          IsKappaCompactVertex.{u,u,max (u+1) w} κ x ↔
            compactEndpoints.{u,u,max (u+1) w} κ x.val) := by
  obtain ⟨κ₀, h₀, hC₀⟩ := hC.1
  obtain ⟨κ, hUncountable, hκ, _, hCκ, hEndpoints⟩ :=
    exists_uniform_compactEndpoint_rank h₀ hC₀ generators
  obtain ⟨_, _, hSmallCore, _⟩ := ((isKappaAccessibleQuasicategory_tfae_in_ambient.{u,u,w} C hκ).out 1 2).1 hCκ
  have hSmall := essentiallySmall_compactArrows hS κ hSmallCore
  obtain ⟨A, hA, g, F, hg, hF, hCont, hFF⟩ := exists_compactArrow_indExtension hκ hC.2 hS hSmall
  let : A.Quasicategory := hA
  let : (ambientInd.{u,u,w} A κ).Quasicategory := ambientInd_quasicategory
  let : (Arrows C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (arrowsOf S : SSet.{max (u+1) w}).Quasicategory := fullSubcategory_quasicategory _
  let F' := F ≫ (arrowsOf S).ι
  let T := arrowEssentialImage F'
  let E := arrowsOf T
  let : (E : SSet.{max (u+1) w}).Quasicategory := fullSubcategory_quasicategory _
  have hFF' : SimplicialMap.IsFullyFaithful F' :=
    isFullyFaithful_comp_maps F (arrowsOf S).ι hFF (isFullyFaithful_fullSubcategory_ι _)
  have hAClosed : IsKappaClosed A κ := isKappaClosed_of_ambientSourceEquivalence
    (isKappaClosed_compactArrows hκ hC.2 hS) hg
  obtain ⟨hBCol, hFCol⟩ := ambientInd_preservesSmallColimits_of_compactArrowRestriction
    hAClosed hC.2 hS g hg F hF hCont
  have hTCol : ArrowColimitClosure.{max (u+1) w,u} T := arrowEssentialImage_colimitClosure F' hFF' hBCol hFCol
  have hTCpt (f : Edge C) (hf : f ∈ S) (hCpt : compactEndpoints.{u,u,max (u+1) w} κ (arrowVertex f)) :
      f ∈ T := mem_arrowEssentialImage_of_compactEndpoints hκ g hg F hF hf hCpt
  have hTEquiv {f : Edge C} (hf : IsEquivalenceEdge f) : f ∈ T := by
    apply equivalences_mem_of_filteredArrowClosure hκ hCκ hS hTCpt ?_
      (fun ⟨iso⟩ hx ↦ mem_arrowEssentialImage_of_iso F' iso hx) hf
    intro K hSmall _ c hc hd
    exact hTCol hSmall hc hd
  have hTReplete {x y : (Arrows C).HomotopyCategory} (e : x ≅ y) (hx : arrowProperty T x) :
      arrowProperty T y := by
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    change edgeOfArrowVertex x ∈ T at hx
    change edgeOfArrowVertex y ∈ T
    have he : HomotopyCategory.mk (arrowVertex (edgeOfArrowVertex x)) ≅
        HomotopyCategory.mk (arrowVertex (edgeOfArrowVertex y)) := by
      rw [arrowVertex_edgeOfArrowVertex, arrowVertex_edgeOfArrowVertex]
      exact e
    exact mem_arrowEssentialImage_of_iso F' he hx
  have hRange : Subcomplex.range F' ≤ E := by
    apply range_le_fullSubcategory_of_vertices (arrowProperty T)
    intro b
    change edgeOfArrowVertex (F'.app (op ⦋0⦌) b) ∈ T
    change (mapHomotopyCategory F').essImage
      (HomotopyCategory.mk (arrowVertex (edgeOfArrowVertex (F'.app (op ⦋0⦌) b))))
    rw [arrowVertex_edgeOfArrowVertex]
    exact ⟨HomotopyCategory.mk b, ⟨Iso.refl _⟩⟩
  let e := Subcomplex.lift F' hRange
  have he : e ≫ E.ι = F' := Subcomplex.lift_ι _ _
  have heFF : SimplicialMap.IsFullyFaithful e := by
    apply isFullyFaithful_of_comp e E.ι (isFullyFaithful_fullSubcategory_ι _)
    rwa [he]
  have heEquiv : categoricalEquivalences e := categoricalEquivalence_of_arrowEssentialImage e heFF (he.symm ▸ Set.Subset.rfl)
  have hTκ : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} (E : SSet.{max (u+1) w}) κ :=
    ⟨A, hA, e, heEquiv⟩
  have hTMap (i : Fin 2) : compactMapCondition (E.ι ≫ arrowEndpoint C i) κ := by
    apply compactMapCondition_of_sameRank_Yoneda hκ e heEquiv
    intro a
    let z := g.app (op ⦋0⦌) a
    have hz := (mem_fullSubcategory_obj_zero (compactArrowProperty.{u,u,max (u+1) w} S κ) _).1 z.property
    let j := ambientYoneda.{u,u,w} (A := A) hκ
    let D := arrowsOf S
    let U := compactArrows.{u,u,max (u+1) w} S κ
    let k := compactArrowInclusion.{u,u,max (u+1) w} S κ
    have hRes : j ≫ F' = g ≫ U.ι := calc
      j ≫ F' = (j ≫ F) ≫ D.ι := (Category.assoc ..).symm
      _ = (g ≫ k) ≫ D.ι := congrArg (· ≫ D.ι) hF
      _ = g ≫ U.ι := (Category.assoc ..).trans (congrArg (g ≫ ·) (compactArrowInclusion_ι S κ))
    have hEq : j ≫ e ≫ E.ι ≫ arrowEndpoint C i =
        g ≫ U.ι ≫ arrowEndpoint C i := by
      rw [← Category.assoc e, he, ← Category.assoc j, hRes, Category.assoc]
    change IsSmallKappaCompact.{max (u+1) w,u,u}
      (SSet.const ((j ≫ e ≫ E.ι ≫ arrowEndpoint C i).app (op ⦋0⦌) a)) κ
    rw [hEq]
    change IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const (endpoint i z.val)) κ
    intro K hK hk c hc
    exact hz.2 i (K := K) hk c hc
  have hTS : T ⊆ S := arrowEssentialImage_subset hS F
  have hSat : SaturationAxioms.{max (u+1) w,u} T :=
    ⟨hTCol, hTEquiv,
      comp_mem_of_compactArrowSubcategory hκ hUncountable hC.2 hCκ hS hTS hTCpt hTCol hTReplete hTκ hTMap,
      fun hs hf ↦ pushouts_mem_of_arrowColimitClosure hTCol hTEquiv _ hs hf⟩
  have hST : S ⊆ T := hLeast T hSat (fun i ↦ hTCpt _ (hGen i) (hEndpoints i))
  have hEq : T = S := Set.Subset.antisymm hTS hST
  have hSMap : ∀ i : Fin 2, compactMapCondition ((arrowsOf S).ι ≫ arrowEndpoint C i) κ := by
    let P (U : Set (Edge C)) : Prop := ∀ i : Fin 2,
      compactMapCondition ((arrowsOf U).ι ≫ arrowEndpoint C i) κ
    exact (congrArg P hEq).mp hTMap
  refine ⟨κ, hκ, A, hA, g, F, hUncountable, hCκ, hEndpoints, hg, hF, hCont, hFF,
    categoricalEquivalence_of_arrowEssentialImage F hFF hST, fun x ↦
      ⟨fun h i ↦ ?_, isKappaCompactVertex_compactArrow hκ hC.2 hS.colimit x⟩⟩
  have h' : IsSmallKappaCompact.{max (u+1) w,u,u}
      (SSet.const x ≫ (arrowsOf S).ι ≫ arrowEndpoint C i) κ := fun {_} [_] ↦
    hSMap i (SSet.const x) ((isSmallKappaCompact_const_iff_isKappaCompactVertex x κ).2 h)
  rw [SSet.const_comp] at h'
  exact @h'

set_option backward.isDefEq.respectTransparency false in
/-- HTT Lemma 5.5.5.9, for the original quasicategory of arrows. -/
private theorem smallGeneration_iff_presentable_arrowSubcategory
    {C : SSet.{max (u+1) w}} [C.Quasicategory] (hC : IsIndPresentableQuasicategory.{u,w} C)
    {S : Set (Edge C)} (hS : SaturationAxioms.{max (u+1) w,u} S) :
    SmallGeneration.{max (u+1) w,u} S ↔
      IsIndPresentableQuasicategory.{u,w} (arrowsOf S : SSet.{max (u+1) w}) := by
  constructor
  · rintro ⟨I, f, hf, hLeast⟩
    obtain ⟨κ, hκ, A, hA, _, F, _, _, _, _, _, _, _, hF, _⟩ :=
      exists_literalIndEquivalence_of_smallGeneration hC hS f hf hLeast
    exact ⟨⟨κ, hκ, A, hA, F, hF⟩, admitsSmallColimits_arrowsOf hC.2 hS.colimit⟩
  · exact smallGeneration_of_presentable_arrowSubcategory hC.2 hS

public section

namespace LocalEquivalences

/-- **HTT Lemma 5.5.5.9.** For a saturated class of edges in a presentable
quasicategory, generation by a small family is equivalent to presentability
of the full subcategory of the original arrow quasicategory on those edges. -/
theorem smallGeneration_iff_isPresentable_saturatedArrows
    {C : SSet.{max (u+1) w}} [C.Quasicategory] (hC : IsIndPresentableQuasicategory.{u,w} C)
    {S : Set ((Δ[1] : SSet.{max (u+1) w}) ⟶ C)}
    (hS : IsSaturated.{max (u+1) w,u} S) :
    (∃ (I : Type u) (f : I → ((Δ[1] : SSet.{max (u+1) w}) ⟶ C)), (∀ i, f i ∈ S) ∧
      ∀ T : Set ((Δ[1] : SSet.{max (u+1) w}) ⟶ C),
        IsSaturated.{max (u+1) w,u} T → (∀ i, f i ∈ T) → S ⊆ T) ↔
    IsIndPresentableQuasicategory.{u,w}
      (fullSubcategory ((ihom (Δ[1] : SSet.{max (u+1) w})).obj C)
        (fun x ↦ edgeOfArrowVertex (HomotopyCategory.objEquiv x) ∈ S) :
          SSet.{max (u+1) w}) :=
  smallGeneration_iff_presentable_arrowSubcategory hC hS

/-- Generation by a small family is small generation in the sense of
`IsSmallGeneratedSaturated` (HTT Remark 5.5.5.2), for a saturated class. -/
theorem isSmallGeneratedSaturated_iff_exists_family {C : SSet.{max (u+1) w}}
    {S : Set ((Δ[1] : SSet.{max (u+1) w}) ⟶ C)} (hS : IsSaturated.{max (u+1) w,u} S) :
    IsSmallGeneratedSaturated.{max (u+1) w,u} S ↔
      ∃ (I : Type u) (f : I → ((Δ[1] : SSet.{max (u+1) w}) ⟶ C)), (∀ i, f i ∈ S) ∧
        ∀ T : Set ((Δ[1] : SSet.{max (u+1) w}) ⟶ C),
          IsSaturated.{max (u+1) w,u} T → (∀ i, f i ∈ T) → S ⊆ T := by
  constructor
  · rintro ⟨T, hT, hTS, rfl⟩
    refine ⟨Shrink.{u} T, fun i ↦ ((equivShrink T).symm i).1,
      fun i ↦ subset_saturatedClosure T ((equivShrink T).symm i).2, fun T' hT' h ↦ ?_⟩
    refine (saturatedClosure_subset_iff hT').2 fun x hx ↦ ?_
    simpa only [Equiv.symm_apply_apply] using h (equivShrink T ⟨x, hx⟩)
  · rintro ⟨I, f, hf, hLeast⟩
    refine ⟨Set.range f, inferInstance, Set.range_subset_iff.2 hf,
      Set.Subset.antisymm ((saturatedClosure_subset_iff hS).2 (Set.range_subset_iff.2 hf)) ?_⟩
    exact hLeast _ (isSaturated_saturatedClosure _)
      fun i ↦ subset_saturatedClosure (Set.range f) ⟨i, rfl⟩

/-- **HTT Lemma 5.5.5.9** for the Book's presentability predicate
`IsPresentableQuasicategory`: a saturated class `S` of arrows of a presentable
quasicategory `C` is of small generation exactly when the full subcategory of
`Fun(Δ¹, C)` spanned by the arrows in `S` is presentable. -/
theorem isSmallGeneratedSaturated_iff_isPresentableQuasicategory_saturatedArrows
    {C : SSet.{max (u+1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u+1) w} C)
    {S : Set ((Δ[1] : SSet.{max (u+1) w}) ⟶ C)} (hS : IsSaturated.{max (u+1) w,u} S) :
    IsSmallGeneratedSaturated.{max (u+1) w,u} S ↔
      IsPresentableQuasicategory.{u, max (u+1) w}
        (fullSubcategory ((ihom (Δ[1] : SSet.{max (u+1) w})).obj C)
          (fun x ↦ edgeOfArrowVertex (HomotopyCategory.objEquiv x) ∈ S) : SSet.{max (u+1) w}) := by
  let : ((ihom (Δ[1] : SSet.{max (u+1) w})).obj C).Quasicategory := quasicategory_ihom _ _
  let : (fullSubcategory ((ihom (Δ[1] : SSet.{max (u+1) w})).obj C)
      (fun x ↦ edgeOfArrowVertex (HomotopyCategory.objEquiv x) ∈ S) : SSet.{max (u+1) w}).Quasicategory :=
    fullSubcategory_quasicategory _
  rw [isSmallGeneratedSaturated_iff_exists_family hS, isPresentableQuasicategory_iff_isIndPresentableQuasicategory]
  exact smallGeneration_iff_isPresentable_saturatedArrows
    ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).1 hC) hS

end LocalEquivalences

end

end

end HigherToposTheory
