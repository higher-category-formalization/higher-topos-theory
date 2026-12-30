module

public import HigherToposTheory.Chapter5.KappaCofinalUndercategories
public import HigherToposTheory.Chapter5.KappaContinuity
import all HigherToposTheory.Chapter5.CofinalLinearOrderGluing
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.SmallPosetNerve
import HigherToposTheory.Chapter4.DiagramDecompositionExtension
import HigherToposTheory.Chapter4.FilteredDiagramSimplices
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.KappaSmallColimitPreservation
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.NecklaceCubes
import HigherToposTheory.Chapter2.NCategories
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import all LeanFormalizations.Quasicategories.SubdivisionRightCone
import Mathlib.AlgebraicTopology.Quasicategory.CompStruct
import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Common images of κ-cofinal functors

This proves [HTT Lemma 5.4.6.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=462)
(April 9, 2017, printed pp. 444–446). The lexicographic order on pairs
`(i, b)` with `i < κ.ord` and `b : Fin 2` has order type `κ.ord`. Its
two columns give the two cofinal suborders. At a limit cut the active
column is cofinal in the preceding segment. At a successor cut an edge in
the original undercategory joins the preceding opposite-column vertex to
the newly chosen object. The first successor is treated using the
point-shaped κ-cofinality test because its preceding column is empty.

Lemma 5.4.6.2 fills the two gluing inclusions. Compatible maps on the
original lower segments glue on their union, and the least missing index
of a maximal partial diagram would admit one more extension. The two
preserved colimit cones are then compared with the literal restrictions
of the original ambient colimit cone. Projecting from the undercategories
compares the actual image vertices in the homotopy category of `Y`.

The ordinal of `κ` and the original simplicial sets share a universe.
The cardinal `τ` may be in an independent universe. The assumptions on
colimits use the bound on nondegenerate simplices, including finite
diagrams when the relevant bound is `ℵ₀`.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (simplicialJoinStdIso_zero_zero_inl
  simplicialJoinStdIso_zero_zero_inr nerveSubsetInclusion nerveSubsetInclusion_app_obj)
open scoped CategoryTheory.Prod Ordinal Prod.Lex
open scoped Simplicial

universe u v w

namespace HigherToposTheory

/-- Existence of the original κ-filtered colimits on diagrams with fewer
than `τ` nondegenerate simplices. -/
def HasKappaFilteredColimitsBelow (C : SSet.{u}) (κ : Cardinal.{v}) (τ : Cardinal.{w}) : Prop :=
  ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N τ → IsKappaFiltered K κ → ∀ q : K ⟶ C,
    ∃ c : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = q ∧ IsColimitDiagram c

/-- Preservation of the original κ-filtered colimits with the bound `τ`. -/
def PreservesKappaFilteredColimitsBelow {X Y : SSet.{u}} (p : X ⟶ Y)
    (κ : Cardinal.{v}) (τ : Cardinal.{w}) : Prop :=
  ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N τ → IsKappaFiltered K κ →
    ∀ c : simplicialRightCone K ⟶ X, IsColimitDiagram c → IsColimitDiagram (c ≫ p)

namespace KappaCofinalCommonImage

noncomputable section

private abbrev coneVertex {K C : SSet.{u}} (c : simplicialRightCone K ⟶ C) : C _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)

private theorem coneVertex_comp {K C D : SSet.{u}}
    (c : simplicialRightCone K ⟶ C) (f : C ⟶ D) :
    coneVertex (c ≫ f) = f.app (op ⦋0⦌) (coneVertex c) := by
  change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c ≫ f) = _
  rw [← Category.assoc, SSet.yonedaEquiv_comp]

private theorem coneVertex_restrict {J K C : SSet.{u}}
    (i : J ⟶ K) (c : simplicialRightCone K ⟶ C) :
    coneVertex (simplicialRightConeFunctor.map i ≫ c) = coneVertex c := by
  change SSet.yonedaEquiv ((simplicialRightConePoint.app J ≫ simplicialRightConeFunctor.map i) ≫ c) = _
  rw [← simplicialRightConePoint.naturality i]
  change SSet.yonedaEquiv ((𝟙 _ ≫ simplicialRightConePoint.app K) ≫ c) = _
  rw [Category.id_comp]

private theorem projection_colimitVertex {K C : SSet.{u}} {p : K ⟶ C}
    (c : simplicialRightCone K ⟶ C) (hc : simplicialRightConeDiagram.app K ≫ c = p) :
    (simplicialUndercategoryProjection p).app (op ⦋0⦌)
      ((simplicialUndercategoryVertexEquiv p).symm ⟨c, hc⟩) = coneVertex c := by
  rw [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
    simplicialUndercategoryProjection_homEquiv]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- Colimit cones on the same diagram give isomorphic original vertices in
its ambient homotopy category, through the actual undercategory projection. -/
private theorem coneVerticesIso {K C : SSet.{u}} {p : K ⟶ C}
    (c d : simplicialRightCone K ⟶ C)
    (hc : simplicialRightConeDiagram.app K ≫ c = p)
    (hd : simplicialRightConeDiagram.app K ≫ d = p)
    (hcolim : IsColimitDiagram c) (hcolim' : IsColimitDiagram d) :
    Nonempty (HomotopyCategory.mk (coneVertex c) ≅ HomotopyCategory.mk (coneVertex d)) := by
  let x := (simplicialUndercategoryVertexEquiv p).symm ⟨c, hc⟩
  let y := (simplicialUndercategoryVertexEquiv p).symm ⟨d, hd⟩
  have hx : IsInfinityColimit p x := by
    apply (isInfinityColimit_iff_isColimitDiagram p x).2
    simpa only [x, Equiv.apply_symm_apply] using hcolim
  have hy : IsInfinityColimit p y := by
    apply (isInfinityColimit_iff_isColimitDiagram p y).2
    simpa only [y, Equiv.apply_symm_apply] using hcolim'
  obtain ⟨hx'⟩ := hx.isHInitial.isInitial_homotopyCategory
  obtain ⟨hy'⟩ := hy.isHInitial.isInitial_homotopyCategory
  have he := (SSet.mapHomotopyCategory (simplicialUndercategoryProjection p)).mapIso
    (hx'.uniqueUpToIso hy')
  refine ⟨?_⟩
  simpa only [SSet.mapHomotopyCategory_obj_mk, x, y, projection_colimitVertex] using he

/-- The comparison for one original side of the alternating diagram uses
its actual mapped cone and the restriction of the single ambient cone. -/
private theorem compareColimit {J K X Y : SSet.{u}} [Y.Quasicategory]
    {κ : Cardinal.{v}} {τ : Cardinal.{w}} {p : X ⟶ Y} {i : J ⟶ K}
    (hp : PreservesKappaFilteredColimitsBelow p κ τ)
    (hi : IsCofinal i) (hJ : IsKappaFiltered J κ) (hτ : HasCardinalLT J.N τ)
    (c : simplicialRightCone J ⟶ X) (d : simplicialRightCone K ⟶ Y)
    (hc : IsColimitDiagram c) (hd : IsColimitDiagram d)
    (h : (simplicialRightConeDiagram.app J ≫ c) ≫ p =
      i ≫ simplicialRightConeDiagram.app K ≫ d) :
    Nonempty (HomotopyCategory.mk (p.app (op ⦋0⦌) (coneVertex c)) ≅
      HomotopyCategory.mk (coneVertex d)) := by
  have hc' := hp hτ hJ c hc
  have hd' := (hi.isColimitDiagram_reindex_iff d).2 hd
  have h₁ : simplicialRightConeDiagram.app J ≫ c ≫ p =
      i ≫ simplicialRightConeDiagram.app K ≫ d := by
    rwa [← Category.assoc]
  have h₂ : simplicialRightConeDiagram.app J ≫ simplicialRightConeFunctor.map i ≫ d =
      i ≫ simplicialRightConeDiagram.app K ≫ d := by
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality i, Category.assoc]
    rfl
  have e := coneVerticesIso (c ≫ p) (simplicialRightConeFunctor.map i ≫ d) h₁ h₂ hc' hd'
  rwa [coneVertex_restrict, coneVertex_comp] at e

private theorem exists_extension_of_innerAnodyne {A B Y : SSet.{u}} [Y.Quasicategory]
    {i : A ⟶ B} (hi : SSet.innerAnodyneExtensions i) (q : A ⟶ Y) :
    ∃ r : B ⟶ Y, i ≫ r = q := by
  have hrlp : SSet.innerAnodyneExtensions.rlp (terminal.from Y) := by
    rw [SSet.innerAnodyneExtensions_eq_llp_rlp, MorphismProperty.rlp_llp_rlp]
    exact SSet.mem_innerFibrations (terminal.from Y)
  let : HasLiftingProperty i (terminal.from Y) := hrlp i hi
  have hsq : CommSq q i (terminal.from Y) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  exact ⟨hsq.lift, hsq.fac_left⟩

/-- Extend the original prefix and the prescribed terminal suborder by the
reviewed linear-order gluing inclusion. Both legs of its pushout are fixed. -/
private theorem extend_glued {A : Type u} [LinearOrder A] [OrderTop A]
    {B : Set A} (hB : B ⊆ CofinalLinearOrderGluing.belowTop A)
    (hcof : ∀ a : CofinalLinearOrderGluing.belowTop A, ∃ b : B, a.val ≤ b.val)
    {Y : SSet.{u}} [Y.Quasicategory]
    (q : nerve (CofinalLinearOrderGluing.belowTop A) ⟶ Y)
    (r : nerve (CofinalLinearOrderGluing.withTopVertices B) ⟶ Y)
    (h : CofinalLinearOrderGluing.intoBase hB ≫ q = CofinalLinearOrderGluing.intoTop ≫ r) :
    ∃ k : nerve A ⟶ Y,
      CofinalLinearOrderGluing.baseInclusion ≫ k = q ∧
      CofinalLinearOrderGluing.topInclusion ≫ k = r := by
  open CofinalLinearOrderGluing in
  obtain ⟨k, hk⟩ := exists_extension_of_innerAnodyne (innerAnodyne_comparison hB hcof)
    (pushout.desc q r h)
  refine ⟨k, ?_, ?_⟩
  · rw [← inl_comparison hB, Category.assoc, hk, pushout.inl_desc]
  · rw [← inr_comparison hB, Category.assoc, hk, pushout.inr_desc]

private abbrev coneEndpoint (K : SSet.{u}) (j : Fin 2) :
    simplicialRightCone K ⟶ simplicialJoin K (Δ[1] : SSet.{u}) :=
  simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.δ j)

/-- The outgoing edge in the original undercategory produces the two
specified cone restrictions of an extension over the join with the edge. -/
private theorem extend_along_cofinal_edge {K X Y : SSet.{u}} {κ : Cardinal.{v}}
    {p : X ⟶ Y} (hp : IsKappaCofinal p κ)
    (hK : HasCardinalLT K.N κ) (hK' : IsWeaklyContractible K)
    (q : K ⟶ X) (r : simplicialRightCone K ⟶ Y)
    (hr : simplicialRightConeDiagram.app K ≫ r = q ≫ p) :
    ∃ s : simplicialRightCone K ⟶ X, simplicialRightConeDiagram.app K ≫ s = q ∧
      ∃ t : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ Y,
        coneEndpoint K 1 ≫ t = r ∧ coneEndpoint K 0 ≫ t = s ≫ p := by
  let v := (simplicialUndercategoryVertexEquiv (q ≫ p)).symm ⟨r, hr⟩
  obtain ⟨w, ⟨e⟩⟩ := hp hK hK' q v
  let s := simplicialUndercategoryVertexEquiv q w
  let f : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (q ≫ p) := SSet.yonedaEquiv.symm e.edge
  let t := simplicialUndercategoryHomEquiv (q ≫ p) Δ[1] f
  have hsrc : SSet.stdSimplex.δ 1 ≫ f = SSet.yonedaEquiv.symm v := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
  have htgt : SSet.stdSimplex.δ 0 ≫ f = SSet.yonedaEquiv.symm
      ((simplicialUndercategoryPostcomp q p).app (op ⦋0⦌) w) := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
  refine ⟨s.val, s.property, t.val, ?_, ?_⟩
  · change simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.δ 1) ≫ _ = _
    rw [← simplicialUndercategoryHomEquiv_naturality, hsrc,
      ← simplicialUndercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
  · change simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.δ 0) ≫ _ = _
    rw [← simplicialUndercategoryHomEquiv_naturality, htgt,
      ← simplicialUndercategoryVertexEquiv_apply_val, simplicialUndercategoryVertexEquiv_postcomp]
    rfl

private theorem joinPoints_inl :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      SSet.stdSimplex.δ (1 : Fin 2) := by
  rw [simplicialJoinStdIso_inl, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  exact simplicialJoinStdIso_zero_zero_inl

private theorem joinPoints_inr :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      SSet.stdSimplex.δ (0 : Fin 2) := by
  rw [simplicialJoinStdIso_inr, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  exact simplicialJoinStdIso_zero_zero_inr

set_option backward.isDefEq.respectTransparency false in
private def edgeOfPointCone {C : SSet.{u}} (c : simplicialRightCone (Δ[0] : SSet.{u}) ⟶ C) :
    SSet.Edge (SSet.yonedaEquiv (simplicialRightConeDiagram.app Δ[0] ≫ c)) (coneVertex c) where
  edge := SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ c)
  src_eq := by
    change C.δ 1 (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ c)) = _
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    congr 2
    rw [Iso.comp_inv_eq]
    exact joinPoints_inl.symm
  tgt_eq := by
    change C.δ 0 (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ c)) = _
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    congr 2
    rw [Iso.comp_inv_eq]
    exact joinPoints_inr.symm

set_option backward.isDefEq.respectTransparency false in
/-- The first successor may have an empty previous column. Obtain the
required edge using the point-shaped κ-cofinality test and a two-vertex cone. -/
private theorem weaklyCofinal_of_kappaCofinal {X Y : SSet.{u}} {κ : Cardinal.{v}}
    {p : X ⟶ Y} (hp : IsKappaCofinal p κ) (hX : IsKappaFiltered X κ)
    (hY : IsKappaFiltered Y κ) : IsWeaklyCofinal p := by
  let : Y.Quasicategory := hY.1
  intro y
  obtain ⟨x⟩ := hX.isWeaklyContractible.nonempty
  let q : (Δ[0] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm x
  let A := ULift.{u} (Fin 2)
  let K := nerve (Discrete A)
  let vertices (a : A) := if a.down = 0 then y else p.app (op ⦋0⦌) x
  have hK : HasCardinalLT K.N κ := hasCardinalLT_discreteNerve_nonDegenerate
    (hasCardinalLT_of_finite A κ hY.2.1.aleph0_le)
  obtain ⟨c, hc⟩ := hY.2.2 hK (discreteDiagram vertices)
  let cone (a : A) := simplicialRightConeFunctor.map (discreteNerveVertex A a) ≫ c
  have hcone (a : A) : simplicialRightConeDiagram.app Δ[0] ≫ cone a =
      SSet.yonedaEquiv.symm (vertices a) := by
    change simplicialRightConeDiagram.app Δ[0] ≫ simplicialRightConeFunctor.map _ ≫ c = _
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hc]
    exact discreteNerveVertex_comp_discreteDiagram vertices a
  have hq : simplicialRightConeDiagram.app Δ[0] ≫ cone ⟨1⟩ = q ≫ p := by
    rw [hcone]
    simp [vertices, q]
  let v := (simplicialUndercategoryVertexEquiv (q ≫ p)).symm ⟨cone ⟨1⟩, hq⟩
  obtain ⟨w, ⟨e⟩⟩ := hp
    (hasCardinalLT_of_finite (Δ[0] : SSet.{u}).N κ hY.2.1.aleph0_le)
    (isWeaklyContractible_stdSimplex ⦋0⦌) q v
  let cw := simplicialUndercategoryVertexEquiv q w
  have hw : (simplicialUndercategoryProjection (q ≫ p)).app (op ⦋0⦌)
      ((simplicialUndercategoryPostcomp q p).app (op ⦋0⦌) w) =
      p.app (op ⦋0⦌) (coneVertex cw.val) := by
    have hw' := simplicialUndercategoryVertexEquiv_postcomp q p w
    let z := (simplicialUndercategoryPostcomp q p).app (op ⦋0⦌) w
    have ht : (simplicialUndercategoryVertexEquiv (q ≫ p)).symm
        (simplicialUndercategoryVertexEquiv (q ≫ p) z) = z := Equiv.symm_apply_apply _ _
    change (simplicialUndercategoryProjection (q ≫ p)).app (op ⦋0⦌) z = _
    rw [← ht, projection_colimitVertex, hw', coneVertex_comp]
    rfl
  let e₁ := edgeOfPointCone (cone ⟨0⟩)
  have h₁ : SSet.yonedaEquiv (simplicialRightConeDiagram.app Δ[0] ≫ cone ⟨0⟩) = y := by
    rw [hcone, Equiv.apply_symm_apply]
    simp [vertices]
  let e₂ := e.map (simplicialUndercategoryProjection (q ≫ p))
  have h₂ : (simplicialUndercategoryProjection (q ≫ p)).app (op ⦋0⦌) v = coneVertex c :=
    (projection_colimitVertex (cone ⟨1⟩) hq).trans (coneVertex_restrict _ _)
  exact ⟨coneVertex cw.val, ⟨(e₁.ofEq h₁ (coneVertex_restrict _ _)).comp (e₂.ofEq h₂ hw)⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem extend_along_empty_edge {K X Y : SSet.{u}}
    {p : X ⟶ Y} (hp : IsWeaklyCofinal p) (hK : Limits.IsInitial K)
    (q : K ⟶ X) (r : simplicialRightCone K ⟶ Y) :
    ∃ s : simplicialRightCone K ⟶ X, simplicialRightConeDiagram.app K ≫ s = q ∧
      ∃ t : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ Y,
        coneEndpoint K 1 ≫ t = r ∧ coneEndpoint K 0 ≫ t = s ≫ p := by
  let c₀ := simplicialJoinLeftUnitIso hK (Δ[0] : SSet.{u})
  let c₁ := simplicialJoinLeftUnitIso hK (Δ[1] : SSet.{u})
  let y := SSet.yonedaEquiv (c₀.hom ≫ r)
  obtain ⟨x, ⟨e⟩⟩ := hp y
  let s := c₀.inv ≫ SSet.yonedaEquiv.symm x
  let t := c₁.inv ≫ SSet.yonedaEquiv.symm e.edge
  have hn (a : Fin 2) : c₀.hom ≫ coneEndpoint K a = SSet.stdSimplex.δ a ≫ c₁.hom := by
    change simplicialJoinInr K Δ[0] ≫ simplicialJoinBifunctor.map _ = _
    rw [simplicialJoinInr_naturality]
    rfl
  refine ⟨s, hK.hom_ext _ _, t, ?_, ?_⟩
  · apply (cancel_epi c₀.hom).1
    rw [← Category.assoc, hn, Category.assoc]
    change _ ≫ c₁.hom ≫ c₁.inv ≫ SSet.yonedaEquiv.symm e.edge = _
    rw [Iso.hom_inv_id_assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
    exact Equiv.symm_apply_apply _ _
  · apply (cancel_epi c₀.hom).1
    rw [← Category.assoc, hn, Category.assoc]
    change _ ≫ c₁.hom ≫ c₁.inv ≫ SSet.yonedaEquiv.symm e.edge =
      c₀.hom ≫ (c₀.inv ≫ SSet.yonedaEquiv.symm x) ≫ p
    rw [Iso.hom_inv_id_assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
      ← Category.assoc, Iso.hom_inv_id_assoc, ← SSet.yonedaEquiv_symm_comp]

private def subsetMap {A : Type u} [PartialOrder A] {S T : Set A} (h : S ⊆ T) :
    nerve S ⟶ nerve T :=
  nerveMap ((show Monotone (Set.inclusion h) from fun _ _ e ↦ e).functor)

@[reassoc] private theorem subsetMap_comp {A : Type u} [PartialOrder A] {S T U : Set A}
    (h : S ⊆ T) (k : T ⊆ U) : subsetMap h ≫ subsetMap k = subsetMap (h.trans k) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

@[reassoc] private theorem subsetMap_inclusion {A : Type u} [PartialOrder A] {S T : Set A}
    (h : S ⊆ T) : subsetMap h ≫ nerveSubsetInclusion T = nerveSubsetInclusion S := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  change ((nerveSubsetInclusion T).app d ((subsetMap h).app d x)).obj i = _
  simp only [nerveSubsetInclusion_app_obj]
  rfl

@[instance_reducible] private def insertTop {A : Type u} [PartialOrder A] (S : Set A) (a : A)
    (ha : ∀ s ∈ S, s < a) : OrderTop (insert a S : Set A) where
  top := ⟨a, Set.mem_insert _ _⟩
  le_top := fun x ↦ (Set.mem_insert_iff.mp x.property).elim (fun h ↦ h.le) (fun h ↦ (ha _ h).le)

private def insertTopBase {A : Type u} [PartialOrder A] (S : Set A) (a : A)
    (ha : ∀ s ∈ S, s < a) :
    S ≃o {b : (insert a S : Set A) // b ≠ (insertTop S a ha).top} where
  toFun x := ⟨⟨x.val, Set.mem_insert_of_mem _ x.property⟩,
    fun h ↦ (ha x.val x.property).ne (congrArg Subtype.val h)⟩
  invFun x := ⟨x.val.val, (Set.mem_insert_iff.mp x.val.property).resolve_left
    (fun h ↦ x.property (Subtype.ext h))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The simplicial cone on the exact subset nerve corresponds to adjoining
one specified vertex strictly above the subset. -/
private def insertTopConeIso {A : Type u} [PartialOrder A] (S : Set A) (a : A)
    (ha : ∀ s ∈ S, s < a) : simplicialRightCone (nerve S) ≅ nerve (insert a S : Set A) :=
  let : OrderTop (insert a S : Set A) := insertTop S a ha
  simplicialJoinBifunctor.mapIso ((NecklaceCubes.nerveIsoOfOrderIso
    (insertTopBase S a ha)).prod (Iso.refl _)) ≪≫
    LeanFormalizations.Quasicategories.posetNerveRightConeIso (insert a S : Set A)

set_option backward.isDefEq.respectTransparency false in
@[reassoc] private theorem insertTopConeIso_inl {A : Type u} [PartialOrder A]
    (S : Set A) (a : A) (ha : ∀ s ∈ S, s < a) :
    simplicialRightConeDiagram.app (nerve S) ≫ (insertTopConeIso S a ha).hom =
      subsetMap (Set.subset_insert a S) := by
  let : OrderTop (insert a S : Set A) := insertTop S a ha
  let f := (NecklaceCubes.nerveIsoOfOrderIso (insertTopBase S a ha)).hom
  let e := LeanFormalizations.Quasicategories.posetNerveRightConeIso (insert a S : Set A)
  have he : simplicialJoinInl _ Δ[0] ≫ e.hom =
      nerveSubsetInclusion ({x | x ≠ ⊤} : Set (insert a S : Set A)) :=
    LeanFormalizations.Quasicategories.posetNerveRightConeIso_inl _
  change simplicialJoinInl _ _ ≫ (simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) ≫ e.hom) = _
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, he]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun i ↦ Subtype.ext ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  change (((nerveSubsetInclusion ({z | z ≠ ⊤} : Set (insert a S : Set A))).app d
    (f.app d x)).obj i).val = _
  rw [nerveSubsetInclusion_app_obj]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc] private theorem insertTopConeIso_inr {A : Type u} [PartialOrder A]
    (S : Set A) (a : A) (ha : ∀ s ∈ S, s < a) :
    simplicialRightConePoint.app (nerve S) ≫ (insertTopConeIso S a ha).hom =
      SSet.const (nerveEquiv.symm (⟨a, Set.mem_insert _ _⟩ : (insert a S : Set A))) := by
  let : OrderTop (insert a S : Set A) := insertTop S a ha
  let f := (NecklaceCubes.nerveIsoOfOrderIso (insertTopBase S a ha)).hom
  let e := LeanFormalizations.Quasicategories.posetNerveRightConeIso (insert a S : Set A)
  change simplicialJoinInr _ _ ≫ (simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) ≫ e.hom) = _
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  exact LeanFormalizations.Quasicategories.posetNerveRightConeIso_inr _

private theorem nerveMap_join_ext {K L : SSet.{u}} {A : Type u} [PartialOrder A]
    {f g : simplicialJoin K L ⟶ nerve A}
    (hl : simplicialJoinInl K L ≫ f = simplicialJoinInl K L ≫ g)
    (hr : simplicialJoinInr K L ≫ f = simplicialJoinInr K L ≫ g) : f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  let a := SimplexCategory.const ⦋0⦌ d.unop j
  have vertex (q : simplicialJoin K L ⟶ nerve A) :
      (q.app d x).obj j = (q.app (op ⦋0⦌) ((simplicialJoin K L).map a.op x)).obj 0 := by
    rw [NatTrans.naturality_apply]
    rfl
  rw [vertex f, vertex g]
  rcases simplicialJoin_vertex_mem_range K L ((simplicialJoin K L).map a.op x) with
    ⟨y, hy⟩ | ⟨y, hy⟩
  · rw [← hy]
    exact congrArg (fun q : K ⟶ nerve A ↦ (q.app (op ⦋0⦌) y).obj 0) hl
  · rw [← hy]
    exact congrArg (fun q : L ⟶ nerve A ↦ (q.app (op ⦋0⦌) y).obj 0) hr

open LeanFormalizations.Quasicategories (simplicialJoinAssociator
  simplicialJoinInl_comp_associator simplicialJoinMapInr_comp_associator)

private def coneToDouble (K : SSet.{u}) :
    simplicialJoin K (Δ[1] : SSet.{u}) ≅ simplicialRightCone (simplicialRightCone K) :=
  simplicialJoinBifunctor.mapIso ((Iso.refl K).prod (simplicialJoinStdIso 0 0).symm) ≪≫
    (simplicialJoinAssociator K Δ[0] Δ[0]).symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc] private theorem coneToDouble_left (K : SSet.{u}) :
    coneEndpoint K 1 ≫ (coneToDouble K).hom =
      simplicialRightConeDiagram.app (simplicialRightCone K) := by
  have hd : SSet.stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq, joinPoints_inl]
  have ha : simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) =
      simplicialRightConeDiagram.app (simplicialRightCone K) ≫
        (simplicialJoinAssociator K Δ[0] Δ[0]).hom :=
    (simplicialJoinInl_comp_associator K Δ[0] Δ[0]).symm
  change simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.δ 1) ≫
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ (simplicialJoinStdIso 0 0).inv) ≫ _) = _
  rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, hd]
  change simplicialJoinBifunctor.map (𝟙 K ×ₘ _) ≫ _ = _
  rw [ha, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
@[reassoc] private theorem coneToDouble_rightPoint (K : SSet.{u}) :
    simplicialRightConePoint.app K ≫ coneEndpoint K 0 ≫ (coneToDouble K).hom =
      simplicialRightConePoint.app (simplicialRightCone K) := by
  have hd : SSet.stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq, joinPoints_inr]
  have hA : simplicialJoinInr (simplicialRightCone K) Δ[0] ≫ (simplicialJoinAssociator K Δ[0] Δ[0]).hom =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ simplicialJoinInr K (simplicialRightCone Δ[0]) := by
    have hM : simplicialJoinBifunctor.map (simplicialJoinInr K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinAssociator K Δ[0] Δ[0]).hom = simplicialJoinInr K (simplicialRightCone Δ[0]) :=
      simplicialJoinMapInr_comp_associator K Δ[0] Δ[0]
    rw [← hM, ← Category.assoc, simplicialJoinInr_naturality,
      Category.id_comp]
    rfl
  change simplicialJoinInr K Δ[0] ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.δ 0) ≫
    (simplicialJoinBifunctor.map (𝟙 K ×ₘ (simplicialJoinStdIso 0 0).inv) ≫ _) = _
  rw [← Category.assoc, simplicialJoinInr_naturality]
  simp only [Category.assoc]
  rw [reassoc_of% (simplicialJoinInr_naturality (𝟙 K) (simplicialJoinStdIso 0 0).inv)]
  rw [← Category.assoc, hd, ← Category.assoc]
  change (simplicialJoinInr Δ[0] Δ[0] ≫ simplicialJoinInr K (simplicialRightCone Δ[0])) ≫ _ = _
  rw [← hA, Category.assoc]
  simp only [Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]
  rfl

private def doubleTopIso {A : Type u} [PartialOrder A] (S : Set A) (a b : A)
    (ha : ∀ s ∈ S, s < a) (hab : a < b) :
    simplicialJoin (nerve S) (Δ[1] : SSet.{u}) ≅ nerve (insert b (insert a S) : Set A) :=
  coneToDouble (nerve S) ≪≫ simplicialRightConeFunctor.mapIso (insertTopConeIso S a ha) ≪≫
    insertTopConeIso (insert a S) b (fun x hx ↦ (Set.mem_insert_iff.mp hx).elim
      (fun h ↦ h ▸ hab) (fun h ↦ (ha x h).trans hab))

set_option backward.isDefEq.respectTransparency false in
@[reassoc] private theorem doubleTopIso_left {A : Type u} [PartialOrder A]
    (S : Set A) (a b : A) (ha : ∀ s ∈ S, s < a) (hab : a < b) :
    coneEndpoint (nerve S) 1 ≫ (doubleTopIso S a b ha hab).hom =
      (insertTopConeIso S a ha).hom ≫ subsetMap (Set.subset_insert b (insert a S)) := by
  rw [doubleTopIso, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, coneToDouble_left_assoc,
    ← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc,
    insertTopConeIso_inl]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc] private theorem doubleTopIso_right {A : Type u} [PartialOrder A]
    (S : Set A) (a b : A) (ha : ∀ s ∈ S, s < a) (hab : a < b) :
    coneEndpoint (nerve S) 0 ≫ (doubleTopIso S a b ha hab).hom =
      (insertTopConeIso S b (fun x hx ↦ (ha x hx).trans hab)).hom ≫
        subsetMap (Set.insert_subset_insert (Set.subset_insert a S) (a := b)) := by
  apply nerveMap_join_ext
  · change simplicialRightConeDiagram.app (nerve S) ≫ _ = simplicialRightConeDiagram.app (nerve S) ≫ _
    have h (j : Fin 2) : simplicialRightConeDiagram.app (nerve S) ≫ coneEndpoint (nerve S) j =
        simplicialJoinInl (nerve S) Δ[1] := by
      change simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map _ = _
      rw [simplicialJoinInl_naturality]
      exact Category.id_comp _
    rw [← Category.assoc, h 0, ← h 1, Category.assoc, doubleTopIso_left,
      insertTopConeIso_inl_assoc, insertTopConeIso_inl_assoc, subsetMap_comp, subsetMap_comp]
  · change simplicialRightConePoint.app (nerve S) ≫ _ = simplicialRightConePoint.app (nerve S) ≫ _
    simp only [doubleTopIso, Iso.trans_hom, Functor.mapIso_hom]
    rw [coneToDouble_rightPoint_assoc]
    rw [← Category.assoc, ← simplicialRightConePoint.naturality]
    rw [Category.assoc, insertTopConeIso_inr, insertTopConeIso_inr_assoc, SSet.const_comp]
    apply congrArg SSet.const
    apply nerveEquiv.injective
    rfl

open CofinalLinearOrderGluing in
set_option backward.isDefEq.respectTransparency false in
private theorem extend_column_at_top {A : Type u} [LinearOrder A] [OrderTop A]
    {B : Set A} (hB : B ⊆ belowTop A)
    (hcut : (∀ a : belowTop A, ∃ b : B, a.val ≤ b.val) ∨
      ∃ a : belowTop A, (∀ b : belowTop A, b.val ≤ a.val) ∧ a.val ∉ B)
    {κ : Cardinal.{v}} {X Y : SSet.{u}} [Y.Quasicategory]
    {p : X ⟶ Y} (hX : IsKappaFiltered X κ) (hp : IsKappaCofinal p κ)
    (hp' : IsWeaklyCofinal p) (hsmall : HasCardinalLT B κ)
    (q : nerve B ⟶ X) (Q : nerve (belowTop A) ⟶ Y)
    (h : subsetMap hB ≫ Q = q ≫ p) :
    ∃ (q' : nerve (withTopVertices B) ⟶ X) (Q' : nerve A ⟶ Y),
      subsetMap (Set.subset_insert ⊤ B) ≫ q' = q ∧
      baseInclusion ≫ Q' = Q ∧ topInclusion ≫ Q' = q' ≫ p := by
  have htop (x : A) (hx : x ∈ B) : x < ⊤ := lt_of_le_of_ne le_top (hB hx)
  let e := insertTopConeIso B (⊤ : A) htop
  rcases hcut with hc | ⟨a, ha, haB⟩
  · obtain ⟨c, hc'⟩ := hX.extend_posetNerve hsmall q
    let q' := e.inv ≫ c
    have hq' : subsetMap (Set.subset_insert ⊤ B) ≫ q' = q := by
      change _ ≫ e.inv ≫ c = _
      rw [← insertTopConeIso_inl B ⊤ htop, Category.assoc, Iso.hom_inv_id_assoc, hc']
    obtain ⟨Q', hQ', hsin⟩ := extend_glued hB hc Q (q' ≫ p) (by
      change subsetMap hB ≫ Q = subsetMap (Set.subset_insert ⊤ B) ≫ q' ≫ p
      rwa [← Category.assoc, hq'])
    exact ⟨q', Q', hq', hQ', hsin⟩
  · let B₁ := insert a.val B
    have hB₁ : B₁ ⊆ belowTop A := by
      intro x hx
      exact (Set.mem_insert_iff.mp hx).elim (fun he ↦ he ▸ a.property) (fun hx' ↦ hB hx')
    have hbelow (x : A) (hx : x ∈ B) : x < a.val :=
      lt_of_le_of_ne (ha ⟨x, hB hx⟩) (fun he ↦ haB (he ▸ hx))
    have hatop : a.val < ⊤ := lt_of_le_of_ne le_top a.property
    let ea := insertTopConeIso B a.val hbelow
    let eb := doubleTopIso B a.val (⊤ : A) hbelow hatop
    let r := ea.hom ≫ subsetMap hB₁ ≫ Q
    have hr : simplicialRightConeDiagram.app (nerve B) ≫ r = q ≫ p := by
      change _ ≫ ea.hom ≫ subsetMap hB₁ ≫ Q = _
      rw [insertTopConeIso_inl_assoc, ← Category.assoc, subsetMap_comp, h]
    have hex : ∃ s : simplicialRightCone (nerve B) ⟶ X,
        simplicialRightConeDiagram.app (nerve B) ≫ s = q ∧
        ∃ t : simplicialJoin (nerve B) (Δ[1] : SSet.{u}) ⟶ Y,
          coneEndpoint (nerve B) 1 ≫ t = r ∧ coneEndpoint (nerve B) 0 ≫ t = s ≫ p := by
      cases isEmpty_or_nonempty B with
      | inl hEmpty =>
        have hK : IsEmpty ((nerve B) _⦋0⦌) := ⟨fun x ↦ hEmpty.false (nerveEquiv x)⟩
        obtain ⟨hinit⟩ := (nonempty_isInitial_iff_isEmpty (C := nerve B)).2 hK
        exact extend_along_empty_edge hp' hinit q r
      | inr hNonempty =>
        have hsmall' := (hasCardinalLT_nonDegenerate_posetNerve_iff hX.2.1.aleph0_le).2 hsmall
        exact extend_along_cofinal_edge hp hsmall' isWeaklyContractible_nerve_of_isFiltered q r hr
    obtain ⟨s, hs, t, ht₀, ht₁⟩ := hex
    let q' := e.inv ≫ s
    let R := eb.inv ≫ t
    have hq' : subsetMap (Set.subset_insert ⊤ B) ≫ q' = q := by
      change _ ≫ e.inv ≫ s = _
      rw [← insertTopConeIso_inl B ⊤ htop, Category.assoc, Iso.hom_inv_id_assoc, hs]
    have hR₀ : subsetMap (Set.subset_insert ⊤ B₁) ≫ R = subsetMap hB₁ ≫ Q := by
      apply (cancel_epi ea.hom).1
      change _ ≫ _ ≫ eb.inv ≫ t = r
      rw [← Category.assoc, ← doubleTopIso_left B a.val ⊤ hbelow hatop, Category.assoc,
        Iso.hom_inv_id_assoc, ht₀]
    have hR₁ : subsetMap (Set.insert_subset_insert (Set.subset_insert a.val B) (a := ⊤)) ≫ R =
        q' ≫ p := by
      apply (cancel_epi e.hom).1
      change _ ≫ _ ≫ eb.inv ≫ t = _ ≫ (e.inv ≫ s) ≫ p
      rw [← Category.assoc, ← doubleTopIso_right B a.val ⊤ hbelow hatop, Category.assoc,
        Iso.hom_inv_id_assoc, ht₁, Category.assoc, Iso.hom_inv_id_assoc]
    have hcof (x : belowTop A) : ∃ b : B₁, x.val ≤ b.val :=
      ⟨⟨a.val, Set.mem_insert _ _⟩, ha x⟩
    obtain ⟨Q', hQ', hR'⟩ := extend_glued hB₁ hcof Q R hR₀.symm
    refine ⟨q', Q', hq', hQ', ?_⟩
    change nerveSubsetInclusion (insert (⊤ : A) B) ≫ Q' = _
    rw [← subsetMap_inclusion (Set.insert_subset_insert (Set.subset_insert a.val B) (a := ⊤)),
      Category.assoc, hR', hR₁]

private theorem subsetMap_app_obj {A : Type u} [PartialOrder A] {S T : Set A}
    (h : S ⊆ T) {d : SimplexCategoryᵒᵖ} (x : (nerve S).obj d) (i : Fin (d.unop.len + 1)) :
    ((subsetMap h).app d x).obj i = Set.inclusion h (x.obj i) := rfl

private theorem subset_nerve_range_mem {A : Type u} [PartialOrder A] {S : Set A}
    {d : SimplexCategoryᵒᵖ} (x : (nerve A).obj d) :
    x ∈ (Subcomplex.range (nerveSubsetInclusion S)).obj d ↔
      ∀ j : Fin (d.unop.len + 1), x.obj j ∈ S := by
  constructor
  · rintro ⟨y, rfl⟩ j
    simpa only [nerveSubsetInclusion_app_obj] using (y.obj j).property
  · intro hx
    let f : Fin (d.unop.len + 1) → S := fun i ↦ ⟨x.obj i, hx i⟩
    have hm : Monotone f := fun i j hij ↦ leOfHom (x.map (homOfLE hij))
    let z : (nerve S).obj d := hm.functor
    refine ⟨z, ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)⟩
    rw [nerveSubsetInclusion_app_obj]
    rfl

private theorem subset_range_mono {A : Type u} [PartialOrder A] {S T : Set A}
    (h : S ⊆ T) : Subcomplex.range (nerveSubsetInclusion S) ≤
      Subcomplex.range (nerveSubsetInclusion T) := by
  intro d x hx
  exact (subset_nerve_range_mem x).2 (fun j ↦ h ((subset_nerve_range_mem x).1 hx j))

private theorem cover_subset_nerve {A : Type u} [PartialOrder A]
    {ι : Type*} (S : ι → Set A) (hdir : ∀ i j, ∃ k, S i ⊆ S k ∧ S j ⊆ S k)
    {d : SimplexCategoryᵒᵖ} {x : (nerve A).obj d} (hx : ∀ j, x.obj j ∈ ⋃ i, S i) :
    ∃ i, ∀ j, x.obj j ∈ S i := by
  classical
  obtain ⟨i₀, _⟩ := Set.mem_iUnion.1 (hx 0)
  have cover (F : Finset (Fin (d.unop.len + 1))) : ∃ i, ∀ j ∈ F, x.obj j ∈ S i := by
    induction F using Finset.induction_on with
    | empty => exact ⟨i₀, by simp⟩
    | insert a F _ ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hx a)
      obtain ⟨k, hik, hjk⟩ := hdir i j
      refine ⟨k, ?_⟩
      intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact hjk hj
      · exact hik (hi _ hb')
  obtain ⟨i, hi⟩ := cover Finset.univ
  exact ⟨i, fun j ↦ hi j (Finset.mem_univ _)⟩

/-- Descend a compatible family on the exact suborder nerves to their union.
The proof also works when the index type is empty. -/
private theorem exists_unionMap {A : Type u} [PartialOrder A] {W : SSet.{u}} {ι : Type*}
    (S : ι → Set A) (f : ∀ i, nerve (S i) ⟶ W)
    (hdir : ∀ i j, ∃ k, ∃ (hi : S i ⊆ S k) (hj : S j ⊆ S k),
      subsetMap hi ≫ f k = f i ∧ subsetMap hj ≫ f k = f j) :
    ∃ g : nerve (⋃ i, S i : Set A) ⟶ W,
      ∀ i, subsetMap (Set.subset_iUnion S i) ≫ g = f i := by
  let C (i : ι) := Subcomplex.range (nerveSubsetInclusion (S i))
  let e (i : ι) : nerve (S i) ≅ (C i : SSet.{u}) := asIso (Subcomplex.toRange _)
  have fac (i : ι) : (e i).hom ≫ (C i).ι = nerveSubsetInclusion (S i) := rfl
  have inv_fac (i : ι) : (e i).inv ≫ nerveSubsetInclusion (S i) = (C i).ι := by
    rw [← fac i, Iso.inv_hom_id_assoc]
  have compat {i j : ι} (h : S i ⊆ S j) : Subcomplex.homOfLE (subset_range_mono h) ≫
      (e j).inv = (e i).inv ≫ subsetMap h := by
    apply (cancel_mono (nerveSubsetInclusion (S j))).1
    simp only [Category.assoc, inv_fac, subsetMap_inclusion]
    rfl
  obtain ⟨g, hg⟩ := DiagramDecomposition.exists_iSup_desc C (fun i ↦ (e i).inv ≫ f i) (by
    intro i j
    obtain ⟨k, hi, hj, h₁, h₂⟩ := hdir i j
    refine ⟨k, subset_range_mono hi, subset_range_mono hj, ?_, ?_⟩
    · rw [← Category.assoc, compat hi, Category.assoc, h₁]
    · rw [← Category.assoc, compat hj, Category.assoc, h₂])
  let U := Subcomplex.range (nerveSubsetInclusion (⋃ i, S i : Set A))
  have hU : U ≤ ⨆ i, C i := by
    intro d x hx
    obtain ⟨i, hi⟩ := cover_subset_nerve S (fun i j ↦ by
      obtain ⟨k, h₁, h₂, -, -⟩ := hdir i j
      exact ⟨k, h₁, h₂⟩) ((subset_nerve_range_mem x).1 hx)
    exact (le_iSup C i) d ((subset_nerve_range_mem x).2 hi)
  let u : nerve (⋃ i, S i : Set A) ⟶ ((⨆ i, C i : (nerve A).Subcomplex) : SSet.{u}) :=
    Subcomplex.toRange _ ≫ Subcomplex.homOfLE hU
  have hu (i : ι) : subsetMap (Set.subset_iUnion S i) ≫ u =
      (e i).hom ≫ Subcomplex.homOfLE (le_iSup C i) := by
    apply (cancel_mono ((⨆ i, C i) : (nerve A).Subcomplex).ι).1
    simp only [u, Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.toRange_ι, subsetMap_inclusion, fac]
  refine ⟨u ≫ g, fun i ↦ ?_⟩
  rw [← Category.assoc, hu, Category.assoc, hg, Iso.hom_inv_id_assoc]

private theorem unionMap_ext {A : Type u} [PartialOrder A] {W : SSet.{u}} {ι : Type*}
    (S : ι → Set A) (hdir : ∀ i j, ∃ k, S i ⊆ S k ∧ S j ⊆ S k)
    {f g : nerve (⋃ i, S i : Set A) ⟶ W}
    (h : ∀ i, subsetMap (Set.subset_iUnion S i) ≫ f = subsetMap (Set.subset_iUnion S i) ≫ g) :
    f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  let z := (nerveSubsetInclusion (⋃ i, S i : Set A)).app d x
  obtain ⟨i, hi⟩ := cover_subset_nerve S hdir (x := z) (fun k ↦ by
    rw [show z.obj k = (x.obj k).val from nerveSubsetInclusion_app_obj _ x k]
    exact (x.obj k).property)
  obtain ⟨y, hy⟩ := (subset_nerve_range_mem z).2 hi
  have hl : (subsetMap (Set.subset_iUnion S i)).app d y = x := by
    apply (CategoryTheory.mono_iff_injective ((nerveSubsetInclusion (⋃ i, S i : Set A)).app d)).1 inferInstance
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (subsetMap_inclusion (Set.subset_iUnion S i)) d)
      y).trans hy
  rw [← hl]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) d) y

private abbrev Index (κ : Cardinal.{u}) := κ.ord.ToType ×ₗ Fin 2

private def column {κ : Cardinal.{u}} (b : Fin 2) : Set (Index κ) :=
  {a | (ofLex a).2 = b}

private theorem cutCase {κ : Cardinal.{u}} (a : Index κ) :
    (∀ j < a, ∃ i < a, i ∈ column (ofLex a).2 ∧ j ≤ i) ∨
      ∃ i < a, (∀ j < a, j ≤ i) ∧ i ∉ column (ofLex a).2 := by
  obtain ⟨⟨s, b⟩, rfl⟩ := toLex.surjective a
  fin_cases b
  · have first_lt (j : Index κ) (hj : j < toLex (s, 0)) : (ofLex j).1 < s := by
      rcases Prod.Lex.lt_iff.1 hj with h | ⟨_, h⟩
      · exact h
      · exact False.elim ((Fin.not_lt_zero _) h)
    by_cases h : ∃ t : Set.Iio s, ∀ j : Set.Iio s, j.val ≤ t.val
    · obtain ⟨t, ht⟩ := h
      refine Or.inr ⟨toLex (t.val, 1), Prod.Lex.lt_iff.2 (Or.inl t.property), ?_, ?_⟩
      · intro j hj
        apply Prod.Lex.le_iff'.2
        exact ⟨ht ⟨_, first_lt j hj⟩, fun _ ↦ Fin.le_last _⟩
      · change (1 : Fin 2) ≠ 0
        decide
    · push Not at h
      left
      intro j hj
      obtain ⟨t, ht⟩ := h ⟨_, first_lt j hj⟩
      exact ⟨toLex (t.val, 0), Prod.Lex.lt_iff.2 (Or.inl t.property), rfl,
        Prod.Lex.le_iff.2 (Or.inl ht)⟩
  · refine Or.inr ⟨toLex (s, 0), Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, by change (0 : Fin 2) < 1; decide⟩), ?_, ?_⟩
    · intro j hj
      apply Prod.Lex.le_iff.2
      rcases Prod.Lex.lt_iff.1 hj with h | ⟨h, hb⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, (Fin.le_iff_val_le_val).2 (Nat.le_of_lt_succ hb)⟩
    · change (0 : Fin 2) ≠ 1
      decide

private theorem column_above {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (b : Fin 2) (a : Index κ) : ∃ j : column b, a ≤ j.val := by
  let : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  obtain ⟨t, ht⟩ := exists_gt (ofLex a).1
  exact ⟨⟨toLex (t, b), rfl⟩, Prod.Lex.le_iff.2 (Or.inl ht)⟩

private theorem index_filtered {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaFiltered (nerve (Index κ)) κ := by
  let : Fact κ.IsRegular := ⟨hκ⟩
  apply (isKappaFiltered_nerve_iff hκ).2
  intro S hS
  let f (x : S) := (ofLex x.val).1
  refine ⟨toLex (IsCardinalFiltered.max f hS, 1), fun a ha ↦ ?_⟩
  apply Prod.Lex.le_iff'.2
  exact ⟨leOfHom (IsCardinalFiltered.toMax f hS ⟨a, ha⟩), fun _ ↦ Fin.le_last _⟩

private theorem column_filtered {κ : Cardinal.{u}} (hκ : κ.IsRegular) (b : Fin 2) :
    IsKappaFiltered (nerve (column (κ := κ) b)) κ := by
  apply (isKappaFiltered_nerve_iff hκ).2
  intro S hS
  let f : S → Index κ := fun a ↦ a.val.val
  let T := Set.range f
  have hT : HasCardinalLT T κ := hS.of_surjective _ Set.rangeFactorization_surjective
  obtain ⟨t, ht⟩ := (isKappaFiltered_nerve_iff hκ).1 (index_filtered hκ) T hT
  obtain ⟨j, hj⟩ := column_above hκ b t
  exact ⟨j, fun a ha ↦ (ht a.val ⟨⟨a, ha⟩, rfl⟩).trans hj⟩

private theorem cofinal_column {κ : Cardinal.{u}} (hκ : κ.IsRegular) (b : Fin 2) :
    IsCofinal (LeanFormalizations.Quasicategories.nerveSubsetInclusion (column (κ := κ) b)) := by
  let m : Monotone (Subtype.val : column (κ := κ) b → Index κ) := fun _ _ h ↦ h
  have hm : nerveSubsetInclusion (column (κ := κ) b) = nerveMap m.functor := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    rw [nerveSubsetInclusion_app_obj]
    rfl
  rw [hm, isCofinal_nerveMap_iff]
  intro a
  let : Nonempty (column (κ := κ) b) := ⟨(column_above hκ b a).choose⟩
  have hf : m.functor.Final := m.final_functor_iff.2 (column_above hκ b)
  let : CategoryTheory.IsFiltered (StructuredArrow a m.functor) :=
    (m.functor.final_iff_isFiltered_structuredArrow.mp hf) a
  exact isWeaklyContractible_nerve_of_isFiltered

private theorem small_initialSegment {κ : Cardinal.{u}} (hκ : κ.IsRegular) (a : Index κ) :
    HasCardinalLT (Set.Iio a) κ := by
  let : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  obtain ⟨b, hb⟩ := exists_gt (ofLex a).1
  have hI : HasCardinalLT (Set.Iio b) κ := by
    have h := Cardinal.mk_Iio_lt b (by simp [Ordinal.type_toType])
    simpa only [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_ord_toType] using h
  let f (x : Set.Iio a) : Set.Iio b × Fin 2 :=
    (⟨(ofLex x.val).1, (Prod.Lex.monotone_fst _ _ x.property.le).trans_lt hb⟩, (ofLex x.val).2)
  refine (hasCardinalLT_prod hκ.aleph0_le hI
    (hasCardinalLT_of_finite (Fin 2) κ hκ.aleph0_le)).of_injective f ?_
  intro x y h
  apply Subtype.ext
  apply ofLex.injective
  exact Prod.ext (congrArg (fun z ↦ z.1.val) h) (congrArg (fun z : Set.Iio b × Fin 2 ↦ z.2) h)

/-- The two-column well-order has exactly the order type of the original
initial ordinal, including at `ℵ₀`. -/
private theorem index_orderType {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    typeLT (Index κ) = κ.ord := by
  have hm : Cardinal.mk (Index κ) = κ := by
    have he : Cardinal.mk (Index κ) = κ * 2 := by
      rw [Cardinal.mk_congr (ofLex : Index κ ≃ κ.ord.ToType × Fin 2), Cardinal.mk_prod]
      simp only [Cardinal.mk_ord_toType, Cardinal.lift_mk_fin, Cardinal.lift_uzero, Nat.cast_ofNat]
    exact he.trans (Cardinal.mul_eq_left hκ.aleph0_le
      ((show (2 : Cardinal.{u}) < Cardinal.aleph0 from Cardinal.natCast_lt_aleph0 (n := 2)).le.trans
        hκ.aleph0_le) (by norm_num))
  apply le_antisymm
  · apply le_of_forall_lt
    intro o ho
    have he := Ordinal.typein_enum ((· < ·) : Index κ → Index κ → Prop) ho
    rw [← he, Cardinal.lt_ord, Ordinal.card_typein]
    exact (hasCardinalLT_iff_cardinal_mk_lt _ _).mp (small_initialSegment hκ _)
  · simpa only [Ordinal.card_type, hm] using Cardinal.ord_card_le (typeLT (Index κ))

private theorem small_index {κ : Cardinal.{u}} {τ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hκτ : Cardinal.lift.{v} κ < Cardinal.lift.{u} τ) :
    HasCardinalLT (Index κ) τ := by
  change Cardinal.lift.{v} (Cardinal.mk (Index κ)) < Cardinal.lift.{u} τ
  rwa [← Ordinal.card_type ((· < ·) : Index κ → Index κ → Prop), index_orderType hκ, Cardinal.card_ord]

private theorem subsetMap_id {A : Type u} [PartialOrder A] (S : Set A) :
    subsetMap (Set.Subset.rfl (s := S)) = 𝟙 (nerve S) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

private theorem subsetCover_hom_ext {A : Type u} [PartialOrder A] {W : SSet.{u}} {ι : Type*}
    (S : ι → Set A) {U : Set A} (hU : U = ⋃ i, S i) (hS : ∀ i, S i ⊆ U)
    (hdir : ∀ i j, ∃ k, S i ⊆ S k ∧ S j ⊆ S k)
    {f g : nerve U ⟶ W} (h : ∀ i, subsetMap (hS i) ≫ f = subsetMap (hS i) ≫ g) : f = g := by
  subst U
  exact unionMap_ext S hdir h

private structure DiagramOn {κ : Cardinal.{u}} (X : Fin 2 → SSet.{u}) (Y : SSet.{u})
    (p : ∀ b, X b ⟶ Y) (S : Set (Index κ)) where
  all : nerve S ⟶ Y
  side (b : Fin 2) : nerve (S ∩ column b : Set (Index κ)) ⟶ X b
  comm (b : Fin 2) : subsetMap Set.inter_subset_left ≫ all = side b ≫ p b

private theorem intersect_subset {A : Type u} {S T B : Set A} (h : S ⊆ T) :
    S ∩ B ⊆ T ∩ B := fun _ hx ↦ ⟨h hx.1, hx.2⟩

private structure DiagramOn.Extends {κ : Cardinal.{u}} {X : Fin 2 → SSet.{u}} {Y : SSet.{u}}
    {p : ∀ b, X b ⟶ Y} {S T : Set (Index κ)} (D : DiagramOn X Y p S) (E : DiagramOn X Y p T) : Prop where
  subset : S ⊆ T
  all : subsetMap subset ≫ E.all = D.all
  side (b : Fin 2) : subsetMap (intersect_subset subset) ≫ E.side b = D.side b

private theorem DiagramOn.Extends.refl {κ : Cardinal.{u}} {X : Fin 2 → SSet.{u}} {Y : SSet.{u}}
    {p : ∀ b, X b ⟶ Y} {S : Set (Index κ)} (D : DiagramOn X Y p S) : D.Extends D :=
  ⟨Set.Subset.rfl, by rw [subsetMap_id, Category.id_comp],
    fun b ↦ by rw [show subsetMap (intersect_subset Set.Subset.rfl) = _ from subsetMap_id _, Category.id_comp]⟩

private theorem DiagramOn.Extends.trans {κ : Cardinal.{u}} {X : Fin 2 → SSet.{u}} {Y : SSet.{u}}
    {p : ∀ b, X b ⟶ Y} {S T U : Set (Index κ)} {D : DiagramOn X Y p S} {E : DiagramOn X Y p T}
    {F : DiagramOn X Y p U} (h : D.Extends E) (k : E.Extends F) : D.Extends F := by
  refine ⟨h.subset.trans k.subset, ?_, fun b ↦ ?_⟩
  · rw [← subsetMap_comp h.subset k.subset, Category.assoc, k.all, h.all]
  · rw [← subsetMap_comp (intersect_subset h.subset) (intersect_subset k.subset),
      Category.assoc, k.side, h.side]

private theorem exists_union_diagram {κ : Cardinal.{u}} {X : Fin 2 → SSet.{u}} {Y : SSet.{u}}
    {p : ∀ b, X b ⟶ Y} {ι : Type*} (S : ι → Set (Index κ)) (D : ∀ i, DiagramOn X Y p (S i))
    (h : ∀ i j, ∃ k, (D i).Extends (D k) ∧ (D j).Extends (D k)) :
    ∃ E : DiagramOn X Y p (⋃ i, S i), ∀ i, (D i).Extends E := by
  obtain ⟨all, hall⟩ := exists_unionMap S (fun i ↦ (D i).all) (fun i j ↦ by
    obtain ⟨k, h₁, h₂⟩ := h i j
    exact ⟨k, h₁.subset, h₂.subset, h₁.all, h₂.all⟩)
  have hex (b : Fin 2) : ∃ g : nerve ((⋃ i, S i) ∩ column b : Set (Index κ)) ⟶ X b,
      ∀ i, subsetMap (intersect_subset (Set.subset_iUnion S i)) ≫ g = (D i).side b := by
    have e : (⋃ i, S i) ∩ column b = ⋃ i, S i ∩ column b := Set.iUnion_inter _ _
    obtain ⟨g, hg⟩ := exists_unionMap (fun i ↦ S i ∩ column b) (fun i ↦ (D i).side b) (fun i j ↦ by
      obtain ⟨k, h₁, h₂⟩ := h i j
      exact ⟨k, intersect_subset h₁.subset, intersect_subset h₂.subset, h₁.side b, h₂.side b⟩)
    have he : (⋃ i, S i) ∩ column b ⊆ ⋃ i, S i ∩ column b := fun _ hx ↦ e ▸ hx
    refine ⟨subsetMap he ≫ g, fun i ↦ ?_⟩
    rw [← Category.assoc, subsetMap_comp]
    exact hg i
  choose side hside using hex
  have hcomm (b : Fin 2) : subsetMap Set.inter_subset_left ≫ all = side b ≫ p b := by
    apply subsetCover_hom_ext (fun i ↦ S i ∩ column b) (Set.iUnion_inter _ _)
      (fun i ↦ intersect_subset (Set.subset_iUnion S i))
    · intro i j
      obtain ⟨k, h₁, h₂⟩ := h i j
      exact ⟨k, intersect_subset h₁.subset, intersect_subset h₂.subset⟩
    · intro i
      rw [← Category.assoc, subsetMap_comp, ← subsetMap_comp Set.inter_subset_left (Set.subset_iUnion S i),
        Category.assoc, hall, ← Category.assoc, hside, (D i).comm]
  exact ⟨⟨all, side, hcomm⟩, fun i ↦ ⟨Set.subset_iUnion S i, hall i, fun b ↦ hside b i⟩⟩

private def flattenIso {A : Type u} [PartialOrder A] {I : Set A} {T : Set I} {U : Set A}
    (h : ∀ x : I, x ∈ T ↔ x.val ∈ U) (hU : U ⊆ I) : T ≃o U where
  toFun x := ⟨x.val.val, (h x.val).1 x.property⟩
  invFun x := ⟨⟨x.val, hU x.property⟩, (h ⟨x.val, hU x.property⟩).2 x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private abbrev flattenNerveIso {A : Type u} [PartialOrder A] {I : Set A} {T : Set I} {U : Set A}
    (h : ∀ x : I, x ∈ T ↔ x.val ∈ U) (hU : U ⊆ I) : nerve T ≅ nerve U :=
  NecklaceCubes.nerveIsoOfOrderIso (flattenIso h hU)

set_option backward.isDefEq.respectTransparency false in
@[reassoc] private theorem flattenNerveIso_inclusion {A : Type u} [PartialOrder A]
    {I : Set A} {T : Set I} {U : Set A} (h : ∀ x : I, x ∈ T ↔ x.val ∈ U) (hU : U ⊆ I) :
    (flattenNerveIso h hU).hom ≫ nerveSubsetInclusion U =
      nerveSubsetInclusion T ≫ nerveSubsetInclusion I := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveSubsetInclusion_app_obj]
  rfl

@[reassoc] private theorem flattenNerveIso_subset {A : Type u} [PartialOrder A]
    {I : Set A} {T : Set I} {U : Set A} (h : ∀ x : I, x ∈ T ↔ x.val ∈ U) (hU : U ⊆ I) :
    (flattenNerveIso h hU).hom ≫ subsetMap hU = nerveSubsetInclusion T := by
  apply (cancel_mono (nerveSubsetInclusion I)).1
  rw [Category.assoc, subsetMap_inclusion, flattenNerveIso_inclusion]

@[reassoc] private theorem flattenNerveIso_naturality {A : Type u} [PartialOrder A]
    {I : Set A} {T T' : Set I} {U U' : Set A}
    (h : ∀ x : I, x ∈ T ↔ x.val ∈ U) (hU : U ⊆ I)
    (h' : ∀ x : I, x ∈ T' ↔ x.val ∈ U') (hU' : U' ⊆ I)
    (ht : T ⊆ T') (hu : U ⊆ U') :
    subsetMap ht ≫ (flattenNerveIso h' hU').hom = (flattenNerveIso h hU).hom ≫ subsetMap hu := by
  apply (cancel_mono (nerveSubsetInclusion U')).1
  simp only [Category.assoc, subsetMap_inclusion, flattenNerveIso_inclusion, ← subsetMap_inclusion_assoc ht]

open CofinalLinearOrderGluing in
set_option backward.isDefEq.respectTransparency false in
private theorem DiagramOn.extend_at {κ : Cardinal.{u}} {X : Fin 2 → SSet.{u}} {Y : SSet.{u}}
    [Y.Quasicategory] {p : ∀ b, X b ⟶ Y} (hκ : κ.IsRegular)
    (hX : ∀ b, IsKappaFiltered (X b) κ) (hp : ∀ b, IsKappaCofinal (p b) κ)
    (hp' : ∀ b, IsWeaklyCofinal (p b)) (a : Index κ)
    (D : DiagramOn X Y p (Set.Iio a)) :
    ∃ E : DiagramOn X Y p (Set.Iic a), D.Extends E := by
  classical
  let I := Set.Iic a
  let S := Set.Iio a
  let c := (ofLex a).2
  let B : Set I := {j | j.val ∈ S ∩ column c}
  have hSI : S ⊆ I := Set.Iio_subset_Iic_self
  have hbase (j : I) : j ∈ belowTop I ↔ j.val ∈ S := by
    change j ≠ ⊤ ↔ j.val < a
    exact ⟨fun hj ↦ lt_of_le_of_ne j.property (fun h ↦ hj (Subtype.ext h)),
      fun hj he ↦ hj.ne (congrArg Subtype.val he)⟩
  have hB : B ⊆ belowTop I := fun j hj ↦ (hbase j).2 hj.1
  have hc₀ : S ∩ column c ⊆ I := fun _ hj ↦ hSI hj.1
  have hc₁ : I ∩ column c ⊆ I := Set.inter_subset_left
  have h₀ (j : I) : j ∈ B ↔ j.val ∈ S ∩ column c := Iff.rfl
  have h₁ (j : I) : j ∈ withTopVertices B ↔ j.val ∈ I ∩ column c := by
    change j ∈ insert (⊤ : I) B ↔ j.val ∈ I ∩ column c
    constructor
    · intro hj
      rcases Set.mem_insert_iff.1 hj with rfl | hj'
      · exact ⟨show a ≤ a from le_rfl, rfl⟩
      · exact ⟨j.property, hj'.2⟩
    · intro hj
      rcases lt_or_eq_of_le (show j.val ≤ a from j.property) with hl | he
      · exact Set.mem_insert_of_mem _ ⟨hl, hj.2⟩
      · exact Set.mem_insert_iff.2 (Or.inl (Subtype.ext he))
  let e := flattenNerveIso hbase hSI
  let e₀ := flattenNerveIso h₀ hc₀
  let e₁ := flattenNerveIso h₁ hc₁
  have hsmall : HasCardinalLT B κ := (small_initialSegment hκ a).of_injective
    (fun x : B ↦ (⟨x.val.val, x.property.1⟩ : S))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : S ↦ z.val) h)))
  have hcut : (∀ j : belowTop I, ∃ i : B, j.val ≤ i.val) ∨
      ∃ j : belowTop I, (∀ i : belowTop I, i.val ≤ j.val) ∧ j.val ∉ B := by
    rcases cutCase a with he | ⟨i, hi, hmax, hnot⟩
    · left
      intro j
      obtain ⟨i, hi, hic, hle⟩ := he j.val.val ((hbase j.val).1 j.property)
      exact ⟨⟨⟨i, hi.le⟩, ⟨hi, hic⟩⟩, hle⟩
    · exact Or.inr ⟨⟨⟨i, hi.le⟩, (hbase ⟨i, hi.le⟩).2 hi⟩,
        fun j ↦ hmax j.val.val ((hbase j.val).1 j.property), fun hj ↦ hnot hj.2⟩
  have hleg : subsetMap hB ≫ e.hom ≫ D.all = (e₀.hom ≫ D.side c) ≫ p c := by
    rw [← Category.assoc, flattenNerveIso_naturality h₀ hc₀ hbase hSI hB Set.inter_subset_left,
      Category.assoc, D.comm, Category.assoc]
  obtain ⟨q, Q, hq, hQ, htop⟩ := extend_column_at_top hB hcut (hX c) (hp c) (hp' c) hsmall
    (e₀.hom ≫ D.side c) (e.hom ≫ D.all) hleg
  have old : subsetMap hSI ≫ Q = D.all := by
    apply (cancel_epi e.hom).1
    rw [← Category.assoc, flattenNerveIso_subset, hQ]
  have hother (b : Fin 2) (hb : b ≠ c) : I ∩ column b ⊆ S ∩ column b := by
    intro j hj
    rcases lt_or_eq_of_le (show j ≤ a from hj.1) with hl | he
    · exact ⟨hl, hj.2⟩
    · exact (hb (by subst j; exact hj.2.symm)).elim
  let side (b : Fin 2) : nerve (I ∩ column b : Set (Index κ)) ⟶ X b := by
    by_cases hb : b = c
    · subst b
      exact e₁.inv ≫ q
    · exact subsetMap (hother b hb) ≫ D.side b
  have hcEq : side c = e₁.inv ≫ q := by simp [side]
  have hbEq (b : Fin 2) (hb : b ≠ c) : side b = subsetMap (hother b hb) ≫ D.side b := by simp [side, hb]
  have hs (b : Fin 2) : subsetMap Set.inter_subset_left ≫ Q = side b ≫ p b := by
    by_cases hb : b = c
    · subst b
      apply (cancel_epi e₁.hom).1
      rw [hcEq, ← Category.assoc, flattenNerveIso_subset, htop, Category.assoc, Iso.hom_inv_id_assoc]
    · rw [hbEq b hb, Category.assoc, ← D.comm, ← Category.assoc, subsetMap_comp,
        ← subsetMap_comp (show I ∩ column b ⊆ S from (hother b hb).trans Set.inter_subset_left) hSI,
        Category.assoc, old]
  refine ⟨⟨Q, side, hs⟩, hSI, old, ?_⟩
  intro b
  change subsetMap (intersect_subset hSI) ≫ side b = D.side b
  by_cases hb : b = c
  · subst b
    apply (cancel_epi e₀.hom).1
    have hN := flattenNerveIso_naturality h₀ hc₀ h₁ hc₁ (Set.subset_insert (⊤ : I) B)
      (intersect_subset hSI)
    rw [hcEq, ← Category.assoc, ← hN, Category.assoc, Iso.hom_inv_id_assoc, hq]
  · rw [hbEq b hb, ← Category.assoc, subsetMap_comp, subsetMap_id, Category.id_comp]

private structure PartialDiagram {κ : Cardinal.{u}} (X : Fin 2 → SSet.{u}) (Y : SSet.{u})
    (p : ∀ b, X b ⟶ Y) where
  vertices : LowerSet (Index κ)
  diagram : DiagramOn X Y p (vertices : Set (Index κ))

private instance {κ : Cardinal.{u}} {X : Fin 2 → SSet.{u}} {Y : SSet.{u}}
    {p : ∀ b, X b ⟶ Y} : Preorder (PartialDiagram (κ := κ) X Y p) where
  le D E := D.diagram.Extends E.diagram
  le_refl D := DiagramOn.Extends.refl D.diagram
  le_trans _ _ _ h k := h.trans k

private theorem nerve_empty {A : Type u} [PartialOrder A] {S : Set A} (h : S = ∅) :
    Nonempty (Limits.IsInitial (nerve S)) :=
  nonempty_isInitial_iff_isEmpty.2 ⟨fun x ↦ by simpa [h] using (nerveEquiv x : S).property⟩

private theorem empty_partialDiagram {κ : Cardinal.{u}} {X : Fin 2 → SSet.{u}} {Y : SSet.{u}}
    {p : ∀ b, X b ⟶ Y} : Nonempty (PartialDiagram (κ := κ) X Y p) := by
  obtain ⟨h₀⟩ := nerve_empty (A := Index κ) rfl
  let h₁ (b : Fin 2) : Limits.IsInitial (nerve (∅ ∩ column b : Set (Index κ))) :=
    Classical.choice (nerve_empty (Set.empty_inter _))
  exact ⟨⟨⊥, ⟨h₀.to Y, fun b ↦ (h₁ b).to (X b), fun b ↦ (h₁ b).hom_ext _ _⟩⟩⟩

private theorem maximal_partialDiagram {κ : Cardinal.{u}} {X : Fin 2 → SSet.{u}} {Y : SSet.{u}}
    {p : ∀ b, X b ⟶ Y} : ∃ D : PartialDiagram (κ := κ) X Y p, IsMax D := by
  let : Nonempty (PartialDiagram (κ := κ) X Y p) := empty_partialDiagram
  apply zorn_le_nonempty
  intro c hc _
  let S (i : c) : Set (Index κ) := i.val.vertices
  obtain ⟨E, hE⟩ := exists_union_diagram S (fun i ↦ i.val.diagram) (by
    intro i j
    rcases hc.total i.property j.property with h | h
    · exact ⟨j, h, DiagramOn.Extends.refl j.val.diagram⟩
    · exact ⟨i, DiagramOn.Extends.refl i.val.diagram, h⟩)
  exact ⟨⟨⟨⋃ i, S i, isLowerSet_iUnion (fun i ↦ i.val.vertices.lower')⟩, E⟩,
    fun _ hi ↦ hE ⟨_, hi⟩⟩

private structure AlternatingDiagram {κ : Cardinal.{u}} {X X' Y : SSet.{u}}
    (p : X ⟶ Y) (p' : X' ⟶ Y) where
  even : nerve (column (κ := κ) 0) ⟶ X
  odd : nerve (column (κ := κ) 1) ⟶ X'
  all : nerve (Index κ) ⟶ Y
  even_eq : even ≫ p = LeanFormalizations.Quasicategories.nerveSubsetInclusion (column 0) ≫ all
  odd_eq : odd ≫ p' = LeanFormalizations.Quasicategories.nerveSubsetInclusion (column 1) ≫ all

private theorem AlternatingDiagram.commonImage {κ : Cardinal.{u}} {τ : Cardinal.{v}}
    {X X' Y : SSet.{u}} [Y.Quasicategory] {p : X ⟶ Y} {p' : X' ⟶ Y}
    (D : AlternatingDiagram (κ := κ) p p') (hκ : κ.IsRegular) (hτ : τ.IsRegular)
    (hκτ : Cardinal.lift.{v} κ < Cardinal.lift.{u} τ)
    (hX : HasKappaFilteredColimitsBelow X κ τ) (hX' : HasKappaFilteredColimitsBelow X' κ τ)
    (hY : HasKappaFilteredColimitsBelow Y κ τ)
    (hp : PreservesKappaFilteredColimitsBelow p κ τ) (hp' : PreservesKappaFilteredColimitsBelow p' κ τ) :
    ∃ (x : X _⦋0⦌) (x' : X' _⦋0⦌), Nonempty
      (HomotopyCategory.mk (p.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (p'.app (op ⦋0⦌) x')) := by
  have hs := small_index hκ hκτ
  have hc (b : Fin 2) : HasCardinalLT (nerve (column (κ := κ) b)).N τ :=
    (hasCardinalLT_nonDegenerate_posetNerve_iff hτ.aleph0_le).2
      (hs.of_injective Subtype.val Subtype.val_injective)
  obtain ⟨c, hcr, hcl⟩ := hX (hc 0) (column_filtered hκ 0) D.even
  obtain ⟨c', hcr', hcl'⟩ := hX' (hc 1) (column_filtered hκ 1) D.odd
  obtain ⟨d, hdr, hdl⟩ := hY ((hasCardinalLT_nonDegenerate_posetNerve_iff hτ.aleph0_le).2 hs)
    (index_filtered hκ) D.all
  obtain ⟨e⟩ := compareColimit hp (cofinal_column hκ 0) (column_filtered hκ 0) (hc 0)
    c d hcl hdl (by rw [hcr, hdr]; exact D.even_eq)
  obtain ⟨e'⟩ := compareColimit hp' (cofinal_column hκ 1) (column_filtered hκ 1) (hc 1)
    c' d hcl' hdl (by rw [hcr', hdr]; exact D.odd_eq)
  exact ⟨coneVertex c, coneVertex c', ⟨e ≪≫ e'.symm⟩⟩

private theorem exists_full_diagram {κ : Cardinal.{u}} {X : Fin 2 → SSet.{u}} {Y : SSet.{u}}
    [Y.Quasicategory] {p : ∀ b, X b ⟶ Y} (hκ : κ.IsRegular)
    (hX : ∀ b, IsKappaFiltered (X b) κ) (hp : ∀ b, IsKappaCofinal (p b) κ)
    (hp' : ∀ b, IsWeaklyCofinal (p b)) :
    Nonempty (DiagramOn X Y p (Set.univ : Set (Index κ))) := by
  classical
  obtain ⟨⟨V, D⟩, hD⟩ := maximal_partialDiagram (κ := κ) (p := p)
  have hV : (V : Set (Index κ)) = Set.univ := by
    by_contra hn
    let W : Set (Index κ) := {a | a ∉ V}
    have hW : W.Nonempty := by
      by_contra hempty
      apply hn
      apply Set.eq_univ_of_forall
      intro a
      by_contra ha
      exact hempty ⟨a, ha⟩
    let a := wellFounded_lt.min W hW
    have ha : a ∉ V := wellFounded_lt.min_mem W hW
    have he : V = LowerSet.Iio a := by
      apply SetLike.coe_injective
      ext j
      constructor
      · intro hj
        exact lt_of_not_ge (fun h ↦ ha (V.lower' h hj))
      · intro hj
        by_contra hj'
        exact wellFounded_lt.not_lt_min W (show j ∈ W from hj') hj
    have enlarge (b : Index κ) (U : LowerSet (Index κ)) (F : DiagramOn X Y p (U : Set (Index κ)))
        (hb : U = LowerSet.Iio b) :
        ∃ G : PartialDiagram X Y p, PartialDiagram.mk U F ≤ G ∧ b ∈ G.vertices := by
      subst U
      obtain ⟨E, hE⟩ := F.extend_at hκ hX hp hp' b
      refine ⟨⟨LowerSet.Iic b, E⟩, hE, ?_⟩
      change b ≤ b
      exact le_rfl
    obtain ⟨G, hG, haG⟩ := enlarge a V D he
    exact ha ((show G.diagram.Extends D from hD hG).subset haG)
  exact ⟨hV ▸ D⟩

private def columnCospan (X X' : SSet.{u}) : Fin 2 → SSet.{u} :=
  Fin.cases X (fun _ ↦ X')

private def cospanMaps {X X' Y : SSet.{u}} (p : X ⟶ Y) (p' : X' ⟶ Y) :
    ∀ b, columnCospan X X' b ⟶ Y :=
  Fin.cases p (fun _ ↦ p')

private def DiagramOn.toAlternating {κ : Cardinal.{u}} {X X' Y : SSet.{u}} {p : X ⟶ Y} {p' : X' ⟶ Y}
    (D : DiagramOn (columnCospan X X') Y (cospanMaps p p') (Set.univ : Set (Index κ))) :
    AlternatingDiagram (κ := κ) p p' := by
  let f : Index κ → (Set.univ : Set (Index κ)) := fun a ↦ ⟨a, trivial⟩
  let u : nerve (Index κ) ⟶ nerve (Set.univ : Set (Index κ)) :=
    nerveMap ((show Monotone f from fun _ _ h ↦ h).functor)
  let v (b : Fin 2) : nerve (column (κ := κ) b) ⟶ nerve (Set.univ ∩ column b : Set (Index κ)) :=
    subsetMap (fun _ hx ↦ ⟨trivial, hx⟩)
  have he (b : Fin 2) : v b ≫ subsetMap Set.inter_subset_left = nerveSubsetInclusion (column b) ≫ u := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    refine ComposableArrows.ext (fun i ↦ Subtype.ext ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    change (x.obj i).val = (f ((nerveSubsetInclusion (column b)).app d x |>.obj i)).val
    rw [nerveSubsetInclusion_app_obj]
  have h (b : Fin 2) : (v b ≫ D.side b) ≫ cospanMaps p p' b =
      nerveSubsetInclusion (column b) ≫ u ≫ D.all := by
    rw [Category.assoc, ← D.comm, ← Category.assoc, he, Category.assoc]
  exact ⟨v 0 ≫ D.side 0, v 1 ≫ D.side 1, u ≫ D.all, h 0, h 1⟩

end

end KappaCofinalCommonImage

/-- **HTT Lemma 5.4.6.3.** For regular `κ < τ`, two κ-cofinal functors out of
κ-filtered quasicategories with τ-small κ-filtered colimits have equivalent
objects in their images, provided they preserve those colimits in the
κ-filtered common target. -/
theorem exists_equivalent_images_of_isKappaCofinal {κ : Cardinal.{u}} {τ : Cardinal.{v}}
    {X X' Y : SSet.{u}} {p : X ⟶ Y} {p' : X' ⟶ Y}
    (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : Cardinal.lift.{v} κ < Cardinal.lift.{u} τ)
    (hX : IsKappaFiltered X κ) (hX' : IsKappaFiltered X' κ) (hY : IsKappaFiltered Y κ)
    (hcolimX : HasKappaFilteredColimitsBelow X κ τ) (hcolimX' : HasKappaFilteredColimitsBelow X' κ τ)
    (hcolimY : HasKappaFilteredColimitsBelow Y κ τ)
    (hpres : PreservesKappaFilteredColimitsBelow p κ τ)
    (hpres' : PreservesKappaFilteredColimitsBelow p' κ τ)
    (hp : IsKappaCofinal p κ) (hp' : IsKappaCofinal p' κ) :
    ∃ (x : X _⦋0⦌) (x' : X' _⦋0⦌), Nonempty
      (HomotopyCategory.mk (p.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (p'.app (op ⦋0⦌) x')) := by
  open KappaCofinalCommonImage in
  let : Y.Quasicategory := hY.1
  have hf (b : Fin 2) : IsKappaFiltered (columnCospan X X' b) κ := Fin.cases hX (fun _ ↦ hX') b
  have hc (b : Fin 2) : IsKappaCofinal (cospanMaps p p' b) κ := Fin.cases hp (fun _ ↦ hp') b
  obtain ⟨D⟩ := exists_full_diagram hκ hf hc (fun b ↦ weaklyCofinal_of_kappaCofinal (hc b) (hf b) hY)
  exact D.toAlternating.commonImage hκ hτ hκτ hcolimX hcolimX' hcolimY hpres hpres'

end HigherToposTheory
