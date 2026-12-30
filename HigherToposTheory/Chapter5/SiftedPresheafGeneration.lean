module

public import HigherToposTheory.Chapter5.ProductPreservingLocalization
public import HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
import all HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
import all HigherToposTheory.Chapter5.ProductPreservingLocalization
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter2.NerveSourceLifts
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.PresheafSimplicialResolution
import all HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter5.SiftedSimplexCategory
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import LeanFormalizations.Quasicategories.FilteredUniverse
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
import all HigherToposTheory.Chapter6.CoequalizerSelfPullback

/-!
# Generation of product-preserving presheaves under filtered colimits and geometric realizations

[HTT Lemma 5.5.8.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=527), April 2017, printed
p. 509.

Let `C` be a small ∞-category with finite coproducts. HTT states the lemma for objects of `P_Σ(C)`
and simplicial objects of `Ind(C)`. We prove two forms.

* `productPreservingPresheafObjects_iff_exists_simplicialResolution`: a presheaf belongs to
  `P_Σ(C)` exactly when it is the colimit of a simplicial object whose terms are small filtered
  colimits of representable presheaves.
* `productPreservingPresheafObjects_le`: `P_Σ(C)` is the smallest full subcategory of the
  presheaves which contains the representable presheaves and is stable under small filtered
  colimits and geometric realizations.

Both use a reflector `L` onto `P_Σ(C)`. It preserves small sifted colimits and it carries a finite
coproduct of representable presheaves to a representable presheaf. So `L` carries a small coproduct
of representable presheaves to a filtered colimit of representable presheaves, and it carries the
simplicial resolution of HTT Lemma 5.5.8.13 to a simplicial object of the required form.

The Book defines `Ind(C)` by filteredness of the classified right fibration
(`HigherToposTheory.indObjects`). That its objects are the small filtered colimits of representable
presheaves is HTT Corollary 5.3.5.4, which is not proved here. We therefore use the second
description, `IsFilteredColimitOfRepresentables`. The module
`HigherToposTheory.Chapter5.IndObjectResolutions` identifies the two descriptions and states the
lemma for simplicial objects of `Ind(C)`.

The first section has general lemmas on colimit cones: the apex of a colimit cone depends, up to
isomorphism, only on the homotopy class of the base, and it can be replaced by any isomorphic
object.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ## Colimit cones and full subcategories -/

/-- Homotopic maps agree on vertices up to isomorphism. -/
theorem AreHomotopic.nonempty_vertex_iso {K X : SSet.{v}} {f g : K ⟶ X}
    (h : AreHomotopic f g) (k : K _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) k) ≅
      HomotopyCategory.mk (g.app (op ⦋0⦌) k)) := by
  obtain ⟨e⟩ := h
  have hv (f : K ⟶ X) : (evalAtVertex k X).app (op ⦋0⦌)
      ((functorSimplicialSetVertexEquiv K X).symm f) = f.app (op ⦋0⦌) k := by
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact evalAtVertex_app_functionSpaceVertexEquiv f k
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (hv f).symm) ≪≫
    (mapHomotopyCategory (evalAtVertex k X)).mapIso e ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hv g))⟩

/-- The apexes of two colimit cones with homotopic bases are isomorphic. -/
theorem IsColimitDiagram.nonempty_apex_iso {K X : SSet.{v}} [X.Quasicategory]
    {q r : simplicialRightCone K ⟶ X} (hq : IsColimitDiagram q) (hr : IsColimitDiagram r)
    (h : AreHomotopic (simplicialRightConeDiagram.app K ≫ q)
      (simplicialRightConeDiagram.app K ≫ r)) :
    Nonempty (HomotopyCategory.mk (colimitConeApex q) ≅
      HomotopyCategory.mk (colimitConeApex r)) := by
  have : Mono (simplicialRightConeDiagram.app K) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  obtain ⟨q', hq', hqq⟩ := exists_homotopic_extension (simplicialRightConeDiagram.app K) q h
  obtain ⟨e⟩ := isomorphic_colimitConeApex_of_same_base
    ((isColimitDiagram_iff_of_areHomotopic hqq).1 hq) hr hq'
  obtain ⟨e'⟩ := hqq.nonempty_vertex_iso (simplicialRightConeVertex K)
  exact ⟨eqToIso (congrArg _ (cone_apex q)) ≪≫ e' ≪≫ eqToIso (congrArg _ (cone_apex q').symm) ≪≫ e⟩

/-- Stability under colimits of a shape, stated for cones. -/
theorem stableUnderColimitsOfShape_iff {X : SSet.{v}} {Q : ObjectProperty X.HomotopyCategory}
    {K : SSet.{v}} : StableUnderColimitsOfShape Q K ↔
      ∀ q : simplicialRightCone K ⟶ X, IsColimitDiagram q → (∀ k, Q (HomotopyCategory.mk
        ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) →
          Q (HomotopyCategory.mk (colimitConeApex q)) := by
  constructor
  · intro h q hq hk
    let p := simplicialRightConeDiagram.app K ≫ q
    let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
    have hc : (simplicialUndercategoryVertexEquiv p c).val = q :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have := h p (range_le_fullSubcategory_of_vertices _ _ hk) c
      ((isInfinityColimit_iff_isColimitDiagram p c).2 (hc.symm ▸ hq))
    refine (congrArg (fun x ↦ Q (HomotopyCategory.mk x)) ?_).mp this
    exact (vertex_apex p c).symm.trans (congrArg _ hc)
  · intro h p hp c hc
    refine (congrArg (fun x ↦ Q (HomotopyCategory.mk x)) (vertex_apex p c)).mp ?_
    refine h _ ((isInfinityColimit_iff_isColimitDiagram p c).1 hc) fun k ↦ ?_
    have hb : simplicialRightConeDiagram.app K ≫ (simplicialUndercategoryVertexEquiv p c).val = p :=
      (simplicialUndercategoryVertexEquiv p c).property
    rw [hb]
    exact (mem_fullSubcategory_obj_zero _ _).1 (hp _ ⟨k, rfl⟩)

/-- The point is filtered. -/
theorem isKappaFiltered_point {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaFiltered (Δ[0] : SSet.{v}) κ :=
  ⟨inferInstance, hκ, fun _ _ _ ↦ ⟨stdSimplex.isTerminalObj₀.from _,
    stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩

/-- A class of objects which is stable under small filtered colimits is stable under
isomorphism. -/
theorem prop_of_iso_of_filtered {X : SSet.{v}} [X.Quasicategory]
    {Q : ObjectProperty X.HomotopyCategory}
    (h : StableUnderColimitsOfShape Q (Δ[0] : SSet.{v})) {x y : X.HomotopyCategory} (e : x ≅ y)
    (hx : Q x) : Q y :=
  stable_of_iso_apex Q h (x := HomotopyCategory.objEquiv x) (y := HomotopyCategory.objEquiv y) e hx

/-- The inclusion of a full subcategory followed by a left adjoint is homotopic to the identity. -/
theorem areHomotopic_ι_comp_reflector {X : SSet.{v}} [X.Quasicategory]
    {Q : ObjectProperty X.HomotopyCategory} {L : X ⟶ (fullSubcategory X Q : SSet.{v})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory X Q).ι) :
    AreHomotopic ((fullSubcategory X Q).ι ≫ L) (𝟙 _) := by
  let D : SSet.{v} := fullSubcategory X Q
  let : D.Quasicategory := fullSubcategory_quasicategory _
  let : D.op.Quasicategory := quasicategory_op
  let : X.op.Quasicategory := quasicategory_op
  let : (opFunctor.obj X).Quasicategory := quasicategory_op
  let : (opFunctor.obj D).Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL.op
  have h := η.isEquivalenceCylinder_whisker_opCounit hη (isFullyFaithful_fullSubcategory_ι Q) (𝟙 D)
  have hIso := functionSpaceIsoClass_eq_of_cylinder _ fun t ↦
    (isIso_homMk_iff_nonempty_invStruct _).1
      ((EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff _).1 h t)
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ?_
  have h₀ : ι₀ ≫ (𝟙 D ▷ (Δ[1] : SSet.{v})) ≫ η.opCounit.h = (fullSubcategory X Q).ι ≫ L := by
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp, η.opCounit.h₀]
  have h₁ : ι₁ ≫ (𝟙 D ▷ (Δ[1] : SSet.{v})) ≫ η.opCounit.h = 𝟙 D := by
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp, η.opCounit.h₁]
  rwa [h₀, h₁] at hIso

/-- Every morphism of the homotopy category is the class of an edge. This repeats a private lemma
of `HigherToposTheory.Chapter7.LeftAdjointableSquares`, which is later in the import order. -/
private theorem exists_homMk_eq {X : SSet.{v}} [X.Quasicategory] {x y : X _⦋0⦌}
    (g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    ∃ e : X.Edge x y, HomotopyCategory.homMk e = g := by
  suffices h : ∀ {a b : X.HomotopyCategory} (m : a ⟶ b),
      ∃ e : X.Edge (HomotopyCategory.objEquiv a) (HomotopyCategory.objEquiv b),
        HomotopyCategory.homMk e = m from h g
  intro a b m
  induction m using SSet.HomotopyCategory.hom_rec with
  | homMk e => exact ⟨e, rfl⟩
  | comp m₁ m₂ hm₁ hm₂ =>
    obtain ⟨e₁, rfl⟩ := hm₁
    obtain ⟨e₂, rfl⟩ := hm₂
    obtain ⟨⟨p, hp⟩⟩ := Truncated.Quasicategory₂.fill21 e₁.toTruncated e₂.toTruncated
    exact ⟨Edge.ofTruncated p,
      (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.ofTruncated hp)).symm⟩

/-- The apex of a colimit cone can be replaced by any isomorphic object, with the same base. -/
theorem IsColimitDiagram.exists_apex_eq {K X : SSet.{v}} [X.Quasicategory]
    {q : simplicialRightCone K ⟶ X} (hq : IsColimitDiagram q) {y : X _⦋0⦌}
    (e : HomotopyCategory.mk (colimitConeApex q) ≅ HomotopyCategory.mk y) :
    ∃ q' : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ q' = simplicialRightConeDiagram.app K ≫ q ∧
        IsColimitDiagram q' ∧ colimitConeApex q' = y := by
  let d := simplicialRightConeDiagram.app K ≫ q
  let c := (simplicialUndercategoryVertexEquiv d).symm ⟨q, rfl⟩
  have hcq : (simplicialUndercategoryVertexEquiv d c).val = q :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  let π := simplicialUndercategoryProjection d
  have hc : colimitConeApex q = π.app (op ⦋0⦌) c :=
    (congrArg colimitConeApex hcq).symm.trans (vertex_apex d c)
  obtain ⟨f, hf⟩ : ∃ f : SSet.Edge (π.app (op ⦋0⦌) c) y,
      IsIso (HomotopyCategory.homMk f) := by
    rw [← hc]
    obtain ⟨f, hf⟩ := exists_homMk_eq e.hom
    exact ⟨f, hf ▸ inferInstance⟩
  have hπ := isLeftFibration_simplicialUndercategoryProjection d
  let : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  obtain ⟨c', g, hy, hg⟩ := exists_edge_lift_of_sourceHorn π (hπ 0 0 (by decide)) f
  subst hy
  have hiso : IsIso (HomotopyCategory.homMk g) := by
    refine isIso_homMk_of_isLeftFibration π hπ g ?_
    rw [← hg] at hf
    exact hf
  have hcc : IsInfinityColimit d c' := (isInfinityColimit_iff_isHInitial d c').2
    ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (asIso (HomotopyCategory.homMk g))).1
      ((isInfinityColimit_iff_isHInitial d c).1 hq))
  exact ⟨_, (simplicialUndercategoryVertexEquiv d c').property,
    (isInfinityColimit_iff_isColimitDiagram d c').1 hcc, vertex_apex d c'⟩

/-- A diagram whose values are isomorphic to values of a fully faithful functor factors through
this functor up to homotopy. -/
theorem exists_areHomotopic_comp_of_forall_iso {K A X : SSet.{v}} [A.Quasicategory]
    [X.Quasicategory] {f : A ⟶ X} (hf : SimplicialMap.IsFullyFaithful f) (g : K ⟶ X)
    (h : ∀ k : K _⦋0⦌, ∃ a : A _⦋0⦌, Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) a) ≅
      HomotopyCategory.mk (g.app (op ⦋0⦌) k))) :
    ∃ g' : K ⟶ A, AreHomotopic (g' ≫ f) g := by
  let E := essentialImageSubcategory f
  let j := toEssentialImage f
  have hj := toEssentialImage_isCategoricalEquivalence f hf
  let g₀ : K ⟶ (E : SSet.{v}) := Subcomplex.lift g
    (range_le_fullSubcategory_of_vertices _ g fun k ↦ by
      obtain ⟨a, ⟨e⟩⟩ := h k
      exact ⟨HomotopyCategory.mk a, ⟨e⟩⟩)
  obtain ⟨z, hz⟩ := ((categoricalEquivalences_iff_postcomposition j).1
    hj.categoricalEquivalences K).surjective (functionSpaceIsoClass g₀)
  obtain ⟨g', rfl⟩ := functionSpaceIsoClass_surjective K A z
  rw [post_functionSpaceIsoClass] at hz
  refine ⟨g', ?_⟩
  have := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hz).comp_right E.ι
  rwa [Category.assoc, toEssentialImage_ι, Subcomplex.lift_ι] at this

/-! ## Generation of `P_Σ(C)` -/

variable {C : SSet.{u}} [C.Quasicategory]

/-- A reflector onto `P_Σ(C)` carries a finite coproduct of representable presheaves to a
representable presheaf. -/
private theorem reflector_finiteCoproduct
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u})
    {L : printedPresheaves C ⟶ (productPreservingPresheaves C : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (productPreservingPresheaves C).ι)
    {A : Type (u + 1)} [Finite A] (d : nerve (Discrete A) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C)
    {t : simplicialRightCone (nerve (Discrete A)) ⟶ printedPresheaves C}
    (ht : IsColimitDiagram t)
    (h : simplicialRightConeDiagram.app _ ≫ t = d ≫ printedYonedaEmbedding C) :
    ∃ c, Nonempty (HomotopyCategory.mk ((printedYonedaEmbedding C).app (op ⦋0⦌) c) ≅
      HomotopyCategory.mk ((L ≫ (productPreservingPresheaves C).ι).app (op ⦋0⦌)
        (colimitConeApex t))) := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  let : (productPreservingPresheaves C : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let i := (productPreservingPresheaves C).ι
  obtain ⟨q, hq, hcol⟩ := ProductPreservingLocalization.exists_isCoproductDiagram_lift hC d
  have hq' : IsColimitDiagram (q ≫ productPreservingYoneda C) :=
    isCoproductDiagram_productPreservingYoneda hcol
  have ht' : IsColimitDiagram (t ≫ L) := hL.isColimitDiagram_comp t ht
  have hb : AreHomotopic (simplicialRightConeDiagram.app _ ≫ q ≫ productPreservingYoneda C)
      (simplicialRightConeDiagram.app _ ≫ t ≫ L) := by
    rw [reassoc_of% hq, reassoc_of% h, ← productPreservingYoneda_ι]
    have := (areHomotopic_ι_comp_reflector hL).comp_left (d ≫ productPreservingYoneda C)
    rw [Category.comp_id] at this
    simpa only [Category.assoc] using this.symm
  obtain ⟨e⟩ := hq'.nonempty_apex_iso ht' hb
  refine ⟨colimitConeApex q, ⟨?_⟩⟩
  have h₁ : (printedYonedaEmbedding C).app (op ⦋0⦌) (colimitConeApex q) =
      i.app (op ⦋0⦌) (colimitConeApex (q ≫ productPreservingYoneda C)) := by
    rw [← productPreservingYoneda_ι]
    exact congrArg (i.app (op ⦋0⦌)) (SSet.yonedaEquiv_comp _ _).symm
  have h₂ : (L ≫ i).app (op ⦋0⦌) (colimitConeApex t) =
      i.app (op ⦋0⦌) (colimitConeApex (t ≫ L)) :=
    congrArg (i.app (op ⦋0⦌)) (SSet.yonedaEquiv_comp _ _).symm
  exact eqToIso (congrArg _ h₁) ≪≫ (mapHomotopyCategory i).mapIso e ≪≫
    eqToIso (congrArg HomotopyCategory.mk h₂.symm : HomotopyCategory.mk
      (i.app (op ⦋0⦌) (colimitConeApex (t ≫ L))) = _)

omit [C.Quasicategory] in
/-- A reflector onto `P_Σ(C)` fixes the objects of `P_Σ(C)`, up to isomorphism. -/
private theorem reflector_fixed
    {L : printedPresheaves C ⟶ (productPreservingPresheaves C : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (productPreservingPresheaves C).ι)
    {x : (printedPresheaves C) _⦋0⦌}
    (hx : productPreservingPresheafObjects C (HomotopyCategory.mk x)) :
    Nonempty (HomotopyCategory.mk ((L ≫ (productPreservingPresheaves C).ι).app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk x) := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  let x' : (productPreservingPresheaves C : SSet.{u + 1}) _⦋0⦌ :=
    ⟨x, (mem_fullSubcategory_obj_zero _ _).2 hx⟩
  exact ((areHomotopic_ι_comp_reflector hL).comp_right
    (productPreservingPresheaves C).ι).nonempty_vertex_iso x'

/-- **`P_Σ(C)` is generated by the representable presheaves.** Let `C` be a small ∞-category with
finite coproducts. Every full subcategory of the presheaves on `C` which contains the
representable presheaves and is stable under small filtered colimits and geometric realizations
contains `P_Σ(C)`. Since `P_Σ(C)` has these three properties, it is the smallest such
subcategory. This is the form in which HTT uses Lemma 5.5.8.14. -/
theorem productPreservingPresheafObjects_le
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u})
    {Q : ObjectProperty (printedPresheaves C).HomotopyCategory}
    (hrep : ∀ c, Q (HomotopyCategory.mk ((printedYonedaEmbedding C).app (op ⦋0⦌) c)))
    (hfilt : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K],
      IsKappaFiltered K Cardinal.aleph0.{u} → StableUnderColimitsOfShape Q K)
    (hreal : StableUnderColimitsOfShape Q (simplexCategoryNerve.{u + 1}).op) :
    productPreservingPresheafObjects C ≤ Q := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  obtain ⟨L, hL⟩ := isReflectiveSubcategory_productPreservingPresheafObjects hC
  let R := L ≫ (productPreservingPresheaves C).ι
  have hpt : StableUnderColimitsOfShape Q (Δ[0] : SSet.{u + 1}) :=
    hfilt _ (isKappaFiltered_point Cardinal.isRegular_aleph0)
  have hΔ : IsSifted (simplexCategoryNerve.{u + 1}).op := isSifted_op_nerve_asSmall_simplexCategory
  have := ProductPreservingLocalization.small_simplexCategoryNerve_op.{u}
  have step {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsSifted K)
      (hQ : StableUnderColimitsOfShape Q K) (q : simplicialRightCone K ⟶ printedPresheaves C)
      (hq : IsColimitDiagram q) (h : ∀ k, Q (HomotopyCategory.mk (R.app (op ⦋0⦌)
        ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k)))) :
      Q (HomotopyCategory.mk (R.app (op ⦋0⦌) (colimitConeApex q))) := by
    have := stableUnderColimitsOfShape_iff.1 hQ (q ≫ R)
      (isColimitDiagram_comp_productPreservingReflector hL hK hq) h
    rwa [show colimitConeApex (q ≫ R) = R.app (op ⦋0⦌) (colimitConeApex q) from
      SSet.yonedaEquiv_comp _ _] at this
  intro x hx
  have key := ProductPreservingLocalization.of_printedPresheaf
    (T := fun x ↦ Q (HomotopyCategory.mk (R.app (op ⦋0⦌) (HomotopyCategory.objEquiv x))))
    (fun hK q hq h ↦ step hK.isSifted (hfilt _ hK) q hq h) (fun q hq h ↦ step hΔ hreal q hq h)
    (fun d t ht h ↦ by
      obtain ⟨c, ⟨e⟩⟩ := reflector_finiteCoproduct hC hL d ht h
      exact prop_of_iso_of_filtered hpt e (hrep c)) (HomotopyCategory.objEquiv x)
  obtain ⟨e⟩ := reflector_fixed hL (x := HomotopyCategory.objEquiv x) hx
  exact prop_of_iso_of_filtered hpt e key

/-- A presheaf on `C` is a small filtered colimit of representable presheaves if it is the apex of
a colimit cone over the composite of a small filtered diagram in `C` with the Yoneda embedding.
These are the objects of `Ind(C)` by HTT Corollary 5.3.5.4. -/
@[expose] def IsFilteredColimitOfRepresentables (C : SSet.{u})
    (x : (printedPresheaves C) _⦋0⦌) : Prop :=
  ∃ (K : SSet.{u + 1}) (d : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C)
    (q : simplicialRightCone K ⟶ printedPresheaves C), FunctorToTypes.Small.{u} K ∧
      IsKappaFiltered K Cardinal.aleph0.{u} ∧ IsColimitDiagram q ∧
        simplicialRightConeDiagram.app K ≫ q = d ≫ printedYonedaEmbedding C ∧
          colimitConeApex q = x

/-- A colimit of a small filtered diagram whose values are isomorphic to representable presheaves
is a filtered colimit of representable presheaves. -/
private theorem isFilteredColimitOfRepresentables_of_iso {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K Cardinal.aleph0.{u})
    {q : simplicialRightCone K ⟶ printedPresheaves C} (hq : IsColimitDiagram q)
    (h : ∀ k, ∃ c, Nonempty (HomotopyCategory.mk ((printedYonedaEmbedding C).app (op ⦋0⦌) c) ≅
      HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k)))
    {x : (printedPresheaves C) _⦋0⦌}
    (e : HomotopyCategory.mk (colimitConeApex q) ≅ HomotopyCategory.mk x) :
    IsFilteredColimitOfRepresentables C x := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  obtain ⟨d, hd⟩ := exists_areHomotopic_comp_of_forall_iso
    (printedYonedaEmbedding_isFullyFaithful C) _ h
  have : Mono (simplicialRightConeDiagram.app K) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  obtain ⟨r, hr, hqr⟩ := exists_homotopic_extension (simplicialRightConeDiagram.app K) q hd.symm
  have hrc := (isColimitDiagram_iff_of_areHomotopic hqr).1 hq
  obtain ⟨e'⟩ := hrc.nonempty_apex_iso hq (hqr.symm.comp_left _)
  obtain ⟨r', hr', hrc', hx⟩ := hrc.exists_apex_eq (e' ≪≫ e)
  exact ⟨K, d, r', inferInstance, hK, hrc', hr'.trans hr, hx⟩

/-- **HTT Lemma 5.5.8.14.** Let `C` be a small ∞-category with finite coproducts. A presheaf on `C`
belongs to `P_Σ(C)` exactly when it is the colimit, in the presheaves on `C`, of a simplicial
object all of whose terms belong to `Ind(C)`, that is, are small filtered colimits of
representable presheaves. -/
theorem productPreservingPresheafObjects_iff_exists_simplicialResolution
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u}) (x : (printedPresheaves C) _⦋0⦌) :
    productPreservingPresheafObjects C (HomotopyCategory.mk x) ↔
      ∃ q : simplicialRightCone (simplexCategoryNerve.{u + 1}).op ⟶ printedPresheaves C,
        IsColimitDiagram q ∧ colimitConeApex q = x ∧ ∀ n, IsFilteredColimitOfRepresentables C
          ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) n) := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  have hΔ : IsSifted (simplexCategoryNerve.{u + 1}).op := isSifted_op_nerve_asSmall_simplexCategory
  have := ProductPreservingLocalization.small_simplexCategoryNerve_op.{u}
  constructor
  · intro hx
    obtain ⟨L, hL⟩ := isReflectiveSubcategory_productPreservingPresheafObjects hC
    let R := L ≫ (productPreservingPresheaves C).ι
    have hR {K : SSet.{u + 1}} (q : simplicialRightCone K ⟶ printedPresheaves C) :
        colimitConeApex (q ≫ R) = R.app (op ⦋0⦌) (colimitConeApex q) := SSet.yonedaEquiv_comp _ _
    obtain ⟨r⟩ := PresheafSimplicialResolution.exists_printedPresheaf_simplicialResolution C x
    have hrx : colimitConeApex r.cone = x :=
      (congrArg SSet.yonedaEquiv r.apex).trans (SSet.yonedaEquiv_const _)
    obtain ⟨e⟩ := reflector_fixed hL hx
    obtain ⟨q, hqr, hq, hqx⟩ := (isColimitDiagram_comp_productPreservingReflector hL hΔ
      r.isColimit).exists_apex_eq (eqToIso (congrArg HomotopyCategory.mk
        ((hR r.cone).trans (congrArg _ hrx))) ≪≫ e)
    refine ⟨q, hq, hqx, fun k ↦ ?_⟩
    rw [hqr]
    obtain ⟨n, rfl⟩ := ProductPreservingLocalization.exists_degreeVertex_eq k
    obtain ⟨I, _, a, c, hc, hcx, hcol⟩ := r.degreeCoproduct n
    have hv := (congrArg SSet.yonedaEquiv hcx).trans (SSet.yonedaEquiv_const _)
    obtain ⟨K, b, _, hK, hb, hbc, hvb⟩ :=
      ProductPreservingLocalization.exists_filteredColimit_of_smallCoproduct_printedYoneda a hcol hc
    refine isFilteredColimitOfRepresentables_of_iso hK
      (isColimitDiagram_comp_productPreservingReflector hL hK.isSifted hb) (fun k ↦ ?_)
      (eqToIso (congrArg HomotopyCategory.mk
        ((hR b).trans (congrArg (R.app (op ⦋0⦌)) (hbc.trans hv)))))
    obtain ⟨A, _, d, s, hs, hsd, hk⟩ := hvb k
    obtain ⟨c, ⟨e⟩⟩ := reflector_finiteCoproduct hC hL d hs hsd
    exact ⟨c, ⟨e ≪≫ eqToIso (congrArg (fun x ↦ HomotopyCategory.mk (R.app (op ⦋0⦌) x)) hk.symm)⟩⟩
  · rintro ⟨q, hq, rfl, h⟩
    refine productPreservingPresheafObjects_colimitConeApex hΔ.1 hΔ.2 hq fun k ↦ ?_
    obtain ⟨K, d, r, _, hK, hr, hrd, hk⟩ := h k
    rw [← hk]
    refine productPreservingPresheafObjects_colimitConeApex hK.isSifted.1 hK.isSifted.2 hr
      fun k ↦ ?_
    rw [hrd]
    exact productPreservingPresheafObjects_printedYoneda _

end

end HigherToposTheory
