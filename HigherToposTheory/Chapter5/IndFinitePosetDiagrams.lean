module

public import HigherToposTheory.Chapter4.PointedMappingFiberComparison
public import HigherToposTheory.Chapter5.CompactYonedaInInd
public import HigherToposTheory.Chapter5.DiagramLinks
public import HigherToposTheory.Chapter5.IndFreeCocompletion
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter5.CompactDiagramObjectsRelative
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter5.IndYonedaColimits
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.ContinuousFunctorLimits
import all HigherToposTheory.Chapter5.FreeCocompletionProperty
import all HigherToposTheory.Chapter5.FullyFaithfulPresheafFunctors
import all HigherToposTheory.Chapter5.IndKanExtension
import all HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import all HigherToposTheory.Chapter5.PresheafColimitAdjunction
import all HigherToposTheory.Chapter5.SiftedColimitPreservation

/-!
# Finite diagrams of Ind-objects

[HTT Proposition 5.3.5.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=428), April 2017,
printed p. 410.

Let `C` be a small `∞`-category, `κ` a regular cardinal and `A` a finite poset. The Yoneda embedding
`C ⟶ Ind_κ(C)` induces a functor `j' : Fun(N(A), C) ⟶ Fun(N(A), Ind_κ(C))`
(`indDiagramEmbedding`), which extends to a `κ`-continuous functor
`F : Ind_κ(Fun(N(A), C)) ⟶ Fun(N(A), Ind_κ(C))`. We show that `F` is an equivalence.

* `categoricalEquivalences_of_areHomotopic_indDiagramEmbedding`: every `κ`-continuous extension of
  `j'` is an equivalence.
* `exists_categoricalEquivalence_indObjects_diagrams`: such an extension exists.
* `isFreeCocompletion_indDiagramEmbedding`: so `j'` freely adjoins small `κ`-filtered colimits.
* `isSmallFilteredColimitOf_ihom_indYonedaEmbedding`: every diagram `N(A) ⟶ Ind_κ(C)` is a small
  `κ`-filtered colimit of diagrams `N(A) ⟶ C`.

The functor `j'` is fully faithful with `κ`-compact values, since a finite diagram of `κ`-compact
objects is `κ`-compact. Hence `F` is fully faithful. The last item gives essential surjectivity.

For the last item we show, as HTT does, that the slice of `Fun(N(A), C)` over a diagram `G` is
`κ`-filtered and that its evaluation at each `a` is cofinal in the slice of `C` over `G a`. HTT
constructs the required extensions one element of `A` at a time. Here the slices are identified with
spaces of sections of a cocartesian fibration over `N(A)`, and the induction on `A` is carried out
for sections (`isKappaFiltered_link_diagrams`, `isColimitDiagram_linkEvaluation_diagrams`).

The recognition of equivalences by compact objects is private here. It is the case of HTT
Proposition 5.3.5.11 needed for the proof, under the extra hypothesis that every object is one small
`κ`-filtered colimit of the given compact objects.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (functionSpaceDiagramPoint categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

open PointwiseKanExtension

noncomputable section

/-! ### Small filtered colimits of the values of a functor -/

section Presentations

/-- The object `x` is the colimit of a diagram `K ⟶ C ⟶ X` with `K` a `u`-small `κ`-filtered
`∞`-category. -/
@[expose] def IsSmallFilteredColimitOf {C X : SSet.{w}} (J : C ⟶ X) (κ : Cardinal.{v})
    (x : X _⦋0⦌) : Prop :=
  ∃ (K : SSet.{w}) (_ : FunctorToTypes.Small.{u} K) (d : K ⟶ C) (q : simplicialRightCone K ⟶ X),
    IsKappaFiltered K κ ∧ simplicialRightConeDiagram.app K ≫ q = d ≫ J ∧
      colimitConeApex q = x ∧ IsColimitDiagram q

variable {C X : SSet.{w}} {κ : Cardinal.{v}}

private theorem colimitConeApex_comp {K D : SSet.{w}} (q : simplicialRightCone K ⟶ X) (F : X ⟶ D) :
    colimitConeApex (q ≫ F) = F.app (op ⦋0⦌) (colimitConeApex q) :=
  (congrArg SSet.yonedaEquiv (Category.assoc (simplicialRightConePoint.app K) q F).symm).trans
    (SSet.yonedaEquiv_comp _ F)

/-- Transport along isomorphisms of the target. -/
theorem IsSmallFilteredColimitOf.of_isIso {J : C ⟶ X} {x : X _⦋0⦌}
    (h : IsSmallFilteredColimitOf.{u} J κ x) {C' X' : SSet.{w}} [X.Quasicategory] [X'.Quasicategory]
    {J' : C' ⟶ X'} (i : C ⟶ C') (m : X ⟶ X') [IsIso m] (w : J ≫ m = i ≫ J') :
    IsSmallFilteredColimitOf.{u} J' κ (m.app (op ⦋0⦌) x) := by
  obtain ⟨K, hK, d, q, hfilt, hd, rfl, hq⟩ := h
  refine ⟨K, hK, d ≫ i, q ≫ m, hfilt, ?_, colimitConeApex_comp q m, ?_⟩
  · exact (Category.assoc _ q m).symm.trans ((congrArg (· ≫ m) hd).trans (by simp only
      [Category.assoc, w]))
  · exact isColimitDiagram_postcomp_iso (asIso m) q hq

private theorem IsSmallFilteredColimitOf.of_iso {J : C ⟶ X} {C' X' : SSet.{w}} [X.Quasicategory]
    [X'.Quasicategory] {J' : C' ⟶ X'} (i : C ⟶ C') (m : X ≅ X') (w : J ≫ m.hom = i ≫ J')
    (y : X' _⦋0⦌) (h : IsSmallFilteredColimitOf.{u} J κ (m.inv.app (op ⦋0⦌) y)) :
    IsSmallFilteredColimitOf.{u} J' κ y := by
  have hy : m.hom.app (op ⦋0⦌) (m.inv.app (op ⦋0⦌) y) = y :=
    ConcreteCategory.congr_hom (congr_app m.inv_hom_id (op ⦋0⦌)) y
  have h' := h.of_isIso i m.hom w
  rwa [hy] at h'

/-- The same diagrams, indexed by an isomorphic category. -/
private theorem IsSmallFilteredColimitOf.precomp_iso {J : C ⟶ X} {C' : SSet.{w}} [X.Quasicategory]
    (f : C' ⟶ C) [IsIso f] {x : X _⦋0⦌} (h : IsSmallFilteredColimitOf.{u} J κ x) :
    IsSmallFilteredColimitOf.{u} (f ≫ J) κ x := by
  obtain ⟨K, hK, d, q, hfilt, hd, hx, hq⟩ := h
  exact ⟨K, hK, d ≫ inv f, q, hfilt, by rw [hd, Category.assoc, IsIso.inv_hom_id_assoc], hx, hq⟩

private theorem essentiallySmallSpace_iso {X Y : SSet.{w}} (i : X ≅ Y)
    (h : IsEssentiallySmallSpace.{u} X) : IsEssentiallySmallSpace.{u} Y := by
  obtain ⟨K, hs, hk, f, hf⟩ := h
  exact ⟨K, hs, hk, f ≫ i.hom, simplicialGeometricWeakEquivalences.comp_mem _ _ hf
    (simplicialGeometricWeakEquivalences.of_isIso i.hom)⟩

/-- The slice of an essentially small quasicategory over an object of a locally small one is
essentially small. -/
theorem isEssentiallySmallQuasicategory_relativeLink [C.Quasicategory] [X.Quasicategory]
    (J : C ⟶ X) (hC : IsEssentiallySmallQuasicategory.{u} C)
    (hX : ∀ x y : X _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) (x : X _⦋0⦌) :
    IsEssentiallySmallQuasicategory.{u} (relativeLink J (SSet.const x : Δ[0] ⟶ X)) := by
  let π := simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ X)
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection _
  refine isEssentiallySmallQuasicategory_of_rightFibration (q := linkProjection J (SSet.const x))
    ((isRightFibration_iff_rightFibrations _).2
      (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
        (IsPullback.of_hasPullback π J) ((isRightFibration_iff_rightFibrations π).1 hπ))) hC
    fun c ↦ ?_
  let a : (Δ[0] : SSet.{w}) ⟶ C := SSet.const c
  have pb := ((IsPullback.of_hasPullback (linkProjection J (SSet.const x)) a).flip.paste_vert
    (IsPullback.of_hasPullback π J).flip).flip
  have eq : a ≫ J = SSet.const (J.app (op ⦋0⦌) c) := SSet.const_comp c J
  rw [eq] at pb
  exact essentiallySmallSpace_iso (X := rightMappingSpace (J.app (op ⦋0⦌) c) x)
    pb.isoPullback.symm (hX _ x)

/-- If the slice of an essentially small quasicategory over `x` is `κ`-filtered with colimit `x`,
then `x` is a small `κ`-filtered colimit. -/
theorem IsSmallFilteredColimitOf.of_relativeLink [C.Quasicategory] [X.Quasicategory]
    (J : C ⟶ X) (hC : IsEssentiallySmallQuasicategory.{u} C)
    (hX : ∀ x y : X _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) (x : X _⦋0⦌)
    (hfilt : IsKappaFiltered (relativeLink J (SSet.const x : Δ[0] ⟶ X)) κ)
    (hcol : IsColimitDiagram (linkEvaluation J (SSet.const x : Δ[0] ⟶ X))) :
    IsSmallFilteredColimitOf.{u} J κ x := by
  obtain ⟨K, hK, _, f, hf⟩ := isEssentiallySmallQuasicategory_relativeLink J hC hX x
  have : (relativeLink J (SSet.const x : Δ[0] ⟶ X)).Quasicategory := hfilt.1
  refine ⟨K, hK, f ≫ linkProjection J _, simplicialRightConeFunctor.map f ≫ linkEvaluation J _,
    (isKappaFiltered_iff_of_categoricalEquivalence hf).2 hfilt, ?_, ?_, ?_⟩
  · have h := (reassoc_of% (simplicialRightConeDiagram.naturality f))
      (linkEvaluation J (SSet.const x))
    exact h.symm.trans
      ((congrArg (f ≫ ·) (linkEvaluation_inl J _)).trans (Category.assoc _ _ _).symm)
  · have h : simplicialRightConePoint.app K ≫ simplicialRightConeFunctor.map f ≫
        linkEvaluation J (SSet.const x) = SSet.const x := by
      have h := (reassoc_of% (simplicialRightConePoint.naturality f))
        (linkEvaluation J (SSet.const x))
      exact h.symm.trans ((Category.id_comp _).trans (linkEvaluation_inr J _))
    exact (congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const x)
  · exact (isColimitDiagram_restrict_iff (isCofinal_of_isCategoricalEquivalence
      (.of_categoricalEquivalences _ hf)) _).1 hcol

end Presentations

/-! ### Recognition of equivalences -/

section Recognition

local notation "W" => simplicialGeometricWeakEquivalences
local notation "mapR" => LeanFormalizations.Quasicategories.rightMappingSpaceMap

variable {S P D : SSet.{w}} [S.Quasicategory] [P.Quasicategory] [D.Quasicategory]
  {κ : Cardinal.{v}} {j : S ⟶ P} {F : P ⟶ D}

omit [S.Quasicategory] in
private theorem geometric_of_isFullyFaithful [S.Quasicategory] {F : S ⟶ D}
    (hF : SimplicialMap.IsFullyFaithful F)
    (x y : S _⦋0⦌) : W (mapR F x y) :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap F).1
      hF x y)

private theorem isFullyFaithful_of_geometric (h : ∀ x y : P _⦋0⦌, W (mapR F x y)) :
    SimplicialMap.IsFullyFaithful F :=
  (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap F).2
    fun x y ↦ by
      let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
      let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
        (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)
      exact (geometric_iff_homotopyInverse _).1 (h x y)

/-- Let every object of `P` be a small `κ`-filtered colimit of objects `j s`, and let `F` be
`κ`-continuous. If `j` and `j ≫ F` are fully faithful with `κ`-compact values, then `F` is fully
faithful. -/
private theorem isFullyFaithful_of_compact_generation
    (hgen : ∀ x, IsSmallFilteredColimitOf.{u} j κ x) (hF : IsSmallKappaContinuous.{w, v, u} F κ)
    (hj : SimplicialMap.IsFullyFaithful j) (hjF : SimplicialMap.IsFullyFaithful (j ≫ F))
    (h : ∀ s, IsKappaCompactObject.{w, v, u} κ (j.app (op ⦋0⦌) s))
    (h' : ∀ s, IsKappaCompactObject.{w, v, u} κ ((j ≫ F).app (op ⦋0⦌) s)) :
    SimplicialMap.IsFullyFaithful F := by
  have h₀ (s t : S _⦋0⦌) : W (mapR F (j.app (op ⦋0⦌) s) (j.app (op ⦋0⦌) t)) := by
    have h₁ := geometric_of_isFullyFaithful hj s t
    have h₂ := geometric_of_isFullyFaithful hjF s t
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at h₂
    exact (geometric_iff_of_square (b := 𝟙 _) (Category.comp_id _) h₁
      (simplicialGeometricWeakEquivalences.id_mem _)).1 h₂
  have h₁ (s : S _⦋0⦌) (y : P _⦋0⦌) : W (mapR F (j.app (op ⦋0⦌) s) y) := by
    obtain ⟨K, _, d, q, hK, hd, rfl, hq⟩ := hgen y
    refine geometric_rightMappingSpaceMap_of_compact_colimit F q _
      ((fixedSource_colimit_lift_iff _ q).1 ((h s).2 hK q hq))
      ((fixedSource_colimit_lift_iff _ (q ≫ F)).1
        ((h' s).2 hK _ (hF.preserves_colimit hK q hq))) fun k ↦ ?_
    rw [hd]
    exact h₀ s _
  refine isFullyFaithful_of_geometric fun x y ↦ ?_
  obtain ⟨K, _, d, q, hK, hd, rfl, hq⟩ := hgen x
  refine geometric_rightMappingSpaceMap_of_colimit F q y hq (hF.preserves_colimit hK q hq)
    fun k ↦ ?_
  rw [hd]
  exact h₁ _ y

private theorem nonempty_vertex_iso {K X : SSet.{w}} {f g : K ⟶ X} (h : AreHomotopic f g)
    (k : K _⦋0⦌) : Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) k) ≅
      HomotopyCategory.mk (g.app (op ⦋0⦌) k)) := by
  obtain ⟨e⟩ := h
  have hv (f : K ⟶ X) : (evalAtVertex k X).app (op ⦋0⦌)
      ((functorSimplicialSetVertexEquiv K X).symm f) = f.app (op ⦋0⦌) k := by
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact evalAtVertex_app_functionSpaceVertexEquiv f k
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (hv f).symm) ≪≫
    (mapHomotopyCategory (evalAtVertex k X)).mapIso e ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hv g))⟩

/-- Colimits of homotopic diagrams are isomorphic. -/
private theorem nonempty_iso_of_homotopic_base {K X : SSet.{w}} [X.Quasicategory]
    {q r : simplicialRightCone K ⟶ X} (hq : IsColimitDiagram q) (hr : IsColimitDiagram r)
    (h : AreHomotopic (simplicialRightConeDiagram.app K ≫ q)
      (simplicialRightConeDiagram.app K ≫ r)) :
    Nonempty (HomotopyCategory.mk (colimitConeApex q) ≅
      HomotopyCategory.mk (colimitConeApex r)) := by
  have : Mono (simplicialRightConeDiagram.app K) :=
    LeanFormalizations.Quasicategories.mono_inl _ _
  obtain ⟨q', hq', hqq⟩ := exists_homotopic_extension_of_base (simplicialRightConeDiagram.app K) q h
  have h' := hqq.trans (areHomotopic_of_isColimitDiagram_same_base
    ((isColimitDiagram_iff_of_areHomotopic hqq).1 hq) hr hq')
  obtain ⟨e⟩ := nonempty_vertex_iso h' (simplicialRightConeVertex K)
  exact ⟨e⟩

/-- In the situation of `isFullyFaithful_of_compact_generation`, let `F` also satisfy
`j ≫ F ≃ j'`, where every object of `D` is a small `κ`-filtered colimit of objects `j' s`. Then `F`
is an equivalence. -/
private theorem categoricalEquivalences_of_compact_generation {j' : S ⟶ D}
    (hgen : ∀ x, IsSmallFilteredColimitOf.{u} j κ x) (hF : IsSmallKappaContinuous.{w, v, u} F κ)
    (hj : SimplicialMap.IsFullyFaithful j) (hj' : SimplicialMap.IsFullyFaithful j')
    (h : ∀ s, IsKappaCompactObject.{w, v, u} κ (j.app (op ⦋0⦌) s))
    (h' : ∀ s, IsKappaCompactObject.{w, v, u} κ (j'.app (op ⦋0⦌) s))
    (hjF : AreHomotopic (j ≫ F) j') (hgen' : ∀ y, IsSmallFilteredColimitOf.{u} j' κ y) :
    categoricalEquivalences F := by
  have hff : SimplicialMap.IsFullyFaithful F :=
    isFullyFaithful_of_compact_generation hgen hF hj
      (isFullyFaithful_of_areHomotopic hjF.symm hj') h fun s ↦ by
        obtain ⟨e⟩ := nonempty_vertex_iso hjF s
        exact .of_retract (Retract.ofIso e) (h' s)
  refine (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
    F).2 ⟨⟨fun y ↦ ?_⟩,
      (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
        F).1 hff⟩
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  obtain ⟨K, _, d, q, hK, hd, rfl, hq⟩ := hgen' y
  obtain ⟨t, ht, htc⟩ := hF.domain.exists_colimit hK (d ≫ j)
  obtain ⟨e⟩ := nonempty_iso_of_homotopic_base (hF.preserves_colimit hK t htc) hq (by
    have h₁ : simplicialRightConeDiagram.app K ≫ t ≫ F = d ≫ j ≫ F :=
      (Category.assoc _ t F).symm.trans ((congrArg (· ≫ F) ht).trans (Category.assoc _ _ _))
    exact h₁ ▸ hd ▸ hjF.comp_left d)
  exact ⟨HomotopyCategory.mk (colimitConeApex t), ⟨e⟩⟩

end Recognition

/-! ### Ind-objects as small filtered colimits -/

section Ind

variable {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}

omit [C.Quasicategory] in
/-- The mapping spaces of `Ind_κ(C)` are essentially small. -/
theorem isEssentiallySmallSpace_rightMappingSpace_indObjects
    (x y : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    IsEssentiallySmallSpace.{u} (rightMappingSpace x y) := by
  obtain ⟨g, h₁, h₂⟩ :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).1
      (isFullyFaithful_fullSubcategory_ι _) x y
  obtain ⟨K, hs, hk, f, hf⟩ := locallySmall_printedPresheaves C _ _
  exact ⟨K, hs, hk, f ≫ g, simplicialGeometricWeakEquivalences.comp_mem _ _ hf
    (simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨_, h₂, h₁⟩)⟩

private theorem isEssentiallySmallQuasicategory_ulift (C : SSet.{u}) [C.Quasicategory] :
    IsEssentiallySmallQuasicategory.{u} ((SSet.uliftFunctor.{u + 1, u}).obj C) :=
  ⟨_, fun _ ↦ small_of_injective ULift.down_injective,
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance, 𝟙 _,
    categoricalEquivalences.id_mem _⟩

variable (hκ : κ.IsRegular)

/-- The slice of `C` over an Ind-object is `κ`-filtered. -/
theorem isKappaFiltered_relativeLink_indYonedaEmbedding
    (x : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    IsKappaFiltered (relativeLink (indYonedaEmbedding C κ hκ) (SSet.const x : Δ[0] ⟶ _)) κ :=
  (isKappaFiltered_iff_of_iso (pullbackSymmetry _ _) κ).1
    ((isKappaFiltered_pullback_overcategory_iff_isIndObject (isFullyFaithful_fullSubcategory_ι _)
      (indYonedaEmbedding_ι C κ hκ) x κ).2 ((mem_indObjects_obj_zero C κ x.val).1 x.property))

/-- An Ind-object is the colimit of the slice of `C` over it. -/
theorem isColimitDiagram_linkEvaluation_indYonedaEmbedding
    (x : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    IsColimitDiagram (linkEvaluation (indYonedaEmbedding C κ hκ) (SSet.const x : Δ[0] ⟶ _)) :=
  (isColimitDiagram_restrict_iff (isCofinal_of_isCategoricalEquivalence
    (.of_isIso (indYonedaDensityIso C κ hκ x).inv)) _).2
      (isColimitDiagram_indYonedaDensityCone C κ hκ x)

/-- Every Ind-object is a small `κ`-filtered colimit of objects of `C`. -/
theorem isSmallFilteredColimitOf_indYonedaEmbedding (x : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    IsSmallFilteredColimitOf.{u} (indYonedaEmbedding C κ hκ) κ x := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  exact .of_relativeLink _ (isEssentiallySmallQuasicategory_ulift C)
    isEssentiallySmallSpace_rightMappingSpace_indObjects x
    (isKappaFiltered_relativeLink_indYonedaEmbedding hκ x)
    (isColimitDiagram_linkEvaluation_indYonedaEmbedding hκ x)

end Ind

/-! ### Diagrams of Ind-objects -/

section Diagrams

/-- Lifting the universe of a poset lifts its nerve. -/
private def nerveULiftIso (A : Type u) [PartialOrder A] :
    nerve (ULift.{u + 1} A) ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve A) where
  hom := { app := fun _ ↦ ↾fun s ↦ ⟨s ⋙ (Monotone.functor (f := ULift.down) fun _ _ h ↦ h)⟩ }
  inv := { app := fun _ ↦ ↾fun s ↦ s.down ⋙ (Monotone.functor (f := ULift.up) fun _ _ h ↦ h) }

/-- Restriction along an isomorphism of shapes, as an isomorphism of diagram categories. -/
private def preIso {K N : SSet.{w}} (e : K ≅ N) (X : SSet.{w}) :
    (ihom K).obj X ≅ (ihom N).obj X where
  hom := (pre e.inv).app X
  inv := (pre e.hom).app X
  hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id, NatTrans.id_app]
  inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id, NatTrans.id_app]

private theorem preIso_naturality {K N L X : SSet.{w}} (e : K ≅ N) (j : L ⟶ X) :
    (ihom K).map j ≫ (preIso e X).hom = (preIso e L).hom ≫ (ihom N).map j :=
  (pre e.inv).naturality j

variable (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
  (A : Type u) [PartialOrder A]

/-- The functor `Fun(N(A), C) ⟶ Fun(N(A), Ind_κ(C))` given by the Yoneda embedding of `C`. -/
@[expose] def indDiagramEmbedding : (SSet.uliftFunctor.{u + 1, u}).obj ((ihom (nerve A)).obj C) ⟶
    (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve A))).obj (indObjects C κ : SSet.{u + 1}) :=
  simplicialULiftExpComparison.{u, u + 1} (nerve A) C ≫ (ihom _).map (indYonedaEmbedding C κ hκ)

private theorem isFullyFaithful_indDiagramEmbedding :
    SimplicialMap.IsFullyFaithful (indDiagramEmbedding C hκ A) := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  have := isIso_simplicialULiftExpComparison.{u, u + 1} (nerve A) C
  exact isFullyFaithful_comp ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1
    (isFullyFaithful_ihom_map (indYonedaEmbedding_isFullyFaithful C κ hκ))

variable [Finite A]

private theorem isKappaCompactObject_indYonedaEmbedding
    (x : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌) :
    IsKappaCompactObject.{u + 1, v, u} κ ((indYonedaEmbedding C κ hκ).app (op ⦋0⦌) x) := by
  have h : (indYonedaEmbedding C κ hκ).app (op ⦋0⦌) x = printedIndYonedaVertex hκ x.down :=
    Subtype.ext (printedIndYonedaVertex_ι hκ x.down).symm
  exact h ▸ isKappaCompactObject_printedIndYonedaVertex hκ x.down

private theorem isKappaCompactObject_indDiagramEmbedding
    (x : ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom (nerve A)).obj C)) _⦋0⦌) :
    IsKappaCompactObject.{u + 1, v, u} κ ((indDiagramEmbedding C hκ A).app (op ⦋0⦌) x) := by
  obtain ⟨p, hp⟩ := (functionSpaceVertexEquiv _ _).surjective
    ((simplicialULiftExpComparison.{u, u + 1} (nerve A) C).app (op ⦋0⦌) x)
  have h : (indDiagramEmbedding C hκ A).app (op ⦋0⦌) x =
      functionSpaceVertexEquiv _ _ (p ≫ indYonedaEmbedding C κ hκ) :=
    (congrArg (((ihom _).map (indYonedaEmbedding C κ hκ)).app (op ⦋0⦌)) hp.symm).trans
      (functionSpaceVertexEquiv_post p _)
  rw [h]
  have hK : LeanFormalizations.Quasicategories.IsKappaSmall
      ((SSet.uliftFunctor.{u + 1, u}).obj (nerve A)) κ :=
    (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff _ _).2
      (isKappaSmall_nerve_of_finite hκ.aleph0_le A)
  have := isSmallKappaCompact_diagramPoint_of_vertexwise
    (hasSmallKappaFilteredColimits_indObjects C hκ) hK (p ≫ indYonedaEmbedding C κ hκ)
    fun a ↦ isKappaCompactObject_indYonedaEmbedding C hκ (p.app _ a)
  rwa [functionSpaceDiagramPoint, Equiv.apply_symm_apply] at this

variable {A' : Type (u + 1)} [PartialOrder A'] [Finite A']

omit [C.Quasicategory] in
private theorem small_nerve_of_finite : FunctorToTypes.Small.{u} (nerve A') := fun n ↦ by
  have : Finite ((nerve A').obj n) :=
    Finite.of_injective (fun s : ComposableArrows A' n.unop.len ↦ s.obj) fun s t h ↦
      CategoryTheory.Functor.ext (congrFun h) fun _ _ _ ↦ Subsingleton.elim _ _
  infer_instance

private theorem isSmallFilteredColimitOf_nerve
    (G : ((ihom (nerve A')).obj (indObjects C κ : SSet.{u + 1})) _⦋0⦌) :
    IsSmallFilteredColimitOf.{u} ((ihom (nerve A')).map (indYonedaEmbedding C κ hκ)) κ G := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  obtain ⟨G, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective G
  have hG : (SSet.const (functionSpaceVertexEquiv _ _ G) : (Δ[0] : SSet) ⟶ _) =
      functionSpaceDiagramPoint G := SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_const, functionSpaceDiagramPoint, Equiv.apply_symm_apply])
  have hc (a : A') : nervePoint a ≫ G = SSet.const (G.app (op ⦋0⦌) (ComposableArrows.mk₀ a)) :=
    (congrArg (· ≫ G) (SSet.yonedaEquiv.symm_apply_eq.2 (SSet.yonedaEquiv_const _).symm)).trans
      (SSet.const_comp _ _)
  have hfilt (a : A') :
      IsKappaFiltered (relativeLink (indYonedaEmbedding C κ hκ) (nervePoint a ≫ G)) κ := by
    rw [hc]
    exact isKappaFiltered_relativeLink_indYonedaEmbedding hκ _
  have hA := small_nerve_of_finite (A' := A')
  have hC := small_functorSimplicialSet hA
    (C := (SSet.uliftFunctor.{u + 1, u}).obj C) fun _ ↦ small_of_injective ULift.down_injective
  refine .of_relativeLink _ ⟨_, hC, inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩
    (locallySmall_functorQuasicategory
      ⟨_, hA, inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩
      isEssentiallySmallSpace_rightMappingSpace_indObjects) _ ?_ ?_
  · rw [hG]
    exact isKappaFiltered_link_diagrams _ hκ G hfilt
  · rw [hG]
    refine isColimitDiagram_linkEvaluation_diagrams _ hκ G hfilt fun a ↦ ?_
    rw [hc]
    exact isColimitDiagram_linkEvaluation_indYonedaEmbedding hκ _

/-- Every diagram of Ind-objects on a finite poset is a small `κ`-filtered colimit of diagrams in
`C`. The shape `N` may be any simplicial set isomorphic to the nerve of a finite poset, for instance
the simplex `Δ[n]`. -/
theorem isSmallFilteredColimitOf_ihom_indYonedaEmbedding {N : SSet.{u + 1}} (e : nerve A' ≅ N)
    (G : ((ihom N).obj (indObjects C κ : SSet.{u + 1})) _⦋0⦌) :
    IsSmallFilteredColimitOf.{u} ((ihom N).map (indYonedaEmbedding C κ hκ)) κ G :=
  (isSmallFilteredColimitOf_nerve C hκ _).of_iso (preIso e _).hom (preIso e _)
    (preIso_naturality e _) G

/-- Every object of `Fun(N(A), Ind_κ(C))` is a small `κ`-filtered colimit of objects of
`Fun(N(A), C)`. -/
theorem isSmallFilteredColimitOf_indDiagramEmbedding
    (G : ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve A))).obj
      (indObjects C κ : SSet.{u + 1})) _⦋0⦌) :
    IsSmallFilteredColimitOf.{u} (indDiagramEmbedding C hκ A) κ G := by
  have := isIso_simplicialULiftExpComparison.{u, u + 1} (nerve A) C
  exact (isSmallFilteredColimitOf_ihom_indYonedaEmbedding C hκ (nerveULiftIso A) G).precomp_iso
    (simplicialULiftExpComparison.{u, u + 1} (nerve A) C)

/-- **HTT Proposition 5.3.5.15.** Let `C` be a small `∞`-category and `A` a finite poset. A
`κ`-continuous functor `F : Ind_κ(Fun(N(A), C)) ⟶ Fun(N(A), Ind_κ(C))` which extends the functor
`Fun(N(A), C) ⟶ Fun(N(A), Ind_κ(C))` given by the Yoneda embedding is an equivalence. -/
theorem categoricalEquivalences_of_areHomotopic_indDiagramEmbedding
    {F : (indObjects ((ihom (nerve A)).obj C) κ : SSet.{u + 1}) ⟶
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve A))).obj (indObjects C κ : SSet.{u + 1})}
    (hF : IsSmallKappaContinuous.{u + 1, v, u} F κ)
    (h : AreHomotopic (indYonedaEmbedding _ κ hκ ≫ F) (indDiagramEmbedding C hκ A)) :
    categoricalEquivalences F := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom (nerve A)).obj C)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  exact categoricalEquivalences_of_compact_generation
    (isSmallFilteredColimitOf_indYonedaEmbedding hκ) hF (indYonedaEmbedding_isFullyFaithful _ κ hκ)
    (isFullyFaithful_indDiagramEmbedding C hκ A) (isKappaCompactObject_indYonedaEmbedding _ hκ)
    (isKappaCompactObject_indDiagramEmbedding C hκ A) h
    (isSmallFilteredColimitOf_indDiagramEmbedding C hκ A)

/-- The functor of HTT Proposition 5.3.5.15 exists: the embedding of `Fun(N(A), C)` extends to a
`κ`-continuous functor on `Ind_κ(Fun(N(A), C))`, and every such extension is an equivalence. Any two
extensions are homotopic, by `IsFreeCocompletion.areHomotopic_of_comp`. -/
theorem exists_categoricalEquivalence_indObjects_diagrams :
    ∃ F : (indObjects ((ihom (nerve A)).obj C) κ : SSet.{u + 1}) ⟶
        (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve A))).obj (indObjects C κ : SSet.{u + 1}),
      IsSmallKappaContinuous.{u + 1, v, u} F κ ∧
        AreHomotopic (indYonedaEmbedding _ κ hκ ≫ F) (indDiagramEmbedding C hκ A) ∧
          categoricalEquivalences F := by
  have hD := (hasSmallKappaFilteredColimits_indObjects C hκ).diagramCategory
    ((SSet.uliftFunctor.{u + 1, u}).obj (nerve A))
  obtain ⟨F, hF, h⟩ := (isFreeCocompletion_indYonedaEmbedding ((ihom (nerve A)).obj C)
    hκ).exists_extension ((admitsColimitsIndexedBy_smallFilteredShapes_iff hκ).2 hD)
      (g := indDiagramEmbedding C hκ A) fun _ _ h ↦ h.elim
  have hF' := (preservesColimitsIndexedBy_smallFilteredShapes_iff
    (hasSmallKappaFilteredColimits_indObjects _ hκ) F).1 hF
  exact ⟨F, hF', h, categoricalEquivalences_of_areHomotopic_indDiagramEmbedding C hκ A hF' h⟩

/-- The `∞`-category of diagrams `N(A) ⟶ Ind_κ(C)` freely adjoins the small `κ`-filtered colimits
to the `∞`-category of diagrams `N(A) ⟶ C`. -/
theorem isFreeCocompletion_indDiagramEmbedding :
    IsFreeCocompletion (smallFilteredShapes.{u, u + 1, v} κ) ∅ (indDiagramEmbedding C hκ A) := by
  obtain ⟨F, -, h, hF⟩ := exists_categoricalEquivalence_indObjects_diagrams C hκ A
  exact (isFreeCocompletion_smallFilteredShapes_iff_exists_categoricalEquivalence _ hκ _).2
    ⟨F, hF, h⟩

end Diagrams

end

end HigherToposTheory
