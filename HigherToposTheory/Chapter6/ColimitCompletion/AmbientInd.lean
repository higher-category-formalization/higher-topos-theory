module

public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.IndKanExtension
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
public import HigherToposTheory.Chapter5.PresheafRecognition
public import HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter5.IndKanExtension
import all HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import all HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import all HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import all HigherToposTheory.Chapter4.CoproductColimits
import all HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter5.PresheafEquivalenceCriterion
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# `Ind_κ(D)` in a larger simplicial universe

[HTT Proposition 5.3.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=395), April 9,
2017, printed p. 377, for a target with small colimits in a larger simplicial universe. The proof
of HTT Lemma 6.3.4.2 applies HTT Proposition 5.3.5.10 to a target `E'` in the universe of the
∞-category `E` of that lemma, which may be larger than the universe of `Ind_κ(D)`. Here
`Ind_κ(D)` is lifted to that universe, as `PresheafAmbient` does for `P(D)`.

* `isKappaCompactObject_uliftFunctor`: a `κ`-compact object stays `κ`-compact after lifting to a
  larger universe, if the lift has small `κ`-filtered colimits.
* `categoricalEquivalences_continuousRestriction`: for a target `Y` with small colimits,
  restriction along the lifted Yoneda embedding `j : D → Ind_κ(D)` is a categorical equivalence
  from the functors `Ind_κ(D) → Y` preserving small `κ`-filtered colimits to all functors
  `D → Y` (HTT Proposition 5.3.5.10). Such functors are pointwise left Kan extensions along `j`
  (`isPointwiseLeftKan_of_preserves`, as in HTT Lemma 5.3.5.8), and every functor `D → Y` extends
  to one: extend to `P(D)` by HTT Theorem 5.1.5.6 and restrict to `Ind_κ(D) ⊆ P(D)`
  (`exists_preserves_extension`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (cocartesianFibrations_of_isTerminal
  joinExtensionsProjection uliftJoinExtensionsIso uliftJoinStdIso uliftStdIso uliftJoinIso uliftJoinIso_inr
  quasicategory_ulift_iff)
open scoped CategoryTheory.Prod Simplicial

universe u w s

namespace HigherToposTheory.ColimitCompletion.AmbientInd

open PointwiseKanExtension

noncomputable section

/-! ### `κ`-compactness under the universe lift -/

section CompactLift

variable {C : SSet.{u + 1}} [C.Quasicategory]

set_option backward.isDefEq.respectTransparency false in
private theorem uliftJoinProjectionAmbient {K X : SSet.{u + 1}} (p : K ⟶ X) :
    (uliftJoinExtensionsIso.{u + 1, w} p).hom ≫
        joinExtensionsProjection ((SSet.uliftFunctor.{w, u + 1}).map p) =
      (SSet.uliftFunctor.{w, u + 1}).map (joinExtensionsProjection p) := by
  let L := SSet.uliftFunctor.{w, u + 1}
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let e := uliftJoinStdIso.{u + 1, w} K d.unop
  let T := SSet.stdSimplex.{u + 1}.obj d.unop
  let δ := uliftStdIso.{u + 1, w} d.unop
  have h : L.map (simplicialJoinInr K T) ≫ e.hom =
      δ.hom ≫ simplicialJoinInr (L.obj K) (SSet.stdSimplex.obj d.unop) := by
    change L.map (simplicialJoinInr K T) ≫
      ((uliftJoinIso.{u + 1, w} K T).hom ≫ simplicialJoinBifunctor.map ((𝟙 _) ×ₘ δ.hom)) = _
    rw [← Category.assoc]
    exact (congrArg (fun f ↦ f ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ δ.hom))
      (uliftJoinIso_inr.{u + 1, w} K T)).trans
      (simplicialJoinInr_naturality (𝟙 _) δ.hom)
  have h' : simplicialJoinInr _ _ ≫ e.inv = δ.inv ≫ L.map (simplicialJoinInr K T) := by
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, h, Iso.inv_hom_id_assoc]
  change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ e.inv ≫ L.map s.down.right) = _
  rw [← Category.assoc, h', Category.assoc, ← L.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The lift of the undercategory of a vertex is the undercategory of the lifted vertex. -/
private def liftPointSliceIso (x : C _⦋0⦌) :
    (SSet.uliftFunctor.{w, u + 1}).obj
        (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ C)) ≅
      simplicialUndercategory (SSet.const (ULift.up x) :
        (Δ[0] : SSet.{max (u + 1) w}) ⟶ (SSet.uliftFunctor.{w, u + 1}).obj C) :=
  (SSet.uliftFunctor.{w, u + 1}).mapIso (simplicialUndercategoryIsoShared (SSet.const x)) ≪≫
    uliftJoinExtensionsIso (SSet.const x) ≪≫
    (simplicialUndercategoryIsoShared ((SSet.uliftFunctor.{w, u + 1}).map (SSet.const x))).symm ≪≫
    (simplicialUndercategoryReindexIso (uliftStdIso.{u + 1, w} ⦋0⦌).symm
      (p := (SSet.uliftFunctor.{w, u + 1}).map (SSet.const x)) rfl) ≪≫
    eqToIso (congrArg simplicialUndercategory (show (uliftStdIso.{u + 1, w} ⦋0⦌).symm.hom ≫
      (SSet.uliftFunctor.{w, u + 1}).map (SSet.const x) = SSet.const (ULift.up x) from by
        apply SSet.yonedaEquiv.injective
        rfl))

omit [C.Quasicategory] in
set_option backward.isDefEq.respectTransparency false in
private theorem liftPointSliceIso_projection (x : C _⦋0⦌) :
    (liftPointSliceIso.{u, w} x).hom ≫
        simplicialUndercategoryProjection (SSet.const (ULift.up x) :
          (Δ[0] : SSet.{max (u + 1) w}) ⟶ (SSet.uliftFunctor.{w, u + 1}).obj C) =
      (SSet.uliftFunctor.{w, u + 1}).map
        (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ C)) := by
  have eqProjection {P : SSet.{max (u + 1) w}} {f g : P ⟶ (SSet.uliftFunctor.{w, u + 1}).obj C}
      (h : f = g) :
      eqToHom (congrArg simplicialUndercategory h) ≫ simplicialUndercategoryProjection g =
        simplicialUndercategoryProjection f := by subst g; simp
  have hk : (simplicialUndercategoryReindexIso (uliftStdIso.{u + 1, w} ⦋0⦌).symm
      (p := (SSet.uliftFunctor.{w, u + 1}).map (SSet.const x)) rfl).hom ≫
        simplicialUndercategoryProjection ((uliftStdIso.{u + 1, w} ⦋0⦌).inv ≫
          (SSet.uliftFunctor.{w, u + 1}).map (SSet.const x)) =
      simplicialUndercategoryProjection ((SSet.uliftFunctor.{w, u + 1}).map (SSet.const x)) :=
    (simplicialUndercategoryChange_projection
      (r := (uliftStdIso.{u + 1, w} ⦋0⦌).symm.hom ≫
        (SSet.uliftFunctor.{w, u + 1}).map (SSet.const x))
      ((SSet.uliftFunctor.{w, u + 1}).map (SSet.const x)) (uliftStdIso.{u + 1, w} ⦋0⦌).symm.hom
      (𝟙 _) (by rw [Category.comp_id])).trans (Category.comp_id _)
  have hx : (uliftStdIso.{u + 1, w} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{w, u + 1}).map (SSet.const x) =
      SSet.const (X := (Δ[0] : SSet.{max (u + 1) w}))
        (ULift.up x : ((SSet.uliftFunctor.{w, u + 1}).obj C) _⦋0⦌) := by
    apply SSet.yonedaEquiv.injective
    rfl
  simp only [liftPointSliceIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Functor.mapIso_hom,
    eqToIso.hom]
  rw [eqProjection hx, hk,
    ← simplicialUndercategoryIsoShared_projection ((SSet.uliftFunctor.{w, u + 1}).map (SSet.const x)),
    Iso.inv_hom_id_assoc, uliftJoinProjectionAmbient, ← Functor.map_comp,
    simplicialUndercategoryIsoShared_projection]

set_option backward.isDefEq.respectTransparency false in
/-- A `κ`-compact object stays `κ`-compact in the lift of its ∞-category to a larger universe,
provided the lift has small `κ`-filtered colimits. -/
theorem isKappaCompactObject_uliftFunctor {κ : Cardinal.{s}} {x : C _⦋0⦌}
    (hC : HasSmallKappaFilteredColimits.{max (u + 1) w, s, u}
      ((SSet.uliftFunctor.{w, u + 1}).obj C) κ)
    (hx : IsKappaCompactObject.{u + 1, s, u} κ x) :
    IsKappaCompactObject.{max (u + 1) w, s, u} κ
      (C := (SSet.uliftFunctor.{w, u + 1}).obj C) (ULift.up x) := by
  let L := SSet.uliftFunctor.{w, u + 1}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  refine ⟨hC, ?_⟩
  intro K hKs hK c hc
  let : FunctorToTypes.Small.{u + 1} K := fun d ↦ by
    let : Small.{u} (K.obj d) := hKs d
    exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{u + 1}.symm)
  let J := FunctorToTypes.shrink.{u + 1} K
  let e := IndAmbient.shrinkLiftIso.{u + 1, w} K
  let : FunctorToTypes.Small.{u} J := fun d ↦
    small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective)
  have hJ : IsKappaFiltered J κ :=
    (isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff J κ).1
        ((LeanFormalizations.Quasicategories.isKappaFiltered_iff_of_iso e κ).2
          ((isKappaFiltered_iff_shared _ _).1 hK)))
  let c' : simplicialRightCone (IndAmbient.lift.{u + 1, w}.obj J) ⟶ L.obj C :=
    simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0]) ≫ c
  let c₀ : simplicialRightCone J ⟶ C := IndAmbient.descendCone.{u + 1, w} c'
  have hc₀ : IsColimitDiagram c₀ := by
    rw [← IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, w}, IndAmbient.liftCone_descendCone]
    exact (isColimitDiagram_precomp_iso_iff e c).2 hc
  have hG₀ := (isColimitDiagram_compactTestCone_iff x c₀).1 (hx.2 hJ c₀ hc₀)
  have hG' := (geometric_pullback_liftCone_iff.{u + 1, w}
    (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ C)) c₀
    (simplicialUndercategoryProjection (SSet.const (ULift.up x) :
      (Δ[0] : SSet.{max (u + 1) w}) ⟶ L.obj C))
    (liftPointSliceIso.{u, w} x) (liftPointSliceIso_projection.{u, w} x)).2 hG₀
  rw [IndAmbient.liftCone_descendCone] at hG'
  rw [isColimitDiagram_compactTestCone_iff]
  exact (geometric_pullback_precomp_iso_iff _ e c).1 hG'

end CompactLift

/-! ### The lifted `Ind_κ(D)` -/

/-- Preservation of colimits of `u`-small `κ`-filtered shape, in any simplicial universe. -/
def PreservesKappaFilteredColimits {B Y : SSet.{s}} (κ : Cardinal.{u}) (f : B ⟶ Y) : Prop :=
  ∀ {K : SSet.{s}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
    ∀ c : simplicialRightCone K ⟶ B, IsColimitDiagram c → IsColimitDiagram (c ≫ f)

/-- `Ind_κ(D)`, lifted to the simplicial universe `max (u + 1) w`. -/
abbrev ambientInd (D : SSet.{u}) (κ : Cardinal.{u}) : SSet.{max (u + 1) w} :=
  (SSet.uliftFunctor.{w, u + 1}).obj (indObjects D κ : SSet.{u + 1})

instance ambientInd_quasicategory (D : SSet.{u}) (κ : Cardinal.{u}) :
    (ambientInd.{u, w} D κ).Quasicategory :=
  (quasicategory_ulift_iff _).2 inferInstance

variable (D : SSet.{u}) [D.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular)

/-- The lifted Yoneda embedding `j : D → Ind_κ(D)`. -/
abbrev ambientIndYoneda :
    (SSet.uliftFunctor.{w, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj D) ⟶
      ambientInd.{u, w} D κ :=
  (SSet.uliftFunctor.{w, u + 1}).map (indYonedaEmbedding D κ hκ)

/-- A vertex of `Ind_κ(D)`, as a vertex of its lift. -/
abbrev upVertex (X : (indObjects D κ : SSet.{u + 1}) _⦋0⦌) : (ambientInd.{u, w} D κ) _⦋0⦌ :=
  ULift.up X

/-- The vertices of the lifted `Ind_κ(D)` in the image of `j`. -/
abbrev representativeVertices : ObjectProperty (ambientInd.{u, w} D κ).HomotopyCategory :=
  fun x ↦ SSet.HomotopyCategory.objEquiv x ∈
    Set.range ((ambientIndYoneda.{u, w} D hκ).app (op ⦋0⦌))

/-- The full subcategory of the lifted `Ind_κ(D)` on the image of `j`. -/
abbrev representables := fullVertexImage (ambientIndYoneda.{u, w} D hκ)

theorem isFullyFaithful_ambientIndYoneda :
    SimplicialMap.IsFullyFaithful (ambientIndYoneda.{u, w} D hκ) := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  exact (isFullyFaithful_ulift_iff _).2 (indYonedaEmbedding_isFullyFaithful D κ hκ)

theorem categoricalEquivalences_toFullVertexImage :
    SSet.categoricalEquivalences (toFullVertexImage (ambientIndYoneda.{u, w} D hκ)) :=
  (fullVertexImage_equivalence _ (isFullyFaithful_ambientIndYoneda D hκ)).categoricalEquivalences

/-- The lift of the comma index of `j` over `X` maps to the comma index of the lifted
representables over `X`. -/
private def commaComparison (X : (indObjects D κ : SSet.{u + 1}) _⦋0⦌) :
    IndAmbient.lift.{u + 1, w}.obj (relativeLink (indYonedaEmbedding D κ hκ) (SSet.const (X := (Δ[0] : SSet.{u + 1})) X)) ⟶
      relativeLink (representables.{u, w} D hκ).ι (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) (upVertex.{u, w} D X)) :=
  IndAmbient.liftComma (indYonedaEmbedding D κ hκ) X ≫
    linkPostcomp ((Category.comp_id (ambientIndYoneda.{u, w} D hκ)).trans
        (toFullVertexImage_ι _).symm)
      (Category.comp_id (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) (upVertex.{u, w} D X)))

private theorem categoricalEquivalences_commaComparison
    (X : (indObjects D κ : SSet.{u + 1}) _⦋0⦌) :
    SSet.categoricalEquivalences (commaComparison.{u, w} D hκ X) := by
  unfold commaComparison
  let := IndAmbient.isIso_liftComma.{u + 1, w} (indYonedaEmbedding D κ hκ) X
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_linkPostcomp_over_identity
      (toFullVertexImage (ambientIndYoneda.{u, w} D hκ)) (representables.{u, w} D hκ).ι
      (toFullVertexImage_ι _).symm (categoricalEquivalences_toFullVertexImage D hκ)
      (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) (upVertex.{u, w} D X)))

private theorem isCofinal_commaComparison (X : (indObjects D κ : SSet.{u + 1}) _⦋0⦌) :
    IsCofinal (commaComparison.{u, w} D hκ X) :=
  isCofinal_of_isCategoricalEquivalence
    (.of_categoricalEquivalences _ (categoricalEquivalences_commaComparison D hκ X))

set_option backward.isDefEq.respectTransparency false in
private theorem commaComparison_evaluation (X : (indObjects D κ : SSet.{u + 1}) _⦋0⦌) :
    simplicialRightConeFunctor.map (commaComparison.{u, w} D hκ X) ≫
        linkEvaluation (representables.{u, w} D hκ).ι
          (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) (upVertex.{u, w} D X)) =
      IndAmbient.liftCone.{u + 1, w}
        (linkEvaluation (indYonedaEmbedding D κ hκ) (SSet.const (X := (Δ[0] : SSet.{u + 1})) X)) := by
  unfold commaComparison
  rw [Functor.map_comp, Category.assoc]
  have h : simplicialRightConeFunctor.map (linkPostcomp ((Category.comp_id
      (ambientIndYoneda.{u, w} D hκ)).trans (toFullVertexImage_ι _).symm)
      (Category.comp_id (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) (upVertex.{u, w} D X)))) ≫
        linkEvaluation (representables.{u, w} D hκ).ι
          (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) (upVertex.{u, w} D X)) =
      linkEvaluation (ambientIndYoneda.{u, w} D hκ)
        (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) (upVertex.{u, w} D X)) := by
    change simplicialJoinBifunctor.map (linkPostcomp _ _ ×ₘ 𝟙 Δ[0]) ≫ _ = _
    rw [linkPostcomp_evaluation, Category.comp_id]
  rw [h]
  exact IndAmbient.liftComma_evaluation _ _

private theorem small_commaIndex (X : (indObjects D κ : SSet.{u + 1}) _⦋0⦌) :
    FunctorToTypes.Small.{u}
      (IndAmbient.lift.{u + 1, w}.obj (relativeLink (indYonedaEmbedding D κ hκ) (SSet.const (X := (Δ[0] : SSet.{u + 1})) X))) := by
  let := printedYonedaDensityIndex_degreewiseSmall D X.val
  have : FunctorToTypes.Small.{u} (relativeLink (indYonedaEmbedding D κ hκ) (SSet.const (X := (Δ[0] : SSet.{u + 1})) X)) :=
    fun d ↦ small_of_injective (((indYonedaDensityIso D κ hκ X).app d).toEquiv.injective)
  exact IndAmbient.small_lift.{u + 1, w, u} _

private theorem isKappaFiltered_commaIndex (X : (indObjects D κ : SSet.{u + 1}) _⦋0⦌) :
    IsKappaFiltered
      (IndAmbient.lift.{u + 1, w}.obj (relativeLink (indYonedaEmbedding D κ hκ) (SSet.const (X := (Δ[0] : SSet.{u + 1})) X)))
      κ := by
  have hK : IsKappaFiltered (printedYonedaDensityIndex D X.val) κ :=
    (isKappaFiltered_printedYonedaDensityIndex_iff_indKanExtension X.val).2
      ((mem_indObjects_obj_zero D κ X.val).1 X.property)
  have h₁ : IsKappaFiltered (relativeLink (indYonedaEmbedding D κ hκ) (SSet.const (X := (Δ[0] : SSet.{u + 1})) X)) κ :=
    (isKappaFiltered_iff_of_iso (indYonedaDensityIso D κ hκ X) κ).2 hK
  exact (isKappaFiltered_iff_shared _ _).2
    ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff _ κ).2
      ((isKappaFiltered_iff_shared _ _).1 h₁))

private theorem isColimitDiagram_commaCone (X : (indObjects D κ : SSet.{u + 1}) _⦋0⦌) :
    IsColimitDiagram (linkEvaluation (indYonedaEmbedding D κ hκ) (SSet.const (X := (Δ[0] : SSet.{u + 1})) X)) := by
  apply (isColimitDiagram_restrict_iff
    (isCofinal_of_isIso (indYonedaDensityIso D κ hκ X).inv) _).2
  exact isColimitDiagram_indYonedaDensityCone D κ hκ X

/-- **HTT Lemma 5.3.5.8**, "if" direction, in a larger universe: a functor out of the lifted
`Ind_κ(D)` preserving small `κ`-filtered colimits is a pointwise left Kan extension of its
restriction to the image of `j`. -/
theorem isPointwiseLeftKan_of_preserves {Y : SSet.{max (u + 1) w}} [Y.Quasicategory]
    {f : ambientInd.{u, w} D κ ⟶ Y} (hf : PreservesKappaFilteredColimits κ f) :
    FullInclusionKanExtension.IsPointwiseLeftKan (representativeVertices.{u, w} D hκ) f := by
  intro x
  let i := (representables.{u, w} D hκ).ι
  change IsColimitDiagram (linkEvaluation i (SSet.yonedaEquiv.symm x) ≫ f)
  rw [SSet.yonedaEquiv_symm_zero]
  let X := x.down
  let m := commaComparison.{u, w} D hκ X
  let := small_commaIndex.{u, w} D hκ X
  apply (isColimitDiagram_restrict_iff (isCofinal_commaComparison D hκ X) _).2
  change IsColimitDiagram (simplicialRightConeFunctor.map m ≫
    linkEvaluation i (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) (upVertex.{u, w} D X)) ≫ f)
  have h : simplicialRightConeFunctor.map m ≫
      linkEvaluation i (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) (upVertex.{u, w} D X)) ≫ f =
        IndAmbient.liftCone.{u + 1, w}
          (linkEvaluation (indYonedaEmbedding D κ hκ) (SSet.const (X := (Δ[0] : SSet.{u + 1})) X)) ≫ f :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (commaComparison_evaluation D hκ X))
  exact (congrArg (fun c ↦ IsColimitDiagram c) h).mpr (hf (isKappaFiltered_commaIndex D hκ X) _
    ((IndAmbient.isColimitDiagram_liftCone_iff _).2 (isColimitDiagram_commaCone D hκ X)))

/-- Every diagram on the lifted representables extends pointwise to the lifted `Ind_κ(D)`, when
the target has small colimits. -/
theorem hasPointwiseExtensions {Y : SSet.{max (u + 1) w}} [Y.Quasicategory]
    (hY : PresheafAmbient.AdmitsSmallColimits.{u} Y) :
    HasPointwiseExtensions (representativeVertices.{u, w} D hκ)
      (terminal.from Y) (terminal.from (ambientInd.{u, w} D κ)) := by
  let P := representativeVertices.{u, w} D hκ
  let T := (⊤_ SSet.{max (u + 1) w})
  let p : Y ⟶ T := terminal.from Y
  let g : ambientInd.{u, w} D κ ⟶ T := terminal.from _
  let : T.Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
    ⟨innerFibrations.of_isIso _⟩
  have hp : IsCocartesianFibration p := (isCocartesianFibration_iff_shared p).2
    (cocartesianFibrations_of_isTerminal p terminalIsTerminal)
  intro f hf
  apply (exists_pointwiseRelativeLeftKanExtension_iff P f p g
    (SSet.categoricalFibrations_of_quasicategoryIsofibrations hp.quasicategoryIsofibrations) hf).2
  intro x
  let X := x.down
  let i := (representables.{u, w} D hκ).ι
  have aux (v : (Δ[0] : SSet.{max (u + 1) w}) ⟶ ambientInd.{u, w} D κ)
      (hv : v = SSet.const (upVertex.{u, w} D X)) :
      ∃ r : simplicialRightCone (relativeLink i v) ⟶ Y,
        simplicialRightConeDiagram.app (relativeLink i v) ≫ r = linkProjection i v ≫ f ∧
          IsColimitDiagram r := by
    subst v
    let m := commaComparison.{u, w} D hκ X
    let := small_commaIndex.{u, w} D hκ X
    let d := linkProjection i (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) (upVertex.{u, w} D X)) ≫ f
    obtain ⟨q, hq, hColim⟩ := hY (m ≫ d)
    have terminalColim {K : SSet.{max (u + 1) w}} (c : simplicialRightCone K ⟶ Y) :
        IsColimitDiagram c ↔ trivialKanFibrations
          (simplicialUndercategoryRelativeComparison (simplicialRightConeDiagram.app K) c p) :=
      (isRelativeColimitDiagram_terminal_iff c).symm
    obtain ⟨r, hr, _, hrColim⟩ := exists_relativeColimit_of_isCofinal_of_isCocartesianFibration
      p hp (isCofinal_commaComparison D hκ X) d (terminal.from _)
        (terminalIsTerminal.hom_ext _ _)
        ⟨q, hq, terminalIsTerminal.hom_ext _ _, (terminalColim q).1 hColim⟩
    exact ⟨r, hr, (terminalColim r).2 hrColim⟩
  obtain ⟨r, hr, hColim⟩ := aux _ (SSet.yonedaEquiv_symm_zero _)
  exact ⟨r, hr, terminalIsTerminal.hom_ext _ _,
    (FullInclusionKanExtension.absolute_iff_relative r).2 hColim⟩

/-- Restriction along the lifted `j` is a categorical equivalence from the pointwise left Kan
extensions along `j` to all functors out of `D`, for a target with small colimits. -/
theorem categoricalEquivalences_restriction_isPointwiseLeftKan {Y : SSet.{max (u + 1) w}}
    [Y.Quasicategory] (hY : PresheafAmbient.AdmitsSmallColimits.{u} Y) :
    SSet.categoricalEquivalences ((fullSubcategory ((ihom (ambientInd.{u, w} D κ)).obj Y)
      (fun x ↦ FullInclusionKanExtension.IsPointwiseLeftKan (representativeVertices.{u, w} D hκ)
        ((functionSpaceVertexEquiv _ Y).symm (SSet.HomotopyCategory.objEquiv x)))).ι ≫
      (MonoidalClosed.pre (ambientIndYoneda.{u, w} D hκ)).app Y) :=
  PresheafUniversalProperty.categoricalEquivalences_restriction_of_pointwiseLeftKan
    (ambientIndYoneda.{u, w} D hκ) (categoricalEquivalences_toFullVertexImage D hκ) _
    (fun _ ↦ Iff.rfl) (hasPointwiseExtensions D hκ hY)

include hκ in
set_option backward.isDefEq.respectTransparency false in
/-- The lifted inclusion `Ind_κ(D) ⊆ P(D)` preserves small `κ`-filtered colimits. -/
theorem preserves_ambientInd_ι :
    PreservesKappaFilteredColimits κ
      ((SSet.uliftFunctor.{w, u + 1}).map (indObjects D κ).ι) := by
  intro K hKs hK c hc
  let : FunctorToTypes.Small.{u + 1} K := fun d ↦ by
    let : Small.{u} (K.obj d) := hKs d
    exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{u + 1}.symm)
  let J := FunctorToTypes.shrink.{u + 1} K
  let e := IndAmbient.shrinkLiftIso.{u + 1, w} K
  let : FunctorToTypes.Small.{u} J := fun d ↦
    small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective)
  have hJ : IsKappaFiltered J κ :=
    (isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff J κ).1
        ((LeanFormalizations.Quasicategories.isKappaFiltered_iff_of_iso e κ).2
          ((isKappaFiltered_iff_shared _ _).1 hK)))
  let t := simplicialRightConeFunctor.map e.hom
  let q := IndAmbient.descendCone.{u + 1, w} (t ≫ c)
  have hLift : IndAmbient.liftCone.{u + 1, w} q = t ≫ c := IndAmbient.liftCone_descendCone _
  have hq : IsColimitDiagram q :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, w} q).1
      (hLift.symm ▸ (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) c).1 hc)
  have hqι := (isSmallKappaContinuous_indObjects_ι D κ hκ).preserves_colimit hJ q hq
  apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) _).2
  have h : t ≫ c ≫ (SSet.uliftFunctor.{w, u + 1}).map (indObjects D κ).ι =
      IndAmbient.liftCone.{u + 1, w} (q ≫ (indObjects D κ).ι) := by
    rw [← Category.assoc, ← hLift]
    unfold IndAmbient.liftCone
    rw [Functor.map_comp, Category.assoc]
  exact (congrArg (fun z ↦ IsColimitDiagram z) h).mpr
    ((IndAmbient.isColimitDiagram_liftCone_iff _).2 hqι)

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.3.5.10**, existence, in a larger universe: every functor `g : D → Y`
into an ∞-category with small colimits is equivalent to the restriction along `j` of a functor
`Ind_κ(D) → Y` preserving small `κ`-filtered colimits. -/
theorem exists_preserves_extension {Y : SSet.{max (u + 1) w}} [Y.Quasicategory]
    (hY : PresheafAmbient.AdmitsSmallColimits.{u} Y)
    (g : (SSet.uliftFunctor.{w, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj D) ⟶ Y) :
    ∃ f : ambientInd.{u, w} D κ ⟶ Y, PreservesKappaFilteredColimits κ f ∧
      AreHomotopic (ambientIndYoneda.{u, w} D hκ ≫ f) g := by
  let P := PresheafAmbient.presheaves.{u, w} D
  let r := PresheafAmbient.yonedaRestriction.{u, w} D Y
  have hr := PresheafAmbient.categoricalEquivalences_yonedaRestriction D hY
  let _ : ((ihom P).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hES : (mapHomotopyCategory r).EssSurj :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences r
      hr).isEquivalence_mapHomotopyCategory.essSurj
  obtain ⟨y, ⟨e⟩⟩ := hES.mem_essImage (HomotopyCategory.mk (functionSpaceVertexEquiv _ Y g))
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  let H := (functionSpaceVertexEquiv P Y).symm y.val
  have hH : PresheafAmbient.PreservesSmallColimits.{u} H :=
    (mem_fullSubcategory_obj_zero _ _).1 y.property
  have hyg : AreHomotopic (PresheafAmbient.yoneda.{u, w} D ≫ H) g := by
    have hyv : y.val = functionSpaceVertexEquiv P Y H := (Equiv.apply_symm_apply _ _).symm
    have h₁ : r.app (op ⦋0⦌) y =
        functionSpaceVertexEquiv _ Y (PresheafAmbient.yoneda.{u, w} D ≫ H) := by
      change ((MonoidalClosed.pre (PresheafAmbient.yoneda.{u, w} D)).app Y).app (op ⦋0⦌) y.val = _
      rw [hyv, functionSpaceVertexEquiv_pre]
    refine (areHomotopic_iff_nonempty_iso _ _).2 ⟨?_⟩
    exact eqToIso (congrArg HomotopyCategory.mk h₁.symm) ≪≫ e
  refine ⟨(SSet.uliftFunctor.{w, u + 1}).map (indObjects D κ).ι ≫ H, ?_, ?_⟩
  · intro K _ hK c hc
    exact (congrArg (fun z ↦ IsColimitDiagram z) (Category.assoc _ _ _)).mp
      (hH _ (preserves_ambientInd_ι D hκ hK c hc))
  · have h : ambientIndYoneda.{u, w} D hκ ≫
        (SSet.uliftFunctor.{w, u + 1}).map (indObjects D κ).ι ≫ H =
          PresheafAmbient.yoneda.{u, w} D ≫ H := by
      rw [← Category.assoc, ← Functor.map_comp, indYonedaEmbedding_ι]
    rw [h]
    exact hyg

/-- The full subcategory of functors out of the lifted `Ind_κ(D)` preserving small
`κ`-filtered colimits. -/
def continuousFunctors (κ : Cardinal.{u}) (Y : SSet.{max (u + 1) w}) :
    ((ihom (ambientInd.{u, w} D κ)).obj Y).Subcomplex :=
  fullSubcategory _ fun x ↦ PreservesKappaFilteredColimits κ
    ((functionSpaceVertexEquiv (ambientInd.{u, w} D κ) Y).symm (HomotopyCategory.objEquiv x))

omit [D.Quasicategory] in
theorem mem_continuousFunctors_obj_zero (κ : Cardinal.{u}) (Y : SSet.{max (u + 1) w})
    (x : ((ihom (ambientInd.{u, w} D κ)).obj Y) _⦋0⦌) :
    x ∈ (continuousFunctors.{u, w} D κ Y).obj (op ⦋0⦌) ↔
      PreservesKappaFilteredColimits κ ((functionSpaceVertexEquiv _ Y).symm x) := by
  unfold continuousFunctors
  rw [mem_fullSubcategory_obj_zero]
  rfl

/-- Restriction along the lifted `j`, on functors preserving small `κ`-filtered colimits. -/
def continuousRestriction (Y : SSet.{max (u + 1) w}) :
    (continuousFunctors.{u, w} D κ Y : SSet.{max (u + 1) w}) ⟶
      (ihom ((SSet.uliftFunctor.{w, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj D))).obj Y :=
  (continuousFunctors.{u, w} D κ Y).ι ≫ (MonoidalClosed.pre (ambientIndYoneda.{u, w} D hκ)).app Y

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.3.5.10** in a larger universe: for a target `Y` with small colimits,
restriction along `j : D → Ind_κ(D)` is a categorical equivalence from the functors preserving
small `κ`-filtered colimits to all functors `D → Y`. -/
theorem categoricalEquivalences_continuousRestriction {Y : SSet.{max (u + 1) w}}
    [Y.Quasicategory] (hY : PresheafAmbient.AdmitsSmallColimits.{u} Y) :
    SSet.categoricalEquivalences (continuousRestriction.{u, w} D hκ Y) := by
  let I := ambientInd.{u, w} D κ
  let yI := ambientIndYoneda.{u, w} D hκ
  let _ : ((ihom I).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let Lk := fullSubcategory ((ihom I).obj Y) (fun x ↦
    FullInclusionKanExtension.IsPointwiseLeftKan (representativeVertices.{u, w} D hκ)
      ((functionSpaceVertexEquiv _ Y).symm (SSet.HomotopyCategory.objEquiv x)))
  let cont := continuousFunctors.{u, w} D κ Y
  let incl : (cont : SSet.{max (u + 1) w}) ⟶ (Lk : SSet.{max (u + 1) w}) :=
    Subcomplex.lift cont.ι (by
      apply range_le_fullSubcategory_of_vertices
      intro x
      change FullInclusionKanExtension.IsPointwiseLeftKan _
        ((functionSpaceVertexEquiv I Y).symm x.val)
      exact isPointwiseLeftKan_of_preserves D hκ
        ((mem_continuousFunctors_obj_zero D κ Y x.val).1 x.property))
  have hincl : incl ≫ Lk.ι = cont.ι := Subcomplex.lift_ι _ _
  have hinclff : SimplicialMap.IsFullyFaithful incl := isFullyFaithful_of_comp_fullSubcategory (by
    rw [hincl]
    exact isFullyFaithful_fullSubcategory_ι _)
  have hE := categoricalEquivalences_restriction_isPointwiseLeftKan D hκ hY
  have hff : SimplicialMap.IsFullyFaithful (continuousRestriction.{u, w} D hκ Y) := by
    have h : continuousRestriction.{u, w} D hκ Y = incl ≫ (Lk.ι ≫ (MonoidalClosed.pre yI).app Y) := by
      rw [← Category.assoc, hincl]
      rfl
    rw [h]
    exact hinclff.comp ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hE)).1
  refine categoricalEquivalences_of_isFullyFaithful hff ⟨fun z ↦ ?_⟩
  obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
  let g := (functionSpaceVertexEquiv _ Y).symm z
  obtain ⟨f, hf, hfg⟩ := exists_preserves_extension D hκ hY g
  let v : (cont : SSet.{max (u + 1) w}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv I Y f, (mem_continuousFunctors_obj_zero D κ Y _).2 (by
      rw [Equiv.symm_apply_apply]
      exact hf)⟩
  have h₁ : (continuousRestriction.{u, w} D hκ Y).app (op ⦋0⦌) v =
      functionSpaceVertexEquiv _ Y (yI ≫ f) := by
    change ((MonoidalClosed.pre yI).app Y).app (op ⦋0⦌) (functionSpaceVertexEquiv I Y f) = _
    rw [functionSpaceVertexEquiv_pre]
  have h₂ : z = functionSpaceVertexEquiv _ Y g := (Equiv.apply_symm_apply _ _).symm
  obtain ⟨φ⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hfg
  exact ⟨HomotopyCategory.mk v, ⟨eqToIso (congrArg HomotopyCategory.mk h₁) ≪≫ φ ≪≫
    eqToIso (congrArg HomotopyCategory.mk h₂.symm)⟩⟩

end

end HigherToposTheory.ColimitCompletion.AmbientInd
