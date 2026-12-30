module

public import HigherToposTheory.Chapter6.ColimitCompletion.Construction
public import HigherToposTheory.Chapter6.ColimitCompletion.PresheafPresentation
public import HigherToposTheory.Chapter5.IndEquivalenceCriterion
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter5.IndCanonicalRepresentative
import HigherToposTheory.Chapter4.FullVertexImageFunctor

/-!
# `Ind_κ(D) ≃ X` in the proof of HTT Lemma 6.3.4.2

[HTT Lemma 6.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=628), April 9, 2017,
printed p. 610. The printed proof observes that `D₀ ⊆ X = S⁻¹ P(C)` consists of `κ`-compact objects
and deduces from HTT Proposition 5.3.5.11 that the inclusion `D ≃ D₀ ⊆ X` determines an equivalence
`Ind_κ(D) ≃ X`.

* `exists_closure_presentation`: every object of `X` is a small `κ`-filtered colimit of objects
  of `D₀`. A presheaf is a small `κ`-filtered colimit of colimits of `κ`-small diagrams of
  representables (`exists_smallYonedaColimit_presentation`); the reflection `L` preserves these
  colimits and carries each stage to an object of `D₀`.
* `exists_isCategoricalEquivalence_ind`: a `κ`-continuous extension `Ind_κ(D) → X` of
  `smallModelInclusion : D → X` (HTT Proposition 5.3.5.10,
  `IndEquivalenceCriterion.exists_kappaContinuous_extension`) is a categorical equivalence
  (HTT Proposition 5.3.5.11, `IndEquivalenceCriterion.categoricalEquivalences_iff_of_kappaContinuous`).
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsKappaSmall)
open HigherToposTheory.IndAmbient (lift)
open scoped Simplicial

universe u

namespace HigherToposTheory.ColimitCompletion

noncomputable section

variable {C : SSet.{u}} {κ : Cardinal.{u}} {ι : Type u} {shape : ι → SSet.{u}}
  (cone : ∀ a, simplicialRightCone (shape a) ⟶ C) (hκ : κ.IsRegular)
  (hshape : ∀ a, HasCardinalLT (shape a).N κ)

section Generation

include hκ in
/-- Every object of `X` is a small `κ`-filtered colimit of objects of `D₀`. -/
theorem exists_closure_presentation (y : (localPresheaves cone : SSet.{u + 1}) _⦋0⦌) :
    ∃ (N : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} N)
      (c : simplicialRightCone N ⟶ (localPresheaves cone : SSet.{u + 1})),
      IsKappaFiltered N κ ∧ IsColimitDiagram c ∧
        Nonempty (HomotopyCategory.mk (colimitConeApex c) ≅ HomotopyCategory.mk y) ∧
        ∀ n, closureVertices κ cone ((simplicialRightConeDiagram.app N ≫ c).app (op ⦋0⦌) n) := by
  let L := localization cone
  let X := localPresheaves cone
  let P : (printedPresheaves C) _⦋0⦌ := X.ι.app (op ⦋0⦌) y
  obtain ⟨N, hN, c₀', hfilt, hc₀, hapex', hstage⟩ := exists_smallYonedaColimit_presentation C hκ P
  let c₀ : simplicialRightCone N ⟶ presheaves C := c₀'
  have hapex : colimitConeApex c₀ = P := hapex'
  refine ⟨N, hN, c₀ ≫ L, hfilt, (localization_isLeftAdjoint cone).isColimitDiagram_comp c₀ hc₀,
    ?_, fun n ↦ ?_⟩
  · obtain ⟨e⟩ := nonempty_iso_localization_ι cone y
    have hapexL : colimitConeApex (c₀ ≫ L) = (X.ι ≫ L).app (op ⦋0⦌) y := by
      change L.app (op ⦋0⦌) (colimitConeApex c₀) = _
      rw [hapex]
      rfl
    exact ⟨eqToIso (congrArg HomotopyCategory.mk hapexL) ≪≫ e⟩
  · obtain ⟨K, hK, g, q', hqbase', hq, hqapex'⟩ := hstage n
    let q : simplicialRightCone K ⟶ presheaves C := q'
    have hqapex : colimitConeApex q = (simplicialRightConeDiagram.app N ≫ c₀).app (op ⦋0⦌) n :=
      hqapex'
    have hqbase : simplicialRightConeDiagram.app K ≫ q = g ≫ printedYonedaEmbedding C := hqbase'
    have hv : (simplicialRightConeDiagram.app N ≫ c₀ ≫ L).app (op ⦋0⦌) n =
        colimitConeApex (q ≫ L) := by
      change L.app (op ⦋0⦌) ((simplicialRightConeDiagram.app N ≫ c₀).app (op ⦋0⦌) n) =
        L.app (op ⦋0⦌) (colimitConeApex q)
      rw [hqapex]
    rw [hv]
    refine isStableUnderKappaSmallColimits_kappaColimitClosure _ hK (q ≫ L)
      ((localization_isLeftAdjoint cone).isColimitDiagram_comp q hq) fun k ↦ ?_
    apply le_kappaColimitClosure
    refine ⟨(g.app (op ⦋0⦌) k).down, ?_⟩
    change L.app (op ⦋0⦌) ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k) = _
    rw [hqbase]
    rfl

end Generation

section IndEquivalence

variable [C.Quasicategory]

/-- The inclusion `D ≃ D₀ ⊆ X`. -/
abbrev smallModelInclusion :
    lift.{u, u + 1}.obj (smallModel cone hκ hshape) ⟶ (localPresheaves cone : SSet.{u + 1}) :=
  smallModelEquiv cone hκ hshape ≫ (closureSubcategory κ cone).ι

theorem isFullyFaithful_smallModelInclusion :
    SimplicialMap.IsFullyFaithful (smallModelInclusion cone hκ hshape) :=
  SimplicialMap.IsFullyFaithful.comp
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences_smallModelEquiv cone hκ hshape))).1
    (isFullyFaithful_fullSubcategory_ι _)

/-- Every object of `D₀` is equivalent to an object in the image of `D`. -/
theorem exists_iso_smallModelInclusion {z : (localPresheaves cone : SSet.{u + 1}) _⦋0⦌}
    (hz : closureVertices κ cone z) :
    ∃ x, Nonempty (HomotopyCategory.mk ((smallModelInclusion cone hκ hshape).app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk z) := by
  let e := smallModelEquiv cone hκ hshape
  have hes : (mapHomotopyCategory e).EssSurj :=
    ((SimplicialMap.isGeometricEquivalence_iff e).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e
        (categoricalEquivalences_smallModelEquiv cone hκ hshape))).2
  obtain ⟨x, ⟨i⟩⟩ := hes.mem_essImage (HomotopyCategory.mk
    (⟨z, (mem_vertexSubcategory_obj_zero _ _).2 hz⟩ : (closureSubcategory κ cone : SSet.{u + 1}) _⦋0⦌))
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  exact ⟨x, ⟨(mapHomotopyCategory (closureSubcategory κ cone).ι).mapIso i⟩⟩

include hκ hshape in
/-- The objects of `D` are carried to `κ`-compact objects of `X`. -/
theorem isKappaCompactObject_smallModelInclusion (x) :
    IsKappaCompactObject.{u + 1, u, u} κ ((smallModelInclusion cone hκ hshape).app (op ⦋0⦌) x) :=
  isKappaCompactObject_of_closureVertices cone hκ hshape
    ((mem_vertexSubcategory_obj_zero _ _).1 ((smallModelEquiv cone hκ hshape).app (op ⦋0⦌) x).property)

include hκ hshape in
/-- **`Ind_κ(D) ≃ X`**, as in the proof of HTT Lemma 6.3.4.2: there is a `κ`-continuous functor
`Ind_κ(D) → X` whose restriction along the Yoneda embedding is equivalent to `D ≃ D₀ ⊆ X`
(HTT Proposition 5.3.5.10), and every such functor is a categorical equivalence
(HTT Proposition 5.3.5.11). -/
theorem exists_isCategoricalEquivalence_ind :
    ∃ F : (indObjects (smallModel cone hκ hshape) κ : SSet.{u + 1}) ⟶
        (localPresheaves cone : SSet.{u + 1}),
      IsSmallKappaContinuous.{u + 1, u, u} F κ ∧
      AreHomotopic (printedIndYoneda (smallModel cone hκ hshape) hκ ≫ F)
        (smallModelInclusion cone hκ hshape) ∧
      SimplicialMap.IsCategoricalEquivalence F := by
  let D := smallModel cone hκ hshape
  let X := (localPresheaves cone : SSet.{u + 1})
  let Φ := smallModelInclusion cone hκ hshape
  have hX := hasSmallKappaFilteredColimits_localPresheaves hκ cone
  obtain ⟨F, hF, hFΦ⟩ := IndEquivalenceCriterion.exists_kappaContinuous_extension D hκ hX Φ
  refine ⟨F, hF, hFΦ, SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ ?_⟩
  refine (IndEquivalenceCriterion.categoricalEquivalences_iff_of_kappaContinuous D hκ hX hF).2
    ⟨isFullyFaithful_of_areHomotopic hFΦ.symm (isFullyFaithful_smallModelInclusion cone hκ hshape),
      fun x ↦ ?_, fun T hbase hcol z ↦ ?_⟩
  · obtain ⟨i⟩ := hFΦ.nonempty_iso_app (ULift.up x)
    exact (isKappaCompactObject_smallModelInclusion cone hκ hshape (ULift.up x)).of_iso i.symm
  · have hpt : IndCanonicalRepresentative.smallKappaFilteredShapes.{u, u, u + 1} κ (Δ[0] : SSet.{u + 1}) :=
      ⟨fun _ ↦ inferInstance, isKappaFiltered_point hκ⟩
    have hiso {a b : X.HomotopyCategory} (e : a ≅ b) (ha : T a) : T b :=
      prop_of_iso_of_filtered (stableUnderColimitsOfShape_iff.2 (hcol _ hpt)) e ha
    obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    obtain ⟨N, hN, c, hfilt, hc, ⟨i⟩, hv⟩ := exists_closure_presentation cone hκ z
    refine hiso i (hcol N ⟨hN, hfilt⟩ c hc fun n ↦ ?_)
    obtain ⟨x, ⟨j⟩⟩ := exists_iso_smallModelInclusion cone hκ hshape (hv n)
    obtain ⟨k⟩ := hFΦ.nonempty_iso_app x
    exact hiso (k ≪≫ j) (hbase x)

end IndEquivalence

end

end HigherToposTheory.ColimitCompletion
