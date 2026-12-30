module

public import HigherToposTheory.Chapter2.MinimalInnerFibrations
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter5.IndCanonicalRepresentative
public import HigherToposTheory.Chapter5.KappaClosed
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter5.ProductPreservingCompactGeneration
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AccessibilityCharacterizations
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter5.IndEquivalenceCriterion
import HigherToposTheory.Chapter5.IndSmallColimitCocompletion
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.ColimitCompletion.SmallModel
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter6.CompactOvercategoryCofinality
import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter5.IndFinitePosetDiagrams

/-!
# Compactly generated ∞-categories as Ind-completions

Formalizes the paragraph after
[HTT Definition 5.5.7.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=519)
(printed p. 501), April 9, 2017:

> The proof of Theorem 5.5.1.1 shows that an ∞-category `C` is `κ`-compactly generated if and
> only if there exists a small ∞-category `D` which admits `κ`-small colimits and an equivalence
> `C ≃ Ind_κ(D)`. In fact, we can choose `D` to be (a minimal model of) the ∞-category of
> `κ`-compact objects of `C`.

Here `C : SSet.{u + 1}` is a quasicategory, `κ : Cardinal.{u}`, small means `u`-small, and
`Ind_κ(D)` is `indObjects D κ` for a quasicategory `D : SSet.{u}`.

## Main results

* `IsKappaCompactlyGeneratedQuasicategory.isKappaClosed_of_smallModel`: a small model of the
  `κ`-compact objects of a `κ`-compactly generated `C` admits `κ`-small colimits.
* `IsKappaCompactlyGeneratedQuasicategory.exists_categoricalEquivalence_indObjects_of_smallModel`:
  for every small quasicategory `D` and every categorical equivalence `e` from `D` to the full
  subcategory of `κ`-compact objects of `C`, there is a `κ`-continuous categorical equivalence
  `Ind_κ(D) ⟶ C` whose restriction along the Yoneda embedding is homotopic to `e` followed by the
  inclusion. This is the second sentence of the source for every small model.
* `IsKappaCompactlyGeneratedQuasicategory.exists_smallModel_kappaCompactObjects` and
  `IsKappaCompactlyGeneratedQuasicategory.exists_minimal_smallModel_kappaCompactObjects`: small
  models exist, and they can be chosen minimal in the sense of HTT Definition 2.3.3.1.
* `isKappaCompactlyGeneratedQuasicategory_indObjects`: `Ind_κ(D)` is `κ`-compactly generated when
  `D` is small with `κ`-small colimits.
* `isKappaCompactlyGeneratedQuasicategory_iff_exists_indObjects`: the equivalence of the first
  sentence. Regularity of `κ` is part of both sides (of `κ`-accessibility and of `IsKappaClosed`),
  so it is not a separate hypothesis.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory.IndCanonicalRepresentative
open LeanFormalizations.Quasicategories
  (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse quasicategory_ulift_iff)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{u}}

/-- A `κ`-compactly generated quasicategory admits small colimits, so its full subcategory of
`κ`-compact objects admits `κ`-small colimits. -/
theorem IsKappaCompactlyGeneratedQuasicategory.isKappaClosed_kappaCompactObjects
    (hC : IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ) :
    IsKappaClosed (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1}) κ :=
  HigherToposTheory.isKappaClosed_kappaCompactObjects.{u, u + 1}
    (isPresentableQuasicategory_iff_isIndAccessible.1 hC.1).2 hC.2.1.isRegular

/-- **HTT §5.5.7, after Definition 5.5.7.1.** A small model of the `κ`-compact objects of a
`κ`-compactly generated quasicategory admits `κ`-small colimits. -/
theorem IsKappaCompactlyGeneratedQuasicategory.isKappaClosed_of_smallModel
    (hC : IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ)
    {D : SSet.{u}} [D.Quasicategory]
    {e : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶
      (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1})}
    (he : categoricalEquivalences e) : IsKappaClosed D κ := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  let : (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1}).Quasicategory :=
    hC.isKappaClosed_kappaCompactObjects.quasicategory
  obtain ⟨eInv, he1, he2⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have heInv : categoricalEquivalences eInv :=
    (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨e, he2, he1⟩
  exact ColimitCompletion.IsKappaClosed.of_lift
    (ColimitCompletion.IsKappaClosed.of_categoricalEquivalences heInv
      hC.isKappaClosed_kappaCompactObjects)

/-- **HTT §5.5.7, after Definition 5.5.7.1.** Let `C` be `κ`-compactly generated and let `D` be a
small model of its full subcategory `C^κ` of `κ`-compact objects, by a categorical equivalence
`e : D ⟶ C^κ`. Then there is a categorical equivalence `F : Ind_κ(D) ⟶ C`. It preserves small
`κ`-filtered colimits, and its restriction along the Yoneda embedding `D ⟶ Ind_κ(D)` is homotopic
to `e` followed by the inclusion `C^κ ⊆ C`. -/
theorem IsKappaCompactlyGeneratedQuasicategory.exists_categoricalEquivalence_indObjects_of_smallModel
    (hC : IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ)
    {D : SSet.{u}} [D.Quasicategory]
    {e : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶
      (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1})}
    (he : categoricalEquivalences e) :
    ∃ F : (indObjects D κ : SSet.{u + 1}) ⟶ C,
      categoricalEquivalences F ∧ IsSmallKappaContinuous.{u + 1, u, u} F κ ∧
        AreHomotopic (printedIndYoneda D hC.2.1.isRegular ≫ F)
          (e ≫ (kappaCompactObjects.{u + 1, u, u} C κ).ι) := by
  have hκ := hC.2.1.isRegular
  have hCol : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ := hC.2.1
  let L := SSet.uliftFunctor.{u + 1, u}
  let Cκ : SSet.{u + 1} := (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1})
  let ι : Cκ ⟶ C := (kappaCompactObjects.{u + 1, u, u} C κ).ι
  let : (L.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let : Cκ.Quasicategory := hC.isKappaClosed_kappaCompactObjects.quasicategory
  obtain ⟨eInv, he1, he2⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  let j' : L.obj D ⟶ C := e ≫ ι
  have hj' : SimplicialMap.IsFullyFaithful j' := SimplicialMap.IsFullyFaithful.comp
    ((SimplicialMap.isGeometricEquivalence_iff e).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he)).1
    (isFullyFaithful_fullSubcategory_ι _)
  have hj'c (s : (L.obj D) _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} κ (j'.app (op ⦋0⦌) s) :=
    (mem_kappaCompactObjects_obj_zero _).1 (e.app (op ⦋0⦌) s).property
  obtain ⟨F, hF, hjF⟩ :=
    IndEquivalenceCriterion.exists_kappaContinuous_extension D hκ hCol j'
  refine ⟨F, ?_, hF, hjF⟩
  have hff : SimplicialMap.IsFullyFaithful F :=
    IndEquivalenceCriterion.isFullyFaithful_of_kappaContinuous D hκ hF
      (isFullyFaithful_of_areHomotopic hjF.symm hj') fun c ↦ by
        obtain ⟨i⟩ := hjF.nonempty_vertex_iso (ULift.up c)
        exact .of_retract (Retract.ofIso i) (hj'c _)
  refine (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse F).2
    ⟨⟨fun y ↦ ?_⟩,
      (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
        F).1 hff⟩
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  obtain ⟨I, hIs, c, hI, hc, hcI, ⟨i⟩⟩ := hC.2.isFilteredColimitOfCompactObjects y
  let b₀ : I ⟶ Cκ := Subcomplex.lift (simplicialRightConeDiagram.app I ≫ c)
    (range_le_fullSubcategory_of_vertices _ _ fun k ↦ hcI k)
  have hb₀ : b₀ ≫ ι = simplicialRightConeDiagram.app I ≫ c := Subcomplex.lift_ι _ _
  let d : I ⟶ L.obj D := b₀ ≫ eInv
  obtain ⟨t, ht, htc⟩ := hF.domain.exists_colimit hI (d ≫ printedIndYoneda D hκ)
  obtain ⟨i'⟩ := nonempty_iso_of_homotopic_base (hF.preserves_colimit hI t htc) hc (by
    have h₁ : simplicialRightConeDiagram.app I ≫ t ≫ F = d ≫ printedIndYoneda D hκ ≫ F :=
      (Category.assoc _ t F).symm.trans ((congrArg (· ≫ F) ht).trans (Category.assoc _ _ _))
    have h₂ : AreHomotopic (d ≫ j') (simplicialRightConeDiagram.app I ≫ c) := by
      have h := (((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 he2).comp_left b₀).comp_right ι
      rw [Category.comp_id, hb₀] at h
      simpa only [d, j', Category.assoc] using h
    exact h₁ ▸ (hjF.comp_left d).trans h₂)
  exact ⟨HomotopyCategory.mk (colimitConeApex t), ⟨i' ≪≫ i⟩⟩

omit [C.Quasicategory] in
/-- The `κ`-compact objects of a `κ`-compactly generated quasicategory have a small model. -/
theorem IsKappaCompactlyGeneratedQuasicategory.exists_smallModel_kappaCompactObjects
    (hC : IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory)
      (e : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶
        (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1})),
      categoricalEquivalences e :=
  isEssentiallySmallQuasicategory_iff_exists_smallModel.1
    hC.2.isKappaAccessibleByCompactObjects.2.2.1

omit [C.Quasicategory] in
/-- **HTT §5.5.7, after Definition 5.5.7.1.** The small model of the `κ`-compact objects of a
`κ`-compactly generated quasicategory can be chosen to be a minimal quasicategory. -/
theorem IsKappaCompactlyGeneratedQuasicategory.exists_minimal_smallModel_kappaCompactObjects
    (hC : IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory)
      (e : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶
        (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1})),
      IsMinimalQuasicategory D ∧ categoricalEquivalences e := by
  obtain ⟨D₀, hD₀, e₀, he₀⟩ := hC.exists_smallModel_kappaCompactObjects
  let q := terminal.from D₀
  let : InnerFibration q := (quasicategory_iff_innerFibration D₀).1 hD₀
  let A := minimalModel q
  have hmin : IsMinimalQuasicategory (A : SSet.{u}) := by
    unfold IsMinimalQuasicategory
    rw [show terminal.from (A : SSet.{u}) = A.ι ≫ q from terminal.hom_ext _ _]
    exact isMinimalInnerFibration_minimalModel q
  obtain ⟨H, h₀, h₁, -, -, hInv⟩ := isHomotopicRelOver_minimalModelRetraction q
  have hι : categoricalEquivalences A.ι :=
    categoricalEquivalences_of_retraction A.ι (minimalModelRetraction q)
      (ι_minimalModelRetraction q) H h₀ h₁ fun v ↦ (hInv v).nonempty_invStruct
  exact ⟨A, (quasicategory_iff_innerFibration _).2 hmin.1, (SSet.uliftFunctor.{u + 1, u}).map A.ι ≫ e₀,
    hmin, categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map hι) he₀⟩

/-- For a small quasicategory `D` with `κ`-small colimits, `Ind_κ(D)` is `κ`-compactly
generated. -/
theorem isKappaCompactlyGeneratedQuasicategory_indObjects {D : SSet.{u}}
    (hD : IsKappaClosed D κ) :
    IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} (indObjects D κ : SSet.{u + 1}) κ := by
  let : D.Quasicategory := hD.quasicategory
  have hInd : IsIndKappaAccessible.{u} (indObjects D κ : SSet.{u + 1}) κ :=
    ⟨hD.isRegular, D, inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩
  exact ⟨isPresentableQuasicategory_iff_isIndAccessible.2 ⟨⟨κ, hInd⟩, fun {K} hK d ↦
    admitsColimitsIndexedBy_smallShapes_indObjects hD hK d⟩, isIndKappaAccessible_iff.1 hInd⟩

/-- **HTT §5.5.7, after Definition 5.5.7.1.** A quasicategory `C` is `κ`-compactly generated if
and only if there are a small quasicategory `D` which admits `κ`-small colimits and a categorical
equivalence `Ind_κ(D) ⟶ C`. -/
theorem isKappaCompactlyGeneratedQuasicategory_iff_exists_indObjects :
    IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ ↔
      ∃ D : SSet.{u}, IsKappaClosed D κ ∧
        ∃ F : (indObjects D κ : SSet.{u + 1}) ⟶ C, categoricalEquivalences F := by
  constructor
  · intro hC
    obtain ⟨D, hD, e, he⟩ := hC.exists_smallModel_kappaCompactObjects
    obtain ⟨F, hF, -, -⟩ := hC.exists_categoricalEquivalence_indObjects_of_smallModel he
    exact ⟨D, hC.isKappaClosed_of_smallModel he, F, hF⟩
  · rintro ⟨D, hD, F, hF⟩
    let : D.Quasicategory := hD.quasicategory
    exact (isKappaCompactlyGeneratedQuasicategory_indObjects hD).of_categoricalEquivalences hF

end

end HigherToposTheory
