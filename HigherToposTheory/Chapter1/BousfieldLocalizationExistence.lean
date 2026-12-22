module

public import HigherToposTheory.Chapter1.AccessibleSubcategories
public import HigherToposTheory.Chapter1.BousfieldLocalEquivalences
public import HigherToposTheory.Chapter1.BousfieldQuillenTransfer
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

import all HigherToposTheory.Chapter1.BousfieldLocalizationGenerators
import HigherToposTheory.Chapter1.AccessibleSubcategoryInverseImage
import HigherToposTheory.Chapter1.PerfectModelRecognition
import HigherToposTheory.Chapter1.SmallObjectPreservation
import HigherToposTheory.Chapter1.SmithAccessibleArrowClasses
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas

/-!
# Existence of left Bousfield localizations

[HTT Proposition A.3.7.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=926),
April 2017, printed pp. 908–910. For a left proper combinatorial simplicial model category and
a small set `S` of maps, the original cofibrations and the `S`-equivalences define a left proper
combinatorial simplicial model structure on the same simplicially enriched category. Its fibrant
objects are the `S`-local objects which are fibrant in the original model.

The `S`-equivalences are the class `bousfieldWeakEquivalences` of HTT A.3.7.4, which takes a class
of maps in the original category as the source does. It is defined by the derived mapping spaces
of the original model. The model structure is obtained from Smith's recognition theorem
A.2.6.10. The input that uses smallness of `S` is the accessibility of the `S`-equivalences: a small
object argument gives an accessible functor `L` with `X ⟶ L X` an `S`-equivalence and `L X`
fibrant and local, and `f` is an `S`-equivalence exactly when `L f` is an original weak
equivalence.

`exists_bousfieldLocalization_of_accessible` isolates this input, for an arbitrary class `S`.

## Differences from the printed proof

The statement is correct, but two steps of the printed proof need a change.

* The source says that a fibrant object is `S`-local if and only if it has the extension property
  for the pushout products of the maps in `S` with `∂Δⁿ → Δⁿ`. This needs cofibrant domains. Let
  `G` be the group with two elements, and take simplicial sets with an action of `G` and the
  projective model structure. Let `f` be the cofibration from the point to the disjoint union of
  the point and `G`, and let `X` be the disjoint union of two copies of `EG`. No simplex of `X` is
  fixed by `G`, so the extension property is empty. But the homotopy fixed points of `X` are two
  points and `X` is not contractible, so `X` is not `f`-local. We first replace the maps in `S` by
  weakly equivalent cofibrations between cofibrant objects.
* The source deduces the compatibility with the simplicial structure from HTT A.3.1.7. That result
  assumes that all objects are cofibrant and that weak equivalences are stable under filtered
  colimits. We use the description of the trivial cofibrations by lifting properties instead.
-/

public section

open CategoryTheory Limits Cardinal HomotopicalAlgebra MorphismProperty

universe w s v v' u u'

namespace HigherToposTheory

noncomputable section

section Accessibility

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- The inverse image of an accessible full subcategory under an accessible functor is accessible.
In contrast to HTT A.2.6.7 the two ranks need not agree. -/
theorem IsAccessibleSubcategory.inverseImage
    [IsLocallyPresentable.{w} C] [IsLocallyPresentable.{w} D]
    {P : ObjectProperty D} (hP : IsAccessibleSubcategory.{w} P) (F : C ⥤ D)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [F.IsCardinalAccessible κ] :
    IsAccessibleSubcategory.{w} (P.inverseImage F) := by
  obtain ⟨ρ, _, hP⟩ := hP
  obtain ⟨θ, hρθ, hLocal⟩ := hP.eventually_containsSmallFilteredSubcolimits
  obtain ⟨σ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} D
  let μ := max κ (max θ σ)
  have hκμ : κ ≤ μ := le_max_left _ _
  have hθμ : θ ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have hσμ : σ ≤ μ := (le_max_right _ _).trans (le_max_right _ _)
  have hμ : ℵ₀ ≤ μ := (Fact.out : κ.IsRegular).aleph0_le.trans hκμ
  let τ : Cardinal.{w} := Order.succ (2 ^ μ)
  have hμτ : μ < τ := (cantor μ).trans (Order.lt_succ _)
  let : Fact τ.IsRegular := ⟨isRegular_succ (hμ.trans (cantor μ).le)⟩
  let : IsCardinalAccessibleCategory D τ :=
    (SharplyLT.succ_two_pow_of_le hσμ hμ).isCardinalAccessibleCategory D
  have hP' : IsKappaAccessibleSubcategory P τ :=
    isKappaAccessibleSubcategory_of_containsSmallFilteredSubcolimits
      (hρθ.trans (hθμ.trans hμτ.le)) hP.closedUnderColimits
      (hLocal τ (hθμ.trans_lt hμτ) (hasSharpCardinalBound_succ_two_pow (hρθ.trans hθμ) hμ))
  let : F.IsCardinalAccessible τ := F.isCardinalAccessible_of_le (hκμ.trans hμτ.le)
  exact ⟨τ, inferInstance, hP'.inverseImage F⟩

private theorem mapArrow_isCardinalAccessible [HasColimitsOfSize.{w, w} C]
    (F : C ⥤ D) (κ : Cardinal.{w}) [Fact κ.IsRegular] [F.IsCardinalAccessible κ] :
    F.mapArrow.IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    let := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    refine ⟨fun {_} ↦ ⟨fun {_} hc ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
    · exact isColimitOfPreserves F (isColimitOfPreserves Arrow.leftFunc hc)
    · exact isColimitOfPreserves F (isColimitOfPreserves Arrow.rightFunc hc)

private def toPoint [HasTerminal C] : C ⥤ Arrow C where
  obj X := Arrow.mk (terminal.from X)
  map f := Arrow.homMk f (𝟙 _) (terminal.hom_ext _ _)
  map_id _ := Arrow.hom_ext _ _ rfl rfl
  map_comp _ _ := Arrow.hom_ext _ _ rfl (Category.id_comp _).symm

private theorem toPoint_isCardinalAccessible [HasTerminal C] [HasColimitsOfSize.{w, w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] : (toPoint (C := C)).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    let K := (Functor.const C).obj (⊤_ C)
    let : K.IsCardinalAccessible κ := inferInstance
    let := K.preservesColimitsOfShape_of_isCardinalAccessible κ J
    refine ⟨fun {_} ↦ ⟨fun {c} hc ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
    · change IsColimit ((𝟭 C).mapCocone c)
      exact isColimitOfPreserves (𝟭 C) hc
    · change IsColimit (K.mapCocone c)
      exact isColimitOfPreserves K hc

end Accessibility

private theorem isSmall_sup {C : Type u} [Category.{v} C] (P Q : MorphismProperty C)
    [IsSmall.{w} P] [IsSmall.{w} Q] : IsSmall.{w} (P ⊔ Q) where
  small_toSet := by
    have : (P ⊔ Q).toSet = P.toSet ∪ Q.toSet := rfl
    rw [this]
    infer_instance

variable {C : Type u} [Category.{v} C] [EnrichedOrdinaryCategory SSet.{s} C]
  [original : ModelCategory C]
  (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)

/-- Existence of the localization at an arbitrary class `S`, given that the `S`-equivalences are
accessible. The weak equivalences, the tensors and the locality test are those of the original
simplicial model category. -/
theorem exists_bousfieldLocalization_of_accessible [IsLocallyPresentable.{w} C]
    (hL : IsLeftProper C) (I : MorphismProperty C) [IsSmall.{w} I]
    (hI : cofibrations C = weakSaturation.{w} I) (S : MorphismProperty C)
    (hS : IsAccessibleSubcategory.{w}
      (fun f : Arrow C ↦ bousfieldWeakEquivalences T hT S f.hom)) :
    ∃ M : ModelCategory C,
      modelCofibrations M = modelCofibrations original ∧
      modelWeakEquivalences M = bousfieldWeakEquivalences (A := original) T hT S ∧
      (∃ (I' : MorphismProperty C) (_ : IsSmall.{w} I'),
        modelCofibrations M = weakSaturation.{w} I') ∧
      (∃ (J' : MorphismProperty C) (_ : IsSmall.{w} J'),
        modelCofibrations M ⊓ modelWeakEquivalences M = weakSaturation.{w} J') ∧
      (letI := M; T.IsModelCompatible) ∧
      (letI := M; IsLeftProper C) ∧
      ∀ X : C, modelIsFibrant M X ↔
        modelIsFibrant original X ∧
          bousfieldLocalObjects (A := original) T hT S ((modelWeakEquivalences original).Q.obj X) := by
  let W := bousfieldWeakEquivalences T hT S
  let := isWeaklySaturated_cofibrations_inf_bousfieldWeakEquivalences.{w} T hT S hL
  have hR : (cofibrations C).rlp ≤ W := by
    rw [cofibrations_rlp]
    exact fun _ _ p hp ↦ weakEquivalences_le_bousfieldWeakEquivalences T hT S p hp.2
  have hfib (X : C) : (cofibrations C ⊓ W).rlp (terminal.from X) ↔
      modelIsFibrant original X ∧
        bousfieldLocalObjects T hT S ((modelWeakEquivalences original).Q.obj X) := by
    rw [rlp_cofibrations_inf_bousfieldWeakEquivalences_iff T hT S hL]
    constructor
    · rintro ⟨hX, h⟩
      exact ⟨hX, (bousfieldLocalObjects_obj_iff T hT S X).2 h⟩
    · rintro ⟨hX, h⟩
      let : IsFibrant X := hX
      exact ⟨hX, (bousfieldLocalObjects_obj_iff T hT S X).1 h⟩
  obtain ⟨M, hc, hw, hf, J, _, hJ⟩ := exists_combinatorialModelCategory_of_accessible
    (cofibrations C) W I hI hS hR
  change modelCofibrations M = modelCofibrations original at hc
  change modelWeakEquivalences M = W at hw
  change @fibrations C _ M.categoryWithFibrations = _ at hf
  let : ModelCategory C := original
  refine ⟨M, hc, hw, ⟨I, inferInstance, hc.trans hI⟩, ⟨J, inferInstance, hJ⟩, ?_, ?_, ?_⟩
  · refine ⟨fun A B K L i j hi hj ↦ ?_, fun A B K L i j hi hj ht ↦ ?_⟩
    · have hi' : modelCofibrations original i := hc ▸ hi.mem
      have h : modelCofibrations original (T.pushoutProduct i j) :=
        (hT.1 i j ((cofibration_iff i).2 hi') hj).mem
      let := M
      exact ⟨hc.ge _ h⟩
    · have hi' : modelCofibrations original i := hc ▸ hi.mem
      change (modelCofibrations M ⊓ modelWeakEquivalences M) (T.pushoutProduct i j)
      rw [hc, hw]
      rcases ht with ht | ht
      · have hiw : W i := hw ▸ ht.mem
        exact cofibrations_inf_bousfieldWeakEquivalences_pushoutProduct T hT S hL i ⟨hi', hiw⟩ j
      · have h := hT.2 i j ((cofibration_iff i).2 hi') hj (Or.inr ht)
        exact ⟨h.1, weakEquivalences_le_bousfieldWeakEquivalences T hT S _ h.2⟩
  · change (modelWeakEquivalences M).IsStableUnderCobaseChangeAgainst (modelCofibrations M)
    rw [hc, hw]
    exact isStableUnderCobaseChangeAgainst_bousfieldWeakEquivalences T hT S hL
  · intro X
    refine Iff.trans ?_ (hfib X)
    let := M
    exact ⟨fun h ↦ hf.le _ h.mem, fun h ↦ ⟨hf.ge _ h⟩⟩

/-- For a small set `S`, the `S`-equivalences form an accessible full subcategory of the category
of arrows. -/
theorem isAccessibleSubcategory_bousfieldWeakEquivalences [IsLocallyPresentable.{w} C]
    (hL : IsLeftProper C) (I J : MorphismProperty C) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : cofibrations C = weakSaturation.{w} I)
    (hJ : trivialCofibrations C = weakSaturation.{w} J)
    (S : MorphismProperty C) [IsSmall.{w} S] :
    IsAccessibleSubcategory.{w} (fun f : Arrow C ↦ bousfieldWeakEquivalences T hT S f.hom) := by
  let W := bousfieldWeakEquivalences T hT S
  let := isWeaklySaturated_cofibrations_inf_bousfieldWeakEquivalences.{w} T hT S hL
  -- Lifting against `G` characterizes fibrant local objects, and `G` consists of `S`-equivalences.
  let g (x : S.toSet × ℕ) := T.pushoutProduct
    (CofibrantGeneratorReplacement.ofHom x.1.val.hom).hom (SSet.boundary.{s} x.2).ι
  let G : MorphismProperty C := J ⊔ ofHoms g
  let : IsSmall.{w} (ofHoms g) := isSmall_ofHoms _
  let : IsSmall.{w} G := isSmall_sup _ _
  have hG : weakSaturation.{w} G ≤ cofibrations C ⊓ W := by
    refine weakSaturation_le (sup_le ?_ ?_)
    · refine (le_weakSaturation.{w} J).trans ?_
      rw [← hJ]
      exact inf_le_inf_left _ (weakEquivalences_le_bousfieldWeakEquivalences T hT S)
    · rintro _ _ _ ⟨x⟩
      exact cofibrations_inf_bousfieldWeakEquivalences_pushoutProduct T hT S hL _
        (cofibrations_inf_bousfieldWeakEquivalences_ofHom T hT S _ x.1.property) _
  have hlocal (X : C) (hX : G.rlp (terminal.from X)) :
      ∃ _ : IsFibrant X, IsFibrantMappingLocal T hT (bousfieldGenerators S) X := by
    have hfib : IsFibrant X := by
      rw [isFibrant_iff, fibration_iff, ← trivialCofibrations_rlp, hJ, rlp_weakSaturation]
      exact antitone_rlp le_sup_left _ hX
    exact ⟨hfib, isFibrantMappingLocal_of_hasLiftingProperty T hT S X
      fun A B f hf n ↦ hX _ (Or.inr (ofHoms.mk (f := g) (⟨Arrow.mk f, hf⟩, n)))⟩
  -- The accessible local fibrant replacement.
  obtain ⟨d, hd⟩ := exists_smallObjectFactorization G
  let endpoints : G.toSet ⊕ G.toSet → C := Sum.elim (fun a ↦ a.1.left) (fun a ↦ a.1.right)
  obtain ⟨κ, _, hκ⟩ := (ObjectProperty.ofObj endpoints).le_isCardinalPresentable.{w}
  let : (factorizationDiagram d).IsCardinalAccessible κ :=
    hd κ (fun a ↦ hκ _ ⟨Sum.inl a⟩) (fun a ↦ hκ _ ⟨Sum.inr a⟩)
  let L : C ⥤ C := toPoint ⋙ factorizationDiagram d ⋙ (evaluation _ C).obj 1
  let : (toPoint (C := C)).IsCardinalAccessible κ := toPoint_isCardinalAccessible κ
  let : ((evaluation (Fin 3) C).obj 1).IsCardinalAccessible κ := ⟨fun _ _ _ ↦ inferInstance⟩
  let : L.IsCardinalAccessible κ := by dsimp only [L]; infer_instance
  let : L.mapArrow.IsCardinalAccessible κ := mapArrow_isCardinalAccessible L κ
  let η (X : C) : X ⟶ L.obj X := d.i.app (toPoint.obj X)
  have hη (X : C) : W (η X) := (hG _ (d.hi _)).2
  have hLX (X : C) := hlocal (L.obj X) (by
    have h : G.rlp (d.p.app (toPoint.obj X)) := d.hp _
    rwa [show d.p.app (toPoint.obj X) = terminal.from (L.obj X) from terminal.hom_ext _ _] at h)
  let : HasColimitsOfSize.{w, w} (Arrow C) := ⟨fun _ _ ↦ Arrow.hasColimitsOfShape⟩
  let : IsLocallyPresentable.{w} (Arrow C) := by
    obtain ⟨σ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
    let : IsCardinalLocallyPresentable (Arrow C) σ := {}
    exact ⟨σ, inferInstance, inferInstance⟩
  obtain ⟨τ, _, -, -, hτ⟩ := smith_accessible_arrowClasses I J hI hJ
  have hEq : (fun f : Arrow C ↦ W f.hom) =
      ObjectProperty.inverseImage (fun f : Arrow C ↦ weakEquivalences C f.hom) L.mapArrow := by
    funext f
    apply propext
    change W f.hom ↔ weakEquivalences C (L.map f.hom)
    have hn : f.hom ≫ η f.right = η f.left ≫ L.map f.hom := d.i.naturality (toPoint.map f.hom)
    constructor
    · intro hf
      obtain ⟨_, hX⟩ := hLX f.left
      obtain ⟨_, hY⟩ := hLX f.right
      refine (weakEquivalence_iff _).1
        (weakEquivalence_of_bousfieldWeakEquivalences T hT S hL hX hY _ ?_)
      refine W.of_precomp _ _ (hη f.left) ?_
      rw [← hn]
      exact W.comp_mem _ _ hf (hη _)
    · intro hf
      refine W.of_postcomp _ _ (hη f.right) ?_
      rw [hn]
      exact W.comp_mem _ _ (hη _) (weakEquivalences_le_bousfieldWeakEquivalences T hT S _ hf)
  change IsAccessibleSubcategory.{w} (fun f : Arrow C ↦ W f.hom)
  rw [hEq]
  exact IsAccessibleSubcategory.inverseImage ⟨τ, inferInstance, hτ⟩ L.mapArrow κ

/-- **HTT Proposition A.3.7.3.** Let `C` be a left proper combinatorial simplicial model category
and `S` a small set of maps. The original cofibrations and the `S`-equivalences define a model
structure `M` on the same category. It is combinatorial, simplicial for the same enrichment,
tensors and cotensors, and left proper. An object is fibrant for `M` exactly when it is fibrant in
the original model and its image in the original homotopy category is `S`-local.

The source assumes in addition that `S` consists of cofibrations. The proof replaces each map in
`S` by a weakly equivalent cofibration between cofibrant objects, so this is not needed. The
replacement is also necessary for cofibrations whose domain is not cofibrant. The maps in
`S` are always weak equivalences of `M`, by `le_bousfieldWeakEquivalences`. -/
theorem exists_bousfieldLocalization [IsLocallyPresentable.{w} C]
    (hL : IsLeftProper C) (I J : MorphismProperty C) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : cofibrations C = weakSaturation.{w} I)
    (hJ : trivialCofibrations C = weakSaturation.{w} J)
    (S : MorphismProperty C) [IsSmall.{w} S] :
    ∃ M : ModelCategory C,
      modelCofibrations M = modelCofibrations original ∧
      modelWeakEquivalences M = bousfieldWeakEquivalences (A := original) T hT S ∧
      (∃ (I' : MorphismProperty C) (_ : IsSmall.{w} I'),
        modelCofibrations M = weakSaturation.{w} I') ∧
      (∃ (J' : MorphismProperty C) (_ : IsSmall.{w} J'),
        modelCofibrations M ⊓ modelWeakEquivalences M = weakSaturation.{w} J') ∧
      (letI := M; T.IsModelCompatible) ∧
      (letI := M; IsLeftProper C) ∧
      ∀ X : C, modelIsFibrant M X ↔
        modelIsFibrant original X ∧
          bousfieldLocalObjects (A := original) T hT S ((modelWeakEquivalences original).Q.obj X) :=
  exists_bousfieldLocalization_of_accessible T hT hL I hI S
    (isAccessibleSubcategory_bousfieldWeakEquivalences T hT hL I J hI hJ S)

end

end HigherToposTheory
