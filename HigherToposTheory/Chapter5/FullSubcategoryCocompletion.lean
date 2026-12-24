module

public import HigherToposTheory.Chapter5.GeneratedCocompletion
public import HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
import all HigherToposTheory.Chapter5.GeneratedCocompletion
import all HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import HigherToposTheory.Chapter5.LocalizationMorphismColimits
import all HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter2.InfinityColimits

/-!
# Freely adjoining colimits of prescribed small shapes

[HTT Remark 5.3.5.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=424), April 2017, printed
p. 406.

Let `𝒦` be a collection of small shapes. The smallest full subcategory of the presheaves on `A`
which contains the representable presheaves and is stable under the colimits indexed by `𝒦` is
obtained from `A` by freely adjoining these colimits.

* `isGeneratedCocompletion_fullSubcategory` verifies the hypotheses of
  `HigherToposTheory.Chapter5.GeneratedCocompletion` for a full subcategory which is known to be the
  smallest one.
* `generatedPresheafObjects` is the smallest one, defined as an intersection, and
  `isFreeCocompletion_generatedYoneda` is its universal property.

The first section shows how colimit cones lift to a stable full subcategory. The proofs of the
private lemmas `isColimitDiagram_of_comp_ι` and `isIso_linkPostcomp_ι` are adapted from pull
request 977 of this repository by ochachacha, which treats HTT Proposition 5.3.5.10. The first one
is `reflectsColimit_fullSubcategory` there.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

open PointwiseKanExtension

set_option backward.isDefEq.respectTransparency false

section FullSubcategory

variable {X K : SSet.{v}} {Q : ObjectProperty X.HomotopyCategory}

private theorem isColimitDiagram_of_comp_ι
    {c : simplicialRightCone K ⟶ (fullSubcategory X Q : SSet.{v})}
    (h : IsColimitDiagram (c ≫ (fullSubcategory X Q).ι)) : IsColimitDiagram c := by
  let p := simplicialRightConeDiagram.app K ≫ c
  let a := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have ha : (simplicialUndercategoryVertexEquiv p a).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hb : IsInfinityColimit (p ≫ (fullSubcategory X Q).ι)
      ((simplicialUndercategoryPostcomp p (fullSubcategory X Q).ι).app (op ⦋0⦌) a) := by
    rwa [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp, ha]
  exact ha ▸ (isInfinityColimit_iff_isColimitDiagram p a).1
    (isInfinityColimit_of_fullSubcategory Q p a hb)

/-- A colimit cone whose base and apex belong to a full subcategory lifts to a colimit cone in
this subcategory. -/
theorem IsColimitDiagram.exists_lift_fullSubcategory {q : simplicialRightCone K ⟶ X}
    (hq : IsColimitDiagram q) (hb : ∀ k, Q (HomotopyCategory.mk
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k)))
    (ha : Q (HomotopyCategory.mk (colimitConeApex q))) :
    ∃ q' : simplicialRightCone K ⟶ (fullSubcategory X Q : SSet.{v}),
      q' ≫ (fullSubcategory X Q).ι = q ∧ IsColimitDiagram q' := by
  have hr : Subcomplex.range q ≤ fullSubcategory X Q := by
    apply simplicialJoin_range_le_fullSubcategory Q q
    · exact range_le_fullSubcategory_of_vertices _ _ hb
    · refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_
      have hx : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})) := by
        apply SSet.yonedaEquiv.symm.injective
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have he : (simplicialJoinInr K Δ[0] ≫ q).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _)) =
          colimitConeApex q :=
        (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (Category.id_comp _))
      rw [hx]
      exact (congrArg (fun y ↦ Q (HomotopyCategory.mk y)) he).mpr ha
  exact ⟨Subcomplex.lift q hr, Subcomplex.lift_ι _ _, isColimitDiagram_of_comp_ι
    (by rwa [Subcomplex.lift_ι])⟩

/-- The full vertex image of a map to a full subcategory is the one in the ambient simplicial
set. -/
private theorem categoricalEquivalences_toFullVertexImage_of_comp_ι {S : SSet.{v}}
    {j : S ⟶ (fullSubcategory X Q : SSet.{v})}
    (h : categoricalEquivalences (toFullVertexImage (j ≫ (fullSubcategory X Q).ι))) :
    categoricalEquivalences (toFullVertexImage j) := by
  let i := (fullSubcategory X Q).ι
  let p : (fullSubcategory X Q : SSet.{v}).HomotopyCategory → Prop :=
    fun y ↦ HomotopyCategory.objEquiv y ∈ Set.range (j.app (op ⦋0⦌))
  let p' : X.HomotopyCategory → Prop :=
    fun y ↦ HomotopyCategory.objEquiv y ∈ Set.range ((j ≫ i).app (op ⦋0⦌))
  have hp (d : SimplexCategoryᵒᵖ) (x : (fullSubcategory X Q : SSet.{v}).obj d) :
      x ∈ (fullVertexImage j).obj d ↔ x.val ∈ (fullVertexImage (j ≫ i)).obj d := by
    rw [mem_fullSubcategory_obj p, mem_fullSubcategory_obj p']
    constructor
    · intro hx a
      obtain ⟨t, ht⟩ := hx a
      exact ⟨t, congrArg Subtype.val ht⟩
    · intro hx a
      obtain ⟨t, ht⟩ := hx a
      exact ⟨t, Subtype.ext ht⟩
  have hQ (d : SimplexCategoryᵒᵖ) (x : (fullVertexImage (j ≫ i) : SSet.{v}).obj d) :
      x.val ∈ (fullSubcategory X Q).obj d := by
    rw [mem_fullSubcategory_obj Q]
    intro a
    obtain ⟨t, ht⟩ := (mem_fullSubcategory_obj p' _).1 x.property a
    have := (mem_fullSubcategory_obj_zero Q _).1 (j.app (op ⦋0⦌) t).property
    exact (congrArg (fun y ↦ Q (HomotopyCategory.mk y)) ht).mp this
  let e : (fullVertexImage j : SSet.{v}) ≅ (fullVertexImage (j ≫ i) : SSet.{v}) :=
    NatIso.ofComponents (fun d ↦ Equiv.toIso
      { toFun := fun x ↦ ⟨x.val.val, (hp d _).1 x.property⟩
        invFun := fun x ↦ ⟨⟨x.val, hQ d x⟩, (hp d _).2 x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (by intros; rfl)
  have he : toFullVertexImage j ≫ e.hom = toFullVertexImage (j ≫ i) := rfl
  exact categoricalEquivalences.of_postcomp _ e.hom (categoricalEquivalences.of_isIso _)
    (he ▸ h)

variable [X.Quasicategory]

/-- The inclusion of a full subcategory stable under the colimits of shape `K` preserves these
colimits, when the ambient ∞-category has them. -/
theorem StableUnderColimitsOfShape.isColimitDiagram_comp_ι (hQ : StableUnderColimitsOfShape Q K)
    (hX : ∀ d : K ⟶ X, ∃ t : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ t = d ∧ IsColimitDiagram t)
    {q : simplicialRightCone K ⟶ (fullSubcategory X Q : SSet.{v})} (hq : IsColimitDiagram q) :
    IsColimitDiagram (q ≫ (fullSubcategory X Q).ι) :=
  LocalizationMorphismColimits.isColimitDiagram_fullSubcategory_ι
    (stableUnderColimitsOfShape_iff.1 hQ) hq (hX _)

omit [X.Quasicategory] in
/-- A full subcategory stable under the colimits of shape `K` has these colimits, when the ambient
∞-category has them. -/
theorem StableUnderColimitsOfShape.exists_isColimitDiagram (hQ : StableUnderColimitsOfShape Q K)
    (hX : ∀ d : K ⟶ X, ∃ t : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ t = d ∧ IsColimitDiagram t)
    (d : K ⟶ (fullSubcategory X Q : SSet.{v})) :
    ∃ q : simplicialRightCone K ⟶ (fullSubcategory X Q : SSet.{v}),
      simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q := by
  obtain ⟨t, ht, htc⟩ := hX (d ≫ (fullSubcategory X Q).ι)
  have hb (k) : Q (HomotopyCategory.mk
      ((simplicialRightConeDiagram.app K ≫ t).app (op ⦋0⦌) k)) := by
    rw [ht]
    exact (mem_fullSubcategory_obj_zero Q _).1 (d.app (op ⦋0⦌) k).property
  obtain ⟨q, hq, hqc⟩ := htc.exists_lift_fullSubcategory hb
    (stableUnderColimitsOfShape_iff.1 hQ t htc hb)
  refine ⟨q, ?_, hqc⟩
  apply (cancel_mono (fullSubcategory X Q).ι).1
  rw [Category.assoc, hq, ht]

end FullSubcategory

section LinkFullSubcategory

/-- The link of a map to a full subcategory is the link in the ambient ∞-category. This repeats
an argument of the proof of HTT Proposition 5.3.5.10. -/
private theorem isIso_linkPostcomp_ι {A B S : SSet.{v}} (P : ObjectProperty B.HomotopyCategory)
    {i : A ⟶ (fullSubcategory B P : SSet.{v})} {σ : S ⟶ (fullSubcategory B P : SSet.{v})}
    {i' : A ⟶ B} {τ : S ⟶ B} (w : i ≫ (fullSubcategory B P).ι = 𝟙 A ≫ i')
    (h : σ ≫ (fullSubcategory B P).ι = τ) : IsIso (linkPostcomp w h) := by
  have hi : i ≫ (fullSubcategory B P).ι = i' := w.trans (Category.id_comp _)
  subst i'
  subst τ
  let I := (fullSubcategory B P).ι
  let m := linkPostcomp (g₀ := 𝟙 A) (Category.id_comp (i ≫ I)).symm
    (rfl : σ ≫ I = _)
  let c := linkEvaluation (i ≫ I) (σ ≫ I)
  let j := linkProjection (i ≫ I) (σ ≫ I)
  have hr : Subcomplex.range c ≤ fullSubcategory B P := by
    apply simplicialJoin_range_le_fullSubcategory P c
    · rw [linkEvaluation_inl]
      rintro d _ ⟨x, rfl⟩
      exact (i.app d (j.app d x)).property
    · rw [linkEvaluation_inr]
      rintro d _ ⟨x, rfl⟩
      exact (σ.app d x).property
  let l := Subcomplex.lift c hr
  have h₀ : simplicialJoinInl _ _ ≫ l = j ≫ i := by
    apply (cancel_mono I).1
    rw [Category.assoc, Subcomplex.lift_ι, linkEvaluation_inl, Category.assoc]
  have h₁ : simplicialJoinInr _ _ ≫ l = σ := by
    apply (cancel_mono I).1
    rw [Category.assoc, Subcomplex.lift_ι, linkEvaluation_inr]
  let n := FullInclusionKanExtension.linkMapFromCone j l h₀ h₁
  have hm₀ : m ≫ j = linkProjection i σ := (linkPostcomp_projection _ _).trans (Category.comp_id _)
  have hm₁ : simplicialJoinBifunctor.map (m ×ₘ 𝟙 S) ≫ c = linkEvaluation i σ ≫ I :=
    linkPostcomp_evaluation _ _
  have hn₀ : n ≫ linkProjection i σ = j := FullInclusionKanExtension.linkMapFromCone_projection ..
  have hn₁ : simplicialJoinBifunctor.map (n ×ₘ 𝟙 S) ≫ linkEvaluation i σ = l :=
    FullInclusionKanExtension.linkMapFromCone_evaluation ..
  refine ⟨⟨n, FullInclusionKanExtension.linkMap_ext ?_ ?_,
    FullInclusionKanExtension.linkMap_ext ?_ ?_⟩⟩
  · rw [Category.assoc, hn₀, hm₀, Category.id_comp]
  · apply (cancel_mono I).1
    have hmn : (m ≫ n) ×ₘ 𝟙 S = (m ×ₘ 𝟙 S) ≫ (n ×ₘ 𝟙 S) := by
      rw [prod_comp, Category.comp_id]
    change (simplicialJoinBifunctor.map ((m ≫ n) ×ₘ 𝟙 S) ≫ linkEvaluation i σ) ≫ I = _
    rw [hmn, CategoryTheory.Functor.map_comp]
    calc
      _ = simplicialJoinBifunctor.map (m ×ₘ 𝟙 S) ≫
          (simplicialJoinBifunctor.map (n ×ₘ 𝟙 S) ≫ linkEvaluation i σ) ≫ I := by
        simp only [Category.assoc]
      _ = linkEvaluation i σ ≫ I := by rw [hn₁, Subcomplex.lift_ι, hm₁]
      _ = _ := by rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
  · rw [Category.assoc, hm₀, hn₀, Category.id_comp]
  · have hnm : (n ≫ m) ×ₘ 𝟙 S = (n ×ₘ 𝟙 S) ≫ (m ×ₘ 𝟙 S) := by
      rw [prod_comp, Category.comp_id]
    change simplicialJoinBifunctor.map ((n ≫ m) ×ₘ 𝟙 S) ≫ c = _
    rw [hnm, Functor.map_comp, Category.assoc, hm₁, ← Category.assoc,
      hn₁, Subcomplex.lift_ι, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

end LinkFullSubcategory

variable {A : SSet.{u}} {Q : ObjectProperty (printedPresheaves A).HomotopyCategory}
  {𝒦 : ObjectProperty SSet.{u + 1}}

private theorem admits_presheaves (h𝒦 : ∀ K, 𝒦 K → FunctorToTypes.Small.{u} K) :
    AdmitsColimitsIndexedBy 𝒦 (printedPresheaves A) := fun K hK d ↦
  let := h𝒦 K hK
  (exists_limitAndColimitDiagrams_functorSpaces d).2

/-- A full subcategory of the presheaves on `A` stable under the small colimits of the shapes in
`𝒦` has these colimits. -/
theorem admitsColimitsIndexedBy_fullSubcategory_presheaves
    (h𝒦 : ∀ K, 𝒦 K → FunctorToTypes.Small.{u} K)
    (hQ : ∀ K, 𝒦 K → StableUnderColimitsOfShape Q K) :
    AdmitsColimitsIndexedBy 𝒦 (fullSubcategory (printedPresheaves A) Q : SSet.{u + 1}) :=
  fun K hK d ↦ (hQ K hK).exists_isColimitDiagram (admits_presheaves h𝒦 hK) d

/-- **HTT Remark 5.3.5.9.** Let `𝒦` be a collection of small shapes, and let `P_Q` be the smallest
full subcategory of the presheaves on `A` which contains the representable presheaves and is
stable under the colimits indexed by `𝒦`. Then the Yoneda embedding presents `P_Q` as a
cocompletion generated by the representable presheaves, so all results of the namespace
`IsGeneratedCocompletion` apply to it. -/
theorem isGeneratedCocompletion_fullSubcategory (h𝒦 : ∀ K, 𝒦 K → FunctorToTypes.Small.{u} K)
    {j : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶
      (fullSubcategory (printedPresheaves A) Q : SSet.{u + 1})}
    (hj : j ≫ (fullSubcategory (printedPresheaves A) Q).ι = printedYonedaEmbedding A)
    (hQ : ∀ K, 𝒦 K → StableUnderColimitsOfShape Q K)
    (hmin : ∀ T : ObjectProperty (printedPresheaves A).HomotopyCategory,
      (∀ a, T (HomotopyCategory.mk ((printedYonedaEmbedding A).app (op ⦋0⦌) a))) →
        (∀ K, 𝒦 K → StableUnderColimitsOfShape T K) → Q ≤ T) :
    IsGeneratedCocompletion 𝒦 j (fullSubcategory (printedPresheaves A) Q).ι := by
  let : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
  let P := fullSubcategory (printedPresheaves A) Q
  let : (P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let m (x : (P : SSet.{u + 1}) _⦋0⦌) := linkPostcomp (i := j) (i' := printedYonedaEmbedding A)
    (g₀ := 𝟙 _) (σ := (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ P))
    (hj.trans (Category.id_comp _).symm) (SSet.const_comp x P.ι)
  have hm x : IsIso (m x) := isIso_linkPostcomp_ι Q _ _
  refine ⟨hj, ?_, fun x ↦ ?_, fun x ↦ ?_, h𝒦, fun K hK q hq ↦
    (hQ K hK).isColimitDiagram_comp_ι (admits_presheaves h𝒦 hK) hq, fun T hT hcl ↦ ?_⟩
  · apply categoricalEquivalences_toFullVertexImage_of_comp_ι
    rw [hj]
    exact (fullVertexImage_equivalence _
      (printedYonedaEmbedding_isFullyFaithful A)).categoricalEquivalences
  · have he : simplicialRightConeFunctor.map (m x) ≫ linkEvaluation (printedYonedaEmbedding A)
        (SSet.const (P.ι.app (op ⦋0⦌) x)) = linkEvaluation j (SSet.const x) ≫ P.ι :=
      linkPostcomp_evaluation _ _
    rw [← he]
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso (m x)) _).1
      (isColimitDiagram_printedYonedaDensityCone A _)
  · have := printedYonedaDensityIndex_degreewiseSmall A (P.ι.app (op ⦋0⦌) x)
    intro d
    exact small_of_injective (((asIso (m x)).app d).toEquiv.injective)
  · let T' : ObjectProperty (printedPresheaves A).HomotopyCategory := fun y ↦
      ∃ hy : Q y, T (HomotopyCategory.mk ⟨HomotopyCategory.objEquiv y,
        (mem_fullSubcategory_obj_zero Q _).2 hy⟩)
    have h : Q ≤ T' := by
      refine hmin T' (fun a ↦ ?_) fun K hK ↦ stableUnderColimitsOfShape_iff.2 fun q hq hk ↦ ?_
      · have ha : P.ι.app (op ⦋0⦌) (j.app (op ⦋0⦌) a) =
            (printedYonedaEmbedding A).app (op ⦋0⦌) a :=
          ConcreteCategory.congr_hom (congr_app hj (op ⦋0⦌)) a
        have hQa := (mem_fullSubcategory_obj_zero Q _).1 (j.app (op ⦋0⦌) a).property
        refine ⟨ha ▸ hQa, ?_⟩
        convert hT a using 2
        exact Subtype.ext ha.symm
      · have hk' := fun k ↦ (hk k).1
        have ha := stableUnderColimitsOfShape_iff.1 (hQ K hK) q hq hk'
        obtain ⟨q', rfl, hq'⟩ := hq.exists_lift_fullSubcategory hk' ha
        refine ⟨ha, ?_⟩
        have := hcl K hK q' hq' fun k ↦ (hk k).2
        convert this using 2
        exact Subtype.ext (SSet.yonedaEquiv_comp (simplicialJoinInr K Δ[0] ≫ q')
          (fullSubcategory (printedPresheaves A) Q).ι)
    intro x
    exact (h (HomotopyCategory.mk (HomotopyCategory.objEquiv x).val)
      ((mem_fullSubcategory_obj_zero Q _).1 (HomotopyCategory.objEquiv x).property)).2

/-- The objects of the smallest full subcategory of the presheaves on `A` which contains the
representable presheaves and is stable under the colimits indexed by `𝒦`. It is generated by the
values of the Yoneda embedding, where HTT uses its essential image. If `𝒦` contains the point, the
two agree, because a cone on the point is a colimit cone exactly when its edge is an isomorphism. In
general they agree up to equivalence. -/
@[expose] def generatedPresheafObjects (𝒦 : ObjectProperty SSet.{u + 1}) (A : SSet.{u}) :
    ObjectProperty (printedPresheaves A).HomotopyCategory := fun x ↦
  ∀ T : ObjectProperty (printedPresheaves A).HomotopyCategory,
    (∀ a, T (HomotopyCategory.mk ((printedYonedaEmbedding A).app (op ⦋0⦌) a))) →
      (∀ K, 𝒦 K → StableUnderColimitsOfShape T K) → T x

/-- The full subcategory on `generatedPresheafObjects` is stable under the given colimits. -/
theorem stableUnderColimitsOfShape_generatedPresheafObjects {K : SSet.{u + 1}} (hK : 𝒦 K) :
    StableUnderColimitsOfShape (generatedPresheafObjects 𝒦 A) K :=
  stableUnderColimitsOfShape_iff.2 fun q hq hk T hT hcl ↦
    stableUnderColimitsOfShape_iff.1 (hcl K hK) q hq fun k ↦ hk k T hT hcl

/-- The Yoneda embedding, as a map to the subcategory generated by the representable presheaves. -/
def generatedYoneda (𝒦 : ObjectProperty SSet.{u + 1}) (A : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj A ⟶
      (fullSubcategory (printedPresheaves A) (generatedPresheafObjects 𝒦 A) : SSet.{u + 1}) :=
  Subcomplex.lift (printedYonedaEmbedding A)
    (range_le_fullSubcategory_of_vertices _ _ fun a _ hT _ ↦ hT a)

@[reassoc (attr := simp)]
theorem generatedYoneda_ι (𝒦 : ObjectProperty SSet.{u + 1}) (A : SSet.{u}) :
    generatedYoneda 𝒦 A ≫ (fullSubcategory (printedPresheaves A) (generatedPresheafObjects 𝒦 A)).ι =
      printedYonedaEmbedding A :=
  Subcomplex.lift_ι _ _

/-- The subcategory generated by the representable presheaves satisfies the hypotheses of the
namespace `IsGeneratedCocompletion`. In particular, functors on it which preserve the colimits
indexed by `𝒦` are left Kan extensions. -/
theorem isGeneratedCocompletion_generatedYoneda (h𝒦 : ∀ K, 𝒦 K → FunctorToTypes.Small.{u} K) :
    IsGeneratedCocompletion 𝒦 (generatedYoneda 𝒦 A)
      (fullSubcategory (printedPresheaves A) (generatedPresheafObjects 𝒦 A)).ι :=
  isGeneratedCocompletion_fullSubcategory h𝒦 (generatedYoneda_ι 𝒦 A)
    (fun _ ↦ stableUnderColimitsOfShape_generatedPresheafObjects) fun T hT hcl _ hx ↦ hx T hT hcl

/-- **HTT Remark 5.3.5.9**, universal property. The subcategory generated by the representable
presheaves under the colimits indexed by `𝒦` is obtained from `A` by freely adjoining these
colimits, for every collection `𝒦` of small shapes. -/
theorem isFreeCocompletion_generatedYoneda (h𝒦 : ∀ K, 𝒦 K → FunctorToTypes.Small.{u} K) :
    IsFreeCocompletion 𝒦 ∅ (generatedYoneda 𝒦 A) :=
  let : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
  let : (fullSubcategory (printedPresheaves A) (generatedPresheafObjects 𝒦 A) :
    SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  (isGeneratedCocompletion_generatedYoneda h𝒦).isFreeCocompletion
    (admitsColimitsIndexedBy_fullSubcategory_presheaves h𝒦
      fun _ ↦ stableUnderColimitsOfShape_generatedPresheafObjects)

end

end HigherToposTheory
