module

public import HigherToposTheory.Chapter3.EnrichedModel.ExcellentModelCategory
public import HigherToposTheory.Chapter3.EnrichedModel.BifibrantFullSubcategories
public import HigherToposTheory.Chapter3.EnrichedModel.LargeEnrichedWeakEquivalences
public import HigherToposTheory.Chapter1.RepleteEnrichedChunks
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.EnrichedQuillenAdjunctions
public import HigherToposTheory.Chapter1.PerfectModelRecognition
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedYonedaEmbedding
public import HigherToposTheory.Chapter3.EnrichedModel.ChunkEnlargement
public import HigherToposTheory.Chapter3.EnrichedModel.AmbientChunk
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Presentable.Dense

/-!
# Small enriched categories as bifibrant parts of chunks

[HTT Lemma A.3.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=904),
April 9, 2017, printed p. 886. Every small category enriched in an excellent
model category `S` admits a weak equivalence of `S`-enriched categories to the
fibrant-cofibrant part `U°` of a chunk `U` of a combinatorial `S`-enriched model
category.

The printed proof replaces `C` fibrantly in `Cat_S`, embeds the replacement by
the enriched Yoneda embedding into the projective model category `S^{C^op}`,
and enlarges the image to a chunk with the same essential image in the
homotopy category by Lemma A.3.4.15. The fibrant replacement, the chunk
condition, the bifibrant full subcategory and the comparison of homotopy
classes are the Book's actual constructions. The embedding step is proved
here (`representableEmbedding`): the enriched Yoneda embedding into the
projective model structure on `S`-enriched presheaves (Proposition A.3.3.2 and
Remark A.3.3.4) is an isomorphism on enriched homs, and representables with
fibrant values are projectively bifibrant.

`ChunkEnlargement` states Lemma A.3.4.15 for the single unit category `[0]_S`,
for which a `[0]_S`-chunk is a chunk in the sense of Definition A.3.4.1. It is
proved as `chunkEnlargement` from the printed proof (`exists_smallChunk`), whose
input is Example A.3.4.4 (`A` is a chunk of itself, `isChunk_top`).

The monoidal model structure on `S` and its limits indexed by `Type` are derived
from excellence: presentability gives completeness and, by the adjoint functor
theorem, right adjoints for the cocontinuous tensor product.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)

universe w u

namespace HigherToposTheory.EnrichedModel

attribute [local instance] enrichedCategory

noncomputable section

/-! ### Consequences of excellence

The tensor product of an excellent model category has right adjoints in each
variable, by the adjoint functor theorem for presentable categories, so an
excellent model category is a monoidal model category. It is complete since it
is presentable. -/

/-- A presentable category is reflective in a category of small presheaves. -/
private theorem exists_presheaf_reflection (B : Type*) [Category* B]
    [IsLocallyPresentable.{w} B] :
    ∃ (K : Type w) (_ : SmallCategory K) (R : B ⥤ Kᵒᵖ ⥤ Type w), Nonempty (Reflective R) := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} B
  let P := isCardinalPresentable B κ
  let K := SmallModel.{w} P.FullSubcategory
  let i : K ⥤ B := (equivSmallModel.{w} P.FullSubcategory).inverse ⋙ P.ι
  let R := Presheaf.restrictedShrinkYoneda.{w} i
  exact ⟨K, inferInstance, R, ⟨{
    L := shrinkYoneda.leftKanExtension i
    adj := Presheaf.restrictedShrinkYonedaAdjunction (shrinkYoneda.leftKanExtensionUnit i)
    toFull := inferInstance
    toFaithful := inferInstance }⟩⟩

/-- A functor out of a reflective subcategory is a left adjoint when its composite
with the reflector is. -/
private theorem isLeftAdjoint_of_reflector_comp {P : Type*} [Category* P]
    {B : Type*} [Category* B] {E : Type*} [Category* E]
    (R : B ⥤ P) [Reflective R] (F : B ⥤ E) (G : E ⥤ P)
    (b : reflector R ⋙ F ⊣ G) : F.IsLeftAdjoint := by
  let a := reflectorAdjunction R
  have hη (Y : E) : IsIso (a.unit.app (G.obj Y)) := by
    let η : G.obj Y ⟶ R.obj ((reflector R).obj (G.obj Y)) := a.unit.app (G.obj Y)
    have : IsIso ((reflector R).map η) := by
      have ht := a.left_triangle_components (G.obj Y)
      exact ⟨⟨a.counit.app _, ht, by
        apply (cancel_mono (a.counit.app _)).1
        rw [Category.assoc, show (reflector R).map η ≫ a.counit.app _ = 𝟙 _ from ht,
          Category.comp_id, Category.id_comp]⟩⟩
    have : IsIso ((reflector R ⋙ F).map η) :=
      inferInstanceAs (IsIso (F.map ((reflector R).map η)))
    let k := (b.homEquiv (R.obj ((reflector R).obj (G.obj Y))) Y)
      (inv ((reflector R ⋙ F).map η) ≫ (b.homEquiv (G.obj Y) Y).symm (𝟙 _))
    have hk : η ≫ k = 𝟙 _ := by
      dsimp only [k]
      rw [← b.homEquiv_naturality_left, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]
    let : IsSplitMono η := ⟨⟨⟨k, hk⟩⟩⟩
    exact Functor.essImage.unit_isIso (mem_essImage_of_unit_isSplitMono (i := R) (A := G.obj Y))
  let eη : G ≅ (G ⋙ reflector R) ⋙ R :=
    NatIso.ofComponents (fun Y ↦ asIso (a.unit.app (G.obj Y)))
      (fun f ↦ a.unit.naturality (G.map f))
  let b' := b.ofNatIsoRight eη
  let e (X : B) (Y : E) : (F.obj X ⟶ Y) ≃ (X ⟶ (G ⋙ reflector R).obj Y) :=
    (Iso.homCongr (F.mapIso (asIso (a.counit.app X))).symm (Iso.refl Y)).trans
      ((b'.homEquiv (R.obj X) Y).trans (Functor.fullyFaithfulOfReflective R).homEquiv.symm)
  refine ⟨_, ⟨Adjunction.adjunctionOfEquivRight e (fun X' X Y f g ↦ ?_)⟩⟩
  apply R.map_injective
  have he (Z : B) (d : F.obj Z ⟶ Y) :
      R.map (e Z Y d) = b'.homEquiv (R.obj Z) Y (F.map (a.counit.app Z) ≫ d) := by
    simp [e]
  rw [R.map_comp, he, he, ← b'.homEquiv_naturality_left]
  congr 1
  simp only [Functor.comp_map, ← Category.assoc, ← F.map_comp]
  congr 2
  exact (a.counit_naturality f).symm

/-- The adjoint functor theorem for a presentable source. -/
private theorem isLeftAdjoint_of_preservesSmallColimits {B : Type*} [Category* B]
    {E : Type*} [Category* E] [IsLocallyPresentable.{w} B] [LocallySmall.{w} E]
    [HasColimitsOfSize.{w, w} E]
    (F : B ⥤ E) [PreservesColimitsOfSize.{w, w} F] : F.IsLeftAdjoint := by
  obtain ⟨K, _, R, ⟨_⟩⟩ := exists_presheaf_reflection.{w} B
  let L := reflector R ⋙ F
  have : L.IsLeftAdjoint := Presheaf.isLeftAdjoint_of_preservesColimits L
  exact isLeftAdjoint_of_reflector_comp R F L.rightAdjoint (Adjunction.ofIsLeftAdjoint L)

namespace IsExcellentModelCategory

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] (hS : IsExcellentModelCategory S)

include hS

/-- An excellent model category has all small limits. -/
theorem hasLimitsOfSize : HasLimitsOfSize.{w, w} S :=
  have := hS.isLocallyPresentable
  hasLimitsOfSize_of_isLocallyPresentable

/-- An excellent model category has the limits indexed by categories in `Type`, as
required by the chunk condition of Definition A.3.4.1. -/
theorem hasLimitsOfSize₀ : HasLimitsOfSize.{0, 0} S :=
  have := hS.hasLimitsOfSize
  hasLimitsOfSizeShrink.{0, 0, w, w} S

/-- An excellent model category is a monoidal model category: (A4) and (A5) give the
left Quillen tensor and the cofibrant unit, and the presentability of (A1) with the
cocontinuity of the tensor gives its right adjoints. -/
theorem isMonoidalModelCategory : IsMonoidalModelCategory S :=
  have := hS.isLocallyPresentable
  { tensor := hS.isLeftQuillenBifunctor_tensor
    isCofibrant_unit := hS.allCofibrant _
    tensorLeft_isLeftAdjoint := fun a ↦
      have := hS.preservesColimits_tensorLeft a
      isLeftAdjoint_of_preservesSmallColimits.{w} _
    tensorRight_isLeftAdjoint := fun a ↦
      have := hS.preservesColimits_tensorRight a
      isLeftAdjoint_of_preservesSmallColimits.{w} _ }

end IsExcellentModelCategory

variable (S : Type u) [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S]

section

variable [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S]

/-- **HTT Lemma A.3.4.15**, for the single unit category `[0]_S`: every small
full subcategory, given by a small family of objects, of a combinatorial
`S`-enriched model category is contained in a chunk with the same essential
image in the homotopy category. -/
def ChunkEnlargement : Prop :=
  ∀ (A : Type (max u w)) [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A],
    IsCombinatorialModelCategory.{w} A → IsEnrichedModelCategory S A →
    ∀ (ι : Type w) (X : ι → A), ∃ U : ObjectProperty A, (∀ i, U (X i)) ∧
      EnrichedChunk.IsChunk S U ∧
      ∀ Y, U Y → ∃ i, Nonempty ((weakEquivalences A).Q.obj Y ≅ (weakEquivalences A).Q.obj (X i))

/-- The first step of the printed proof of A.3.4.6: a small enriched category
whose Hom objects are fibrant embeds fully faithfully, by an enriched functor
that is an isomorphism on every Hom object, into the fibrant-cofibrant objects
of a combinatorial `S`-enriched model category. -/
def RepresentableEmbedding : Prop :=
  ∀ (C : Type w) [EnrichedCategory S C], (∀ x y : C, IsFibrant (x ⟶[S] y)) →
    ∃ (A : Type (max u w)) (_ : Category.{w} A) (_ : EnrichedOrdinaryCategory S A)
      (_ : ModelCategory A),
      IsCombinatorialModelCategory.{w} A ∧ IsEnrichedModelCategory S A ∧
      ∃ Y : EnrichedFunctor S C A, (∀ x, IsCofibrant (Y.obj x) ∧ IsFibrant (Y.obj x)) ∧
        ∀ x y, IsIso (Y.map x y)

/-- **HTT Lemma A.3.4.15** for the unit category `[0]_S` holds for every excellent `S`. It
follows from Example A.3.4.4 (`isChunk_top`) by the printed proof
(`EnrichedChunk.exists_smallChunk`). -/
theorem chunkEnlargement (hS : IsExcellentModelCategory S) : ChunkEnlargement S := by
  intro A _ _ _ hA hAe ι X
  obtain ⟨V, hUV, -, hV, hVU⟩ :=
    EnrichedChunk.exists_smallChunk (isChunk_top hS hA hAe) (ObjectProperty.ofObj X)
  refine ⟨V, fun i ↦ hUV _ (ObjectProperty.ofObj_apply X i), hV, fun Y hY ↦ ?_⟩
  obtain ⟨_, ⟨i⟩, e⟩ := hVU Y hY
  exact ⟨i, e⟩

omit [HasLimitsOfSize.{0, 0} S] in
open scoped MonoidalClosed in
open EnrichedYoneda EnrichedFunctorCategory in
/-- The first step of the printed proof of A.3.4.6 holds over an excellent model category:
the enriched Yoneda embedding into the projective model structure on enriched presheaves
(HTT Proposition A.3.3.2 and Remark A.3.3.4) is an isomorphism on enriched homs, and
representables with fibrant values are projectively bifibrant. -/
theorem representableEmbedding (hS : IsExcellentModelCategory S) : RepresentableEmbedding S := by
  intro C _ hC
  have := hS.hasLimitsOfSize
  have := hS.isLocallyPresentable
  have := hS.allCofibrant (𝟙_ S)
  let : MonoidalClosed S := ((monoidalClosed_iff_tensorLeft_isLeftAdjoint S).2
    IsMonoidalModelCategory.tensorLeft_isLeftAdjoint).some
  let T := selfEnrichedTensors S
  let R := selfEnrichedCotensors (S := S) IsMonoidalModelCategory.tensorRight_isLeftAdjoint
  have hT : T.IsModelCompatible :=
    (T.isLeftQuillenBifunctor_iff R).1 (isEnrichedModelCategory_self.tensor T)
  obtain ⟨ι, A, B, i, J, hJ, -, hI, -, hJ'⟩ := hS.exists_generators
  have : MorphismProperty.IsSmall.{w} (MorphismProperty.ofHoms i) :=
    MorphismProperty.isSmall_ofHoms _
  obtain ⟨P, -, -, -, -, -, hD, ⟨hc, -, hf, hcg, htg, hPT⟩, -⟩ :=
    exists_compatibleEnrichedDiagramModelStructures (C := Cᵒᵖ) T R hS.allCofibrant hT
      (MorphismProperty.ofHoms i) J hI hJ'
  let := P
  exact ⟨EnrichedFunctorCategory S Cᵒᵖ S, inferInstance, inferInstance, P,
    ⟨hD, ⟨_, inferInstance, hcg⟩, ⟨_, inferInstance, htg⟩⟩,
    hPT, presheafYoneda,
    fun c ↦ ⟨isCofibrant_rep hc (Opposite.op c),
      isFibrant_rep hf T (Opposite.op c) (fun y ↦ hC y.unop c)⟩,
    fun c d ↦ inferInstance⟩

end

variable {S}

/-- The enriched functor into the actual bifibrant full subcategory of a chunk
containing its values. It acts by the original maps on Hom objects. -/
def toBifibrantPart {C : Type w} [EnrichedCategory S C] {A : Type (max u w)}
    [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
    (Y : EnrichedFunctor S C A) (U : ObjectProperty A) (hU : ∀ x, U (Y.obj x))
    (hY : ∀ x, IsCofibrant (Y.obj x) ∧ IsFibrant (Y.obj x)) :
    EnrichedFunctor S C (bifibrantPart U).FullSubcategory where
  obj x := ⟨Y.obj x, hU x, hY x⟩
  map x y := Y.map x y
  map_id x := Y.map_id x
  map_comp x y z := Y.map_comp x y z

/-- **HTT Lemma A.3.4.6.** Let `S` be an excellent model category and `C` a
small `S`-enriched category. There is a weak equivalence of `S`-enriched
categories `C → U°`, where `U` is a chunk of a combinatorial `S`-enriched model
category `A` and `U°` is its full subcategory of fibrant-cofibrant objects.
Example A.3.4.4 (`isChunk_top`) is used through Lemma A.3.4.15 (`chunkEnlargement`). -/
theorem exists_enrichedWeakEquivalence_bifibrantChunk (hS : IsExcellentModelCategory S)
    (C : Type w) [EnrichedCategory S C] :
    letI := hS.isMonoidalModelCategory; letI := hS.hasLimitsOfSize₀
    ∃ (A : Type (max u w)) (_ : Category.{w} A) (_ : EnrichedOrdinaryCategory S A)
      (_ : ModelCategory A),
      IsCombinatorialModelCategory.{w} A ∧ IsEnrichedModelCategory S A ∧
      ∃ U : ObjectProperty A, EnrichedChunk.IsChunk S U ∧
        ∃ F : EnrichedFunctor S C (bifibrantPart U).FullSubcategory,
          letI := hS.weakEquivalences_isMonoidal
          IsEnrichedWeakEquivalence (homotopyBase S) (weakEquivalences S) F := by
  let := hS.isMonoidalModelCategory
  let := hS.hasLimitsOfSize₀
  let := hS.weakEquivalences_isMonoidal
  have hChunk := chunkEnlargement S hS
  have : ∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X) := fun X ↦
    have := hS.preservesColimits_tensorLeft X
    have := preservesColimitsOfSize_shrink.{0, w, 0, w} (tensorLeft X)
    inferInstance
  have : ∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X) := fun X ↦
    have := hS.preservesColimits_tensorRight X
    have := preservesColimitsOfSize_shrink.{0, w, 0, w} (tensorRight X)
    inferInstance
  let := hS.enrichedModel
  -- Fibrant replacement of `C` in the model structure of A.3.2.4.
  let Cb : EnrichedCat.{w, u, w} S := EnrichedCat.of S C
  let h := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _)
    (terminal.from Cb)
  have hZ : IsFibrant h.Z := by
    rw [isFibrant_iff, Subsingleton.elim (terminal.from h.Z) h.p, fibration_iff]
    exact h.hp
  have hi : enrichedWeakEquivalences S h.i := by
    rw [← hS.enrichedModel_weakEquivalences]
    exact h.hi.2
  have hloc := hS.isLocallyFibrant_of_isFibrant h.Z hZ
  -- The embedding of the replacement and the enlargement of its image to a chunk.
  obtain ⟨A, _, _, _, hA, hAe, Y, hYb, hYiso⟩ := representableEmbedding S hS h.Z hloc
  obtain ⟨U, hUX, hU, hUY⟩ := hChunk A hA hAe h.Z Y.obj
  let G := toBifibrantPart Y U hUX hYb
  let i : EnrichedFunctor S C h.Z := h.i
  refine ⟨A, inferInstance, inferInstance, inferInstance, hA, hAe, U, hU, i.comp S G, ?_, ⟨?_⟩⟩
  · intro x y
    have h₁ : weakEquivalences S (i.map x y) := (weakEquivalence_iff _).1 (hi.1 x y)
    have h₂ : weakEquivalences S (Y.map (i.obj x) (i.obj y)) :=
      have := hYiso (i.obj x) (i.obj y)
      MorphismProperty.of_isIso _ _
    exact MorphismProperty.comp_mem _ _ _ h₁ h₂
  · intro z
    let Z : (bifibrantPart U).FullSubcategory := ForgetEnrichment.to _
      (C := TransportEnrichment (homotopyBase S) (bifibrantPart U).FullSubcategory) z
    obtain ⟨x, ⟨e⟩⟩ := hUY Z.obj Z.property.1
    have : IsCofibrant (𝟙_ S) := hS.allCofibrant _
    let M := hAe.modelTensors hAe.tensored.some
    let e₁ := bifibrantFullSubcategoryIsoOfLocalizedIso S M (G.obj x) Z e.symm
    obtain ⟨x₀, ⟨e₀⟩⟩ := hi.2.mem_essImage
      (ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase S) h.Z) x)
    exact ⟨x₀, ⟨(EnrichedFunctor.forget
      (enrichedFunctorTransport (homotopyBase S) G)).mapIso e₀ ≪≫ e₁⟩⟩

end

end HigherToposTheory.EnrichedModel
