module

public import HigherToposTheory.Chapter3.EnrichedModel.DiagramChunkInclusion
public import HigherToposTheory.Chapter3.EnrichedModel.ChunkReplacement
public import HigherToposTheory.Chapter3.EnrichedModel.HomotopyCategoryFunctor
public import HigherToposTheory.Chapter1.EnrichedDiagramModelCompatibility

/-!
# Fully faithful enriched functors and maps in `hCat_S`

[HTT Corollary A.3.4.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=907),
April 9, 2017, printed p. 889. Let `S` be an excellent model category and `f : C → C'` an
`S`-enriched functor which is fully faithful: it induces weak equivalences on mapping objects.
For every small `S`-enriched category `D`,

1. composition with `f` is injective on `Hom_{hCat_S}(D, C) → Hom_{hCat_S}(D, C')`, and
2. a map `g : D → C'` of `hCat_S` lies in its image exactly when the essential image of the
   induced functor `hD → hC'` (`inducedHoFunctor`) is contained in the essential image of
   `hf : hC → hC'`.

The proof is the printed one. Lemma A.3.4.6 identifies `C'` with `U°` for a chunk `U`. The
objects weakly equivalent to the image of `f` give `V ⊆ U`, and Lemma A.3.4.15 enlarges `U` and
`V`, with the same essential images, to `D`-chunks for a cofibrant replacement of `D`. The
statement then follows from the nested-chunk case (`comp_bifibrantInclusion_injective`,
`exists_comp_bifibrantInclusion_eq`), that is, from Lemma A.3.4.10.

The inputs that are not formalized enter as named hypotheses:

* `PathObjectTheorem` and `LocallyFibrantIsFibrant`, as in Lemma A.3.4.10 (Theorem A.3.4.8 and
  the "if" direction of Theorem A.3.2.24 (1));
* `ChunkEnlargement`, as in Lemma A.3.4.6 (Lemma A.3.4.15 for `[0]_S`);
* `DiagramChunkEnlargement`: Lemma A.3.4.15 for the collection consisting of one cofibrant
  `D` (together with `[0]_S`, since a `D`-chunk is in particular a chunk).

An isomorphism in the homotopy category of `U°` between bifibrant objects comes from an
isomorphism in `hA` (`nonempty_localizedIso_of_iso`); this is the converse of
`bifibrantFullSubcategoryIsoOfLocalizedIso`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open HigherToposTheory.EnrichedFunctorCategory
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)

universe w u a

namespace HigherToposTheory.EnrichedModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] enrichedCategory

/-! ### Isomorphisms in the homotopy category of `U°` -/

section Reflection

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [ModelCategory S]
  [(weakEquivalences S).IsMonoidal]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)
local notation "L" => homotopyBase S

variable (S) in
/-- The class in the homotopy category of `P°` of a map between bifibrant objects. -/
private def classOf {P : ObjectProperty A} {X Y : (bifibrantPart P).FullSubcategory}
    (f : X.obj ⟶ Y.obj) : localizedBifibrantObject S P X ⟶ localizedBifibrantObject S P Y :=
  ForgetEnrichment.homOf (localizedBase S)
    (Functor.LaxMonoidal.ε (L) ≫ (L).map (eHomEquiv S (C := A) f))

private theorem classOf_id {P : ObjectProperty A} (X : (bifibrantPart P).FullSubcategory) :
    classOf S (𝟙 X.obj) = 𝟙 (localizedBifibrantObject S P X) := by
  rw [classOf, eHomEquiv_id]
  exact ForgetEnrichment.homOf_eId (localizedBase S)
    (C := TransportEnrichment (L) ((bifibrantPart P).FullSubcategory)) X

private theorem classOf_comp {P : ObjectProperty A} {X Y Z : (bifibrantPart P).FullSubcategory}
    (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    classOf S (f ≫ g) = classOf S (P := P) f ≫ classOf S (P := P) g := by
  let F := L
  let ε := Functor.LaxMonoidal.ε F
  change ε ≫ F.map (eHomEquiv S (f ≫ g)) =
    ((λ_ (𝟙_ (localizedBase S))).inv ≫
      ((ε ≫ F.map (eHomEquiv S f)) ⊗ₘ (ε ≫ F.map (eHomEquiv S g)))) ≫
      (Functor.LaxMonoidal.μ F _ _ ≫ F.map (eComp S X.obj Y.obj Z.obj))
  rw [eHomEquiv_comp, F.map_comp, F.map_comp, ← Category.assoc]
  rw [← Functor.LaxMonoidal.left_unitality_inv, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, ← Functor.LaxMonoidal.μ_natural_assoc,
    leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, tensorHom_comp_tensorHom_assoc]

private theorem classOf_surjective (M : EnrichedModelTensors S A) [IsCofibrant (𝟙_ S)]
    {P : ObjectProperty A} (X Y : (bifibrantPart P).FullSubcategory)
    (k : localizedBifibrantObject S P X ⟶ localizedBifibrantObject S P Y) :
    ∃ f : X.obj ⟶ Y.obj, classOf S f = k := by
  let : IsCofibrant X.obj := X.property.2.1
  let : IsFibrant Y.obj := Y.property.2.2
  let ε := Functor.Monoidal.εIso (L)
  let k' : (Q[S]).obj (𝟙_ S) ⟶ (Q[S]).obj (X.obj ⟶[S] Y.obj) :=
    ε.inv ≫ ForgetEnrichment.homTo (localizedBase S) k
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization (Q[A]) X.obj Y.obj
    ((M.unitLocalizedHomEquiv X.obj Y.obj).symm k')
  refine ⟨f, ?_⟩
  have h₁ : (Q[S]).map (eHomEquiv S f) = k' := by
    rw [← M.unitLocalizedHomEquiv_map, hf, Equiv.apply_symm_apply]
  change ForgetEnrichment.homOf (localizedBase S) (ε.hom ≫ (Q[S]).map (eHomEquiv S f)) = k
  rw [h₁]
  change ForgetEnrichment.homOf (localizedBase S)
    (ε.hom ≫ ε.inv ≫ ForgetEnrichment.homTo (localizedBase S) k) = k
  rw [Iso.hom_inv_id_assoc]
  exact ForgetEnrichment.homOf_homTo (localizedBase S) k

private theorem map_eq_of_classOf_eq (M : EnrichedModelTensors S A) [IsCofibrant (𝟙_ S)]
    {P : ObjectProperty A} {X Y : (bifibrantPart P).FullSubcategory} {f g : X.obj ⟶ Y.obj}
    (h : classOf S (P := P) f = classOf S g) : (Q[A]).map f = (Q[A]).map g := by
  let : IsCofibrant X.obj := X.property.2.1
  let : IsFibrant Y.obj := Y.property.2.2
  have h' := congrArg (ForgetEnrichment.homTo (localizedBase S)) h
  simp only [classOf, ForgetEnrichment.homTo_homOf] at h'
  have h'' := (Iso.cancel_iso_hom_left (Functor.Monoidal.εIso (L)) _ _).1 h'
  apply (M.unitLocalizedHomEquiv X.obj Y.obj).injective
  rw [M.unitLocalizedHomEquiv_map, M.unitLocalizedHomEquiv_map]
  exact h''

/-- Two bifibrant objects of `P` which are isomorphic in the homotopy category of `P°` are
isomorphic in `hA`. -/
theorem nonempty_localizedIso_of_iso (M : EnrichedModelTensors S A) [IsCofibrant (𝟙_ S)]
    {P : ObjectProperty A} {X Y : (bifibrantPart P).FullSubcategory}
    (e : localizedBifibrantObject S P X ≅ localizedBifibrantObject S P Y) :
    Nonempty ((Q[A]).obj X.obj ≅ (Q[A]).obj Y.obj) := by
  obtain ⟨f, hf⟩ := classOf_surjective M X Y e.hom
  obtain ⟨g, hg⟩ := classOf_surjective M Y X e.inv
  refine ⟨⟨(Q[A]).map f, (Q[A]).map g, ?_, ?_⟩⟩
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact map_eq_of_classOf_eq M (by rw [classOf_comp, classOf_id, hf, hg, e.hom_inv_id])
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact map_eq_of_classOf_eq M (by rw [classOf_comp, classOf_id, hf, hg, e.inv_hom_id])

/-- An enriched functor `G : C → U°` which induces weak equivalences on mapping objects, and
whose values meet every isomorphism class of `hA` represented in `U°`, is a weak equivalence
`C → U°` of `S`-enriched categories (on the small model of `U°`). -/
theorem shrinkTarget_weakEquivalence (M : EnrichedModelTensors S A) [IsCofibrant (𝟙_ S)]
    {C : EnrichedCat.{w, u, w} S} {U : ObjectProperty A}
    [Small.{w} (bifibrantPart U).FullSubcategory]
    (G : EnrichedFunctor S C (bifibrantPart U).FullSubcategory)
    (hmap : ∀ x y, WeakEquivalence (G.map x y))
    (hess : ∀ Y : (bifibrantPart U).FullSubcategory,
      ∃ x, Nonempty ((Q[A]).obj (G.obj x).obj ≅ (Q[A]).obj Y.obj)) :
    enrichedWeakEquivalences S (shrinkTarget G) := by
  refine ⟨fun x y ↦ ?_, ⟨fun z ↦ ?_⟩⟩
  · change WeakEquivalence (G.map x y ≫ eqToHom _)
    exact (weakEquivalence_iff _).2 (MorphismProperty.comp_mem _ _ _
      ((weakEquivalence_iff _).1 (hmap x y)) (MorphismProperty.of_isIso _ _))
  · let Ub := (bifibrantPart U).FullSubcategory
    let Z : Ub := originalObject S Ub (ForgetEnrichment.to _
      (C := TransportEnrichment (homotopyBase S) (smallModel S Ub)) z)
    obtain ⟨x, ⟨e⟩⟩ := hess Z
    refine ⟨ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase S) C) x, ⟨?_⟩⟩
    let G' := toOriginal S Ub
    have hG : ∀ a b, IsIso ((enrichedFunctorTransport (homotopyBase S) G').map a b) :=
      fun a b ↦ by
        change IsIso ((homotopyBase S).map (𝟙 _))
        rw [(homotopyBase S).map_id]
        infer_instance
    let ff := underlyingFullyFaithful (enrichedFunctorTransport (homotopyBase S) G') hG
    apply ff.preimageIso
    have hx : G'.obj ((shrinkTarget G).obj x) = G.obj x := (equivShrink Ub).symm_apply_apply _
    exact eqToIso (congrArg (ForgetEnrichment.of _
        (C := TransportEnrichment (homotopyBase S) Ub)) hx) ≪≫
      bifibrantFullSubcategoryIsoOfLocalizedIso S M (G.obj x) Z e

end Reflection

section Composition

variable {S : Type u} [Category.{w} S] [MonoidalCategory S]

theorem comp_shrinkTarget {C C' : EnrichedCat.{w, u, w} S} {B : Type a} [EnrichedCategory S B]
    [Small.{w} B] (f : C ⟶ C') (G : EnrichedFunctor S C' B) :
    f ≫ shrinkTarget G = shrinkTarget (f.comp S G) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ by
    change (f.map x y ≫ G.map _ _ ≫ eqToHom _) ≫ eqToHom _ = (f.map x y ≫ G.map _ _) ≫ eqToHom _
    simp)

end Composition

/-! ### Corollary A.3.4.11 -/

section Corollary

open EnrichedChunk
open scoped EnrichedChunk

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal]

variable (S) in
/-- **HTT Lemma A.3.4.15**, for the collection consisting of one cofibrant small `S`-enriched
category `D` (as an explicit hypothesis). Every small family of objects of a combinatorial
`S`-enriched model category `A` is contained in a `D`-chunk with a small set of objects and the
same essential image in `hA`. Here `A^D` carries its projective model structure (supplied as an
instance, see `IsProjectiveModel`). Since a `D`-chunk is a chunk, this covers the collection
`{D, [0]_S}`. -/
def DiagramChunkEnlargement (hS : IsExcellentModelCategory S) [MonoidalClosed S] : Prop :=
  letI := hS.enrichedModel
  ∀ (A : Type a) [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A],
    IsCombinatorialModelCategory.{w} A → IsEnrichedModelCategory S A →
    ∀ D : EnrichedCat.{w, u, w} S, IsCofibrant D →
    ∀ [ModelCategory (EnrichedFunctorCategory S D A)], IsProjectiveModel S D A →
    ∀ (ι : Type w) (X : ι → A), ∃ U : ObjectProperty A, Small.{w} U.FullSubcategory ∧
      (∀ i, U (X i)) ∧ IsDiagramChunk S D U ∧
      ∀ Y, U Y → ∃ i, Nonempty ((weakEquivalences A).Q.obj Y ≅ (weakEquivalences A).Q.obj (X i))

/-- **HTT Corollary A.3.4.11** for a cofibrant `D`. -/
theorem fullyFaithful_classes_of_isCofibrant (hS : IsExcellentModelCategory S)
    [MonoidalClosed S]
    (h8 : PathObjectTheorem.{w, u, max u w} S hS) (h24 : LocallyFibrantIsFibrant S hS)
    (hChunk : ChunkEnlargement S) (h15 : DiagramChunkEnlargement.{w, u, max u w} S hS)
    {C C' : EnrichedCat.{w, u, w} S} (f : C ⟶ C') (hf : ∀ x y, WeakEquivalence (f.map x y))
    (D : EnrichedCat.{w, u, w} S) (hD : letI := hS.enrichedModel; IsCofibrant D) :
    letI := hS.enrichedModel
    Function.Injective (fun φ : (toHoEnrichedCat S).obj D ⟶ (toHoEnrichedCat S).obj C ↦
        φ ≫ (toHoEnrichedCat S).map f) ∧
      ∀ g : (toHoEnrichedCat S).obj D ⟶ (toHoEnrichedCat S).obj C',
        (∃ φ, φ ≫ (toHoEnrichedCat S).map f = g) ↔
          (inducedHoFunctor hS.enrichedModel_weakEquivalences g).essImage ≤
            (forgetHo f).essImage := by
  let := hS.enrichedModel
  have hW := hS.enrichedModel_weakEquivalences
  let L := toHoEnrichedCat S
  have : IsCofibrant (𝟙_ S) := hS.allCofibrant _
  -- Lemma A.3.4.6: `C'` is weakly equivalent to the bifibrant part of a chunk.
  obtain ⟨A, _, _, _, hA, hAe, U₀, -, F, hF⟩ :=
    exists_enrichedWeakEquivalence_bifibrantChunk hS hChunk C'
  -- The projective model structure on `A^D` (Proposition A.3.3.2).
  obtain ⟨T⟩ := hAe.tensored
  obtain ⟨R⟩ := hAe.cotensored
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff R).1 (hAe.tensor T)
  have := hA.isLocallyPresentable
  obtain ⟨I, J, hIs, hJs, -, -, hI, hJ⟩ := hA.exists_generators
  obtain ⟨P, -, -, -, -, -, -, ⟨hc, hw, hfib, -, -, -⟩, -⟩ :=
    exists_compatibleEnrichedDiagramModelStructures (C := D) T R hS.allCofibrant hT I J hI hJ
  let := P
  have hP : IsProjectiveModel S D A := ⟨hc, hw, hfib⟩
  let M := hAe.modelTensors hAe.tensored.some
  -- Lemma A.3.4.15: `D`-chunks `V ⊆ U` with the essential images of `f` and of `C'`.
  obtain ⟨V, hVs, hVX, hV, hVess⟩ := h15 A hA hAe D hD hP C (fun c ↦ (F.obj (f.obj c)).obj)
  obtain ⟨U, hUs, hUX, hU, hUess⟩ := h15 A hA hAe D hD hP (C' ⊕ Shrink.{w} V.FullSubcategory)
    (Sum.elim (fun x ↦ (F.obj x).obj) (fun y ↦ ((equivShrink _).symm y).obj))
  have hVU : V ≤ U := fun X hX ↦ by
    simpa using hUX (Sum.inr (equivShrink _ ⟨X, hX⟩))
  let F' : EnrichedFunctor S C' (bifibrantPart U).FullSubcategory :=
    { obj x := ⟨(F.obj x).obj, hUX (Sum.inl x), (F.obj x).property.2⟩
      map := F.map
      map_id := F.map_id
      map_comp := F.map_comp }
  let fV : EnrichedFunctor S C (bifibrantPart V).FullSubcategory :=
    { obj c := ⟨(F.obj (f.obj c)).obj, hVX c, (F.obj (f.obj c)).property.2⟩
      map c d := f.map c d ≫ F.map _ _
      map_id := (EnrichedFunctor.comp S f F).map_id
      map_comp := (EnrichedFunctor.comp S f F).map_comp }
  have hsq : shrinkTarget fV ≫ smallMap (bifibrantInclusion S hVU) = f ≫ shrinkTarget F' := by
    rw [shrinkTarget_comp_smallMap, comp_shrinkTarget]
    congr 1
    exact EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ by
      change ((f.map x y ≫ F.map _ _) ≫ 𝟙 _) ≫ eqToHom rfl = f.map x y ≫ F.map _ _
      simp)
  have wF' : weakEquivalences _ (shrinkTarget F') := by
    rw [hW]
    refine shrinkTarget_weakEquivalence M F' (fun x y ↦ (weakEquivalence_iff _).2 (hF.1 x y))
      (fun Y ↦ ?_)
    obtain ⟨i, ⟨e⟩⟩ := hUess Y.obj Y.property.1
    rcases i with x | y
    · exact ⟨x, ⟨e.symm⟩⟩
    · obtain ⟨c, ⟨e'⟩⟩ := hVess _ ((equivShrink _).symm y).property
      exact ⟨f.obj c, ⟨e'.symm ≪≫ e.symm⟩⟩
  have wfV : weakEquivalences _ (shrinkTarget fV) := by
    rw [hW]
    refine shrinkTarget_weakEquivalence M fV (fun c d ↦ ?_) (fun Y ↦ ?_)
    · exact (weakEquivalence_iff _).2 (MorphismProperty.comp_mem _ _ _
        ((weakEquivalence_iff _).1 (hf c d)) (hF.1 _ _))
    · obtain ⟨c, ⟨e⟩⟩ := hVess Y.obj Y.property.1
      exact ⟨c, ⟨e.symm⟩⟩
  have : IsIso (L.map (shrinkTarget F')) := Localization.inverts L _ _ wF'
  have : IsIso (L.map (shrinkTarget fV)) := Localization.inverts L _ _ wfV
  have hsqL : L.map (shrinkTarget fV) ≫ L.map (smallMap (bifibrantInclusion S hVU)) =
      L.map f ≫ L.map (shrinkTarget F') := by
    rw [← L.map_comp, ← L.map_comp, hsq]
  have hinj := comp_bifibrantInclusion_injective hS h8 h24 hA hAe D hP hD hU.1 hV hVU
  refine ⟨fun φ ψ h ↦ ?_, fun g ↦ ⟨?_, fun hg ↦ ?_⟩⟩
  · -- (1)
    have h' : φ ≫ L.map f = ψ ≫ L.map f := h
    have : (φ ≫ L.map (shrinkTarget fV)) ≫ L.map (smallMap (bifibrantInclusion S hVU)) =
        (ψ ≫ L.map (shrinkTarget fV)) ≫ L.map (smallMap (bifibrantInclusion S hVU)) := by
      rw [Category.assoc, Category.assoc, hsqL, ← Category.assoc, ← Category.assoc, h']
    exact (cancel_mono _).1 (hinj this)
  · -- (2), the image is contained in the essential image of `f`.
    rintro ⟨φ, rfl⟩ y hy
    obtain ⟨e⟩ := inducedHoFunctor_comp hW φ (L.map f)
    obtain ⟨e'⟩ := inducedHoFunctor_map hW f
    obtain ⟨z, ⟨e''⟩⟩ := Functor.essImage.ofNatIso (e ≪≫ Functor.isoWhiskerLeft _ e') hy
    exact ⟨_, ⟨e''⟩⟩
  · -- (2), the converse, from the nested-chunk case.
    let b := L.map (shrinkTarget F')
    obtain ⟨g₀, hg₀⟩ : ∃ g₀ : EnrichedFunctor S D (bifibrantPart U).FullSubcategory,
        L.map (shrinkTarget g₀) = g ≫ b :=
      exists_shrinkTarget_eq hS h24 hAe U D hD _
    have hval : ∀ x, ∃ Y, V Y ∧
        Nonempty ((weakEquivalences A).Q.obj (g₀.obj x).obj ≅ (weakEquivalences A).Q.obj Y) := by
      intro x
      let xo : enrichedHo D := ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase S) D) x
      obtain ⟨c, ⟨e⟩⟩ := hg _ ⟨xo, ⟨Iso.refl _⟩⟩
      obtain ⟨e₁⟩ := inducedHoFunctor_map hW (shrinkTarget F')
      obtain ⟨e₂⟩ := inducedHoFunctor_comp hW g b
      obtain ⟨e₃⟩ := inducedHoFunctor_map hW (shrinkTarget g₀)
      have e₄ : (inducedHoFunctor hW (g ≫ b)).obj xo =
          (inducedHoFunctor hW (L.map (shrinkTarget g₀))).obj xo := by rw [hg₀]
      let E : (forgetHo (shrinkTarget F')).obj ((forgetHo f).obj c) ≅
          (forgetHo (shrinkTarget g₀)).obj xo :=
        (forgetHo (shrinkTarget F')).mapIso e ≪≫ (e₁.app _).symm ≪≫ (e₂.app xo).symm ≪≫
          eqToIso e₄ ≪≫ e₃.app xo
      let Ub := (bifibrantPart U).FullSubcategory
      let K := (enrichedFunctorTransport (homotopyBase S) (toOriginal S Ub)).forget
      have hx₁ : (toOriginal S Ub).obj ((shrinkTarget F').obj (f.obj c)) = F'.obj (f.obj c) :=
        (equivShrink Ub).symm_apply_apply _
      have hx₂ : (toOriginal S Ub).obj ((shrinkTarget g₀).obj x) = g₀.obj x :=
        (equivShrink Ub).symm_apply_apply _
      let E' : localizedBifibrantObject S U (F'.obj (f.obj c)) ≅
          localizedBifibrantObject S U (g₀.obj x) :=
        eqToIso (congrArg (ForgetEnrichment.of _
            (C := TransportEnrichment (homotopyBase S) Ub)) hx₁.symm) ≪≫ K.mapIso E ≪≫
          eqToIso (congrArg (ForgetEnrichment.of _
            (C := TransportEnrichment (homotopyBase S) Ub)) hx₂)
      obtain ⟨e₅⟩ := nonempty_localizedIso_of_iso M E'
      exact ⟨(F.obj (f.obj c)).obj, hVX c, ⟨e₅.symm⟩⟩
    obtain ⟨φ', hφ'⟩ := exists_comp_bifibrantInclusion_eq hS hAe D hV.1 hVU g₀ hval
    refine ⟨φ' ≫ inv (L.map (shrinkTarget fV)), ?_⟩
    rw [← cancel_mono b, Category.assoc, ← hsqL, Category.assoc, IsIso.inv_hom_id_assoc, hφ',
      hg₀]

/-- **HTT Corollary A.3.4.11.** Let `S` be an excellent model category and `f : C → C'` an
`S`-enriched functor which is fully faithful, in the sense that each map
`Map_C(X, Y) → Map_{C'}(fX, fY)` is a weak equivalence in `S`. Let `D` be a small `S`-enriched
category. Then
1. composition with `f` induces an injective map `Hom_{hCat_S}(D, C) → Hom_{hCat_S}(D, C')`;
2. its image consists of the maps `g : D → C'` in `hCat_S` such that the essential image of the
   induced functor `hD → hC'` is contained in the essential image of `hf : hC → hC'`.

Theorem A.3.4.8, Theorem A.3.2.24 (1) ("if") and Lemma A.3.4.15 enter as the named hypotheses
`PathObjectTheorem`, `LocallyFibrantIsFibrant`, `ChunkEnlargement` and
`DiagramChunkEnlargement`. -/
theorem fullyFaithful_classes (hS : IsExcellentModelCategory S) [MonoidalClosed S]
    (h8 : PathObjectTheorem.{w, u, max u w} S hS) (h24 : LocallyFibrantIsFibrant S hS)
    (hChunk : ChunkEnlargement S) (h15 : DiagramChunkEnlargement.{w, u, max u w} S hS)
    {C C' : EnrichedCat.{w, u, w} S} (f : C ⟶ C') (hf : ∀ x y, WeakEquivalence (f.map x y))
    (D : EnrichedCat.{w, u, w} S) :
    letI := hS.enrichedModel
    Function.Injective (fun φ : (toHoEnrichedCat S).obj D ⟶ (toHoEnrichedCat S).obj C ↦
        φ ≫ (toHoEnrichedCat S).map f) ∧
      ∀ g : (toHoEnrichedCat S).obj D ⟶ (toHoEnrichedCat S).obj C',
        (∃ φ, φ ≫ (toHoEnrichedCat S).map f = g) ↔
          (inducedHoFunctor hS.enrichedModel_weakEquivalences g).essImage ≤
            (forgetHo f).essImage := by
  let := hS.enrichedModel
  have hW := hS.enrichedModel_weakEquivalences
  let L := toHoEnrichedCat S
  -- A cofibrant replacement `p : D̃ → D`.
  let h := MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _)
    (initial.to D)
  have hZ : IsCofibrant h.Z := by
    rw [isCofibrant_iff, Subsingleton.elim (initial.to h.Z) h.i, cofibration_iff]
    exact h.hi
  have hp : weakEquivalences _ h.p := h.hp.2
  obtain ⟨h₁, h₂⟩ := fullyFaithful_classes_of_isCofibrant hS h8 h24 hChunk h15 f hf h.Z hZ
  have : IsIso (L.map h.p) := Localization.inverts L _ _ hp
  refine ⟨fun φ ψ hφψ ↦ ?_, fun g ↦ ?_⟩
  · have e : φ ≫ L.map f = ψ ≫ L.map f := hφψ
    have : (L.map h.p ≫ φ) ≫ L.map f = (L.map h.p ≫ ψ) ≫ L.map f := by
      rw [Category.assoc, Category.assoc, e]
    exact (cancel_epi _).1 (h₁ this)
  · have key : (inducedHoFunctor hW (L.map h.p ≫ g)).essImage =
        (inducedHoFunctor hW g).essImage := by
      obtain ⟨e⟩ := inducedHoFunctor_comp hW (L.map h.p) g
      obtain ⟨e'⟩ := inducedHoFunctor_map hW h.p
      have : (forgetHo h.p).EssSurj := (isEquivalence_forgetHo h.p (hW ▸ hp)).essSurj
      rw [Functor.essImage_eq_of_natIso (e ≪≫ Functor.isoWhiskerRight e' _)]
      funext y
      exact propext Functor.essImage_comp_apply_of_essSurj
    rw [← key, ← h₂ (L.map h.p ≫ g)]
    constructor
    · rintro ⟨φ, rfl⟩
      exact ⟨L.map h.p ≫ φ, Category.assoc _ _ _⟩
    · rintro ⟨φ, hφ⟩
      exact ⟨inv (L.map h.p) ≫ φ, by rw [Category.assoc, hφ, IsIso.inv_hom_id_assoc]⟩

end Corollary

end

end HigherToposTheory.EnrichedModel
