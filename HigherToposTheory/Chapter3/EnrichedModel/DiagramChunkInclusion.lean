module

public import HigherToposTheory.Chapter3.EnrichedModel.DiagramChunks
public import HigherToposTheory.Chapter3.EnrichedModel.BifibrantFullSubcategories

/-!
# Maps into nested chunks

[HTT Corollary A.3.4.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=907),
April 9, 2017, printed p. 889, the final step of its proof.

Let `D` be a cofibrant small `S`-enriched category and let `V ⊆ U` be `D`-chunks of a
combinatorial `S`-enriched model category `A`, both with a small set of objects. The printed
proof of A.3.4.11 reduces to this case and concludes from Lemma A.3.4.10 that composition with
the inclusion `V° → U°` gives

1. an injective map `Hom_{hCat_S}(D, V°) → Hom_{hCat_S}(D, U°)`, and
2. a map `g : D → U°` lies in its image exactly when every value of `g` is isomorphic, in the
   homotopy category `hA`, to an object of `V`.

Every element of `Hom_{hCat_S}(D, U°)` is the class of an actual enriched functor, since `D` is
cofibrant and `U°` is fibrant (`exists_shrinkTarget_eq`). Lemma A.3.4.10 enters with its named
hypotheses `PathObjectTheorem` and `LocallyFibrantIsFibrant`.

For (2), the values of `g` lie in the full subcategory `W ⊆ U` of objects isomorphic in `hA` to
objects of `V`. The inclusion `V° → W°` is a weak equivalence of `S`-enriched categories
(`smallMap_bifibrantInclusion_weakEquivalence`, compare Remark A.3.4.3), because `V` admits
cofibrant and fibrant replacements (the empty families of Definition A.3.4.1).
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

/-! ### The inclusion of bifibrant parts -/

section Inclusion

variable {S : Type u} [Category.{w} S] [MonoidalCategory S]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]

variable (S) in
/-- The inclusion `V° → U°` for full subcategories `V ⊆ U`, the identity on mapping
objects. -/
def bifibrantInclusion {V U : ObjectProperty A} (h : V ≤ U) :
    EnrichedFunctor S (bifibrantPart V).FullSubcategory (bifibrantPart U).FullSubcategory where
  obj X := ⟨X.obj, h _ X.property.1, X.property.2⟩
  map _ _ := 𝟙 _
  map_id X := Category.comp_id _
  map_comp X Y Z := by
    change eComp S X.obj Y.obj Z.obj ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp S X.obj Y.obj Z.obj
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]

theorem bifibrantInclusion_comp {V W U : ObjectProperty A} (h : V ≤ W) (h' : W ≤ U) :
    (bifibrantInclusion S h).comp S (bifibrantInclusion S h') =
      bifibrantInclusion S (h.trans h') :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
    simp)

theorem underlyingDiagram_comp_bifibrantInclusion {C : Type w} [EnrichedCategory S C]
    {V U : ObjectProperty A} (h : V ≤ U)
    (f : EnrichedFunctor S C (bifibrantPart V).FullSubcategory) :
    underlyingDiagram S (f.comp S (bifibrantInclusion S h)) = underlyingDiagram S f := by
  have e : ({ obj x := (f.obj x).obj, map := (f.comp S (bifibrantInclusion S h)).map
              map_id := (f.comp S (bifibrantInclusion S h)).map_id
              map_comp := (f.comp S (bifibrantInclusion S h)).map_comp } :
        EnrichedFunctor S C A) =
      { obj x := (f.obj x).obj, map := f.map, map_id := f.map_id, map_comp := f.map_comp } :=
    EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ by
      change (f.map x y ≫ 𝟙 _) ≫ 𝟙 _ = f.map x y
      simp)
  exact congrArg EnrichedFunctorCategory.of e

end Inclusion

/-! ### Weak equivalences between bifibrant parts with the same image in `hA` -/

section SameImage

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [ModelCategory S]
  [(weakEquivalences S).IsMonoidal]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

omit [(weakEquivalences S).IsMonoidal] in
/-- The inclusion `V° → W°` of the small models is the identity on mapping objects, so it
induces weak equivalences on them. -/
theorem smallMap_bifibrantInclusion_map_weakEquivalence {V W : ObjectProperty A}
    [Small.{w} (bifibrantPart V).FullSubcategory] [Small.{w} (bifibrantPart W).FullSubcategory]
    (i : V ≤ W) (x y : smallModel S (bifibrantPart V).FullSubcategory) :
    WeakEquivalence ((smallMap (bifibrantInclusion S i)).map x y) := by
  change WeakEquivalence (𝟙 _ ≫ eqToHom _)
  rw [Category.id_comp]
  exact (weakEquivalence_iff _).2 (MorphismProperty.of_isIso _ _)

/-- If `V ⊆ W`, every object of `W` is isomorphic in `hA` to an object of `V`, and `V` admits
cofibrant and fibrant replacements, then the inclusion `V° → W°` of the small models is a weak
equivalence of `S`-enriched categories. -/
theorem smallMap_bifibrantInclusion_weakEquivalence (M : EnrichedModelTensors S A)
    [IsCofibrant (𝟙_ S)] {V W : ObjectProperty A} [Small.{w} (bifibrantPart V).FullSubcategory]
    [Small.{w} (bifibrantPart W).FullSubcategory] (i : V ≤ W)
    (sameImage : ∀ X, W X → ∃ Y, V Y ∧ Nonempty ((Q[A]).obj Y ≅ (Q[A]).obj X))
    (cofibrantReplacement : ∀ X, V X →
      ∃ (Y : A) (p : Y ⟶ X), V Y ∧ IsCofibrant Y ∧ trivialFibrations A p)
    (fibrantReplacement : ∀ X, V X →
      ∃ (Y : A) (j : X ⟶ Y), V Y ∧ IsFibrant Y ∧ trivialCofibrations A j) :
    enrichedWeakEquivalences S (smallMap (bifibrantInclusion S i)) := by
  refine ⟨smallMap_bifibrantInclusion_map_weakEquivalence i, ⟨fun z ↦ ?_⟩⟩
  · let Wb := (bifibrantPart W).FullSubcategory
    let Z : Wb := originalObject S Wb (ForgetEnrichment.to _
      (C := TransportEnrichment (homotopyBase S) (smallModel S Wb)) z)
    obtain ⟨Y, hY, ⟨e⟩⟩ := sameImage Z.obj Z.property.1
    obtain ⟨Y₁, p, hY₁, hY₁c, hp⟩ := cofibrantReplacement Y hY
    obtain ⟨B, j, hB, hBf, hj⟩ := fibrantReplacement Y₁ hY₁
    let : IsCofibrant Y₁ := hY₁c
    let : Cofibration j := (cofibration_iff j).2 hj.1
    have hBc : IsCofibrant B := isCofibrant_of_cofibration j
    let X : (bifibrantPart V).FullSubcategory := ⟨B, hB, hBc, hBf⟩
    let x : smallModel S (bifibrantPart V).FullSubcategory := equivShrink _ X
    refine ⟨ForgetEnrichment.of _
      (C := TransportEnrichment (homotopyBase S) (smallModel S (bifibrantPart V).FullSubcategory))
      x, ⟨?_⟩⟩
    let G := toOriginal S Wb
    have hG : ∀ a b, IsIso ((enrichedFunctorTransport (homotopyBase S) G).map a b) := fun a b ↦ by
      change IsIso ((homotopyBase S).map (𝟙 _))
      rw [(homotopyBase S).map_id]
      infer_instance
    let ff := underlyingFullyFaithful (enrichedFunctorTransport (homotopyBase S) G) hG
    apply ff.preimageIso
    have hx : G.obj ((smallMap (bifibrantInclusion S i)).obj x) =
        (bifibrantInclusion S i).obj X := by
      change (equivShrink Wb).symm (equivShrink Wb ((bifibrantInclusion S i).obj
        ((equivShrink _).symm (equivShrink _ X)))) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact eqToIso (congrArg (ForgetEnrichment.of _
        (C := TransportEnrichment (homotopyBase S) Wb)) hx) ≪≫
      bifibrantFullSubcategoryIsoOfLocalizedIso S M ((bifibrantInclusion S i).obj X) Z
        ((Localization.isoOfHom (Q[A]) (weakEquivalences A) j hj.2).symm ≪≫
          Localization.isoOfHom (Q[A]) (weakEquivalences A) p hp.2 ≪≫ e)

end SameImage

/-! ### Corollary A.3.4.11 for nested `D`-chunks -/

section Chunks

open EnrichedChunk
open scoped EnrichedChunk

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal]

omit [SymmetricCategory S] [ModelCategory S] [IsMonoidalModelCategory S]
  [HasLimitsOfSize.{w, w} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
/-- A chunk contains a cofibrant replacement of each of its objects: the factorization of
Definition A.3.4.1(b) for the empty family. -/
theorem _root_.HigherToposTheory.EnrichedChunk.IsChunk.exists_cofibrantReplacement
    {A : Type a} [Category.{w} A]
    [EnrichedOrdinaryCategory S A] [ModelCategory A] {U : ObjectProperty A} (hU : IsChunk S U)
    (X : A) (hX : U X) :
    ∃ (Y : A) (p : Y ⟶ X), U Y ∧ IsCofibrant Y ∧ trivialFibrations A p := by
  obtain ⟨K⟩ := hU.cofan 0
  let D₀ : Families U (CofanShape 0) := ⟨(Functor.const _).obj X, fun _ ↦ hX⟩
  refine ⟨K.middle.obj D₀, K.right.component S D₀, K.middle_mem D₀, ?_, K.trivialFibration D₀⟩
  let hInit : IsInitial (∐ fun i : Fin 0 ↦ D₀.obj.obj (WithTerminal.of (Discrete.mk i))) :=
    IsInitial.ofUniqueHom (fun Y ↦ Sigma.desc (fun j ↦ Fin.elim0 j))
      (fun _ _ ↦ Sigma.hom_ext _ _ (fun j ↦ Fin.elim0 j))
  exact (isCofibrant_iff_of_isInitial _ hInit).2 ((cofibration_iff _).2 (K.cofibration D₀))

omit [SymmetricCategory S] [ModelCategory S] [IsMonoidalModelCategory S]
  [HasLimitsOfSize.{w, w} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
/-- A chunk contains a fibrant replacement of each of its objects: the factorization of
Definition A.3.4.1(a) for the empty family. -/
theorem _root_.HigherToposTheory.EnrichedChunk.IsChunk.exists_fibrantReplacement
    {A : Type a} [Category.{w} A]
    [EnrichedOrdinaryCategory S A] [ModelCategory A] {U : ObjectProperty A} (hU : IsChunk S U)
    (X : A) (hX : U X) :
    ∃ (Y : A) (j : X ⟶ Y), U Y ∧ IsFibrant Y ∧ trivialCofibrations A j := by
  obtain ⟨K⟩ := hU.fan 0
  let D₀ : Families U (FanShape 0) := ⟨(Functor.const _).obj X, fun _ ↦ hX⟩
  refine ⟨K.middle.obj D₀, K.left.component S D₀, K.middle_mem D₀, ?_, K.trivialCofibration D₀⟩
  let hTerm : IsTerminal (∏ᶜ fun i : Fin 0 ↦ D₀.obj.obj (WithInitial.of (Discrete.mk i))) :=
    IsTerminal.ofUniqueHom (fun Y ↦ Pi.lift (fun j ↦ Fin.elim0 j))
      (fun _ _ ↦ Pi.hom_ext _ _ (fun j ↦ Fin.elim0 j))
  exact (isFibrant_iff_of_isTerminal _ hTerm).2 ((fibration_iff _).2 (K.fibration D₀))

omit [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S] in
/-- Every map in `hCat_S` from a cofibrant `D` to the small model of `U°` is the class of an
enriched functor `D → U°`, since `U°` is fibrant (by the named hypothesis
`LocallyFibrantIsFibrant`). -/
theorem exists_shrinkTarget_eq (hS : IsExcellentModelCategory S)
    (h24 : LocallyFibrantIsFibrant S hS) {A : Type a} [Category.{w} A]
    [EnrichedOrdinaryCategory S A] [ModelCategory A] (hAe : IsEnrichedModelCategory S A)
    (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (D : EnrichedCat.{w, u, w} S)
    (hD : letI := hS.enrichedModel; IsCofibrant D)
    (φ : letI := hS.enrichedModel
      (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.obj D ⟶
        (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.obj
          (smallModel S (bifibrantPart U).FullSubcategory)) :
    letI := hS.enrichedModel
    ∃ f : EnrichedFunctor S D (bifibrantPart U).FullSubcategory,
      (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.map (shrinkTarget f) = φ := by
  let := hS.enrichedModel
  have := hD
  have : IsFibrant (smallModel S (bifibrantPart U).FullSubcategory) :=
    h24 _ (isLocallyFibrant_smallModel hAe U)
  obtain ⟨f', rfl⟩ := map_surjective_of_isLocalization
    (weakEquivalences (EnrichedCat.{w, u, w} S)).Q D _ φ
  exact ⟨f'.comp S (toOriginal S _), by rw [toOriginal_shrinkTarget]⟩

omit [SymmetricCategory S] [ModelCategory S] [IsMonoidalModelCategory S]
  [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
/-- Diagrams that are weakly equivalent in the projective model structure have values that are
isomorphic in `hA`. -/
theorem nonempty_values_iso {C : Type w} [EnrichedCategory S C] {A : Type a} [Category.{w} A]
    [EnrichedOrdinaryCategory S A] [ModelCategory A]
    [ModelCategory (EnrichedFunctorCategory S C A)] (hP : IsProjectiveModel S C A)
    {F G : EnrichedFunctorCategory S C A}
    (e : (weakEquivalences (EnrichedFunctorCategory S C A)).Q.obj F ≅
      (weakEquivalences (EnrichedFunctorCategory S C A)).Q.obj G) (x : C) :
    Nonempty ((weakEquivalences A).Q.obj (F.toEnrichedFunctor.obj x) ≅
      (weakEquivalences A).Q.obj (G.toEnrichedFunctor.obj x)) := by
  let E := evaluation (V := S) (A := A) (C := C) x ⋙ (weakEquivalences A).Q
  have hE : (weakEquivalences (EnrichedFunctorCategory S C A)).IsInvertedBy E := by
    intro _ _ f hf
    rw [hP.weakEquivalences_eq] at hf
    exact Localization.inverts (weakEquivalences A).Q _ _ (hf x)
  let Q' := (weakEquivalences (EnrichedFunctorCategory S C A)).Q
  let L := Localization.lift E hE Q'
  let α : Q' ⋙ L ≅ E := Localization.fac E hE Q'
  exact ⟨(α.app F).symm ≪≫ L.mapIso e ≪≫ α.app G⟩

/-- **HTT Corollary A.3.4.11 (1)**, for nested chunks. Let `D` be cofibrant and let `V ⊆ U` be
`D`-chunks with small sets of objects. Composition with the inclusion `V° → U°` is injective
on maps out of `D` in `hCat_S`. -/
theorem comp_bifibrantInclusion_injective (hS : IsExcellentModelCategory S)
    (h8 : PathObjectTheorem.{w, u, a} S hS) (h24 : LocallyFibrantIsFibrant S hS)
    {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A)
    [MonoidalClosed S] (D : EnrichedCat.{w, u, w} S)
    [ModelCategory (EnrichedFunctorCategory S D A)] (hP : IsProjectiveModel S D A)
    (hD : letI := hS.enrichedModel; IsCofibrant D)
    {U V : ObjectProperty A} [Small.{w} U.FullSubcategory] [Small.{w} V.FullSubcategory]
    (hU : IsChunk S U) (hV : IsDiagramChunk S D V) (h : V ≤ U) :
    letI := hS.enrichedModel
    Function.Injective (fun φ : (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.obj D ⟶
        (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.obj
          (smallModel S (bifibrantPart V).FullSubcategory) ↦
      φ ≫ (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.map
        (smallMap (bifibrantInclusion S h))) := by
  let := hS.enrichedModel
  intro φ ψ hφψ
  obtain ⟨f, rfl⟩ : ∃ f : EnrichedFunctor S D (bifibrantPart V).FullSubcategory,
      (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.map (shrinkTarget f) = φ :=
    exists_shrinkTarget_eq hS h24 hAe V D hD φ
  obtain ⟨g, rfl⟩ : ∃ g : EnrichedFunctor S D (bifibrantPart V).FullSubcategory,
      (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.map (shrinkTarget g) = ψ :=
    exists_shrinkTarget_eq hS h24 hAe V D hD ψ
  simp only [← Functor.map_comp, shrinkTarget_comp_smallMap] at hφψ
  obtain ⟨e⟩ := diagram_iso_of_localized_eq hS h8 h24 hA hAe D hP hD U hU _ _ hφψ
  rw [underlyingDiagram_comp_bifibrantInclusion, underlyingDiagram_comp_bifibrantInclusion] at e
  exact localized_eq_of_diagram_iso hS h8 hA hAe D hP V hV f g e

omit [HasLimitsOfSize.{w, w} S] in
/-- A map `g : D → U°` whose values are all isomorphic in `hA` to objects of the chunk `V ⊆ U`
factors in `hCat_S` through the inclusion `V° → U°`. -/
theorem exists_comp_bifibrantInclusion_eq (hS : IsExcellentModelCategory S)
    {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
    (hAe : IsEnrichedModelCategory S A) (D : EnrichedCat.{w, u, w} S)
    {U V : ObjectProperty A} [Small.{w} U.FullSubcategory] [Small.{w} V.FullSubcategory]
    (hV : IsChunk S V) (h : V ≤ U) (g : EnrichedFunctor S D (bifibrantPart U).FullSubcategory)
    (hg : ∀ x, ∃ Y, V Y ∧ Nonempty ((weakEquivalences A).Q.obj (g.obj x).obj ≅
      (weakEquivalences A).Q.obj Y)) :
    letI := hS.enrichedModel
    ∃ φ, φ ≫ (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.map
        (smallMap (bifibrantInclusion S h)) =
      (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.map (shrinkTarget g) := by
  let := hS.enrichedModel
  let W : ObjectProperty A := fun X ↦ U X ∧
    ∃ Y, V Y ∧ Nonempty ((weakEquivalences A).Q.obj X ≅ (weakEquivalences A).Q.obj Y)
  have hVW : V ≤ W := fun X hX ↦ ⟨h X hX, X, hX, ⟨Iso.refl _⟩⟩
  have hWU : W ≤ U := fun X hX ↦ hX.1
  have : Small.{w} W.FullSubcategory :=
    small_of_injective
      (f := fun X : W.FullSubcategory ↦ (⟨X.obj, X.property.1⟩ : U.FullSubcategory))
      (fun X Y hXY ↦ by
        have e := congrArg ObjectProperty.FullSubcategory.obj hXY
        exact ObjectProperty.FullSubcategory.ext e)
  let gW : EnrichedFunctor S D (bifibrantPart W).FullSubcategory :=
    { obj x := ⟨(g.obj x).obj, ⟨(g.obj x).property.1, hg x⟩, (g.obj x).property.2⟩
      map := g.map
      map_id := g.map_id
      map_comp := g.map_comp }
  have hgW : gW.comp S (bifibrantInclusion S hWU) = g :=
    EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ by
      change (g.map x y ≫ 𝟙 _) ≫ 𝟙 _ = g.map x y
      simp)
  have : IsCofibrant (𝟙_ S) := hS.allCofibrant _
  have hw : weakEquivalences _ (smallMap (bifibrantInclusion S hVW)) := by
    rw [hS.enrichedModel_weakEquivalences]
    exact smallMap_bifibrantInclusion_weakEquivalence (hAe.modelTensors hAe.tensored.some) hVW
      (fun X hX ↦ by
        obtain ⟨Y, hY, ⟨e⟩⟩ := hX.2
        exact ⟨Y, hY, ⟨e.symm⟩⟩)
      (fun X hX ↦ hV.exists_cofibrantReplacement X hX)
      (fun X hX ↦ hV.exists_fibrantReplacement X hX)
  let L := (weakEquivalences (EnrichedCat.{w, u, w} S)).Q
  have : IsIso (L.map (smallMap (bifibrantInclusion S hVW))) := Localization.inverts L _ _ hw
  have hi : bifibrantInclusion S h =
      (bifibrantInclusion S hVW).comp S (bifibrantInclusion S hWU) :=
    (bifibrantInclusion_comp hVW hWU).symm
  refine ⟨L.map (shrinkTarget gW) ≫ inv (L.map (smallMap (bifibrantInclusion S hVW))), ?_⟩
  rw [hi, ← smallMap_comp, L.map_comp, Category.assoc, IsIso.inv_hom_id_assoc, ← L.map_comp,
    shrinkTarget_comp_smallMap, hgW]

omit [HasLimitsOfSize.{w, w} S] in
/-- **HTT Corollary A.3.4.11 (2)**, for nested chunks. Let `D` be cofibrant and let `V ⊆ U`
be chunks with small sets of objects. A map `g : D → U°` lies, in `hCat_S`, in the image of
composition with the inclusion `V° → U°` exactly when every value of `g` is isomorphic in `hA`
to an object of `V`. -/
theorem exists_comp_bifibrantInclusion_eq_iff (hS : IsExcellentModelCategory S)
    (h8 : PathObjectTheorem.{w, u, a} S hS) (h24 : LocallyFibrantIsFibrant S hS)
    {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A)
    (D : EnrichedCat.{w, u, w} S)
    [ModelCategory (EnrichedFunctorCategory S D A)] (hP : IsProjectiveModel S D A)
    (hD : letI := hS.enrichedModel; IsCofibrant D)
    {U V : ObjectProperty A} [Small.{w} U.FullSubcategory] [Small.{w} V.FullSubcategory]
    (hU : IsChunk S U) (hV : IsChunk S V) (h : V ≤ U)
    (g : EnrichedFunctor S D (bifibrantPart U).FullSubcategory) :
    letI := hS.enrichedModel
    (∃ φ, φ ≫ (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.map
        (smallMap (bifibrantInclusion S h)) =
      (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.map (shrinkTarget g)) ↔
    ∀ x, ∃ Y, V Y ∧ Nonempty ((weakEquivalences A).Q.obj (g.obj x).obj ≅
      (weakEquivalences A).Q.obj Y) := by
  let := hS.enrichedModel
  refine ⟨?_, exists_comp_bifibrantInclusion_eq hS hAe D hV h g⟩
  rintro ⟨φ, hφ⟩ x
  obtain ⟨f, rfl⟩ : ∃ f : EnrichedFunctor S D (bifibrantPart V).FullSubcategory,
      (weakEquivalences (EnrichedCat.{w, u, w} S)).Q.map (shrinkTarget f) = φ :=
    exists_shrinkTarget_eq hS h24 hAe V D hD φ
  rw [← Functor.map_comp, shrinkTarget_comp_smallMap] at hφ
  obtain ⟨e⟩ := diagram_iso_of_localized_eq hS h8 h24 hA hAe D hP hD U hU _ _ hφ
  rw [underlyingDiagram_comp_bifibrantInclusion] at e
  obtain ⟨e'⟩ := nonempty_values_iso hP e x
  exact ⟨(f.obj x).obj, (f.obj x).property.1, ⟨e'.symm⟩⟩

end Chunks

end

end HigherToposTheory.EnrichedModel
