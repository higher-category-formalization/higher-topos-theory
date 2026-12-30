module

public import HigherToposTheory.Chapter3.EnrichedModel.FullyFaithfulClasses
public import HigherToposTheory.Chapter1.EnrichedDiagramQuillenRestriction
public import HigherToposTheory.Chapter3.EnrichedModel.RestrictionQuillenEquivalence

/-!
# Weak equivalence classes of diagrams and maps to `A°` in `hCat_S`

[HTT Proposition A.3.4.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=907),
April 9, 2017, printed pp. 889–890. Let `S` be an excellent model category, `A` a
combinatorial `S`-enriched model category and `C` a small `S`-enriched category. Let `π₀ A^C`
be the set of weak equivalence classes of objects of `A^C` (projective model structure). Each
class contains a bifibrant representative, which is an `S`-enriched functor `C → A°`. The
resulting map `φ : π₀ A^C → Hom_{hCat_S}(C, A°)` is bijective.

## The large category `A°`

`A°` has a large set of objects, so it is not an object of `Cat_S` (whose objects have a small
set of objects). As in the printed proof, which takes a class `[f] ∈ Hom_{hCat_S}(C, U°)`, we
use chunks: `Hom_{hCat_S}(C, A°)` is the colimit, over the chunks `U ⊆ A` with a small set of
objects ordered by inclusion, of the sets `Hom_{hCat_S}(C, U°)`, along composition with the
inclusions `U° → W°` (`BifibrantHom`). An element is represented by a chunk `U` and a map
`C → U°` of `hCat_S` (`ChunkHom`); two representatives agree when their images agree in
`Hom_{hCat_S}(C, W°)` for some chunk `W` containing both chunks (`ChunkHom.Rel`).

`π₀ A^C` is `DiagramClasses`: the objects of `A^C` up to isomorphism in its homotopy category.

## Main statement

`exists_diagramClasses_equiv`: for every small `C`, there is a bijection
`φ : π₀ A^C ≃ Hom_{hCat_S}(C, A°)` sending the class of `f : C → U°`, viewed as an object of
`A^C`, to the class of `f` itself, for every chunk `U` and every `S`-enriched functor `f`.
These values determine `φ`, since every weak equivalence class contains such an `f`
(`exists_diagram_iso_underlyingDiagram`).

The proof is the printed one. For a cofibrant `C` (`exists_diagramClasses_equiv_of_isCofibrant`)
it uses Lemma A.3.4.10 in a common `C`-chunk. A general `C` is reduced to a cofibrant
replacement `p : C' → C` (`exists_diagramClasses_equiv_of_restriction`): by Proposition A.3.3.8
restriction along `p` is an equivalence of homotopy categories
(`restrictionLocalization_isEquivalence_of_isCombinatorial`), so it is bijective on weak
equivalence classes (`nonempty_iso_restriction_iff`, `exists_iso_restriction`).

As in Corollary A.3.4.11, Lemma A.3.4.15 is used as `diagramChunkEnlargement`, with its input
Example A.3.4.4 (`isChunk_top`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open HigherToposTheory.EnrichedFunctorCategory

universe w u a

namespace HigherToposTheory.EnrichedModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] enrichedCategory

open EnrichedChunk
open scoped EnrichedChunk

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal]

/-! ### `π₀ A^C` -/

section Classes

variable (S) in
/-- Isomorphism in the homotopy category of `A^C`, as a setoid on the objects of `A^C`. -/
def diagramSetoid (C : Type w) [EnrichedCategory S C] (A : Type a) [Category.{w} A]
    [EnrichedOrdinaryCategory S A] [ModelCategory (EnrichedFunctorCategory S C A)] :
    Setoid (EnrichedFunctorCategory S C A) where
  r F G := Nonempty ((weakEquivalences (EnrichedFunctorCategory S C A)).Q.obj F ≅
    (weakEquivalences (EnrichedFunctorCategory S C A)).Q.obj G)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e ≪≫ e'⟩⟩

variable (S) in
/-- `π₀ A^C`: the weak equivalence classes of objects of `A^C`, that is, the objects up to
isomorphism in the homotopy category of `A^C`. -/
abbrev DiagramClasses (C : Type w) [EnrichedCategory S C] (A : Type a) [Category.{w} A]
    [EnrichedOrdinaryCategory S A] [ModelCategory (EnrichedFunctorCategory S C A)] :=
  Quotient (diagramSetoid S C A)

end Classes

/-! ### `Hom_{hCat_S}(C, A°)` through chunks -/

section Chunks

variable (S) in
/-- A representative of a map `C → A°` in `hCat_S`: a chunk `U ⊆ A` with a small set of objects
and a map `C → U°` in `hCat_S`. -/
structure ChunkHom (hS : IsExcellentModelCategory S) (C : EnrichedCat.{w, u, w} S) (A : Type a)
    [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A] where
  /-- The chunk. -/
  U : ObjectProperty A
  [small : Small.{w} U.FullSubcategory]
  isChunk : IsChunk S U
  /-- The map `C → U°` in `hCat_S`. -/
  hom : letI := hS.enrichedModel
    (toHoEnrichedCat S).obj C ⟶ (toHoEnrichedCat S).obj
      (smallModel S (bifibrantPart U).FullSubcategory)

attribute [instance] ChunkHom.small

variable {hS : IsExcellentModelCategory S} {C : EnrichedCat.{w, u, w} S} {A : Type a}
  [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]

/-- Two representatives give the same map `C → A°` when their images in `Hom_{hCat_S}(C, W°)`
agree for a chunk `W` containing both chunks. -/
def ChunkHom.Rel (x y : ChunkHom S hS C A) : Prop :=
  letI := hS.enrichedModel
  ∃ (W : ObjectProperty A) (_ : Small.{w} W.FullSubcategory) (hx : x.U ≤ W) (hy : y.U ≤ W),
    IsChunk S W ∧
      x.hom ≫ (toHoEnrichedCat S).map (smallMap (bifibrantInclusion S hx)) =
        y.hom ≫ (toHoEnrichedCat S).map (smallMap (bifibrantInclusion S hy))

variable (S hS C A) in
/-- `Hom_{hCat_S}(C, A°)`: the colimit of the sets `Hom_{hCat_S}(C, U°)` over the chunks `U ⊆ A`
with a small set of objects. -/
abbrev BifibrantHom := Quot (ChunkHom.Rel (S := S) (hS := hS) (C := C) (A := A))

variable (hS) in
/-- The representative given by an `S`-enriched functor `f : C → U°`. -/
def ChunkHom.ofFunctor (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsChunk S U)
    (f : EnrichedFunctor S C (bifibrantPart U).FullSubcategory) : ChunkHom S hS C A :=
  letI := hS.enrichedModel
  ⟨U, hU, (toHoEnrichedCat S).map (shrinkTarget f)⟩

end Chunks

/-! ### Proposition A.3.4.12 -/

section Proposition

variable (hS : IsExcellentModelCategory S) [MonoidalClosed S]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A)
  (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C A)]
  (hP : IsProjectiveModel S C A)

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

include hS hA hAe hP in
omit [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
/-- Every object of `A^C` whose values lie in `U`, where `U^C` is a chunk of `A^C`, is weakly
equivalent to an `S`-enriched functor `C → U°`. -/
theorem exists_diagram_iso_underlyingDiagram (F : EnrichedFunctorCategory S C A)
    {U : ObjectProperty A} (hU : IsChunk S (diagramsIn S C U)) (hF : diagramsIn S C U F) :
    ∃ f : EnrichedFunctor S C (bifibrantPart U).FullSubcategory,
      Nonempty (Q[EnrichedFunctorCategory S C A].obj F ≅
        Q[EnrichedFunctorCategory S C A].obj (underlyingDiagram S f)) := by
  obtain ⟨T⟩ := hAe.tensored
  obtain ⟨R⟩ := hAe.cotensored
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff R).1 (hAe.tensor T)
  have := hA.isLocallyPresentable
  obtain ⟨I, hIs, hI⟩ := hA.exists_generatingCofibrations
  have hIr : I.rlp = trivialFibrations A := by
    rw [← rlp_weakSaturation.{w}, ← hI, cofibrations_rlp]
  have hcof : cofibrations (EnrichedFunctorCategory S C A) ≤
      EnrichedFunctorCategory.injectiveCofibrations := by
    rw [hP.cofibrations_eq]
    exact (enrichedDiagramCofibrationGeneration T R hS.allCofibrant hT _ hP.cofibrations_eq
      I hIr).2.1
  obtain ⟨Y, p, hY, hYc, hp⟩ := hU.exists_cofibrantReplacement F hF
  obtain ⟨Z, j, hZ, hZf, hj⟩ := hU.exists_fibrantReplacement Y hY
  have : Cofibration j := (cofibration_iff _).2 hj.1
  have : IsCofibrant Z := isCofibrant_of_cofibration j
  let f : EnrichedFunctor S C (bifibrantPart U).FullSubcategory :=
    { obj x := ⟨Z.toEnrichedFunctor.obj x, hZ x, isCofibrant_values R hcof Z x,
        isFibrant_values T hP.fibrations_eq.le Z x⟩
      map := Z.toEnrichedFunctor.map
      map_id := Z.toEnrichedFunctor.map_id
      map_comp := Z.toEnrichedFunctor.map_comp }
  let Q' := Q[EnrichedFunctorCategory S C A]
  exact ⟨f, ⟨(Localization.isoOfHom Q' (weakEquivalences _) p hp.2).symm ≪≫
    Localization.isoOfHom Q' (weakEquivalences _) j hj.2⟩⟩

include hA hAe hP in
/-- Two `S`-enriched functors `f : C → U°` and `f' : C → U'°` which are weakly equivalent as
objects of `A^C` give the same map `C → A°`: by Lemma A.3.4.15 both chunks lie in a `C`-chunk
`W`, and Lemma A.3.4.10 applies in `W`. -/
theorem rel_ofFunctor_of_diagram_iso
    (hC : letI := hS.enrichedModel; IsCofibrant C)
    {U U' : ObjectProperty A} [Small.{w} U.FullSubcategory] [Small.{w} U'.FullSubcategory]
    (hU : IsChunk S U) (hU' : IsChunk S U')
    (f : EnrichedFunctor S C (bifibrantPart U).FullSubcategory)
    (f' : EnrichedFunctor S C (bifibrantPart U').FullSubcategory)
    (e : Q[EnrichedFunctorCategory S C A].obj (underlyingDiagram S f) ≅
      Q[EnrichedFunctorCategory S C A].obj (underlyingDiagram S f')) :
    (ChunkHom.ofFunctor hS U hU f).Rel (ChunkHom.ofFunctor hS U' hU' f') := by
  let := hS.enrichedModel
  have h15 := diagramChunkEnlargement hS
  obtain ⟨W, hWs, hWX, hW, -⟩ := h15 A hA hAe C hC hP
    (Shrink.{w} U.FullSubcategory ⊕ Shrink.{w} U'.FullSubcategory)
    (Sum.elim (fun y ↦ ((equivShrink _).symm y).obj) (fun y ↦ ((equivShrink _).symm y).obj))
  have hUW : U ≤ W := fun X hX ↦ by simpa using hWX (Sum.inl (equivShrink _ ⟨X, hX⟩))
  have hU'W : U' ≤ W := fun X hX ↦ by simpa using hWX (Sum.inr (equivShrink _ ⟨X, hX⟩))
  refine ⟨W, hWs, hUW, hU'W, hW.1, ?_⟩
  change (toHoEnrichedCat S).map (shrinkTarget f) ≫ _ =
    (toHoEnrichedCat S).map (shrinkTarget f') ≫ _
  rw [← Functor.map_comp, ← Functor.map_comp, shrinkTarget_comp_smallMap,
    shrinkTarget_comp_smallMap]
  apply localized_eq_of_diagram_iso hS hA hAe C hP W hW
  rw [underlyingDiagram_comp_bifibrantInclusion, underlyingDiagram_comp_bifibrantInclusion]
  exact e

include hAe hP in
omit [HasLimitsOfSize.{w, w} S] [MonoidalClosed S] in
/-- Two representatives of the same map `C → A°`, represented by `S`-enriched functors, are
weakly equivalent as objects of `A^C` (Lemma A.3.4.10 in the common chunk). -/
theorem diagram_iso_of_rel (hC : letI := hS.enrichedModel; IsCofibrant C)
    {x y : ChunkHom S hS C A} (h : x.Rel y)
    (f : EnrichedFunctor S C (bifibrantPart x.U).FullSubcategory)
    (hf : letI := hS.enrichedModel; (toHoEnrichedCat S).map (shrinkTarget f) = x.hom)
    (g : EnrichedFunctor S C (bifibrantPart y.U).FullSubcategory)
    (hg : letI := hS.enrichedModel; (toHoEnrichedCat S).map (shrinkTarget g) = y.hom) :
    Nonempty (Q[EnrichedFunctorCategory S C A].obj (underlyingDiagram S f) ≅
      Q[EnrichedFunctorCategory S C A].obj (underlyingDiagram S g)) := by
  let := hS.enrichedModel
  obtain ⟨W, hWs, hx, hy, hW, he⟩ := h
  rw [← hf, ← hg, ← Functor.map_comp, ← Functor.map_comp, shrinkTarget_comp_smallMap,
    shrinkTarget_comp_smallMap] at he
  have := diagram_iso_of_localized_eq hS hAe C hP hC W hW _ _ he
  rwa [underlyingDiagram_comp_bifibrantInclusion,
    underlyingDiagram_comp_bifibrantInclusion] at this

omit [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S] [MonoidalClosed S] in
include hA hAe hP in
/-- **HTT Proposition A.3.3.8**, for a combinatorial `S`-enriched model category `A` and the
projective model structures: restriction along a weak equivalence `p : C' → C` of small
`S`-enriched categories induces an equivalence of the localizations of `A^C` and `A^{C'}` at the
componentwise weak equivalences. It is deduced from the Quillen equivalence
`RestrictionEquivalence.isQuillenEquivalence_projective_of_isCombinatorial`, since restriction
preserves all weak equivalences. -/
theorem restrictionLocalization_isEquivalence_of_isCombinatorial
    {C' : EnrichedCat.{w, u, w} S} [ModelCategory (EnrichedFunctorCategory S C' A)]
    (hP' : IsProjectiveModel S C' A) (p : C' ⟶ C)
    (hp : letI := hS.enrichedModel; weakEquivalences _ p) :
    (RestrictionEquivalence.restrictionLocalization (A := A) p).IsEquivalence := by
  obtain ⟨T⟩ := hAe.tensored
  obtain ⟨R⟩ := hAe.cotensored
  have := hA.isLocallyPresentable
  have hq := (RestrictionEquivalence.isQuillenEquivalence_projective_of_isCombinatorial T R hS
    hAe hA p (hS.enrichedModel_weakEquivalences ▸ hp) hP'.cofibrations_eq hP.cofibrations_eq
    hP'.fibrations_eq hP.fibrations_eq hP'.weakEquivalences_eq hP.weakEquivalences_eq).2
  let W := EnrichedFunctorCategory.diagramWeakEquivalences (V := S) (C := C) (A := A)
  let W' := EnrichedFunctorCategory.diagramWeakEquivalences (V := S) (C := C') (A := A)
  have : W'.Q.IsLocalization (weakEquivalences (EnrichedFunctorCategory S C' A)) :=
    hP'.weakEquivalences_eq ▸ inferInstance
  have : W.Q.IsLocalization (weakEquivalences (EnrichedFunctorCategory S C A)) :=
    hP.weakEquivalences_eq ▸ inferInstance
  refine (RestrictionEquivalence.rightDerived_isEquivalence_iff _ (fun _ _ g hg ↦ ?_) _ _ _
    (Localization.fac _ (RestrictionEquivalence.restriction_inverts p) _)).1 hq
  rw [hP'.weakEquivalences_eq]
  rw [hP.weakEquivalences_eq] at hg
  exact fun x ↦ by rw [restriction_map_component]; exact hg _

omit [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S] [MonoidalClosed S] in
include hA hAe hP in
/-- Restriction along a weak equivalence `p : C' → C` of small `S`-enriched categories preserves
and reflects weak equivalence classes of objects of `A^C` (HTT Proposition A.3.3.8). -/
theorem nonempty_iso_restriction_iff
    {C' : EnrichedCat.{w, u, w} S} [ModelCategory (EnrichedFunctorCategory S C' A)]
    (hP' : IsProjectiveModel S C' A) (p : C' ⟶ C)
    (hp : letI := hS.enrichedModel; weakEquivalences _ p) (F G : EnrichedFunctorCategory S C A) :
    Nonempty (Q[EnrichedFunctorCategory S C' A].obj ((restriction A p).obj F) ≅
        Q[EnrichedFunctorCategory S C' A].obj ((restriction A p).obj G)) ↔
      Nonempty (Q[EnrichedFunctorCategory S C A].obj F ≅
        Q[EnrichedFunctorCategory S C A].obj G) := by
  have := restrictionLocalization_isEquivalence_of_isCombinatorial hS hA hAe C hP hP' p hp
  rw [hP.weakEquivalences_eq, hP'.weakEquivalences_eq]
  let W := EnrichedFunctorCategory.diagramWeakEquivalences (V := S) (C := C) (A := A)
  let W' := EnrichedFunctorCategory.diagramWeakEquivalences (V := S) (C := C') (A := A)
  let L := RestrictionEquivalence.restrictionLocalization (A := A) p
  let e : restriction A p ⋙ W'.Q ≅ W.Q ⋙ L :=
    (Localization.fac _ (RestrictionEquivalence.restriction_inverts p) _).symm
  exact ⟨fun ⟨i⟩ ↦ ⟨L.preimageIso ((e.app F).symm ≪≫ i ≪≫ e.app G)⟩,
    fun ⟨i⟩ ↦ ⟨e.app F ≪≫ L.mapIso i ≪≫ (e.app G).symm⟩⟩

omit [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S] [MonoidalClosed S] in
include hA hAe hP in
/-- Along a weak equivalence `p : C' → C` of small `S`-enriched categories, every object of
`A^{C'}` is weakly equivalent to the restriction of an object of `A^C` (HTT Proposition
A.3.3.8). -/
theorem exists_iso_restriction
    {C' : EnrichedCat.{w, u, w} S} [ModelCategory (EnrichedFunctorCategory S C' A)]
    (hP' : IsProjectiveModel S C' A) (p : C' ⟶ C)
    (hp : letI := hS.enrichedModel; weakEquivalences _ p) (G : EnrichedFunctorCategory S C' A) :
    ∃ F : EnrichedFunctorCategory S C A,
      Nonempty (Q[EnrichedFunctorCategory S C' A].obj ((restriction A p).obj F) ≅
        Q[EnrichedFunctorCategory S C' A].obj G) := by
  have := restrictionLocalization_isEquivalence_of_isCombinatorial hS hA hAe C hP hP' p hp
  rw [hP'.weakEquivalences_eq]
  let W := EnrichedFunctorCategory.diagramWeakEquivalences (V := S) (C := C) (A := A)
  let W' := EnrichedFunctorCategory.diagramWeakEquivalences (V := S) (C := C') (A := A)
  let L := RestrictionEquivalence.restrictionLocalization (A := A) p
  let e : restriction A p ⋙ W'.Q ≅ W.Q ⋙ L :=
    (Localization.fac _ (RestrictionEquivalence.restriction_inverts p) _).symm
  have : W.Q.EssSurj := Localization.essSurj W.Q W
  let X := L.objPreimage (W'.Q.obj G)
  exact ⟨W.Q.objPreimage X, ⟨e.app _ ≪≫ L.mapIso (W.Q.objObjPreimageIso X) ≪≫
    L.objObjPreimageIso _⟩⟩

include hA hAe hP in
/-- **HTT Proposition A.3.4.12**, for a cofibrant `C`. Let `S` be an excellent model category,
`A` a combinatorial `S`-enriched model category and `C` a small cofibrant `S`-enriched category.
The map `φ : π₀ A^C → Hom_{hCat_S}(C, A°)`, which sends the class of an `S`-enriched functor
`f : C → U°` (for a chunk `U`), viewed as an object of `A^C`, to the class of `f`, is
well defined and bijective. Here `Hom_{hCat_S}(C, A°)` is `BifibrantHom`, the colimit of the
sets `Hom_{hCat_S}(C, U°)` over the chunks `U ⊆ A` with a small set of objects.

Lemma A.3.4.15 is used as `diagramChunkEnlargement`, with its input Example A.3.4.4
(`isChunk_top`) for `A` and for `A^C`. -/
theorem exists_diagramClasses_equiv_of_isCofibrant
    (hC : letI := hS.enrichedModel; IsCofibrant C) :
    ∃ φ : DiagramClasses S C A ≃ BifibrantHom S hS C A,
      ∀ (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsChunk S U)
        (f : EnrichedFunctor S C (bifibrantPart U).FullSubcategory),
        φ (Quotient.mk _ (underlyingDiagram S f)) = Quot.mk _ (ChunkHom.ofFunctor hS U hU f) := by
  let := hS.enrichedModel
  have h15 := diagramChunkEnlargement hS
  have hrep (x : ChunkHom S hS C A) : ∃ f : EnrichedFunctor S C (bifibrantPart x.U).FullSubcategory,
      (toHoEnrichedCat S).map (shrinkTarget f) = x.hom :=
    exists_shrinkTarget_eq hS hAe x.U C hC x.hom
  choose rep hrep using hrep
  let ψ₀ (x : ChunkHom S hS C A) : DiagramClasses S C A :=
    Quotient.mk _ (underlyingDiagram S (rep x))
  have hψ₀ (x y : ChunkHom S hS C A) (h : x.Rel y) : ψ₀ x = ψ₀ y :=
    Quotient.sound (diagram_iso_of_rel hS hAe C hP hC h _ (hrep x) _ (hrep y))
  let ψ : BifibrantHom S hS C A → DiagramClasses S C A := Quot.lift ψ₀ hψ₀
  have hψ (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsChunk S U)
      (f : EnrichedFunctor S C (bifibrantPart U).FullSubcategory) :
      ψ (Quot.mk _ (ChunkHom.ofFunctor hS U hU f)) = Quotient.mk _ (underlyingDiagram S f) :=
    Quotient.sound (diagram_iso_of_localized_eq hS hAe C hP hC U hU _ _ (hrep _))
  have hx (x : ChunkHom S hS C A) : ChunkHom.ofFunctor hS x.U x.isChunk (rep x) = x := by
    obtain ⟨U, hU, hom⟩ := x
    exact congrArg (ChunkHom.mk U hU) (hrep _)
  have hinj : Function.Injective ψ := by
    intro a b
    induction a using Quot.ind with | mk x => ?_
    induction b using Quot.ind with | mk y => ?_
    intro h
    obtain ⟨e⟩ := Quotient.exact h
    rw [← hx x, ← hx y]
    exact Quot.sound (rel_ofFunctor_of_diagram_iso hS hA hAe C hP hC x.isChunk y.isChunk
      (rep x) (rep y) e)
  have hsurj : Function.Surjective ψ := by
    intro q
    induction q using Quotient.ind with | _ F => ?_
    obtain ⟨W, hWs, hWX, hW, -⟩ := h15 A hA hAe C hC hP C (fun x ↦ F.toEnrichedFunctor.obj x)
    obtain ⟨f, ⟨e⟩⟩ := exists_diagram_iso_underlyingDiagram hS hA hAe C hP F hW.2 hWX
    exact ⟨Quot.mk _ (ChunkHom.ofFunctor hS W hW.1 f), (hψ W hW.1 f).trans
      (Quotient.sound ⟨e.symm⟩)⟩
  refine ⟨(Equiv.ofBijective ψ ⟨hinj, hsurj⟩).symm, fun U _ hU f ↦ ?_⟩
  rw [Equiv.symm_apply_eq]
  exact (hψ U hU f).symm

include hA hAe hP in
/-- **HTT Proposition A.3.4.12**, reduction to a cofibrant `C'`, as in the printed proof. Let
`p : C' → C` be a weak equivalence from a cofibrant `C'`. By Proposition A.3.3.8, restriction
along `p` is bijective on weak equivalence classes, and precomposition with `[p]` is bijective
on maps to `A°`. Then the conclusion of `exists_diagramClasses_equiv_of_isCofibrant` for `C'`
gives it for `C`. -/
theorem exists_diagramClasses_equiv_of_restriction
    {C' : EnrichedCat.{w, u, w} S} [ModelCategory (EnrichedFunctorCategory S C' A)]
    (hP' : IsProjectiveModel S C' A) (hC' : letI := hS.enrichedModel; IsCofibrant C')
    (p : C' ⟶ C) (hp : letI := hS.enrichedModel; weakEquivalences _ p) :
    ∃ φ : DiagramClasses S C A ≃ BifibrantHom S hS C A,
      ∀ (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsChunk S U)
        (f : EnrichedFunctor S C (bifibrantPart U).FullSubcategory),
        φ (Quotient.mk _ (underlyingDiagram S f)) = Quot.mk _ (ChunkHom.ofFunctor hS U hU f) := by
  let := hS.enrichedModel
  let L := toHoEnrichedCat S
  obtain ⟨φ', hφ'⟩ := exists_diagramClasses_equiv_of_isCofibrant hS hA hAe C' hP' hC'
  have hres := nonempty_iso_restriction_iff hS hA hAe C hP hP' p hp
  have hres' := exists_iso_restriction hS hA hAe C hP hP' p hp
  -- Restriction along `p` on weak equivalence classes.
  let α₀ : DiagramClasses S C A → DiagramClasses S C' A :=
    Quotient.map (restriction A p).obj (fun F G h ↦ (hres F G).2 h)
  have hα : Function.Bijective α₀ := by
    refine ⟨fun a b ↦ ?_, fun b ↦ ?_⟩
    · induction a using Quotient.ind with | _ F => ?_
      induction b using Quotient.ind with | _ G => ?_
      intro h
      exact Quotient.sound ((hres F G).1 (Quotient.exact h))
    · induction b using Quotient.ind with | _ G => ?_
      obtain ⟨F, e⟩ := hres' G
      exact ⟨Quotient.mk _ F, Quotient.sound e⟩
  -- Precomposition with the isomorphism `[p]` on maps to `A°`.
  have : IsIso (L.map p) := Localization.inverts L _ _ hp
  let pre (x : ChunkHom S hS C A) : ChunkHom S hS C' A := ⟨x.U, x.isChunk, L.map p ≫ x.hom⟩
  let pre' (x : ChunkHom S hS C' A) : ChunkHom S hS C A :=
    ⟨x.U, x.isChunk, inv (L.map p) ≫ x.hom⟩
  let β : BifibrantHom S hS C A ≃ BifibrantHom S hS C' A :=
    { toFun := Quot.lift (fun x ↦ Quot.mk _ (pre x)) (fun x y ⟨W, hW, hx, hy, hWc, he⟩ ↦
        Quot.sound ⟨W, hW, hx, hy, hWc, by
          change (L.map p ≫ x.hom) ≫ _ = (L.map p ≫ y.hom) ≫ _
          rw [Category.assoc, Category.assoc, he]⟩)
      invFun := Quot.lift (fun x ↦ Quot.mk _ (pre' x)) (fun x y ⟨W, hW, hx, hy, hWc, he⟩ ↦
        Quot.sound ⟨W, hW, hx, hy, hWc, by
          change (inv (L.map p) ≫ x.hom) ≫ _ = (inv (L.map p) ≫ y.hom) ≫ _
          rw [Category.assoc, Category.assoc, he]⟩)
      left_inv := fun a ↦ by
        induction a using Quot.ind with | mk x => ?_
        obtain ⟨U, hU, hom⟩ := x
        exact congrArg (Quot.mk _) (congrArg (ChunkHom.mk U hU) (IsIso.inv_hom_id_assoc _ _))
      right_inv := fun a ↦ by
        induction a using Quot.ind with | mk x => ?_
        obtain ⟨U, hU, hom⟩ := x
        exact congrArg (Quot.mk _) (congrArg (ChunkHom.mk U hU) (IsIso.hom_inv_id_assoc _ _)) }
  refine ⟨(Equiv.ofBijective α₀ hα).trans (φ'.trans β.symm), fun U _ hU f ↦ ?_⟩
  change β.symm (φ' (Quotient.mk _ (underlyingDiagram S (p.comp S f)))) = _
  rw [hφ' U hU (p.comp S f), Equiv.symm_apply_eq]
  change _ = Quot.mk _ (ChunkHom.mk U hU (L.map p ≫ L.map (shrinkTarget f)))
  rw [← L.map_comp, comp_shrinkTarget]
  rfl

include hA hAe hP in
/-- **HTT Proposition A.3.4.12.** Let `S` be an excellent model category, `A` a combinatorial
`S`-enriched model category and `C` a small `S`-enriched category, with the projective model
structure on `A^C`. The map `φ : π₀ A^C → Hom_{hCat_S}(C, A°)`, which sends the class of an
`S`-enriched functor `f : C → U°` (for a chunk `U`), viewed as an object of `A^C`, to the class
of `f`, is well defined and bijective. Here `Hom_{hCat_S}(C, A°)` is `BifibrantHom`.

As in the printed proof, `C` is replaced by a cofibrant `C'` with a weak equivalence `C' → C`,
and Proposition A.3.3.8 identifies the weak equivalence classes of `A^C` and `A^{C'}`. Lemma
A.3.4.15 is used as `diagramChunkEnlargement`, with its input Example A.3.4.4 (`isChunk_top`)
for `A` and for `A^{C'}`. There are no further hypotheses. -/
theorem exists_diagramClasses_equiv :
    ∃ φ : DiagramClasses S C A ≃ BifibrantHom S hS C A,
      ∀ (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsChunk S U)
        (f : EnrichedFunctor S C (bifibrantPart U).FullSubcategory),
        φ (Quotient.mk _ (underlyingDiagram S f)) = Quot.mk _ (ChunkHom.ofFunctor hS U hU f) := by
  let := hS.enrichedModel
  -- A cofibrant replacement `p : C' → C`.
  let h := MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _)
    (initial.to C)
  have hZ : IsCofibrant h.Z := by
    rw [isCofibrant_iff, Subsingleton.elim (initial.to h.Z) h.i, cofibration_iff]
    exact h.hi
  -- The projective model structure on `A^{C'}` (Proposition A.3.3.2).
  have : IsCofibrant (𝟙_ S) := hS.allCofibrant _
  obtain ⟨T⟩ := hAe.tensored
  obtain ⟨R⟩ := hAe.cotensored
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff R).1 (hAe.tensor T)
  have := hA.isLocallyPresentable
  obtain ⟨I, J, _, _, -, -, hI, hJ⟩ := hA.exists_generators
  obtain ⟨P, -, -, -, -, -, -, ⟨hc, hw, hfib, -, -, -⟩, -⟩ :=
    exists_compatibleEnrichedDiagramModelStructures (C := h.Z) T R hS.allCofibrant hT I J hI hJ
  let := P
  exact exists_diagramClasses_equiv_of_restriction hS hA hAe C hP ⟨hc, hw, hfib⟩ hZ
    h.p h.hp.2

end Proposition

end

end HigherToposTheory.EnrichedModel
