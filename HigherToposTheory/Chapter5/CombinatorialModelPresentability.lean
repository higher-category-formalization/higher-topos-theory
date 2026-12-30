module

public import HigherToposTheory.Chapter1.BousfieldLocalizationDerived
public import HigherToposTheory.Chapter1.BousfieldLocalizationExistence
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.KanModelStructure
public import HigherToposTheory.Chapter1.ProperDiagramModelCategories
public import HigherToposTheory.Chapter1.QuillenAdjunctionLocalization
public import HigherToposTheory.Chapter1.SimplicialSetSelfTensor
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter4.ModelStructureChange
public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerPresentation
public import HigherToposTheory.Chapter5.DerivedQuillenEquivalences
public import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import HigherToposTheory.Chapter5.LocalizationColimits
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.PresheafLimitsColimits
public import HigherToposTheory.Chapter6.SlicePresentability

import HigherToposTheory.Chapter1.AllCofibrantLeftProper
import HigherToposTheory.Chapter1.EdgeHomotopyCategoryComparison
import HigherToposTheory.Chapter1.EnrichedQuillenAdjunctions
import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.PresheafRecognition
import Mathlib.AlgebraicTopology.ModelCategory.Transport
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Presentable ∞-categories and combinatorial simplicial model categories

Progress toward [HTT Proposition A.3.7.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=929),
April 9, 2017, printed pp. 911–912:

> *Let `𝒞` be an ∞-category. The following conditions are equivalent:*
> *(1) The ∞-category `𝒞` is presentable.*
> *(2) There exists a combinatorial simplicial model category `𝐀` and an equivalence
>      `𝒞 ≃ N(𝐀°)`.*

Because [HTT Proposition 4.2.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=276) is
refuted in general (Hub `#3400`), this module builds directly on the verified left Bousfield
localization machinery of §A.3.7 (`exists_bousfieldLocalization`, `LeftBousfieldLocalization`,
`exists_quillenAdjunctionLocalization`), the derived Quillen adjunction and equivalence theorems
(`DerivedQuillenHomotopyCategories`, `DerivedQuillenEquivalences`, `ModelStructureChange`), and
unconditional Dugger presheaf presentations (`WeakExponentialLimit.Dugger`).

## Main results

1. **Underlying ∞-categories of simplicial model categories**:
   - `bifibrantNerve_quasicategory`: `N(A°)` is a quasicategory for every simplicial model
     category `A`.
   - `isLocallySmallQuasicategory_bifibrantNerve`: `N(A°)` is locally `u`-small for every
     simplicial model category `A` enriched in `SSet.{u}`.
   - `isLocallySmallQuasicategory_spaces`: `spaces.{u}` is locally `u`-small.
   - `exists_categoricalEquivalence_of_simplicialQuillenEquivalence` and
     `exists_categoricalEquivalence_of_simplicialQuillenEquivalence_ulift`: any simplicial Quillen
     equivalence induces a categorical equivalence on bifibrant simplicial nerves.

2. **Adjoint full faithfulness from homotopy categories**:
   - `isFullyFaithful_right_iff_nonempty_fullyFaithful`: dual to `FullyFaithfulLeftAdjoints`, a
     right adjoint `g` in an ∞-categorical adjunction `f ⊣ g` is fully faithful if and only if
     `mapHomotopyCategory g` is fully faithful.
   - `isLocalizationFunctor_of_right_fullyFaithful`: `f` is a localization functor whenever `g` is
     fully faithful on homotopy categories.
   - `isReflectiveSubcategory_essentialImage`: if `f ⊣ g` with `g` fully faithful, then the
     essential image of `g` is a reflective full subcategory of the source.

3. **Underlying ∞-categories of left Bousfield localizations**:
   - `bousfieldBifibrantInclusion`, `bousfieldNerveInclusion`, and
     `bousfieldBifibrantIsoFullSubcategory`: for any left Bousfield localization `loc` of `A`,
     `N((WithModel A loc.model)°)` embeds as a strict full subcomplex of `N(A°)`.
   - `exists_bousfieldNerveLocalization`: the derived identity adjunction
     `L : N(A°) ⇄ N((WithModel A loc.model)°) : R` has fully faithful right adjoint `R`, so `L` is
     a localization functor (`IsLocalizationFunctor L`) exhibiting `N((WithModel A loc.model)°)`
     as the localization of `N(A°)` at the localized weak equivalences (`IsLocalizationAt`), and
     `N((WithModel A loc.model)°)` is categorically equivalent to a reflective full subcategory of
     `N(A°)`.
   - `admitsSmallColimits_bousfieldNerve`: if `N(A°)` admits `w`-small colimits, so does
     `N((WithModel A loc.model)°)`.

4. **Small left Bousfield localizations and `(1) ⇒ (2)` realization**:
   - `exists_smallBousfieldModelLocalization`: for a left proper combinatorial simplicial model
     category `A` and a `w`-small class `S` of morphisms, `exists_bousfieldLocalization` produces
     a left proper combinatorial simplicial left Bousfield localization `loc` of `A` whose
     bifibrant nerve is strictly isomorphic over `N(A°)` to the reflective full subcategory of
     `S`-local objects (`bousfieldLocalObjectProperty`), with localization functor inverting
     precisely the `S`-equivalences.
   - `exists_combinatorialSimplicialModel_of_smallEdgeSet`: for any `w`-small set `E` of edges in
     `N(A°)`, the full subcategory of `E`-local objects is strictly isomorphic to
     `N((WithModel A loc.model)°)` for a left proper combinatorial simplicial localization `loc`.
   - `kanBifibrantNerveIsoSpaces`, `exists_combinatorialSimplicialModel_of_smallSpacesLocalization`,
     `exists_combinatorialSimplicialModel_of_smallDiagramLocalization`, and
     `exists_combinatorialSimplicialModel_of_presheafLocalization`: instantiations for
     `spaces.{u}`, projective simplicial diagram categories `Jᵒᵖ ⥤ SSet.{u}`, and any presented
     presheaf ∞-category `𝒫(K) ≃ N(B°)`.

5. **Direction `(2) ⇒ (1)` via A.3.7.10 and Dugger presentations**:
   - `exists_simplicialQuillenLocalization_nerveEquivalence`: applying HTT Corollary A.3.7.10 to a
     simplicial Quillen adjunction with fully faithful right derived functor realizes `N(D°)` as
     equivalent to a combinatorial simplicial left Bousfield localization `N((L_S C)°)` of `N(C°)`
     (transferring small colimits and presentability).
   - `exists_duggerPresentation_of_combinatorial`: every combinatorial model category admits a
     Dugger Quillen equivalence from a left proper combinatorial simplicial localization of
     `Jᵒᵖ ⥤ SSet.{u}`.

All declarations are scoped under `HigherToposTheory.CombinatorialModelPresentability` with no
global instances.
-/

public section

open CategoryTheory hiding nerve
open EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open HigherToposTheory.SplitUniverseQuillen
open HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
open HigherToposTheory.ModelStructureChange
open scoped Simplicial

noncomputable section

universe u v w

namespace HigherToposTheory.CombinatorialModelPresentability

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment SSet.{u}

/-! ### Section 1: Underlying ∞-categories of simplicial model categories -/

section SimplicialModelNerve

/-- The simplicial nerve of the bifibrant objects of a simplicial model category is a
quasicategory. -/
theorem bifibrantNerve_quasicategory (A : Type v) [EnrichedCategory V A]
    [ModelCategory (U A)] (hA : IsSimplicialModelCategory.{u} (U A)) :
    (nerve (BifibrantCategory A)).Quasicategory := by
  let h : ∀ x y : U (BifibrantCategory A), (x ⟶[V] y).KanComplex := fun x y ↦ by
    let : IsCofibrant (ForgetEnrichment.of V x.val) := x.property.1
    let : IsFibrant (ForgetEnrichment.of V y.val) := y.property.2
    exact IsSimplicialModelCategory.kanComplex_eHom hA
      (ForgetEnrichment.of V x.val) (ForgetEnrichment.of V y.val)
  exact @SimplicialNerve.quasicategory (U (BifibrantCategory A)) _ _ h

private theorem small_uliftSSet (K : SSet.{u}) :
    FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{max u v, u}).obj K) := fun _ ↦
  small_of_injective (f := ULift.down) ULift.down_injective

private theorem isLocallySmallQuasicategory_nerve_of_kan (E : Type (max u v))
    [EnrichedCategory V E] (hKan : ∀ x y : E, (x ⟶[V] y).KanComplex) :
    IsLocallySmallQuasicategory.{u, max u v} (nerve E) := by
  intro x y
  let X := simplicialNerveVertexEquiv (U E) x
  let Y := simplicialNerveVertexEquiv (U E) y
  have hx : (simplicialNerveVertexEquiv (U E)).symm X = x :=
    (simplicialNerveVertexEquiv _).symm_apply_apply x
  have hy : (simplicialNerveVertexEquiv (U E)).symm Y = y :=
    (simplicialNerveVertexEquiv _).symm_apply_apply y
  have hXY : (X ⟶[V] Y).KanComplex := hKan X Y
  let H : SSet.{max u v} := (SSet.uliftFunctor.{max u v, u}).obj (X ⟶[V] Y)
  have : H.KanComplex := (kanComplex_ulift_iff (X ⟶[V] Y)).2 hXY
  let e : rightMappingSpace x y ≅
      (rightMappingSingular coherentRealizationObjectsIso).obj H :=
    eqToIso (by rw [hx, hy]) ≪≫
      simplicialNerveRightMappingULiftIso.{u, max u v} (U E) X Y
  let f : H ⟶ rightMappingSpace x y :=
    (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app H ≫ e.inv
  have hIsoMate : IsIso (toKanHomotopyCategory.map
      ((projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app H)) :=
    isIso_map_projectionMate coherentRightMappingAdjunction coherentRightMappingProjection
      isIso_map_coherentRightMappingProjection H
  have hIsoF : IsIso (toKanHomotopyCategory.map f) := by
    dsimp only [f]
    rw [Functor.map_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hIsoMate inferInstance
  exact ⟨H, small_uliftSSet.{u, v} (X ⟶[V] Y), inferInstance, f,
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2 hIsoF⟩

/-- **Local smallness of `N(A°)`.** Every simplicial model category `A` enriched in `SSet.{u}` has
locally `u`-small underlying ∞-category `N(A°)`. Each right mapping space is geometrically
weakly equivalent to the `u`-small Kan complex `Map_A(x, y)`. -/
theorem isLocallySmallQuasicategory_bifibrantNerve (A : Type v) [EnrichedCategory V A]
    [ModelCategory (U A)] (hA : IsSimplicialModelCategory.{u} (U A)) :
    IsLocallySmallQuasicategory.{u, max u v} (nerve (BifibrantCategory A)) := by
  let : ModelCategory (U (Objects.{max u v} A)) := ObjectPresentation.model A
  have hKanObj : ∀ x y : BifibrantCategory (Objects.{max u v} A), (x ⟶[V] y).KanComplex := by
    intro x y
    let x' := (ObjectPresentation.bifibrantEquiv.{u, v, max u v} A).symm x
    let y' := (ObjectPresentation.bifibrantEquiv.{u, v, max u v} A).symm y
    have : IsCofibrant (ForgetEnrichment.of V x'.val) := x'.property.1
    have : IsFibrant (ForgetEnrichment.of V y'.val) := y'.property.2
    exact IsSimplicialModelCategory.kanComplex_eHom hA
      (ForgetEnrichment.of V x'.val) (ForgetEnrichment.of V y'.val)
  have hLocObj : IsLocallySmallQuasicategory.{u, max u v}
      (nerve (BifibrantCategory (Objects.{max u v} A))) :=
    isLocallySmallQuasicategory_nerve_of_kan.{u, v}
      (BifibrantCategory (Objects.{max u v} A)) hKanObj
  have : (nerve (BifibrantCategory A)).Quasicategory := bifibrantNerve_quasicategory A hA
  have : (nerve (BifibrantCategory (Objects.{max u v} A))).Quasicategory :=
    @SimplicialNerve.quasicategory (U (BifibrantCategory (Objects.{max u v} A))) _ _ hKanObj
  let iso : nerve (BifibrantCategory A) ≅ nerve (BifibrantCategory (Objects.{max u v} A)) :=
    (simplifyNerveLift (nerve (BifibrantCategory A))).symm ≪≫
      ObjectPresentation.endpointIso.{u, v, max u v} A
  exact hLocObj.of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso iso.inv)

/-- The ∞-category `spaces.{u} = N(Kan)` is locally `u`-small. -/
theorem isLocallySmallQuasicategory_spaces :
    IsLocallySmallQuasicategory.{u, u + 1} spaces.{u} := by
  intro x y
  let X := spaces.vertexEquiv x
  let Y := spaces.vertexEquiv y
  have hx : spaces.ofKan X = x := spaces.ofKan_vertexEquiv x
  have hy : spaces.ofKan Y = y := spaces.ofKan_vertexEquiv y
  let H : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj ((ihom X.obj).obj Y.obj)
  have : ((ihom X.obj).obj Y.obj).KanComplex := KanCat.kanComplex_sHom X Y
  have : H.KanComplex := (kanComplex_ulift_iff _).2 inferInstance
  let f : H ⟶ rightMappingSpace x y :=
    spacesInternalHomToRightMapping X Y ≫ eqToHom (by rw [hx, hy])
  have h1 := simplicialGeometricWeakEquivalences_of_homotopyInverse
    (spacesInternalHomToRightMapping_homotopyInverse X Y)
  have h2 : simplicialGeometricWeakEquivalences (eqToHom (by rw [hx, hy]) :
      rightMappingSpace (spaces.ofKan X) (spaces.ofKan Y) ⟶ rightMappingSpace x y) :=
    simplicialGeometricWeakEquivalences.of_isIso _
  exact ⟨H, small_uliftSSet.{u, u + 1} _, inferInstance, f,
    simplicialGeometricWeakEquivalences.comp_mem _ _ h1 h2⟩

/-- Any simplicial Quillen equivalence between simplicial model categories whose objects lie in
the same universe `v` induces a categorical equivalence on their bifibrant simplicial nerves. -/
theorem exists_categoricalEquivalence_of_simplicialQuillenEquivalence
    {C D : Type v} [EnrichedCategory V C] [EnrichedCategory V D]
    [ModelCategory (U C)] [ModelCategory (U D)]
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj)
    (A : SplitUniverseQuillen.ObjectPresentation.Adjunction F G)
    (hC : IsSimplicialModelCategory.{u} (U C)) (hD : IsSimplicialModelCategory.{u} (U D))
    [q.leftDerived.IsEquivalence] :
    ∃ f : nerve (BifibrantCategory C) ⟶ nerve (BifibrantCategory D),
      SSet.categoricalEquivalences f := by
  obtain ⟨f₀, -, hf₀, -⟩ := exists_originalDerivedTransitions q A hC hD
  have hf₀Cat : SSet.categoricalEquivalences f₀ :=
    categoricalEquivalences_of_isAssociatedLeft q A hC hD hf₀
  let e := simplifyNerveLift (nerve (BifibrantCategory C))
  let d := simplifyNerveLift (nerve (BifibrantCategory D))
  exact ⟨e.inv ≫ f₀ ≫ d.hom,
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso e.inv)
      (SSet.categoricalEquivalences.comp_mem _ _ hf₀Cat
        (SSet.categoricalEquivalences.of_isIso d.hom))⟩

/-- Split-universe version of `exists_categoricalEquivalence_of_simplicialQuillenEquivalence`:
for simplicial model categories `C : Type v` and `D : Type w`, a simplicial Quillen equivalence
induces a categorical equivalence between the lifted bifibrant nerves in `SSet.{max u v w}`. -/
theorem exists_categoricalEquivalence_of_simplicialQuillenEquivalence_ulift
    {C : Type v} {D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
    [ModelCategory (U C)] [ModelCategory (U D)]
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj)
    (A : SplitUniverseQuillen.ObjectPresentation.Adjunction F G)
    (hC : IsSimplicialModelCategory.{u} (U C)) (hD : IsSimplicialModelCategory.{u} (U D))
    [q.leftDerived.IsEquivalence] :
    ∃ f : (SSet.uliftFunctor.{max u v w, max u v}).obj (nerve (BifibrantCategory C)) ⟶
        (SSet.uliftFunctor.{max u v w, max u w}).obj (nerve (BifibrantCategory D)),
      SSet.categoricalEquivalences f := by
  obtain ⟨f₀, -, hf₀, -⟩ := exists_originalDerivedTransitions q A hC hD
  exact ⟨f₀, categoricalEquivalences_of_isAssociatedLeft q A hC hD hf₀⟩

end SimplicialModelNerve

/-! ### Section 2: Adjoint full faithfulness and reflective essential images -/

section AdjointLocalization

private theorem homMk_eq_iff_targetHomotopic {X : SSet.{v}} [X.Quasicategory]
    {x y : X _⦋0⦌} (e₁ e₂ : SSet.Edge x y) :
    SSet.HomotopyCategory.homMk e₁ = SSet.HomotopyCategory.homMk e₂ ↔
      TargetHomotopic e₁ e₂ := by
  let e := Cat.equivOfIso (homotopyCategoryIsoEdgeHomotopyCategory X)
  have h1 : SSet.HomotopyCategory.homMk e₁ = SSet.HomotopyCategory.homMk e₂ ↔
      e.functor.map (SSet.HomotopyCategory.homMk e₁) =
        e.functor.map (SSet.HomotopyCategory.homMk e₂) :=
    ⟨fun h ↦ congrArg e.functor.map h, fun h ↦ e.fullyFaithfulFunctor.map_injective h⟩
  rw [h1]
  change (homotopyCategoryIsoEdgeHomotopyCategory X).hom.toFunctor.map _ =
      (homotopyCategoryIsoEdgeHomotopyCategory X).hom.toFunctor.map _ ↔ _
  rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
    homotopyCategoryIsoEdgeHomotopyCategory_hom_map]
  exact ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

private def unopEdge {X : SSet.{v}} {x y : X _⦋0⦌}
    (e : SSet.Edge (X := X.op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)) :
    SSet.Edge x y :=
  SSet.Edge.mk (SSet.opObjEquiv e.edge)
    (by
      have h := congrArg SSet.opObjEquiv e.tgt_eq
      rw [SSet.op_δ] at h
      simpa only [show (0 : Fin 2).rev = 1 from rfl, Equiv.apply_symm_apply] using h)
    (by
      have h := congrArg SSet.opObjEquiv e.src_eq
      rw [SSet.op_δ] at h
      simpa only [show (1 : Fin 2).rev = 0 from rfl, Equiv.apply_symm_apply] using h)

private theorem opEdge_unopEdge {X : SSet.{v}} {x y : X _⦋0⦌}
    (e : SSet.Edge (X := X.op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)) :
    opEdge (unopEdge e) = e :=
  SSet.Edge.ext (Equiv.symm_apply_apply _ _)

private theorem opEdge_map {D C : SSet.{v}} (g : D ⟶ C) {x y : D _⦋0⦌} (e : SSet.Edge x y) :
    opEdge (e.map g) = (opEdge e).map (opFunctor.map g) :=
  SSet.Edge.ext rfl

private theorem exists_edge_of_hom {X : SSet.{v}} [X.Quasicategory] {x y : X _⦋0⦌}
    (f : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
    ∃ e : SSet.Edge x y, SSet.HomotopyCategory.homMk e = f :=
  LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f

/-- The opposite functor on homotopy categories is fully faithful if and only if the original
functor on homotopy categories is. -/
private theorem nonempty_fullyFaithful_mapHomotopyCategory_op_iff
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] (g : D ⟶ C) :
    Nonempty (mapHomotopyCategory (opFunctor.map g)).FullyFaithful ↔
      Nonempty (mapHomotopyCategory g).FullyFaithful := by
  have : C.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  have hEdgeBij :
      (∀ (x y : D _⦋0⦌),
        Function.Bijective
          (fun f : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y ↦
            (mapHomotopyCategory g).map f)) ↔
      (∀ (x y : D _⦋0⦌),
        Function.Bijective
          (fun f : SSet.HomotopyCategory.mk (X := D.op) (SSet.opObjEquiv.symm y) ⟶
              SSet.HomotopyCategory.mk (X := D.op) (SSet.opObjEquiv.symm x) ↦
            (mapHomotopyCategory (opFunctor.map g)).map f)) := by
    constructor <;> intro h x y
    · refine ⟨fun f₁ f₂ hf ↦ ?_, fun k ↦ ?_⟩
      · obtain ⟨e₁, rfl⟩ := exists_edge_of_hom f₁
        obtain ⟨e₂, rfl⟩ := exists_edge_of_hom f₂
        let d₁ := unopEdge e₁
        let d₂ := unopEdge e₂
        have hd₁ : opEdge d₁ = e₁ := opEdge_unopEdge e₁
        have hd₂ : opEdge d₂ = e₂ := opEdge_unopEdge e₂
        rw [← hd₁, ← hd₂] at hf ⊢
        change SSet.HomotopyCategory.homMk ((opEdge d₁).map (opFunctor.map g)) =
          SSet.HomotopyCategory.homMk ((opEdge d₂).map (opFunctor.map g)) at hf
        have hf' : SSet.HomotopyCategory.homMk (opEdge (d₁.map g)) =
            SSet.HomotopyCategory.homMk (opEdge (d₂.map g)) := by
          rw [opEdge_map, opEdge_map]
          exact hf
        have hEqMap : (mapHomotopyCategory g).map (SSet.HomotopyCategory.homMk d₁) =
            (mapHomotopyCategory g).map (SSet.HomotopyCategory.homMk d₂) :=
          (homMk_eq_iff_targetHomotopic (d₁.map g) (d₂.map g)).2
            ((targetHomotopic_iff_op (d₁.map g) (d₂.map g)).2
              ((homMk_eq_iff_targetHomotopic _ _).1 hf'))
        have hEq := (h x y).1 hEqMap
        exact (homMk_eq_iff_targetHomotopic _ _).2
          ((targetHomotopic_iff_op d₁ d₂).1 ((homMk_eq_iff_targetHomotopic _ _).1 hEq))
      · obtain ⟨e, rfl⟩ := exists_edge_of_hom (x := SSet.opObjEquiv.symm (g.app (op ⦋0⦌) y))
          (y := SSet.opObjEquiv.symm (g.app (op ⦋0⦌) x)) k
        let c := unopEdge e
        have hc : opEdge c = e := opEdge_unopEdge e
        obtain ⟨f, hf⟩ := (h x y).2 (SSet.HomotopyCategory.homMk c)
        obtain ⟨d, rfl⟩ := exists_edge_of_hom f
        refine ⟨SSet.HomotopyCategory.homMk (opEdge d), ?_⟩
        change SSet.HomotopyCategory.homMk ((opEdge d).map (opFunctor.map g)) =
          SSet.HomotopyCategory.homMk e
        rw [← hc]
        have hEq : SSet.HomotopyCategory.homMk (opEdge (d.map g)) =
            SSet.HomotopyCategory.homMk (opEdge c) :=
          (homMk_eq_iff_targetHomotopic _ _).2
            ((targetHomotopic_iff_op (d.map g) c).1 ((homMk_eq_iff_targetHomotopic _ _).1 hf))
        rw [← opEdge_map]
        exact hEq
    · refine ⟨fun f₁ f₂ hf ↦ ?_, fun k ↦ ?_⟩
      · obtain ⟨d₁, rfl⟩ := exists_edge_of_hom f₁
        obtain ⟨d₂, rfl⟩ := exists_edge_of_hom f₂
        have hop' : SSet.HomotopyCategory.homMk (opEdge (d₁.map g)) =
            SSet.HomotopyCategory.homMk (opEdge (d₂.map g)) :=
          (homMk_eq_iff_targetHomotopic _ _).2
            ((targetHomotopic_iff_op (d₁.map g) (d₂.map g)).1
              ((homMk_eq_iff_targetHomotopic _ _).1 hf))
        have hop : (mapHomotopyCategory (opFunctor.map g)).map
            (SSet.HomotopyCategory.homMk (opEdge d₁)) =
            (mapHomotopyCategory (opFunctor.map g)).map
              (SSet.HomotopyCategory.homMk (opEdge d₂)) := by
          change SSet.HomotopyCategory.homMk ((opEdge d₁).map (opFunctor.map g)) =
            SSet.HomotopyCategory.homMk ((opEdge d₂).map (opFunctor.map g))
          rw [← opEdge_map, ← opEdge_map]
          exact hop'
        have hEq := (h x y).1 hop
        exact (homMk_eq_iff_targetHomotopic _ _).2
          ((targetHomotopic_iff_op d₁ d₂).2 ((homMk_eq_iff_targetHomotopic _ _).1 hEq))
      · obtain ⟨c, rfl⟩ := exists_edge_of_hom (x := g.app (op ⦋0⦌) x) (y := g.app (op ⦋0⦌) y) k
        obtain ⟨f, hf⟩ := (h x y).2 (SSet.HomotopyCategory.homMk (opEdge c))
        obtain ⟨e, rfl⟩ := exists_edge_of_hom f
        let d := unopEdge e
        have hd : opEdge d = e := opEdge_unopEdge e
        refine ⟨SSet.HomotopyCategory.homMk d, ?_⟩
        rw [← hd] at hf
        change SSet.HomotopyCategory.homMk ((opEdge d).map (opFunctor.map g)) =
          SSet.HomotopyCategory.homMk (opEdge c) at hf
        have hf' : SSet.HomotopyCategory.homMk (opEdge (d.map g)) =
            SSet.HomotopyCategory.homMk (opEdge c) := by
          rw [opEdge_map]
          exact hf
        exact (homMk_eq_iff_targetHomotopic _ _).2
          ((targetHomotopic_iff_op (d.map g) c).2 ((homMk_eq_iff_targetHomotopic _ _).1 hf'))
  constructor
  · rintro ⟨ff⟩
    have h1 : ∀ (x y : D _⦋0⦌),
        Function.Bijective
          (fun f : SSet.HomotopyCategory.mk (X := D.op) (SSet.opObjEquiv.symm y) ⟶
              SSet.HomotopyCategory.mk (X := D.op) (SSet.opObjEquiv.symm x) ↦
            (mapHomotopyCategory (opFunctor.map g)).map f) := fun x y ↦ ff.homEquiv.bijective
    have h2 := hEdgeBij.2 h1
    have : (mapHomotopyCategory g).Full := ⟨fun {a b} k ↦ by
      induction a using SSet.HomotopyCategory.rec with | mk x =>
      induction b using SSet.HomotopyCategory.rec with | mk y =>
      obtain ⟨f, hf⟩ := (h2 x y).2 k
      exact ⟨f, hf⟩⟩
    have : (mapHomotopyCategory g).Faithful := ⟨fun {a b} f₁ f₂ hf ↦ by
      induction a using SSet.HomotopyCategory.rec with | mk x =>
      induction b using SSet.HomotopyCategory.rec with | mk y =>
      exact (h2 x y).1 hf⟩
    exact ⟨Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory g)⟩
  · rintro ⟨ff⟩
    have h1 : ∀ (x y : D _⦋0⦌),
        Function.Bijective
          (fun f : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y ↦
            (mapHomotopyCategory g).map f) := fun x y ↦ ff.homEquiv.bijective
    have h2 := hEdgeBij.1 h1
    have : (mapHomotopyCategory (opFunctor.map g)).Full := ⟨fun {a b} k ↦ by
      induction a using SSet.HomotopyCategory.rec with | mk x =>
      induction b using SSet.HomotopyCategory.rec with | mk y =>
      obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
      obtain ⟨y, rfl⟩ := SSet.opObjEquiv.symm.surjective y
      obtain ⟨f, hf⟩ := (h2 y x).2 k
      exact ⟨f, hf⟩⟩
    have : (mapHomotopyCategory (opFunctor.map g)).Faithful := ⟨fun {a b} f₁ f₂ hf ↦ by
      induction a using SSet.HomotopyCategory.rec with | mk x =>
      induction b using SSet.HomotopyCategory.rec with | mk y =>
      obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
      obtain ⟨y, rfl⟩ := SSet.opObjEquiv.symm.surjective y
      exact (h2 y x).1 hf⟩
    exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩

/-- **Dual of `FullyFaithfulLeftAdjoints`**: a right adjoint `g` in an ∞-categorical adjunction
`f ⊣ g` is fully faithful if and only if `mapHomotopyCategory g` is fully faithful. -/
theorem isFullyFaithful_right_iff_nonempty_fullyFaithful
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) :
    SimplicialMap.IsFullyFaithful g ↔ Nonempty (mapHomotopyCategory g).FullyFaithful := by
  have : C.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  constructor
  · intro hg
    exact hg.ordinary
  · intro hff
    have hop : SimplicialMap.IsFullyFaithful (opFunctor.map g) :=
      (h.op.isFullyFaithful_iff_nonempty_fullyFaithful).2
        ((nonempty_fullyFaithful_mapHomotopyCategory_op_iff g).2 hff)
    have hop2 : SimplicialMap.IsFullyFaithful (opFunctor.map (opFunctor.map g)) :=
      SimplicialMap.isFullyFaithful_op hop
    have hEq : g = opFunctorCompOpFunctorIso.inv.app D ≫
        opFunctor.map (opFunctor.map g) ≫ opFunctorCompOpFunctorIso.hom.app C := by
      have hn := opFunctorCompOpFunctorIso.inv.naturality g
      change opFunctorCompOpFunctorIso.inv.app D ≫ opFunctor.map (opFunctor.map g) =
        g ≫ opFunctorCompOpFunctorIso.inv.app C at hn
      rw [← Category.assoc, hn, Category.assoc, Iso.inv_hom_id_app]
      exact (Category.comp_id g).symm
    rw [hEq]
    exact SimplicialMap.IsFullyFaithful.comp
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1
      (SimplicialMap.IsFullyFaithful.comp hop2
        ((SimplicialMap.isGeometricEquivalence_iff _).1
          (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1)

/-- If `f` is left adjoint to `g` and `g` is fully faithful on homotopy categories, then `f` is a
localization functor (HTT Definition 5.2.7.2). -/
theorem isLocalizationFunctor_of_right_fullyFaithful
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g)
    (hff : Nonempty (mapHomotopyCategory g).FullyFaithful) :
    IsLocalizationFunctor f :=
  ⟨g, h, (isFullyFaithful_right_iff_nonempty_fullyFaithful h).2 hff⟩

/-- If `f` is left adjoint to `g` and `g` is fully faithful, then the essential image of `g` is a
reflective full subcategory of `C` (HTT Definition 5.2.7.2 / Proposition 5.2.7.8). -/
theorem isReflectiveSubcategory_essentialImage
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) (hg : SimplicialMap.IsFullyFaithful g) :
    IsReflectiveSubcategory (essentialImageProperty g) := by
  have : (essentialImageSubcategory g : SSet.{v}).Quasicategory :=
    fullSubcategory_quasicategory _
  let q : D ⟶ (essentialImageSubcategory g : SSet.{v}) := toEssentialImage g
  have hq : SSet.categoricalEquivalences q := categoricalEquivalences_toEssentialImage hg
  obtain ⟨r, hqr, hrq⟩ := (SSet.categoricalEquivalences_iff_exists_inverse q).1 hq
  have hqrH : AreHomotopic (q ≫ r) (𝟙 D) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hqr
  have hrqH : AreHomotopic (r ≫ q) (𝟙 (essentialImageSubcategory g : SSet.{v})) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hrq
  have hqAdj : IsQuasicategoryLeftAdjoint q r :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id hqrH hrqH
  have hComp : IsQuasicategoryLeftAdjoint (f ≫ q) (r ≫ g) :=
    isQuasicategoryLeftAdjoint_comp f q g r h hqAdj
  have hHomotopy : AreHomotopic (r ≫ g) (essentialImageSubcategory g).ι := by
    have h1 : r ≫ g = (r ≫ q) ≫ (essentialImageSubcategory g).ι := by
      rw [Category.assoc, toEssentialImage_ι]
    rw [h1]
    exact (hrqH.comp_right _).trans (by rw [Category.id_comp]; exact .refl _)
  exact ⟨f ≫ q, hComp.of_areHomotopic_right hHomotopy⟩

end AdjointLocalization

/-! ### Section 3: Underlying ∞-categories of left Bousfield localizations -/

section BousfieldNerve

variable (A : Type v) [EnrichedCategory V A] [original : ModelCategory (U A)]
  (loc : LeftBousfieldLocalization (U A))

/-- In a left Bousfield localization, every fibrant object of `loc.model` is fibrant in the
original model structure. -/
theorem isFibrant_original_of_bousfield (X : U A) (hX : modelIsFibrant loc.model X) :
    IsFibrant X := by
  rw [HomotopicalAlgebra.isFibrant_iff, fibration_iff, ← trivialCofibrations_rlp]
  intro P Q i hi
  have hiM : (modelCofibrations loc.model ⊓ modelWeakEquivalences loc.model) i :=
    ⟨loc.cofibrations_eq.symm ▸ hi.1, loc.weakEquivalences_le i hi.2⟩
  have hrlp : (modelCofibrations loc.model ⊓ modelWeakEquivalences loc.model).rlp
      (terminal.from X) := by
    let : ModelCategory (U A) := loc.model
    exact (trivialCofibrations_rlp (C := U A)).symm ▸ hX.mem
  exact hrlp i hiM

/-- In a left Bousfield localization, every bifibrant object of `WithModel A loc.model` is
bifibrant in the original model structure `A`. -/
theorem bifibrant_original_of_bousfield {x : A} (hx : Bifibrant (WithModel A loc.model) x) :
    Bifibrant A x := by
  refine ⟨?_, isFibrant_original_of_bousfield A loc (ForgetEnrichment.of V x) hx.2⟩
  have h1 : modelCofibrations loc.model (initial.to (ForgetEnrichment.of V x)) := hx.1.mem
  have h2 : cofibrations (U A) (initial.to (ForgetEnrichment.of V x)) := by
    change modelCofibrations original _
    rwa [← loc.cofibrations_eq]
  exact (HomotopicalAlgebra.isCofibrant_iff _).2 ((cofibration_iff _).2 h2)

/-- The enriched full-subcategory inclusion of the bifibrant objects of a left Bousfield
localization `loc` into the bifibrant objects of `A`. -/
@[expose] def bousfieldBifibrantInclusion :
    EnrichedFunctor V (BifibrantCategory (WithModel A loc.model)) (BifibrantCategory A) where
  obj x := ⟨x.val, bifibrant_original_of_bousfield A loc x.property⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := (EnrichedFunctor.id V A).map_comp x.val y.val z.val

/-- The induced simplicial nerve inclusion `N((WithModel A loc.model)°) ⟶ N(A°)`. -/
@[expose] def bousfieldNerveInclusion :
    nerve (BifibrantCategory (WithModel A loc.model)) ⟶ nerve (BifibrantCategory A) :=
  enrichedNerveMap (bousfieldBifibrantInclusion A loc)

/-- The object predicate on `h(N(A°))` selecting vertices whose underlying object is fibrant
in the localized model structure `loc.model`. -/
@[expose] def bousfieldFibrantVertexProperty :
    ObjectProperty (nerve (BifibrantCategory A)).HomotopyCategory :=
  fun x ↦ modelIsFibrant loc.model (nerveObject (SSet.HomotopyCategory.objEquiv x))

private theorem bousfieldNerveInclusion_range_le :
    Subcomplex.range (bousfieldNerveInclusion A loc) ≤
      fullSubcategory (nerve (BifibrantCategory A)) (bousfieldFibrantVertexProperty A loc) := by
  apply range_le_fullSubcategory_of_vertices (bousfieldFibrantVertexProperty A loc)
    (bousfieldNerveInclusion A loc)
  intro x
  change modelIsFibrant loc.model (nerveObject ((bousfieldNerveInclusion A loc).app (op ⦋0⦌) x))
  exact (simplicialNerveVertexEquiv (U (BifibrantCategory (WithModel A loc.model))) x).property.2

/-- The bifibrant nerve `N((WithModel A loc.model)°)` is strictly isomorphic over `N(A°)` to the
full subcomplex of `N(A°)` spanned by `loc.model`-fibrant objects. -/
def bousfieldBifibrantIsoFullSubcategory :
    nerve (BifibrantCategory (WithModel A loc.model)) ≅
      (fullSubcategory (nerve (BifibrantCategory A))
        (bousfieldFibrantVertexProperty A loc) : SSet.{max u v}) := by
  let ι := bousfieldNerveInclusion A loc
  let P := bousfieldFibrantVertexProperty A loc
  let fwd := Subcomplex.lift ι (bousfieldNerveInclusion_range_le A loc)
  have hVertex (d : SimplexCategoryᵒᵖ)
      (s : (fullSubcategory (nerve (BifibrantCategory A)) P : SSet.{max u v}).obj d)
      (k : SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) :
      Bifibrant (WithModel A loc.model) (s.val.obj k).val := by
    let v : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop k.as.down
    have hv : P (SSet.HomotopyCategory.mk ((nerve (BifibrantCategory A)).map v.op s.val)) :=
      s.property v
    have hcm : modelCofibrations loc.model (initial.to (ForgetEnrichment.of V (s.val.obj k).val)) :=
      loc.cofibrations_eq.symm ▸ (s.val.obj k).property.1.mem
    have hc : @IsCofibrant (U (WithModel A loc.model)) _ _ _
        (ForgetEnrichment.of V (s.val.obj k).val) :=
      @HomotopicalAlgebra.isCofibrant_iff (U (WithModel A loc.model)) _ _ _ _ |>.2
        ((@cofibration_iff (U (WithModel A loc.model)) _ _ _ _ _).2 hcm)
    exact ⟨hc, hv⟩
  let bwd : (fullSubcategory (nerve (BifibrantCategory A)) P : SSet.{max u v}) ⟶
      nerve (BifibrantCategory (WithModel A loc.model)) :=
    { app d := ↾fun s ↦
        { obj k := ⟨(s.val.obj k).val, hVertex d s k⟩
          map k₁ k₂ := s.val.map k₁ k₂
          map_id k := s.val.map_id k
          map_comp k₁ k₂ k₃ := s.val.map_comp k₁ k₂ k₃ }
      naturality d₁ d₂ f := by
        apply ConcreteCategory.hom_ext
        intro s
        exact EnrichedFunctor.ext V (fun _ ↦ rfl) (fun _ _ ↦ Category.comp_id _) }
  refine ⟨fwd, bwd, ?_, ?_⟩
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
    exact EnrichedFunctor.ext V (fun _ ↦ rfl) (fun _ _ ↦ by
      change (s.map _ _ ≫ 𝟙 _) ≫ eqToHom _ = s.map _ _
      simp)
  · apply (cancel_mono (fullSubcategory (nerve (BifibrantCategory A)) P).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
    exact EnrichedFunctor.ext V (fun _ ↦ rfl) (fun _ _ ↦ by
      change (s.val.map _ _ ≫ 𝟙 _) ≫ eqToHom _ = s.val.map _ _
      simp)

/-- The isomorphism `bousfieldBifibrantIsoFullSubcategory` commutes with the inclusions into
`N(A°)`. -/
@[reassoc (attr := simp)]
theorem bousfieldBifibrantIsoFullSubcategory_hom_ι :
    (bousfieldBifibrantIsoFullSubcategory A loc).hom ≫
      (fullSubcategory (nerve (BifibrantCategory A))
        (bousfieldFibrantVertexProperty A loc)).ι =
      bousfieldNerveInclusion A loc :=
  Subcomplex.lift_ι (bousfieldNerveInclusion A loc) (bousfieldNerveInclusion_range_le A loc)

/-- The nerve inclusion `N((WithModel A loc.model)°) ⟶ N(A°)` is fully faithful. -/
theorem isFullyFaithful_bousfieldNerveInclusion
    (hA : IsSimplicialModelCategory.{u} (U A)) :
    SimplicialMap.IsFullyFaithful (bousfieldNerveInclusion A loc) := by
  have : (nerve (BifibrantCategory A)).Quasicategory := bifibrantNerve_quasicategory A hA
  rw [← bousfieldBifibrantIsoFullSubcategory_hom_ι A loc]
  exact SimplicialMap.IsFullyFaithful.comp
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1
    (isFullyFaithful_fullSubcategory_ι _)

/-- The identity functor is a Quillen adjunction from `A` to any left Bousfield localization
`WithModel A loc.model`. -/
theorem bousfieldIdentityQuillen :
    IsQuillenAdjunction (ModelStructureChange.adjunction A loc.model) where
  map_cofibration _ _ i hi := by
    have h1 : (EnrichedFunctor.id V A).forget.map i = i := Category.comp_id (obj := V) _
    change modelCofibrations loc.model ((EnrichedFunctor.id V A).forget.map i)
    rw [h1, loc.cofibrations_eq]
    exact hi
  map_trivialCofibration _ _ i hi := by
    have h1 : (EnrichedFunctor.id V A).forget.map i = i := Category.comp_id (obj := V) _
    change (modelCofibrations loc.model ⊓ modelWeakEquivalences loc.model)
      ((EnrichedFunctor.id V A).forget.map i)
    rw [h1, loc.cofibrations_eq]
    exact ⟨hi.1, loc.weakEquivalences_le i hi.2⟩

/-- The collection of edges in `N(A°)` whose underlying morphism in `U A` is a weak equivalence
in the left Bousfield localization `loc.model`. -/
@[expose] def bousfieldWeakEquivalenceEdges :
    ∀ ⦃x y : (nerve (BifibrantCategory A)) _⦋0⦌⦄,
      (nerve (BifibrantCategory A)).Edge x y → Prop :=
  fun _ _ e ↦
    modelWeakEquivalences loc.model
      ((bifibrantInclusion A).forget.map (homOfNerveEdge (C := U (BifibrantCategory A)) e))

/-- The essential-image predicate of a left Bousfield localization `loc` on `h(N(A°))`:
an object of `N(A°)` lies in the localized essential image if and only if its image in `hA` is
isomorphic to a `loc.model`-fibrant object. -/
@[expose] def bousfieldDerivedEssImageProperty
    (hA : IsSimplicialModelCategory.{u} (U A)) :
    ObjectProperty (nerve (BifibrantCategory A)).HomotopyCategory :=
  fun x ↦ ∃ Z : U A, modelIsFibrant loc.model Z ∧
    Nonempty ((weakEquivalences (U A)).Q.obj Z ≅ (bifibrantNerveToLocalization hA).obj x)

private theorem toWithModel_forget_eq_id :
    (toWithModel A loc.model).forget = 𝟭 (U A) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ ?_)
  change (ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f ≫ 𝟙 _)) =
    eqToHom rfl ≫ f ≫ eqToHom rfl
  simp only [Category.comp_id, eqToHom_refl, Category.id_comp]
  rfl

private theorem fullyFaithful_of_comp_equivalence {C₁ C₂ C₃ : Type*}
    [Category* C₁] [Category* C₂] [Category* C₃] (F : C₁ ⥤ C₂) (E : C₂ ⥤ C₃)
    [E.IsEquivalence] [hFull : (F ⋙ E).Full] [hFaith : (F ⋙ E).Faithful] :
    Nonempty F.FullyFaithful := by
  have : F.Faithful := ⟨fun {X Y} f g h ↦
    hFaith.map_injective (by change E.map (F.map f) = E.map (F.map g); rw [h])⟩
  have : F.Full := ⟨fun {X Y} k ↦ by
    obtain ⟨f, hf⟩ := hFull.map_surjective (E.map k)
    exact ⟨f, E.map_injective hf⟩⟩
  exact ⟨Functor.FullyFaithful.ofFullyFaithful F⟩

/-- **Underlying ∞-category of a left Bousfield localization.**
Let `A` be a simplicial model category and `loc` a simplicial left Bousfield localization of `A`.
Then the derived identity Quillen adjunction induces an ∞-categorical adjunction
`L : N(A°) ⇄ N((WithModel A loc.model)°) : R` such that:
1. `R` is fully faithful (`SimplicialMap.IsFullyFaithful R`), so `L` is a localization functor
   (`IsLocalizationFunctor L`, HTT Definition 5.2.7.2).
2. `L` inverts an edge `e` of `N(A°)` if and only if its underlying morphism is a weak
   equivalence in `loc.model`, and `L` exhibits `N((WithModel A loc.model)°)` as the localization
   `IsLocalizationAt` of `N(A°)` at `bousfieldWeakEquivalenceEdges A loc`
   (HTT Proposition 5.2.7.12).
3. The essential image of `R` coincides with `bousfieldDerivedEssImageProperty A loc hA` and is a
   reflective full subcategory of `N(A°)` (`IsReflectiveSubcategory`, HTT Proposition 5.2.7.8),
   categorically equivalent to `N((WithModel A loc.model)°)` via `toEssentialImage R`. -/
theorem exists_bousfieldNerveLocalization
    (hA : IsSimplicialModelCategory.{u} (U A))
    (hM : IsSimplicialModelCategory.{u} (U (WithModel A loc.model))) :
    ∃ (L : nerve (BifibrantCategory A) ⟶ nerve (BifibrantCategory (WithModel A loc.model)))
      (R : nerve (BifibrantCategory (WithModel A loc.model)) ⟶ nerve (BifibrantCategory A)),
      IsQuasicategoryLeftAdjoint L R ∧
      SimplicialMap.IsFullyFaithful R ∧
      IsLocalizationFunctor L ∧
      (∀ ⦃x y : (nerve (BifibrantCategory A)) _⦋0⦌⦄
          (e : (nerve (BifibrantCategory A)).Edge x y),
        IsIso (SSet.HomotopyCategory.homMk (e.map L)) ↔
          bousfieldWeakEquivalenceEdges A loc e) ∧
      IsLocalizationAt (bousfieldWeakEquivalenceEdges A loc) L ∧
      essentialImageProperty R = bousfieldDerivedEssImageProperty A loc hA ∧
      IsReflectiveSubcategory (bousfieldDerivedEssImageProperty A loc hA) ∧
      SSet.categoricalEquivalences (toEssentialImage R) := by
  have : (nerve (BifibrantCategory A)).Quasicategory := bifibrantNerve_quasicategory A hA
  have : (nerve (BifibrantCategory (WithModel A loc.model))).Quasicategory :=
    bifibrantNerve_quasicategory (WithModel A loc.model) hM
  let q := bousfieldIdentityQuillen A loc
  let Aenr := ModelStructureChange.enrichedAdjunction A loc.model
  let H := originalAdjunctionOnNerves q Aenr hA hM
  obtain ⟨f₀, g₀, ⟨K₀, hK₀⟩, ⟨J₀, hJ₀⟩⟩ := exists_originalDerivedTransitions q Aenr hA hM
  let eA := simplifyNerveLift (nerve (BifibrantCategory A))
  let eM := simplifyNerveLift (nerve (BifibrantCategory (WithModel A loc.model)))
  let L : nerve (BifibrantCategory A) ⟶ nerve (BifibrantCategory (WithModel A loc.model)) :=
    eA.inv ≫ f₀ ≫ eM.hom
  let R : nerve (BifibrantCategory (WithModel A loc.model)) ⟶ nerve (BifibrantCategory A) :=
    eM.inv ≫ g₀ ≫ eA.hom
  let K : H.Cylinder H.sourceInclusion (L ≫ H.targetInclusion) :=
    { hom := (eA.inv ▷ (Δ[1] : SSet.{max u v})) ≫ K₀.hom
      over := by
        change ((eA.inv ▷ (Δ[1] : SSet.{max u v})) ≫ K₀.hom) ≫
          (correspondence (toWithModel A loc.model)).projection = _
        rw [Category.assoc, K₀.over]
        exact CartesianMonoidalCategory.whiskerRight_snd eA.inv _
      atSource := by
        have h0 : SSet.ι₀ ≫ (eA.inv ▷ (Δ[1] : SSet.{max u v})) = eA.inv ≫ SSet.ι₀ := rfl
        change SSet.ι₀ ≫ (eA.inv ▷ (Δ[1] : SSet.{max u v})) ≫ K₀.hom =
          (eA.inv ≫ (correspondence (toWithModel A loc.model)).source) ≫ pullback.fst _ _
        rw [← Category.assoc, h0, Category.assoc]
        exact (congrArg (eA.inv ≫ ·) K₀.atSource).trans
          (Category.assoc eA.inv (correspondence (toWithModel A loc.model)).source _).symm
      atTarget := by
        have h1 : SSet.ι₁ ≫ (eA.inv ▷ (Δ[1] : SSet.{max u v})) = eA.inv ≫ SSet.ι₁ := rfl
        change SSet.ι₁ ≫ (eA.inv ▷ (Δ[1] : SSet.{max u v})) ≫ K₀.hom =
          (eA.inv ≫ f₀ ≫ eM.hom) ≫ (eM.inv ≫ (correspondence (toWithModel A loc.model)).target) ≫
            pullback.fst _ _
        rw [← Category.assoc, h1, Category.assoc]
        refine (congrArg (eA.inv ≫ ·) K₀.atTarget).trans ?_
        simp only [Category.assoc, Iso.hom_inv_id_assoc] }
  have hK : ∀ x, IsCocartesianEdge H.projection (IntervalCorrespondence.intervalEdge x ≫ K.hom) := by
    intro x
    have hEdge : IntervalCorrespondence.intervalEdge x ≫ (eA.inv ▷ (Δ[1] : SSet.{max u v})) =
        IntervalCorrespondence.intervalEdge (eA.inv.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    change IsCocartesianEdge _ (IntervalCorrespondence.intervalEdge x ≫
      (eA.inv ▷ (Δ[1] : SSet.{max u v})) ≫ K₀.hom)
    rw [← Category.assoc, hEdge]
    exact hK₀ (eA.inv.app (op ⦋0⦌) x)
  let J : H.Cylinder (R ≫ H.sourceInclusion) H.targetInclusion :=
    { hom := (eM.inv ▷ (Δ[1] : SSet.{max u v})) ≫ J₀.hom
      over := by
        change ((eM.inv ▷ (Δ[1] : SSet.{max u v})) ≫ J₀.hom) ≫
          (correspondence (toWithModel A loc.model)).projection = _
        rw [Category.assoc, J₀.over]
        exact CartesianMonoidalCategory.whiskerRight_snd eM.inv _
      atSource := by
        have h0 : SSet.ι₀ ≫ (eM.inv ▷ (Δ[1] : SSet.{max u v})) = eM.inv ≫ SSet.ι₀ := rfl
        change SSet.ι₀ ≫ (eM.inv ▷ (Δ[1] : SSet.{max u v})) ≫ J₀.hom =
          (eM.inv ≫ g₀ ≫ eA.hom) ≫ (eA.inv ≫ (correspondence (toWithModel A loc.model)).source) ≫
            pullback.fst _ _
        rw [← Category.assoc, h0, Category.assoc]
        refine (congrArg (eM.inv ≫ ·) J₀.atSource).trans ?_
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
      atTarget := by
        have h1 : SSet.ι₁ ≫ (eM.inv ▷ (Δ[1] : SSet.{max u v})) = eM.inv ≫ SSet.ι₁ := rfl
        change SSet.ι₁ ≫ (eM.inv ▷ (Δ[1] : SSet.{max u v})) ≫ J₀.hom =
          (eM.inv ≫ (correspondence (toWithModel A loc.model)).target) ≫ pullback.fst _ _
        rw [← Category.assoc, h1, Category.assoc]
        exact (congrArg (eM.inv ≫ ·) J₀.atTarget).trans
          (Category.assoc eM.inv (correspondence (toWithModel A loc.model)).target _).symm }
  have hJ : ∀ y, IsCartesianEdge H.projection (IntervalCorrespondence.intervalEdge y ≫ J.hom) := by
    intro y
    have hEdge : IntervalCorrespondence.intervalEdge y ≫ (eM.inv ▷ (Δ[1] : SSet.{max u v})) =
        IntervalCorrespondence.intervalEdge (eM.inv.app (op ⦋0⦌) y) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    change IsCartesianEdge _ (IntervalCorrespondence.intervalEdge y ≫
      (eM.inv ▷ (Δ[1] : SSet.{max u v})) ≫ J₀.hom)
    rw [← Category.assoc, hEdge]
    exact hJ₀ (eM.inv.app (op ⦋0⦌) y)
  have hAdj : IsQuasicategoryLeftAdjoint L R := ⟨H, ⟨K, hK⟩, ⟨J, hJ⟩⟩
  obtain ⟨α, β, -, -, -⟩ := exists_derivedFunctor_comparison_onNerves q Aenr hA hM K hK J hJ
  -- `q.leftDerived` is a localization functor at `(weakEquivalences (U (WithModel A loc.model))).map Q`.
  let WM := weakEquivalences (U (WithModel A loc.model))
  have hLeftIso : (weakEquivalences (U A)).Q ⋙ q.leftDerived ≅ WM.Q := by
    have hinverts : (weakEquivalences (U A)).IsInvertedBy ((toWithModel A loc.model).forget ⋙ WM.Q) := by
      intro X Y g hg
      have hEq : (toWithModel A loc.model).forget.map g = g := Category.comp_id (obj := V) _
      change IsIso (WM.Q.map ((toWithModel A loc.model).forget.map g))
      rw [hEq]
      exact Localization.inverts WM.Q WM g (loc.weakEquivalences_le g hg)
    have := q.isLeftDerivedFunctor
    have : IsIso q.leftComparison := Functor.isIso_of_isLeftDerivedFunctor_of_inverts _ _ hinverts
    exact asIso q.leftComparison ≪≫
      Functor.isoWhiskerRight (eqToIso (toWithModel_forget_eq_id A loc)) WM.Q ≪≫
      Functor.leftUnitor _
  have : ((weakEquivalences (U A)).Q ⋙ q.leftDerived).IsLocalization WM :=
    Functor.IsLocalization.of_iso WM hLeftIso.symm
  have : q.leftDerived.IsLocalization (WM.map (weakEquivalences (U A)).Q) :=
    Functor.IsLocalization.of_comp (weakEquivalences (U A)).Q q.leftDerived
      (weakEquivalences (U A)) _ WM loc.weakEquivalences_le rfl
  have : IsIso q.derivedAdjunction.counit :=
    isIso_counit_of_isLocalization q.derivedAdjunction (WM.map (weakEquivalences (U A)).Q)
  let ffRDer : q.rightDerived.FullyFaithful := q.derivedAdjunction.fullyFaithfulROfIsIsoCounit
  -- Transfer full faithfulness of `q.rightDerived` to `mapHomotopyCategory R` via `β`.
  have hRHoFF : Nonempty (mapHomotopyCategory R).FullyFaithful := by
    have : (bifibrantNerveToLocalization hM ⋙ q.rightDerived).Full := by
      have := ffRDer.full; infer_instance
    have : (bifibrantNerveToLocalization hM ⋙ q.rightDerived).Faithful := by
      have := ffRDer.faithful; infer_instance
    have : (mapHomotopyCategory R ⋙ bifibrantNerveToLocalization hA).Full :=
      Functor.Full.of_iso β.symm
    have : (mapHomotopyCategory R ⋙ bifibrantNerveToLocalization hA).Faithful :=
      Functor.Faithful.of_iso β.symm
    exact fullyFaithful_of_comp_equivalence (mapHomotopyCategory R) (bifibrantNerveToLocalization hA)
  have hRFF : SimplicialMap.IsFullyFaithful R :=
    (isFullyFaithful_right_iff_nonempty_fullyFaithful hAdj).2 hRHoFF
  have hLocL : IsLocalizationFunctor L := ⟨R, hAdj, hRFF⟩
  -- Characterize edges inverted by `L`.
  have hInvEdge : ∀ ⦃x y : (nerve (BifibrantCategory A)) _⦋0⦌⦄
      (e : (nerve (BifibrantCategory A)).Edge x y),
      IsIso (SSet.HomotopyCategory.homMk (e.map L)) ↔ bousfieldWeakEquivalenceEdges A loc e := by
    intro x y e
    let f := (bifibrantInclusion A).forget.map (homOfNerveEdge (C := U (BifibrantCategory A)) e)
    have h1 : IsIso (SSet.HomotopyCategory.homMk (e.map L)) ↔
        IsIso ((mapHomotopyCategory L ⋙ bifibrantNerveToLocalization hM).map
          (SSet.HomotopyCategory.homMk e)) := by
      change IsIso ((mapHomotopyCategory L).map (SSet.HomotopyCategory.homMk e)) ↔
        IsIso ((bifibrantNerveToLocalization hM).map
          ((mapHomotopyCategory L).map (SSet.HomotopyCategory.homMk e)))
      exact ⟨fun _ ↦ inferInstance, fun _ ↦
        isIso_of_reflects_iso _ (bifibrantNerveToLocalization hM)⟩
    have h2 : IsIso ((mapHomotopyCategory L ⋙ bifibrantNerveToLocalization hM).map
          (SSet.HomotopyCategory.homMk e)) ↔
        IsIso ((bifibrantNerveToLocalization hA ⋙ q.leftDerived).map
          (SSet.HomotopyCategory.homMk e)) := by
      rw [← isIso_comp_left_iff (α.hom.app (SSet.HomotopyCategory.mk x)),
        ← α.hom.naturality (SSet.HomotopyCategory.homMk e), isIso_comp_right_iff]
    have h3 : IsIso ((bifibrantNerveToLocalization hA ⋙ q.leftDerived).map
          (SSet.HomotopyCategory.homMk e)) ↔
        IsIso (q.leftDerived.map ((weakEquivalences (U A)).Q.map f)) := by
      have hm : (bifibrantNerveToLocalization hA).map (SSet.HomotopyCategory.homMk e) =
          (weakEquivalences (U A)).Q.map f :=
        nerveToLocalization_map_homMk (bifibrantInclusion A) hA _ e
      change IsIso (q.leftDerived.map ((bifibrantNerveToLocalization hA).map
        (SSet.HomotopyCategory.homMk e))) ↔ _
      rw [hm]
      rfl
    have h4 : IsIso (q.leftDerived.map ((weakEquivalences (U A)).Q.map f)) ↔
        IsIso (WM.Q.map f) := by
      let fx := (bifibrantInclusion A).forget.obj
        (simplicialNerveVertexEquiv (U (BifibrantCategory A)) x)
      let fy := (bifibrantInclusion A).forget.obj
        (simplicialNerveVertexEquiv (U (BifibrantCategory A)) y)
      have : IsIso (hLeftIso.hom.app fx) := inferInstanceAs (IsIso (hLeftIso.app fx).hom)
      have : IsIso (hLeftIso.hom.app fy) := inferInstanceAs (IsIso (hLeftIso.app fy).hom)
      change IsIso (((weakEquivalences (U A)).Q ⋙ q.leftDerived).map (f : fx ⟶ fy)) ↔ _
      rw [← isIso_comp_right_iff _ (hLeftIso.hom.app fy), hLeftIso.hom.naturality f,
        isIso_comp_left_iff]
    rw [h1, h2, h3, h4]
    exact (@weakEquivalence_iff_localization_isIso (U (WithModel A loc.model)) _
        loc.model _ _ f).symm.trans
      (@weakEquivalence_iff (U (WithModel A loc.model)) _ _ _ f
        loc.model.categoryWithWeakEquivalences)
  have hLocAt : IsLocalizationAt (bousfieldWeakEquivalenceEdges A loc) L := by
    have hBase := hLocL.isLocalizationAt
    have hEqPred : (fun ⦃x y : (nerve (BifibrantCategory A)) _⦋0⦌⦄
        (e : (nerve (BifibrantCategory A)).Edge x y) ↦
          IsIso (SSet.HomotopyCategory.homMk (e.map L))) =
        bousfieldWeakEquivalenceEdges A loc := by
      funext x y e
      exact propext (hInvEdge e)
    exact hEqPred ▸ hBase
  -- Identify `essentialImageProperty R` with `bousfieldDerivedEssImageProperty A loc hA`.
  have hRightIsoObj (Z : U (WithModel A loc.model)) (hZ : modelIsFibrant loc.model Z) :
      (weakEquivalences (U A)).Q.obj Z ≅ q.rightDerived.obj (WM.Q.obj Z) :=
    @asIso _ _ _ _ (q.rightComparison.app Z)
      (@IsQuillenAdjunction.isIso_rightComparison (U A) (U (WithModel A loc.model))
        _ _ original loc.model _ _ _ q Z hZ)
  have hEssEq : essentialImageProperty R = bousfieldDerivedEssImageProperty A loc hA := by
    ext x
    constructor
    · rintro ⟨y, ⟨ey⟩⟩
      let B := (bifibrantNerveToLocalization hM).obj y
      obtain ⟨Z, hZ, ⟨i⟩⟩ := @exists_fibrant_iso (U (WithModel A loc.model)) _ _ B
      refine ⟨Z, hZ, ⟨?_⟩⟩
      exact hRightIsoObj Z hZ ≪≫ q.rightDerived.mapIso i ≪≫
        (β.app y).symm ≪≫ (bifibrantNerveToLocalization hA).mapIso ey
    · rintro ⟨Z, hZ, ⟨eZ⟩⟩
      let B := WM.Q.obj Z
      let y := (bifibrantNerveToLocalization hM).objPreimage B
      let iB : (bifibrantNerveToLocalization hM).obj y ≅ B :=
        (bifibrantNerveToLocalization hM).objObjPreimageIso B
      have hImg : (bifibrantNerveToLocalization hA).obj ((mapHomotopyCategory R).obj y) ≅
          (bifibrantNerveToLocalization hA).obj x :=
        β.app y ≪≫ q.rightDerived.mapIso iB ≪≫ (hRightIsoObj Z hZ).symm ≪≫ eZ
      exact ⟨y, ⟨(bifibrantNerveToLocalization hA).preimageIso hImg⟩⟩
  have hRefl : IsReflectiveSubcategory (bousfieldDerivedEssImageProperty A loc hA) :=
    hEssEq ▸ isReflectiveSubcategory_essentialImage hAdj hRFF
  exact ⟨L, R, hAdj, hRFF, hLocL, hInvEdge, hLocAt, hEssEq, hRefl,
    categoricalEquivalences_toEssentialImage hRFF⟩

/-- **Colimit inheritance for left Bousfield localizations (HTT Remark 5.2.7.5).**
If the underlying ∞-category `N(A°)` admits all `w`-small colimits, then so does
`N((WithModel A loc.model)°)` for every simplicial left Bousfield localization `loc` of `A`. -/
theorem admitsSmallColimits_bousfieldNerve
    (hA : IsSimplicialModelCategory.{u} (U A))
    (hM : IsSimplicialModelCategory.{u} (U (WithModel A loc.model)))
    (hCol : PresheafAmbient.AdmitsSmallColimits.{w, max u v} (nerve (BifibrantCategory A))) :
    PresheafAmbient.AdmitsSmallColimits.{w, max u v}
      (nerve (BifibrantCategory (WithModel A loc.model))) := by
  obtain ⟨L, -, -, -, hLocL, -, -, -, -, -⟩ :=
    exists_bousfieldNerveLocalization A loc hA hM
  intro K _ q
  exact hLocL.hasColimitsOfShape (fun p ↦ hCol p) q

end BousfieldNerve

/-! ### Section 4: Small left Bousfield localizations and `(1) ⇒ (2)` realization -/

section SmallBousfieldRealization

variable {A : Type v} [EnrichedCategory V A] [original : ModelCategory (U A)]

/-- The `S`-local object predicate on `h(N(A°))` induced by `bousfieldLocalObjects` in `hA`. -/
@[expose] def bousfieldLocalObjectProperty (T : SimplicialTensorCotensor (C := U A))
    (hT : T.IsModelCompatible) (S : MorphismProperty (U A)) :
    ObjectProperty (nerve (BifibrantCategory A)).HomotopyCategory :=
  fun x ↦ bousfieldLocalObjects T hT S ((bifibrantNerveToLocalization ⟨T, hT⟩).obj x)

/-- At a vertex `z` of `N(A°)`, `bousfieldLocalObjectProperty` agrees with derived mapping
locality of its underlying bifibrant object `nerveObject z`. -/
theorem bousfieldLocalObjectProperty_iff_isFibrantMappingLocal
    (T : SimplicialTensorCotensor (C := U A)) (hT : T.IsModelCompatible)
    (S : MorphismProperty (U A)) (z : (nerve (BifibrantCategory A)) _⦋0⦌) :
    bousfieldLocalObjectProperty T hT S (SSet.HomotopyCategory.mk z) ↔
      let : IsFibrant (nerveObject z) :=
        (simplicialNerveVertexEquiv (U (BifibrantCategory A)) z).property.2
      IsFibrantMappingLocal T hT (bousfieldGenerators S) (nerveObject z) := by
  let : IsFibrant (nerveObject z) :=
    (simplicialNerveVertexEquiv (U (BifibrantCategory A)) z).property.2
  exact bousfieldLocalObjects_obj_iff T hT S (nerveObject z)

/-- When `S` consists of morphisms between cofibrant objects of `U A`, a vertex `z` of `N(A°)`
lies in `bousfieldLocalObjectProperty` if and only if precomposition with every `f ∈ S` induces a
geometric weak equivalence on enriched mapping spaces into `nerveObject z`. -/
theorem bousfieldLocalObjectProperty_iff_mapping_weakEquivalence
    (T : SimplicialTensorCotensor (C := U A)) (hT : T.IsModelCompatible)
    (S : MorphismProperty (U A))
    (hCof : ∀ ⦃X Y : U A⦄ (f : X ⟶ Y), S f → IsCofibrant X ∧ IsCofibrant Y)
    (z : (nerve (BifibrantCategory A)) _⦋0⦌) :
    bousfieldLocalObjectProperty T hT S (SSet.HomotopyCategory.mk z) ↔
      ∀ ⦃X Y : U A⦄ (f : X ⟶ Y), S f →
        simplicialGeometricWeakEquivalences (eHomWhiskerRight V f (nerveObject z)) := by
  have : IsFibrant (nerveObject z) :=
    (simplicialNerveVertexEquiv (U (BifibrantCategory A)) z).property.2
  refine (bousfieldLocalObjectProperty_iff_isFibrantMappingLocal T hT S z).trans
    ((isFibrantMappingLocal_bousfieldGenerators_iff T hT S (nerveObject z)).trans ?_)
  constructor
  · intro h X Y f hf
    obtain ⟨_, _⟩ := hCof f hf
    exact (isIso_derivedMappingInto_map_iff T hT (nerveObject z) f).1 (h f hf)
  · intro h X Y f hf
    obtain ⟨_, _⟩ := hCof f hf
    exact (isIso_derivedMappingInto_map_iff T hT (nerveObject z) f).2 (h f hf)

/-- **Small left Bousfield localization on bifibrant nerves (HTT A.3.7.3 → A.3.7.6).**
Let `A` be a left proper combinatorial simplicial model category and `S` a `w`-small class of
morphisms in `U A`. Then there exists a left proper combinatorial simplicial left Bousfield
localization `loc` of `U A` such that:
1. `N((WithModel A loc.model)°)` is strictly isomorphic over `N(A°)` to the full subcategory
   `fullSubcategory (N(A°)) (bousfieldLocalObjectProperty T hT S)` of `S`-local objects.
2. That full subcategory is a reflective localization of `N(A°)` (`IsReflectiveSubcategory`),
   with a localization functor `L : N(A°) ⟶ N((WithModel A loc.model)°)` inverting precisely the
   `S`-equivalences (`bousfieldWeakEquivalences T hT S`). -/
theorem exists_smallBousfieldModelLocalization
    (T : SimplicialTensorCotensor (C := U A)) (hT : T.IsModelCompatible)
    (hComb : IsCombinatorialModelCategory.{w} (U A)) (hL : IsLeftProper (U A))
    (S : MorphismProperty (U A)) [IsSmall.{w} S] :
    ∃ loc : LeftBousfieldLocalization (U A),
      IsCombinatorialModelCategory.{w} (U (WithModel A loc.model)) ∧
      IsSimplicialModelCategory.{u} (U (WithModel A loc.model)) ∧
      IsLeftProper (U (WithModel A loc.model)) ∧
      modelWeakEquivalences loc.model = bousfieldWeakEquivalences (A := original) T hT S ∧
      Nonempty (nerve (BifibrantCategory (WithModel A loc.model)) ≅
        (fullSubcategory (nerve (BifibrantCategory A))
          (bousfieldLocalObjectProperty T hT S) : SSet.{max u v})) ∧
      IsReflectiveSubcategory (bousfieldLocalObjectProperty T hT S) ∧
      ∃ (L : nerve (BifibrantCategory A) ⟶ nerve (BifibrantCategory (WithModel A loc.model)))
        (R : nerve (BifibrantCategory (WithModel A loc.model)) ⟶ nerve (BifibrantCategory A)),
        IsQuasicategoryLeftAdjoint L R ∧
        SimplicialMap.IsFullyFaithful R ∧
        IsLocalizationFunctor L ∧
        IsLocalizationAt (bousfieldWeakEquivalenceEdges A loc) L := by
  have hLP_A : IsLocallyPresentable.{w} (U A) := hComb.isLocallyPresentable
  let : IsLocallyPresentable.{w} (U A) := hLP_A
  obtain ⟨I, J, _, _, hI, hJ, -, -⟩ := hComb.exists_generators
  have hWle0 := @weakEquivalences_le_bousfieldWeakEquivalences (U A) _ _ original T hT S
  obtain ⟨loc, hCombM, hSimpM, hLM, hW, hFib⟩ :
      ∃ loc : LeftBousfieldLocalization (U A),
        IsCombinatorialModelCategory.{w} (U (WithModel A loc.model)) ∧
        IsSimplicialModelCategory.{u} (U (WithModel A loc.model)) ∧
        IsLeftProper (U (WithModel A loc.model)) ∧
        modelWeakEquivalences loc.model = bousfieldWeakEquivalences (A := original) T hT S ∧
        ∀ X : U A, modelIsFibrant loc.model X ↔
          modelIsFibrant original X ∧
            bousfieldLocalObjects (A := original) T hT S ((modelWeakEquivalences original).Q.obj X) := by
    obtain ⟨M, hcof, hW, ⟨I', hI's, hI'⟩, ⟨J', hJ's, hJ'⟩, hTM, hLM, hFib⟩ :=
      exists_bousfieldLocalization.{w} T hT hL I J hI hJ S
    refine ⟨@LeftBousfieldLocalization.mk (U A) _ original M hcof (hW.symm ▸ hWle0), ?_, ?_, ?_, hW, hFib⟩
    · exact @IsCombinatorialModelCategory.mk (U (WithModel A M)) _ M
        hLP_A ⟨I', hI's, hI'⟩ ⟨J', hJ's, hJ'⟩
    · exact ⟨T, hTM⟩
    · exact hLM
  have hPropEq : bousfieldFibrantVertexProperty A loc = bousfieldLocalObjectProperty T hT S := by
    ext x
    induction x using SSet.HomotopyCategory.rec with | mk z =>
    change modelIsFibrant loc.model (nerveObject z) ↔
      bousfieldLocalObjects (A := original) T hT S
        ((modelWeakEquivalences original).Q.obj (nerveObject z))
    rw [hFib (nerveObject z)]
    have hz : modelIsFibrant original (nerveObject z) :=
      (simplicialNerveVertexEquiv (U (BifibrantCategory A)) z).property.2
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hz, h⟩⟩
  have hEssEq : bousfieldDerivedEssImageProperty A loc ⟨T, hT⟩ =
      bousfieldLocalObjectProperty T hT S := by
    ext x
    induction x using SSet.HomotopyCategory.rec with | mk z =>
    constructor
    · rintro ⟨Z, hZ, ⟨e⟩⟩
      obtain ⟨hZfib, hZloc⟩ := (hFib Z).1 hZ
      have : IsFibrant Z := hZfib
      have : IsFibrant (nerveObject z) :=
        (simplicialNerveVertexEquiv (U (BifibrantCategory A)) z).property.2
      have hlocalZ : IsFibrantMappingLocal T hT (bousfieldGenerators S) Z :=
        (bousfieldLocalObjects_obj_iff T hT S Z).1 hZloc
      let Z' := CofibrantObject.HoCat.resolutionObj Z
      let p := CofibrantObject.HoCat.pResolutionObj Z
      have : IsFibrant Z' := isFibrant_of_fibration p
      have : IsIso ((weakEquivalences (U A)).Q.map p) :=
        Localization.inverts _ _ p (mem_weakEquivalences p)
      let g := (weakEquivalences (U A)).Q.map p ≫ e.hom
      have : IsIso g := by dsimp [g]; infer_instance
      obtain ⟨f, hf⟩ := map_surjective_of_isLocalization (weakEquivalences (U A)).Q Z' (nerveObject z) g
      have : WeakEquivalence f :=
        (weakEquivalence_iff_localization_isIso f).2 (hf.symm ▸ inferInstanceAs (IsIso g))
      exact (bousfieldLocalObjects_obj_iff T hT S (nerveObject z)).2
        ((isFibrantMappingLocal_iff_of_weakEquivalence T hT _ f).1
          ((isFibrantMappingLocal_iff_of_weakEquivalence T hT _ p).2 hlocalZ))
    · intro hx
      have hloc : bousfieldLocalObjects (A := original) T hT S
          ((modelWeakEquivalences original).Q.obj (nerveObject z)) := hx
      have hZ : modelIsFibrant loc.model (nerveObject z) :=
        (hFib (nerveObject z)).2
          ⟨(simplicialNerveVertexEquiv (U (BifibrantCategory A)) z).property.2, hloc⟩
      exact ⟨nerveObject z, hZ, ⟨Iso.refl _⟩⟩
  let isoSub : nerve (BifibrantCategory (WithModel A loc.model)) ≅
      (fullSubcategory (nerve (BifibrantCategory A))
        (bousfieldLocalObjectProperty T hT S) : SSet.{max u v}) :=
    bousfieldBifibrantIsoFullSubcategory A loc ≪≫
      eqToIso (congrArg (fun P ↦ (fullSubcategory (nerve (BifibrantCategory A)) P : SSet.{max u v}))
        hPropEq)
  obtain ⟨L, R, hAdj, hRFF, hLocL, -, hLocAt, -, hRefl, -⟩ :=
    exists_bousfieldNerveLocalization A loc ⟨T, hT⟩ hSimpM
  exact ⟨loc, hCombM, hSimpM, hLM, hW, ⟨isoSub⟩, hEssEq ▸ hRefl,
    L, R, hAdj, hRFF, hLocL, hLocAt⟩

/-- The `SSet.Edge` determined by a 1-simplex `e : Δ[1] ⟶ X`. -/
@[expose] def edgeOfSimplicialMap {X : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ X) :
    X.Edge (e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))
      (e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) :=
  SSet.Edge.mk (SSet.yonedaEquiv e)
    (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
        SSet.const_comp, SSet.yonedaEquiv_const])
    (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
        SSet.const_comp, SSet.yonedaEquiv_const])

/-- The underlying morphism in `U A` represented by a 1-simplex `e : Δ[1] ⟶ N(A°)`. -/
@[expose] def edgeUnderlyingHom (e : (Δ[1] : SSet.{max u v}) ⟶ nerve (BifibrantCategory A)) :
    nerveObject (e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) ⟶
      nerveObject (e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) :=
  (bifibrantInclusion A).forget.map
    (homOfNerveEdge (C := U (BifibrantCategory A)) (edgeOfSimplicialMap e))

/-- The class of underlying morphisms in `U A` represented by a set `E` of edges in `N(A°)`. -/
@[expose] def edgeMorphismProperty
    (E : Set ((Δ[1] : SSet.{max u v}) ⟶ nerve (BifibrantCategory A))) :
    MorphismProperty (U A) :=
  MorphismProperty.ofHoms (fun e : E ↦ edgeUnderlyingHom (A := A) e.val)

/-- A `w`-small set of edges in `N(A°)` yields a `w`-small `MorphismProperty (U A)`. -/
theorem isSmall_edgeMorphismProperty
    (E : Set ((Δ[1] : SSet.{max u v}) ⟶ nerve (BifibrantCategory A))) [Small.{w} E] :
    IsSmall.{w} (edgeMorphismProperty (A := A) E) :=
  isSmall_ofHoms (fun e : E ↦ edgeUnderlyingHom (A := A) e.val)

/-- The enriched mapping-space locality predicate on `h(N(A°))` for a set `E` of edges in
`N(A°)`: a vertex `z` is `E`-local if precomposition with every `e ∈ E` induces a weak homotopy
equivalence on simplicial mapping spaces into `z`. -/
@[expose] def edgeLocalObjectProperty
    (E : Set ((Δ[1] : SSet.{max u v}) ⟶ nerve (BifibrantCategory A))) :
    ObjectProperty (nerve (BifibrantCategory A)).HomotopyCategory :=
  fun x ↦ ∀ e ∈ E, simplicialGeometricWeakEquivalences
    (eHomWhiskerRight V (edgeUnderlyingHom (A := A) e)
      (nerveObject (SSet.HomotopyCategory.objEquiv x)))

/-- For any set `E` of edges in `N(A°)`, `bousfieldLocalObjectProperty` for
`edgeMorphismProperty E` coincides with `edgeLocalObjectProperty E`. -/
theorem bousfieldLocalObjectProperty_edgeMorphismProperty
    (T : SimplicialTensorCotensor (C := U A)) (hT : T.IsModelCompatible)
    (E : Set ((Δ[1] : SSet.{max u v}) ⟶ nerve (BifibrantCategory A))) :
    bousfieldLocalObjectProperty T hT (edgeMorphismProperty (A := A) E) =
      edgeLocalObjectProperty (A := A) E := by
  ext x
  induction x using SSet.HomotopyCategory.rec with | mk z =>
  have hCof : ∀ ⦃X Y : U A⦄ (f : X ⟶ Y),
      edgeMorphismProperty (A := A) E f → IsCofibrant X ∧ IsCofibrant Y := by
    rintro _ _ _ ⟨⟨e, _⟩⟩
    let v₀ := e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
    let v₁ := e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)
    exact ⟨(simplicialNerveVertexEquiv (U (BifibrantCategory A)) v₀).property.1,
      (simplicialNerveVertexEquiv (U (BifibrantCategory A)) v₁).property.1⟩
  rw [bousfieldLocalObjectProperty_iff_mapping_weakEquivalence T hT _ hCof z]
  constructor
  · intro h e he
    have hmem : edgeMorphismProperty (A := A) E (edgeUnderlyingHom (A := A) e) :=
      MorphismProperty.ofHoms.mk (f := fun a : E ↦ edgeUnderlyingHom (A := A) a.val) ⟨e, he⟩
    exact h _ hmem
  · rintro h _ _ _ ⟨⟨e, he⟩⟩
    exact h e he

/-- **Small edge-set localization realization (core `(1) ⇒ (2)` engine of HTT A.3.7.6).**
Given any left proper combinatorial simplicial model category `A` and any `w`-small set `E` of
edges in `N(A°)`, there exists a left proper combinatorial simplicial left Bousfield localization
`loc` of `A` such that `N((WithModel A loc.model)°)` is strictly isomorphic to the reflective full
subcategory `E⁻¹ N(A°) = fullSubcategory (N(A°)) (edgeLocalObjectProperty E)` of `E`-local
objects. -/
theorem exists_combinatorialSimplicialModel_of_smallEdgeSet
    (T : SimplicialTensorCotensor (C := U A)) (hT : T.IsModelCompatible)
    (hComb : IsCombinatorialModelCategory.{w} (U A)) (hL : IsLeftProper (U A))
    (E : Set ((Δ[1] : SSet.{max u v}) ⟶ nerve (BifibrantCategory A))) [Small.{w} E] :
    ∃ loc : LeftBousfieldLocalization (U A),
      IsCombinatorialModelCategory.{w} (U (WithModel A loc.model)) ∧
      IsSimplicialModelCategory.{u} (U (WithModel A loc.model)) ∧
      IsLeftProper (U (WithModel A loc.model)) ∧
      Nonempty (nerve (BifibrantCategory (WithModel A loc.model)) ≅
        (fullSubcategory (nerve (BifibrantCategory A))
          (edgeLocalObjectProperty (A := A) E) : SSet.{max u v})) ∧
      IsReflectiveSubcategory (edgeLocalObjectProperty (A := A) E) := by
  let : IsSmall.{w} (edgeMorphismProperty (A := A) E) := isSmall_edgeMorphismProperty E
  obtain ⟨loc, hCombM, hSimpM, hLM, -, hIso, hRefl, -⟩ :=
    exists_smallBousfieldModelLocalization T hT hComb hL (edgeMorphismProperty (A := A) E)
  rw [bousfieldLocalObjectProperty_edgeMorphismProperty T hT E] at hIso hRefl
  exact ⟨loc, hCombM, hSimpM, hLM, hIso, hRefl⟩

/-- **Equivalence-invariant realization of small localizations**: if `𝒞` is categorically
equivalent to `E⁻¹ N(A°)` for a left proper combinatorial simplicial model category `A` and a
`w`-small set `E` of edges in `N(A°)`, then `𝒞` is categorically equivalent to
`N((WithModel A loc.model)°)` for a left proper combinatorial simplicial localization `loc`. -/
theorem exists_combinatorialSimplicialModel_of_smallLocalization_equiv
    (T : SimplicialTensorCotensor (C := U A)) (hT : T.IsModelCompatible)
    (hComb : IsCombinatorialModelCategory.{w} (U A)) (hL : IsLeftProper (U A))
    (E : Set ((Δ[1] : SSet.{max u v}) ⟶ nerve (BifibrantCategory A))) [Small.{w} E]
    {𝒞 : SSet.{max u v}}
    {e : 𝒞 ⟶ (fullSubcategory (nerve (BifibrantCategory A))
      (edgeLocalObjectProperty (A := A) E) : SSet.{max u v})}
    (he : SSet.categoricalEquivalences e) :
    ∃ loc : LeftBousfieldLocalization (U A),
      IsCombinatorialModelCategory.{w} (U (WithModel A loc.model)) ∧
      IsSimplicialModelCategory.{u} (U (WithModel A loc.model)) ∧
      IsLeftProper (U (WithModel A loc.model)) ∧
      ∃ f : 𝒞 ⟶ nerve (BifibrantCategory (WithModel A loc.model)),
        SSet.categoricalEquivalences f := by
  obtain ⟨loc, hCombM, hSimpM, hLM, ⟨isoSub⟩, -⟩ :=
    exists_combinatorialSimplicialModel_of_smallEdgeSet T hT hComb hL E
  exact ⟨loc, hCombM, hSimpM, hLM, e ≫ isoSub.inv,
    SSet.categoricalEquivalences.comp_mem _ _ he (SSet.categoricalEquivalences.of_isIso _)⟩

end SmallBousfieldRealization

/-! ### Section 4b: Concrete realizations on `spaces.{u}` and simplicial presheaf models -/

section ConcreteModels

namespace ForgetEnrichmentModelTransport

universe a

/-- Canonical equivalence `ForgetEnrichment V C ≌ C` for any `V`-enriched ordinary category `C`. -/
@[expose] def forgetEnrichmentEquiv (C : Type v) [Category.{a} C] [EnrichedOrdinaryCategory V C] :
    U C ≌ C where
  functor :=
    { obj := ForgetEnrichment.to V
      map f := (eHomEquiv V).symm (ForgetEnrichment.homTo V f)
      map_id X := by
        change (eHomEquiv V).symm (eId V (ForgetEnrichment.to V X)) = 𝟙 _
        exact (eHomEquiv V).symm_apply_eq.2 (eHomEquiv_id V _).symm
      map_comp f g := by
        apply (eHomEquiv V).injective
        rw [Equiv.apply_symm_apply, eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rfl }
  inverse :=
    { obj := ForgetEnrichment.of V
      map f := ForgetEnrichment.homOf V (eHomEquiv V f)
      map_id X := by
        change ForgetEnrichment.homOf V (eHomEquiv V (𝟙 X)) = eId V X
        rw [eHomEquiv_id]
        rfl
      map_comp f g := by
        rw [eHomEquiv_comp]
        rfl }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, Category.comp_id, Category.id_comp,
      Functor.id_map, Functor.comp_map]
    exact (Equiv.apply_symm_apply (eHomEquiv V) (ForgetEnrichment.homTo V f)).symm)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    simp only [Functor.comp_obj, Functor.id_obj, Iso.refl_hom, Category.comp_id, Category.id_comp,
      Functor.comp_map, Functor.id_map]
    exact (eHomEquiv V).symm_apply_apply f)
  functor_unitIso_comp X := by
    simp only [Functor.id_obj, Functor.comp_obj, NatIso.ofComponents_hom_app, Iso.refl_hom,
      Category.comp_id]
    change (eHomEquiv V).symm (eId V (ForgetEnrichment.to V X)) = 𝟙 _
    exact (eHomEquiv V).symm_apply_eq.2 (eHomEquiv_id V _).symm

/-- Transport a model category structure on an enriched ordinary category `C` to `U C`. -/
@[expose, instance_reducible]
def transportModelToForgetEnrichment (C : Type v) [Category.{a} C]
    [EnrichedOrdinaryCategory V C] [ModelCategory C] : ModelCategory (U C) := by
  let e := forgetEnrichmentEquiv.{u, v} C
  letI : CategoryWithCofibrations (U C) := ⟨(cofibrations C).inverseImage e.functor⟩
  letI : CategoryWithFibrations (U C) := ⟨(fibrations C).inverseImage e.functor⟩
  letI : CategoryWithWeakEquivalences (U C) := ⟨(weakEquivalences C).inverseImage e.functor⟩
  exact ModelCategory.transport e rfl rfl rfl

end ForgetEnrichmentModelTransport

/-- The ordinary equivalence for the native Hom universe. -/
@[expose] def forgetEnrichmentEquiv (C : Type v) [Category.{u} C] [EnrichedOrdinaryCategory V C] :
    U C ≌ C :=
  ForgetEnrichmentModelTransport.forgetEnrichmentEquiv C

/-- The transported model structure for the native Hom universe. -/
@[expose, instance_reducible]
def transportModelToForgetEnrichment (C : Type v) [Category.{u} C]
    [EnrichedOrdinaryCategory V C] [ModelCategory C] : ModelCategory (U C) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment C

private theorem inverseImage_rlp_iff {C D : Type*} [Category* C] [Category* D]
    (e : C ≌ D) (P : MorphismProperty D) [P.RespectsIso] {X Y : C} (p : X ⟶ Y) :
    (P.inverseImage e.functor).rlp p ↔ P.rlp (e.functor.map p) := by
  refine ⟨fun hp S T f hf ↦ ?_, fun hp S T f hf ↦
    (e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).1 (hp _ hf)⟩
  let i : Arrow.mk (e.functor.map (e.inverse.map f)) ≅ Arrow.mk f :=
    ((Functor.mapArrowFunctor _ _).mapIso e.counitIso).app (Arrow.mk f)
  exact (HasLiftingProperty.iff_of_arrow_iso_left i (e.functor.map p)).1
    ((e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).2
      (hp _ ((arrow_mk_iso_iff P i).2 hf)))

private theorem isSmall_inverseImage_of_obj_injective {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} [F.Faithful] (hObj : Function.Injective F.obj)
    (I : MorphismProperty D) [IsSmall.{w} I] :
    IsSmall.{w} (I.inverseImage F) where
  small_toSet := by
    refine small_of_injective (f := fun a : (I.inverseImage F).toSet ↦
      (⟨Arrow.mk (F.map a.1.hom), a.2⟩ : I.toSet)) ?_
    rintro ⟨⟨X₁, Y₁, f₁⟩, h₁⟩ ⟨⟨X₂, Y₂, f₂⟩, h₂⟩ h
    have hA : Arrow.mk (F.map f₁) = Arrow.mk (F.map f₂) := congrArg Subtype.val h
    have hX : X₁ = X₂ := hObj (congrArg Comma.left hA)
    have hY : Y₁ = Y₂ := hObj (congrArg Comma.right hA)
    subst hX hY
    have hf : F.map f₁ = F.map f₂ := by
      have hg : ∀ (g₁ g₂ : F.obj X₁ ⟶ F.obj Y₁), Arrow.mk g₁ = Arrow.mk g₂ → g₁ = g₂ := by
        intro g₁ g₂ h; cases h; rfl
      exact hg (F.map f₁) (F.map f₂) hA
    have hf' : f₁ = f₂ := F.map_injective hf
    subst hf'
    rfl

namespace ForgetEnrichmentModelTransport

/-- Transport `IsCombinatorialModelCategory` from `C` to `U C`. -/
theorem isCombinatorialModelCategory_forgetEnrichment (C : Type v) [Category.{a} C]
    [EnrichedOrdinaryCategory V C] [ModelCategory C]
    (hComb : IsCombinatorialModelCategory.{w} C) :
    letI := transportModelToForgetEnrichment.{u, v} C
    IsCombinatorialModelCategory.{w} (U C) := by
  let := transportModelToForgetEnrichment.{u, v} C
  let e := forgetEnrichmentEquiv.{u, v} C
  have : IsLocallyPresentable.{w} C := hComb.isLocallyPresentable
  have : IsLocallyPresentable.{w} (U C) := e.symm.isLocallyPresentable
  obtain ⟨I, J, _, _, -, -, hIrlp, hJrlp⟩ := hComb.exists_generators
  let : IsSmall.{w} (I.inverseImage e.functor) :=
    isSmall_inverseImage_of_obj_injective (fun _ _ h ↦ h) I
  let : IsSmall.{w} (J.inverseImage e.functor) :=
    isSmall_inverseImage_of_obj_injective (fun _ _ h ↦ h) J
  have hIrlp' : (I.inverseImage e.functor).rlp = trivialFibrations (U C) := by
    ext X Y p
    have h1 : (I.inverseImage e.functor).rlp p ↔
        ((I.rlp.llp).inverseImage e.functor).rlp p := by
      constructor
      · intro hp A B f hf
        have hfl : I.rlp.llp (e.functor.map f) := hf
        have hpr : I.rlp (e.functor.map p) := by
          intro S T g hg
          have hEq : e.functor.map (e.inverse.map g) = g := (eHomEquiv V).symm_apply_apply g
          have hmem : (I.inverseImage e.functor) (e.inverse.map g) := by
            change I (e.functor.map (e.inverse.map g)); rwa [hEq]
          exact hEq ▸ (e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).2 (hp _ hmem)
        exact (e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).1 (hfl _ hpr)
      · exact antitone_rlp (fun _ _ f hf ↦ le_llp_rlp I (e.functor.map f) hf) p
    rw [h1, inverseImage_rlp_iff e (I.rlp.llp), rlp_llp_rlp, hIrlp]
    rfl
  have hJrlp' : (J.inverseImage e.functor).rlp = fibrations (U C) := by
    ext X Y p
    have h1 : (J.inverseImage e.functor).rlp p ↔
        ((J.rlp.llp).inverseImage e.functor).rlp p := by
      constructor
      · intro hp A B f hf
        have hfl : J.rlp.llp (e.functor.map f) := hf
        have hpr : J.rlp (e.functor.map p) := by
          intro S T g hg
          have hEq : e.functor.map (e.inverse.map g) = g := (eHomEquiv V).symm_apply_apply g
          have hmem : (J.inverseImage e.functor) (e.inverse.map g) := by
            change J (e.functor.map (e.inverse.map g)); rwa [hEq]
          exact hEq ▸ (e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).2 (hp _ hmem)
        exact (e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).1 (hfl _ hpr)
      · exact antitone_rlp (fun _ _ f hf ↦ le_llp_rlp J (e.functor.map f) hf) p
    rw [h1, inverseImage_rlp_iff e (J.rlp.llp), rlp_llp_rlp, hJrlp]
    rfl
  exact IsCombinatorialModelCategory.of_rlp hIrlp' hJrlp'

end ForgetEnrichmentModelTransport

/-- Transport the combinatorial model structure for the native Hom universe. -/
theorem isCombinatorialModelCategory_forgetEnrichment (C : Type v) [Category.{u} C]
    [EnrichedOrdinaryCategory V C] [ModelCategory C]
    (hComb : IsCombinatorialModelCategory.{w} C) :
    letI := transportModelToForgetEnrichment.{u, v} C
    IsCombinatorialModelCategory.{w} (U C) :=
  ForgetEnrichmentModelTransport.isCombinatorialModelCategory_forgetEnrichment C hComb

/-- Transport `IsLeftProper` from `C` to `U C`. -/
theorem isLeftProper_forgetEnrichment (C : Type v) [Category.{u} C]
    [EnrichedOrdinaryCategory V C] [ModelCategory C] (hL : IsLeftProper C) :
    letI := transportModelToForgetEnrichment.{u, v} C
    IsLeftProper (U C) := by
  let := transportModelToForgetEnrichment.{u, v} C
  let e := forgetEnrichmentEquiv.{u, v} C
  rw [isLeftProper_iff] at hL ⊢
  intro X Y X' Y' f g f' g' sq hf hg
  have sq' : IsPushout (e.functor.map f) (e.functor.map g) (e.functor.map f') (e.functor.map g') :=
    sq.map e.functor
  have hf' : Cofibration (e.functor.map f) := (cofibration_iff _).2 hf.mem
  have hg' : WeakEquivalence (e.functor.map g) := (weakEquivalence_iff _).2 hg.mem
  exact (weakEquivalence_iff f').2 (hL sq' hf' hg').mem

namespace ForgetEnrichmentModelTransport

private abbrev forgetToHom (C : Type v) [Category.{a} C] [EnrichedOrdinaryCategory V C]
    {X Y : U C} (f : X ⟶ Y) : ForgetEnrichment.to V X ⟶ ForgetEnrichment.to V Y :=
  (eHomEquiv (C := C) V).symm (ForgetEnrichment.homTo V f)

private abbrev forgetOfHom (C : Type v) [Category.{a} C] [EnrichedOrdinaryCategory V C]
    {A B : C} (f : A ⟶ B) : ForgetEnrichment.of V A ⟶ ForgetEnrichment.of V B :=
  ForgetEnrichment.homOf V (eHomEquiv (C := C) V f)

private theorem forgetToHom_ofHom (C : Type v) [Category.{a} C] [EnrichedOrdinaryCategory V C]
    {A B : C} (f : A ⟶ B) : forgetToHom C (forgetOfHom C f) = f :=
  (eHomEquiv (C := C) V).symm_apply_apply f

private theorem forgetOfHom_toHom (C : Type v) [Category.{a} C] [EnrichedOrdinaryCategory V C]
    {X Y : U C} (f : X ⟶ Y) : forgetOfHom C (forgetToHom C f) = f :=
  Equiv.apply_symm_apply (eHomEquiv (C := C) V) (ForgetEnrichment.homTo V f)

private theorem forgetToHom_injective (C : Type v) [Category.{a} C] [EnrichedOrdinaryCategory V C]
    {X Y : U C} {f g : X ⟶ Y} (h : forgetToHom C f = forgetToHom C g) : f = g := by
  rw [← forgetOfHom_toHom C f, ← forgetOfHom_toHom C g, h]

private theorem forgetToHom_id (C : Type v) [Category.{a} C] [EnrichedOrdinaryCategory V C]
    (X : U C) : forgetToHom C (𝟙 X) = 𝟙 (ForgetEnrichment.to V X) :=
  (eHomEquiv (C := C) V).symm_apply_eq.2 (eHomEquiv_id V _).symm

private theorem forgetToHom_comp (C : Type v) [Category.{a} C] [EnrichedOrdinaryCategory V C]
    {X Y Z : U C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    forgetToHom C (f ≫ g) = forgetToHom C f ≫ forgetToHom C g := by
  apply (eHomEquiv (C := C) V).injective
  rw [Equiv.apply_symm_apply, eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

private theorem forgetOfHom_id (C : Type v) [Category.{a} C] [EnrichedOrdinaryCategory V C]
    (A : C) : forgetOfHom C (𝟙 A) = 𝟙 (ForgetEnrichment.of V A) :=
  forgetToHom_injective C ((forgetToHom_ofHom C _).trans (forgetToHom_id C _).symm)

private theorem forgetOfHom_comp (C : Type v) [Category.{a} C] [EnrichedOrdinaryCategory V C]
    {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    forgetOfHom C (f ≫ g) = forgetOfHom C f ≫ forgetOfHom C g :=
  forgetToHom_injective C ((forgetToHom_ofHom C _).trans
    (by rw [forgetToHom_comp, forgetToHom_ofHom, forgetToHom_ofHom]))

private theorem forgetWhiskerLeft (C : Type v) [Category.{a} C] [EnrichedOrdinaryCategory V C]
    (X : U C) {Y₁ Y₂ : U C} (g : Y₁ ⟶ Y₂) :
    ((eHomFunctor V (U C)).obj (op X)).map g =
      ((eHomFunctor V C).obj (op (ForgetEnrichment.to V X))).map (forgetToHom C g) := by
  have h : ForgetEnrichment.homTo V g = eHomEquiv (C := C) V (forgetToHom C g) :=
    (Equiv.apply_symm_apply (eHomEquiv (C := C) V) (ForgetEnrichment.homTo V g)).symm
  exact congrArg (fun u : 𝟙_ V ⟶ (ForgetEnrichment.to V Y₁ ⟶[V] ForgetEnrichment.to V Y₂) ↦
    (ρ_ _).inv ≫ _ ◁ u ≫ eComp V (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y₁)
      (ForgetEnrichment.to V Y₂)) h

private theorem forgetWhiskerRight (C : Type v) [Category.{a} C] [EnrichedOrdinaryCategory V C]
    {X₁ X₂ : U C} (f : X₁ ⟶ X₂) (Y : U C) :
    ((eHomFunctor V (U C)).map f.op).app Y =
      ((eHomFunctor V C).map (forgetToHom C f).op).app (ForgetEnrichment.to V Y) := by
  have h : ForgetEnrichment.homTo V f = eHomEquiv (C := C) V (forgetToHom C f) :=
    (Equiv.apply_symm_apply (eHomEquiv (C := C) V) (ForgetEnrichment.homTo V f)).symm
  exact congrArg (fun u : 𝟙_ V ⟶ (ForgetEnrichment.to V X₁ ⟶[V] ForgetEnrichment.to V X₂) ↦
    (λ_ _).inv ≫ u ▷ _ ≫ eComp V (ForgetEnrichment.to V X₁) (ForgetEnrichment.to V X₂)
      (ForgetEnrichment.to V Y)) h

private abbrev transportTensorFunctor (C : Type v) [Category.{a} C]
    [EnrichedOrdinaryCategory V C] (T : SimplicialTensorCotensor.{u} (C := C)) :
    U C ⥤ V ⥤ U C where
  obj X :=
    { obj K := ForgetEnrichment.of V ((T.tensor.obj (ForgetEnrichment.to V X)).obj K)
      map k := forgetOfHom C ((T.tensor.obj (ForgetEnrichment.to V X)).map k)
      map_id K := by rw [CategoryTheory.Functor.map_id, forgetOfHom_id]
      map_comp k₁ k₂ := by rw [CategoryTheory.Functor.map_comp, forgetOfHom_comp] }
  map f :=
    { app K := forgetOfHom C ((T.tensor.map (forgetToHom C f)).app K)
      naturality K₁ K₂ k := forgetToHom_injective C (by
        change forgetToHom C (forgetOfHom C _ ≫ forgetOfHom C _) =
          forgetToHom C (forgetOfHom C _ ≫ forgetOfHom C _)
        rw [forgetToHom_comp, forgetToHom_comp, forgetToHom_ofHom, forgetToHom_ofHom,
          forgetToHom_ofHom, forgetToHom_ofHom]
        exact (T.tensor.map (forgetToHom C f)).naturality k) }
  map_id X := by
    ext K
    change forgetOfHom C ((T.tensor.map (forgetToHom C (𝟙 X))).app K) = 𝟙 _
    rw [forgetToHom_id, CategoryTheory.Functor.map_id]
    exact forgetOfHom_id C _
  map_comp f g := by
    ext K
    change forgetOfHom C ((T.tensor.map (forgetToHom C (f ≫ g))).app K) =
      forgetOfHom C _ ≫ forgetOfHom C _
    rw [forgetToHom_comp, CategoryTheory.Functor.map_comp]
    exact forgetOfHom_comp C _ _

private abbrev transportCotensorFunctor (C : Type v) [Category.{a} C]
    [EnrichedOrdinaryCategory V C] (T : SimplicialTensorCotensor.{u} (C := C)) :
    Vᵒᵖ ⥤ U C ⥤ U C where
  obj K :=
    { obj X := ForgetEnrichment.of V ((T.cotensor.obj K).obj (ForgetEnrichment.to V X))
      map f := forgetOfHom C ((T.cotensor.obj K).map (forgetToHom C f))
      map_id X := by rw [forgetToHom_id, CategoryTheory.Functor.map_id, forgetOfHom_id]
      map_comp f g := by rw [forgetToHom_comp, CategoryTheory.Functor.map_comp, forgetOfHom_comp] }
  map k :=
    { app X := forgetOfHom C ((T.cotensor.map k).app (ForgetEnrichment.to V X))
      naturality X₁ X₂ f := forgetToHom_injective C (by
        change forgetToHom C (forgetOfHom C _ ≫ forgetOfHom C _) =
          forgetToHom C (forgetOfHom C _ ≫ forgetOfHom C _)
        rw [forgetToHom_comp, forgetToHom_comp, forgetToHom_ofHom, forgetToHom_ofHom,
          forgetToHom_ofHom, forgetToHom_ofHom]
        exact (T.cotensor.map k).naturality (forgetToHom C f)) }
  map_id K := by
    ext X
    change forgetOfHom C ((T.cotensor.map (𝟙 K)).app _) = 𝟙 _
    rw [CategoryTheory.Functor.map_id]
    exact forgetOfHom_id C _
  map_comp k₁ k₂ := by
    ext X
    change forgetOfHom C ((T.cotensor.map (k₁ ≫ k₂)).app _) =
      forgetOfHom C _ ≫ forgetOfHom C _
    rw [CategoryTheory.Functor.map_comp]
    exact forgetOfHom_comp C _ _

private def transportTensorHomAdj (C : Type v) [Category.{a} C]
    [EnrichedOrdinaryCategory V C] (T : SimplicialTensorCotensor.{u} (C := C)) (X : U C) :
    (transportTensorFunctor C T).obj X ⊣ (eHomFunctor V (U C)).obj (op X) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K Y ↦
        { toFun := fun f ↦
            (T.tensorHom.adj (ForgetEnrichment.to V X)).homEquiv K (ForgetEnrichment.to V Y)
              (forgetToHom C f)
          invFun := fun g ↦
            forgetOfHom C (((T.tensorHom.adj (ForgetEnrichment.to V X)).homEquiv K
              (ForgetEnrichment.to V Y)).symm g)
          left_inv := fun f ↦ by
            dsimp only
            exact (congrArg (forgetOfHom C) (Equiv.symm_apply_apply _ _)).trans
              (forgetOfHom_toHom C f)
          right_inv := fun g ↦ by
            dsimp only
            exact (congrArg ((T.tensorHom.adj (ForgetEnrichment.to V X)).homEquiv K
              (ForgetEnrichment.to V Y)) (forgetToHom_ofHom C _)).trans
              (Equiv.apply_symm_apply _ g) }
      homEquiv_naturality_left_symm := fun {K₁ K₂ Y} k f ↦ forgetToHom_injective C (by
        exact (forgetToHom_ofHom C _).trans
          (((T.tensorHom.adj (ForgetEnrichment.to V X)).homEquiv_naturality_left_symm k f).trans
            ((forgetToHom_comp C _ _).trans
              (congrArg₂ (· ≫ ·) (forgetToHom_ofHom C _) (forgetToHom_ofHom C _))).symm))
      homEquiv_naturality_right := fun {K Y₁ Y₂} f g ↦ by
        rw [forgetWhiskerLeft C X g]
        exact (congrArg ((T.tensorHom.adj (ForgetEnrichment.to V X)).homEquiv K
          (ForgetEnrichment.to V Y₂)) (forgetToHom_comp C f g)).trans
          ((T.tensorHom.adj (ForgetEnrichment.to V X)).homEquiv_naturality_right
            (forgetToHom C f) (forgetToHom C g)) }

private def transportTensorCotensorAdj (C : Type v) [Category.{a} C]
    [EnrichedOrdinaryCategory V C] (T : SimplicialTensorCotensor.{u} (C := C)) (K : V) :
    (transportTensorFunctor C T).flip.obj K ⊣ (transportCotensorFunctor C T).obj (op K) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun f ↦
            forgetOfHom C ((T.tensorCotensor.adj K).homEquiv (ForgetEnrichment.to V X)
              (ForgetEnrichment.to V Y) (forgetToHom C f))
          invFun := fun g ↦
            forgetOfHom C (((T.tensorCotensor.adj K).homEquiv (ForgetEnrichment.to V X)
              (ForgetEnrichment.to V Y)).symm (forgetToHom C g))
          left_inv := fun f ↦ by
            dsimp only
            exact (congrArg (fun u ↦ forgetOfHom C (((T.tensorCotensor.adj K).homEquiv _ _).symm u))
              (forgetToHom_ofHom C _)).trans
              ((congrArg (forgetOfHom C) (Equiv.symm_apply_apply _ _)).trans
                (forgetOfHom_toHom C f))
          right_inv := fun g ↦ by
            dsimp only
            exact (congrArg (fun u ↦ forgetOfHom C ((T.tensorCotensor.adj K).homEquiv _ _ u))
              (forgetToHom_ofHom C _)).trans
              ((congrArg (forgetOfHom C) (Equiv.apply_symm_apply _ _)).trans
                (forgetOfHom_toHom C g)) }
      homEquiv_naturality_left_symm := fun {X₁ X₂ Y} f g ↦ forgetToHom_injective C (by
        refine (forgetToHom_ofHom C _).trans ?_
        refine (congrArg (((T.tensorCotensor.adj K).homEquiv _ _).symm)
          (forgetToHom_comp C f g)).trans ?_
        exact ((T.tensorCotensor.adj K).homEquiv_naturality_left_symm
          (forgetToHom C f) (forgetToHom C g)).trans
          ((forgetToHom_comp C _ _).trans
            (congrArg₂ (· ≫ ·) (forgetToHom_ofHom C _) (forgetToHom_ofHom C _))).symm)
      homEquiv_naturality_right := fun {X Y₁ Y₂} f g ↦ forgetToHom_injective C (by
        refine (forgetToHom_ofHom C _).trans ?_
        refine (congrArg ((T.tensorCotensor.adj K).homEquiv _ _)
          (forgetToHom_comp C f g)).trans ?_
        exact ((T.tensorCotensor.adj K).homEquiv_naturality_right
          (forgetToHom C f) (forgetToHom C g)).trans
          ((forgetToHom_comp C _ _).trans
            (congrArg₂ (· ≫ ·) (forgetToHom_ofHom C _) (forgetToHom_ofHom C _))).symm) }

/-- Transport a `SimplicialTensorCotensor` from `C` to `U C`. -/
def transportTensorCotensorToForgetEnrichment (C : Type v) [Category.{a} C]
    [EnrichedOrdinaryCategory V C] (T : SimplicialTensorCotensor.{u} (C := C)) :
    SimplicialTensorCotensor.{u} (C := U C) := by
  let tens := transportTensorFunctor C T
  let cotens := transportCotensorFunctor C T
  let pTH : tens ⊣₂ eHomFunctor V (U C) :=
    ParametrizedAdjunction.mk' (transportTensorHomAdj C T) fun {X₁ X₂} f K Y g ↦ by
      rw [forgetWhiskerRight C f Y, transportTensorHomAdj, transportTensorHomAdj,
        Adjunction.mkOfHomEquiv_homEquiv, Adjunction.mkOfHomEquiv_homEquiv]
      have h1 : forgetToHom C ((tens.map f).app K ≫ g) =
          (T.tensor.map (forgetToHom C f)).app K ≫ forgetToHom C g :=
        (forgetToHom_comp C _ _).trans (congrArg (· ≫ forgetToHom C g) (forgetToHom_ofHom C _))
      exact (congrArg ((T.tensorHom.adj (ForgetEnrichment.to V X₁)).homEquiv K
        (ForgetEnrichment.to V Y)) h1).trans
        (T.tensorHom.homEquiv_naturality_one (forgetToHom C f) (forgetToHom C g))
  let pTC : tens.flip ⊣₂ cotens :=
    ParametrizedAdjunction.mk' (transportTensorCotensorAdj C T) fun {K₁ K₂} k X Y f ↦
      forgetToHom_injective C (by
        rw [transportTensorCotensorAdj, transportTensorCotensorAdj,
          Adjunction.mkOfHomEquiv_homEquiv, Adjunction.mkOfHomEquiv_homEquiv]
        have h1 : forgetToHom C ((tens.flip.map k).app X ≫ f) =
            (T.tensor.flip.map k).app (ForgetEnrichment.to V X) ≫ forgetToHom C f :=
          (forgetToHom_comp C _ _).trans (congrArg (· ≫ forgetToHom C f) (forgetToHom_ofHom C _))
        refine (forgetToHom_ofHom C _).trans ?_
        refine (congrArg ((T.tensorCotensor.adj K₁).homEquiv _ _) h1).trans ?_
        exact (T.tensorCotensor.homEquiv_naturality_one k (forgetToHom C f)).trans
          ((forgetToHom_comp C _ _).trans
            (congrArg₂ (· ≫ ·) (forgetToHom_ofHom C _) (forgetToHom_ofHom C _))).symm)
  exact
    { tensor := tens
      cotensor := cotens
      tensorHom := pTH
      tensorCotensor := pTC
      isIso_tensor A X K := by
        have hUnit : (pTH.adj A).unit.app K =
            (T.tensorHom.adj (ForgetEnrichment.to V A)).unit.app K := by
          change (transportTensorHomAdj C T A).unit.app K = _
          rw [transportTensorHomAdj, Adjunction.mkOfHomEquiv_unit_app]
          exact (congrArg ((T.tensorHom.adj (ForgetEnrichment.to V A)).homEquiv K
            ((T.tensor.obj (ForgetEnrichment.to V A)).obj K)) (forgetToHom_id C _)).trans
            ((T.tensorHom.adj (ForgetEnrichment.to V A)).homEquiv_id K)
        have hEq :
            MonoidalClosed.curry (((pTH.adj A).unit.app K ⊗ₘ
                𝟙 ((tens.obj A).obj K ⟶[V] X)) ≫ eComp V A ((tens.obj A).obj K) X) =
              MonoidalClosed.curry ((((T.tensorHom.adj (ForgetEnrichment.to V A)).unit.app K) ⊗ₘ
                𝟙 ((T.tensor.obj (ForgetEnrichment.to V A)).obj K ⟶[V] ForgetEnrichment.to V X)) ≫
                  eComp V (ForgetEnrichment.to V A) ((T.tensor.obj (ForgetEnrichment.to V A)).obj K)
                    (ForgetEnrichment.to V X)) :=
          congrArg (fun u ↦ MonoidalClosed.curry ((u ⊗ₘ
            𝟙 ((T.tensor.obj (ForgetEnrichment.to V A)).obj K ⟶[V] ForgetEnrichment.to V X)) ≫
              eComp V (ForgetEnrichment.to V A) ((T.tensor.obj (ForgetEnrichment.to V A)).obj K)
                (ForgetEnrichment.to V X))) hUnit
        exact hEq.symm ▸ T.isIso_tensor (ForgetEnrichment.to V A) (ForgetEnrichment.to V X) K
      isIso_cotensor X Y K := by
        have hUnit :
            (pTH.homEquiv ((pTC.adj K).counit.app Y) :
                K ⟶ ((cotens.obj (op K)).obj Y ⟶[V] Y)) =
              T.tensorHom.homEquiv (((T.tensorCotensor.adj K).counit.app (ForgetEnrichment.to V Y))) := by
          change (transportTensorHomAdj C T _).homEquiv K Y
            ((transportTensorCotensorAdj C T K).counit.app Y) = _
          rw [transportTensorHomAdj, transportTensorCotensorAdj,
            Adjunction.mkOfHomEquiv_homEquiv, Adjunction.mkOfHomEquiv_counit_app]
          have hc : forgetToHom C (forgetOfHom C
              (((T.tensorCotensor.adj K).homEquiv ((T.cotensor.obj (op K)).obj (ForgetEnrichment.to V Y))
                (ForgetEnrichment.to V Y)).symm (forgetToHom C (𝟙 ((cotens.obj (op K)).obj Y))))) =
              (T.tensorCotensor.adj K).counit.app (ForgetEnrichment.to V Y) :=
            (forgetToHom_ofHom C _).trans
              ((congrArg (((T.tensorCotensor.adj K).homEquiv _ _).symm)
                (forgetToHom_id C ((cotens.obj (op K)).obj Y))).trans
                ((T.tensorCotensor.adj K).homEquiv_symm_id (ForgetEnrichment.to V Y)))
          exact congrArg ((T.tensorHom.adj _).homEquiv K (ForgetEnrichment.to V Y)) hc
        have hEq :
            MonoidalClosed.curry ((β_ K (X ⟶[V] (cotens.obj (op K)).obj Y)).hom ≫
              (X ⟶[V] (cotens.obj (op K)).obj Y) ◁ pTH.homEquiv ((pTC.adj K).counit.app Y) ≫
                eComp V X ((cotens.obj (op K)).obj Y) Y) =
            MonoidalClosed.curry ((β_ K (ForgetEnrichment.to V X ⟶[V] (T.cotensor.obj (op K)).obj (ForgetEnrichment.to V Y))).hom ≫
              (ForgetEnrichment.to V X ⟶[V] (T.cotensor.obj (op K)).obj (ForgetEnrichment.to V Y)) ◁
                T.tensorHom.homEquiv ((T.tensorCotensor.adj K).counit.app (ForgetEnrichment.to V Y)) ≫
                eComp V (ForgetEnrichment.to V X) ((T.cotensor.obj (op K)).obj (ForgetEnrichment.to V Y))
                  (ForgetEnrichment.to V Y)) :=
          congrArg (fun u ↦ MonoidalClosed.curry ((β_ K _).hom ≫ _ ◁ u ≫ eComp V _ _ _)) hUnit
        exact hEq.symm ▸ T.isIso_cotensor (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y) K }

theorem transportTensorCotensorToForgetEnrichment_isModelCompatible (C : Type v) [Category.{a} C]
    [EnrichedOrdinaryCategory V C] [ModelCategory C] (T : SimplicialTensorCotensor.{u} (C := C))
    (hT : T.IsModelCompatible) :
    letI := transportModelToForgetEnrichment.{u, v} C
    (transportTensorCotensorToForgetEnrichment C T).IsModelCompatible := by
  let := transportModelToForgetEnrichment.{u, v} C
  let e := forgetEnrichmentEquiv.{u, v} C
  let T' := transportTensorCotensorToForgetEnrichment C T
  have hPushoutIso : ∀ {A B : U C} {K L : V} (i : A ⟶ B) (j : K ⟶ L),
      Arrow.mk (e.functor.map (T'.pushoutProduct i j)) ≅
        Arrow.mk (T.pushoutProduct (e.functor.map i) j) := fun {A B K L} i j ↦ by
    let P := Functor.PushoutObjObj.ofHasPushout T'.tensor i j
    let Q := Functor.PushoutObjObj.ofHasPushout T.tensor (e.functor.map i) j
    have hMap1 : e.functor.map ((T'.tensor.obj A).map j) =
        (T.tensor.obj (e.functor.obj A)).map j := (eHomEquiv V).symm_apply_apply _
    have hMap2 : e.functor.map ((T'.tensor.map i).app K) =
        (T.tensor.map (e.functor.map i)).app K := (eHomEquiv V).symm_apply_apply _
    have hMap3 : e.functor.map ((T'.tensor.obj B).map j) =
        (T.tensor.obj (e.functor.obj B)).map j := (eHomEquiv V).symm_apply_apply _
    have hMap4 : e.functor.map ((T'.tensor.map i).app L) =
        (T.tensor.map (e.functor.map i)).app L := (eHomEquiv V).symm_apply_apply _
    have hSq : IsPushout ((T.tensor.map (e.functor.map i)).app K)
        ((T.tensor.obj (e.functor.obj A)).map j)
        (e.functor.map P.inl) (e.functor.map P.inr) := by
      rw [← hMap1, ← hMap2]
      exact P.isPushout.map e.functor
    let isoPt : e.functor.obj P.pt ≅ Q.pt := hSq.isoPushout
    have hInl : e.functor.map P.inl ≫ isoPt.hom = Q.inl := hSq.inl_isoPushout_hom
    have hInr : e.functor.map P.inr ≫ isoPt.hom = Q.inr := hSq.inr_isoPushout_hom
    refine Arrow.isoMk isoPt (Iso.refl _) ?_
    apply hSq.hom_ext
    · change e.functor.map P.inl ≫ isoPt.hom ≫ Q.ι = e.functor.map P.inl ≫ e.functor.map P.ι ≫ 𝟙 _
      rw [Category.comp_id, ← e.functor.map_comp, P.inl_ι, hMap3, ← Category.assoc, hInl]
      exact Q.inl_ι
    · change e.functor.map P.inr ≫ isoPt.hom ≫ Q.ι = e.functor.map P.inr ≫ e.functor.map P.ι ≫ 𝟙 _
      rw [Category.comp_id, ← e.functor.map_comp, P.inr_ι, hMap4, ← Category.assoc, hInr]
      exact Q.inr_ι
  constructor
  · intro A B K L i j hi hj
    have hi' : Cofibration (e.functor.map i) := (cofibration_iff _).2 hi.mem
    have hPP := hT.1 (e.functor.map i) j hi' hj
    exact (cofibration_iff _).2
      (((cofibrations C).arrow_mk_iso_iff (hPushoutIso i j)).2 hPP.mem)
  · intro A B K L i j hi hj ht
    have hi' : Cofibration (e.functor.map i) := (cofibration_iff _).2 hi.mem
    have ht' : WeakEquivalence (e.functor.map i) ∨ anodyneExtensions j :=
      ht.imp (fun hw ↦ (weakEquivalence_iff _).2 hw.mem) id
    have hPP := hT.2 (e.functor.map i) j hi' hj ht'
    exact ⟨((cofibrations C).arrow_mk_iso_iff (hPushoutIso i j)).2 hPP.1,
      ((weakEquivalences C).arrow_mk_iso_iff (hPushoutIso i j)).2 hPP.2⟩

end ForgetEnrichmentModelTransport

private abbrev forgetToHom (C : Type v) [Category.{u} C] [EnrichedOrdinaryCategory V C]
    {X Y : U C} (f : X ⟶ Y) := ForgetEnrichmentModelTransport.forgetToHom C f

private abbrev forgetOfHom (C : Type v) [Category.{u} C] [EnrichedOrdinaryCategory V C]
    {A B : C} (f : A ⟶ B) : ForgetEnrichment.of V A ⟶ ForgetEnrichment.of V B :=
  ForgetEnrichmentModelTransport.forgetOfHom C f

private theorem forgetToHom_ofHom (C : Type v) [Category.{u} C] [EnrichedOrdinaryCategory V C]
    {A B : C} (f : A ⟶ B) :
    forgetToHom C (forgetOfHom C f) = f :=
  ForgetEnrichmentModelTransport.forgetToHom_ofHom C f

private theorem forgetWhiskerRight (C : Type v) [Category.{u} C] [EnrichedOrdinaryCategory V C]
    {X Y : U C} (f : X ⟶ Y) (Z : U C) :
    ((eHomFunctor V (U C)).map f.op).app Z =
      ((eHomFunctor V C).map (forgetToHom C f).op).app (ForgetEnrichment.to V Z) :=
  ForgetEnrichmentModelTransport.forgetWhiskerRight C f Z

/-- Transport simplicial tensors and cotensors without changing the native Hom universe. -/
def transportTensorCotensorToForgetEnrichment (C : Type v) [Category.{u} C]
    [EnrichedOrdinaryCategory V C] (T : SimplicialTensorCotensor.{u} (C := C)) :
    SimplicialTensorCotensor.{u} (C := U C) :=
  ForgetEnrichmentModelTransport.transportTensorCotensorToForgetEnrichment C T

theorem transportTensorCotensorToForgetEnrichment_isModelCompatible (C : Type v) [Category.{u} C]
    [EnrichedOrdinaryCategory V C] [ModelCategory C] (T : SimplicialTensorCotensor.{u} (C := C))
    (hT : T.IsModelCompatible) :
    letI := transportModelToForgetEnrichment.{u, v} C
    (transportTensorCotensorToForgetEnrichment C T).IsModelCompatible :=
  ForgetEnrichmentModelTransport.transportTensorCotensorToForgetEnrichment_isModelCompatible C T hT

/-- A dedicated type alias for `SSet.{u}` endowed with its closed self-enrichment
`MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}` so that its simplicial model structure
never collides with `SimplicialObject.instSimplicialCategorySSet`. -/
@[expose] def KanModelSSet : Type (u + 1) := SSet.{u}

/-- The ordinary category structure on `KanModelSSet.{u}` (identical to `SSet.{u}`). -/
@[expose, instance_reducible]
def kanModelSSetCategory : Category.{u} KanModelSSet.{u} :=
  inferInstanceAs (Category.{u} SSet.{u})

/-- The closed self-enrichment on `KanModelSSet.{u}` (`MonoidalClosed.enrichedOrdinaryCategorySelf`). -/
@[expose, instance_reducible]
def kanModelSSetEnriched :
    letI := kanModelSSetCategory.{u}
    EnrichedOrdinaryCategory V KanModelSSet.{u} :=
  @MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u} _ _ _

/-- The transported Kan–Quillen model structure on `U KanModelSSet.{u}`. -/
@[expose, instance_reducible]
def kanQuillenForgetModel :
    letI := kanModelSSetCategory.{u}
    letI := kanModelSSetEnriched.{u}
    ModelCategory (U KanModelSSet.{u}) :=
  letI := kanModelSSetCategory.{u}
  letI := kanModelSSetEnriched.{u}
  letI : ModelCategory KanModelSSet.{u} := kanQuillenModelCategory.{u}
  transportModelToForgetEnrichment.{u, u + 1} KanModelSSet.{u}

/-- The Kan–Quillen model category on `KanModelSSet.{u}` is left proper, combinatorial, and
simplicial. -/
theorem kanQuillenForgetModel_properties :
    letI : Category.{u} KanModelSSet.{u} := kanModelSSetCategory.{u}
    letI : EnrichedOrdinaryCategory V KanModelSSet.{u} := kanModelSSetEnriched.{u}
    letI : ModelCategory (U KanModelSSet.{u}) := kanQuillenForgetModel.{u}
    IsCombinatorialModelCategory.{u} (U KanModelSSet.{u}) ∧
    IsLeftProper (U KanModelSSet.{u}) ∧
    (@transportTensorCotensorToForgetEnrichment.{u, u + 1} KanModelSSet.{u}
      kanModelSSetCategory.{u} kanModelSSetEnriched.{u}
      simplicialSetTensorCotensor.{u}).IsModelCompatible := by
  let : Category.{u} KanModelSSet.{u} := kanModelSSetCategory.{u}
  let : EnrichedOrdinaryCategory V KanModelSSet.{u} := kanModelSSetEnriched.{u}
  let : ModelCategory KanModelSSet.{u} := kanQuillenModelCategory.{u}
  obtain ⟨hLP, hIs, hJs, hI, hJ⟩ := KanModelStructure.combinatorial.{u}
  have hComb : IsCombinatorialModelCategory.{u} KanModelSSet.{u} :=
    ⟨hLP, ⟨_, hIs, hI⟩, ⟨_, hJs, hJ⟩⟩
  exact ⟨isCombinatorialModelCategory_forgetEnrichment KanModelSSet.{u} hComb,
    isLeftProper_forgetEnrichment KanModelSSet.{u} KanModelStructure.leftProper.{u},
    @transportTensorCotensorToForgetEnrichment_isModelCompatible.{u, u + 1} KanModelSSet.{u}
      kanModelSSetCategory.{u} kanModelSSetEnriched.{u} kanQuillenModelCategory.{u}
      simplicialSetTensorCotensor.{u} simplicialSetTensorCotensor_isModelCompatible.{u}⟩

private theorem sset_monoidalClosed_id_eq_functorHom_id (X : SSet.{u}) :
    MonoidalClosed.id X =
      @eId SSet.{u} _ _ SSet.{u} SimplicialObject.instSimplicialCategorySSet.toEnrichedCategory X := by
  apply MonoidalClosed.uncurry_injective
  ext n ⟨x, _⟩
  rfl

private theorem sset_monoidalClosed_comp_eq_functorHom_comp (X Y Z : SSet.{u}) :
    MonoidalClosed.comp X Y Z =
      @eComp SSet.{u} _ _ SSet.{u} SimplicialObject.instSimplicialCategorySSet.toEnrichedCategory
        X Y Z := by
  apply MonoidalClosed.uncurry_injective
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, f, g⟩
  rfl

/-- **Recovery of `spaces.{u} = N(Kan)`**: the bifibrant simplicial nerve of `KanModelSSet.{u}`
with the Kan–Quillen model structure is strictly isomorphic to `spaces.{u}`. -/
def kanBifibrantNerveIsoSpaces :
    letI := kanModelSSetCategory.{u}
    letI := kanModelSSetEnriched.{u}
    letI := kanQuillenForgetModel.{u}
    nerve (BifibrantCategory KanModelSSet.{u}) ≅ spaces.{u} := by
  letI : Category.{u} KanModelSSet.{u} := kanModelSSetCategory.{u}
  letI : EnrichedOrdinaryCategory V KanModelSSet.{u} := kanModelSSetEnriched.{u}
  letI : ModelCategory (U KanModelSSet.{u}) := kanQuillenForgetModel.{u}
  let toSSet (X : KanModelSSet.{u}) : SSet.{u} := X
  have hAllCof : ∀ X : KanModelSSet.{u},
      IsCofibrant (ForgetEnrichment.of V X) := fun X ↦ by
    rw [HomotopicalAlgebra.isCofibrant_iff, cofibration_iff]
    let e := forgetEnrichmentEquiv.{u, u + 1} KanModelSSet.{u}
    have hInit : IsInitial (toSSet (e.functor.obj (⊥_ (U KanModelSSet.{u})))) :=
      initialIsInitial.isInitialObj e.functor
    have hEq : e.functor.map (initial.to (ForgetEnrichment.of V X)) = hInit.to (toSSet X) :=
      hInit.hom_ext _ _
    have hIso : hInit.to (toSSet X) = (hInit.uniqueUpToIso initialIsInitial).hom ≫ initial.to (toSSet X) :=
      hInit.hom_ext _ _
    have hMono : Mono (hInit.to (toSSet X)) := by
      rw [hIso]
      exact mono_comp _ _
    let := SSet.modelCategoryQuillen.instCategoryWithCofibrations
    have hCof : Cofibration (hInit.to (toSSet X)) :=
      (SSet.modelCategoryQuillen.cofibration_iff (hInit.to (toSSet X))).2 hMono
    change @cofibrations SSet.{u} _ SSet.modelCategoryQuillen.instCategoryWithCofibrations _ _
      (e.functor.map (initial.to (ForgetEnrichment.of V X)))
    rw [hEq]
    exact hCof.mem
  have hFibIff : ∀ X : KanModelSSet.{u},
      IsFibrant (ForgetEnrichment.of V X) ↔ (toSSet X).KanComplex := fun X ↦ by
    let e := forgetEnrichmentEquiv.{u, u + 1} KanModelSSet.{u}
    have hTerm : IsTerminal (toSSet (e.functor.obj (⊤_ (U KanModelSSet.{u})))) :=
      terminalIsTerminal.isTerminalObj e.functor
    have hEq : e.functor.map (terminal.from (ForgetEnrichment.of V X)) = hTerm.from (toSSet X) :=
      hTerm.hom_ext _ _
    let := SSet.modelCategoryQuillen.instCategoryWithFibrations
    constructor
    · intro hX
      have hF : Fibration (hTerm.from (toSSet X)) :=
        (fibration_iff (hTerm.from (toSSet X))).2 (by
          rw [← hEq]
          exact hX.mem)
      exact (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (hTerm.from (toSSet X)) hTerm).2 hF
    · intro hX
      have hF : Fibration (hTerm.from (toSSet X)) :=
        (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (hTerm.from (toSSet X)) hTerm).1 hX
      refine ⟨?_⟩
      change @fibrations SSet.{u} _ SSet.modelCategoryQuillen.instCategoryWithFibrations _ _
        (e.functor.map (terminal.from (ForgetEnrichment.of V X)))
      rw [hEq]
      exact hF.mem
  let toKan : EnrichedFunctor V (BifibrantCategory KanModelSSet.{u}) KanCat.{u} :=
    { obj X := ⟨toSSet X.val, (hFibIff X.val).1 X.property.2⟩
      map X Y := 𝟙 ((ihom (toSSet X.val)).obj (toSSet Y.val))
      map_id X := by
        change MonoidalClosed.id (toSSet X.val) ≫ 𝟙 _ = _
        rw [Category.comp_id]
        exact sset_monoidalClosed_id_eq_functorHom_id (toSSet X.val)
      map_comp X Y Z := by
        change MonoidalClosed.comp (toSSet X.val) (toSSet Y.val) (toSSet Z.val) ≫ 𝟙 _ =
          (𝟙 _ ⊗ₘ 𝟙 _) ≫
            @eComp V _ _ SSet.{u} SimplicialObject.instSimplicialCategorySSet.toEnrichedCategory
              (toSSet X.val) (toSSet Y.val) (toSSet Z.val)
        simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
        exact sset_monoidalClosed_comp_eq_functorHom_comp (toSSet X.val) (toSSet Y.val) (toSSet Z.val) }
  let ofKan : EnrichedFunctor V KanCat.{u} (BifibrantCategory KanModelSSet.{u}) :=
    { obj X := ⟨X.obj, hAllCof X.obj, (hFibIff X.obj).2 X.property⟩
      map X Y := 𝟙 ((ihom X.obj).obj Y.obj)
      map_id X := by
        change (@eId V _ _ SSet.{u} SimplicialObject.instSimplicialCategorySSet.toEnrichedCategory X.obj) ≫ 𝟙 _ =
          MonoidalClosed.id X.obj
        rw [Category.comp_id]
        exact (sset_monoidalClosed_id_eq_functorHom_id X.obj).symm
      map_comp X Y Z := by
        change (@eComp V _ _ SSet.{u} SimplicialObject.instSimplicialCategorySSet.toEnrichedCategory
            X.obj Y.obj Z.obj) ≫ 𝟙 _ =
          (𝟙 _ ⊗ₘ 𝟙 _) ≫ MonoidalClosed.comp X.obj Y.obj Z.obj
        simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
        exact (sset_monoidalClosed_comp_eq_functorHom_comp X.obj Y.obj Z.obj).symm }
  exact
    { hom :=
        { app _ := ↾fun s ↦ s.comp V toKan
          naturality _ _ _ := by
            apply ConcreteCategory.hom_ext; intro s
            exact EnrichedFunctor.comp_assoc _ _ _ }
      inv :=
        { app _ := ↾fun s ↦ s.comp V ofKan
          naturality _ _ _ := by
            apply ConcreteCategory.hom_ext; intro s
            exact EnrichedFunctor.comp_assoc _ _ _ }
      hom_inv_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
        exact EnrichedFunctor.ext V (fun _ ↦ rfl) (fun _ _ ↦ by
          change ((s.map _ _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ eqToHom _ = s.map _ _
          simp)
      inv_hom_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
        exact EnrichedFunctor.ext V (fun _ ↦ rfl) (fun _ _ ↦ by
          change ((s.map _ _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ eqToHom _ = s.map _ _
          simp) }

/-- **Small localizations of `spaces.{u}` (HTT A.3.7.6 `(1) ⇒ (2)` for `K = Δ[0]`).**
Every `u`-small localization `E⁻¹ spaces.{u}` (formed via `kanBifibrantNerveIsoSpaces`) is
strictly isomorphic to `N((WithModel KanModelSSet.{u} loc.model)°)` for a left proper
combinatorial simplicial left Bousfield localization `loc` of `U KanModelSSet.{u}`, is locally
`u`-small, and admits all `u`-small colimits. -/
theorem exists_combinatorialSimplicialModel_of_smallSpacesLocalization
    (E : Set ((Δ[1] : SSet.{u + 1}) ⟶
      (letI := kanModelSSetCategory.{u}
       letI := kanModelSSetEnriched.{u}
       letI := kanQuillenForgetModel.{u}
       nerve (BifibrantCategory KanModelSSet.{u})))) [Small.{u} E] :
    letI := kanModelSSetCategory.{u}
    letI := kanModelSSetEnriched.{u}
    letI := kanQuillenForgetModel.{u}
    ∃ loc : LeftBousfieldLocalization (U KanModelSSet.{u}),
      IsCombinatorialModelCategory.{u} (U (WithModel KanModelSSet.{u} loc.model)) ∧
      IsSimplicialModelCategory.{u} (U (WithModel KanModelSSet.{u} loc.model)) ∧
      IsLeftProper (U (WithModel KanModelSSet.{u} loc.model)) ∧
      Nonempty (nerve (BifibrantCategory (WithModel KanModelSSet.{u} loc.model)) ≅
        (fullSubcategory (nerve (BifibrantCategory KanModelSSet.{u}))
          (edgeLocalObjectProperty (A := KanModelSSet.{u}) E) : SSet.{u + 1})) ∧
      IsReflectiveSubcategory (edgeLocalObjectProperty (A := KanModelSSet.{u}) E) ∧
      IsLocallySmallQuasicategory.{u, u + 1}
        (nerve (BifibrantCategory (WithModel KanModelSSet.{u} loc.model))) ∧
      PresheafAmbient.AdmitsSmallColimits.{u, u + 1}
        (nerve (BifibrantCategory (WithModel KanModelSSet.{u} loc.model))) := by
  let : Category.{u} KanModelSSet.{u} := kanModelSSetCategory.{u}
  let : EnrichedOrdinaryCategory V KanModelSSet.{u} := kanModelSSetEnriched.{u}
  let : ModelCategory (U KanModelSSet.{u}) := kanQuillenForgetModel.{u}
  let T : SimplicialTensorCotensor (C := U KanModelSSet.{u}) :=
    transportTensorCotensorToForgetEnrichment.{u, u + 1} KanModelSSet.{u}
      (simplicialSetTensorCotensor.{u} : SimplicialTensorCotensor (C := KanModelSSet.{u}))
  obtain ⟨hComb, hLP, hT⟩ := kanQuillenForgetModel_properties.{u}
  let : IsSmall.{u} (edgeMorphismProperty (A := KanModelSSet.{u}) E) :=
    isSmall_edgeMorphismProperty E
  obtain ⟨loc, hCombM, hSimpM, hLM, -, hIso, hRefl, -⟩ :=
    exists_smallBousfieldModelLocalization T hT hComb hLP
      (edgeMorphismProperty (A := KanModelSSet.{u}) E)
  have hSpacesCol : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} spaces.{u} := by
    intro K _ d
    let ePt := presheaves.pointIso.{u}
    obtain ⟨-, ⟨c, hc, hCol⟩⟩ := exists_limitAndColimitDiagrams_presheaves (d ≫ ePt.inv)
    have hCol' : IsColimitDiagram (c ≫ ePt.hom) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso ePt.hom) c).2 hCol
    exact ⟨c ≫ ePt.hom, by rw [← Category.assoc, hc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id], hCol'⟩
  have hKanCol : PresheafAmbient.AdmitsSmallColimits.{u, u + 1}
      (nerve (BifibrantCategory KanModelSSet.{u})) := by
    intro K _ d
    let iso := kanBifibrantNerveIsoSpaces.{u}
    obtain ⟨c, hc, hCol⟩ := hSpacesCol (d ≫ iso.hom)
    have : (nerve (BifibrantCategory KanModelSSet.{u})).Quasicategory :=
      bifibrantNerve_quasicategory KanModelSSet.{u} ⟨T, hT⟩
    have hCol' : IsColimitDiagram (c ≫ iso.inv) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso iso.inv) c).2 hCol
    exact ⟨c ≫ iso.inv, by rw [← Category.assoc, hc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id], hCol'⟩
  have hColM : PresheafAmbient.AdmitsSmallColimits.{u, u + 1}
      (nerve (BifibrantCategory (WithModel KanModelSSet.{u} loc.model))) :=
    admitsSmallColimits_bousfieldNerve.{u, u + 1, u} KanModelSSet.{u} loc ⟨T, hT⟩ hSimpM hKanCol
  rw [bousfieldLocalObjectProperty_edgeMorphismProperty T hT E] at hIso hRefl
  exact ⟨loc, hCombM, hSimpM, hLM, hIso, hRefl,
    isLocallySmallQuasicategory_bifibrantNerve (WithModel KanModelSSet.{u} loc.model) hSimpM,
    hColM⟩

/-- **Small localizations of projective simplicial presheaf categories `Jᵒᵖ ⥤ SSet.{u}`**:
for any small ordinary category `J`, the projective Kan–Quillen model category `Jᵒᵖ ⥤ SSet.{u}`
is left proper, combinatorial, and simplicial, so every `u`-small edge-set localization
`E⁻¹ N((Jᵒᵖ ⥤ SSet.{u})°)` is strictly isomorphic to `N((WithModel _ loc.model)°)` for a left
proper combinatorial simplicial localization `loc`. -/
theorem exists_combinatorialSimplicialModel_of_smallDiagramLocalization
    (J : Type u) [SmallCategory J] :
    letI := WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Jᵒᵖ
    letI := @transportModelToForgetEnrichment.{u, u + 1} (Jᵒᵖ ⥤ SSet.{u}) _
      (WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Jᵒᵖ)
      (projectiveKanQuillenModelCategory Jᵒᵖ)
    IsCombinatorialModelCategory.{u} (U (Jᵒᵖ ⥤ SSet.{u})) ∧
    IsLeftProper (U (Jᵒᵖ ⥤ SSet.{u})) ∧
    IsSimplicialModelCategory.{u} (U (Jᵒᵖ ⥤ SSet.{u})) ∧
    ∀ (E : Set ((Δ[1] : SSet.{u + 1}) ⟶ nerve (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}))))
      [Small.{u} E],
      ∃ loc : LeftBousfieldLocalization (U (Jᵒᵖ ⥤ SSet.{u})),
        IsCombinatorialModelCategory.{u} (U (WithModel (Jᵒᵖ ⥤ SSet.{u}) loc.model)) ∧
        IsSimplicialModelCategory.{u} (U (WithModel (Jᵒᵖ ⥤ SSet.{u}) loc.model)) ∧
        IsLeftProper (U (WithModel (Jᵒᵖ ⥤ SSet.{u}) loc.model)) ∧
        Nonempty (nerve (BifibrantCategory (WithModel (Jᵒᵖ ⥤ SSet.{u}) loc.model)) ≅
          (fullSubcategory (nerve (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u})))
            (edgeLocalObjectProperty (A := Jᵒᵖ ⥤ SSet.{u}) E) : SSet.{u + 1})) ∧
        IsReflectiveSubcategory (edgeLocalObjectProperty (A := Jᵒᵖ ⥤ SSet.{u}) E) := by
  let := WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Jᵒᵖ
  let : ModelCategory (Jᵒᵖ ⥤ SSet.{u}) := projectiveKanQuillenModelCategory Jᵒᵖ
  let : ModelCategory (U (Jᵒᵖ ⥤ SSet.{u})) :=
    transportModelToForgetEnrichment.{u, u + 1} (Jᵒᵖ ⥤ SSet.{u})
  let : IsLocallyPresentable.{u} (Jᵒᵖ ⥤ SSet.{u}) :=
    WeakExponentialLimit.Dugger.projectiveLocallyPresentable J
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := KanModelStructure.combinatorial.{u}.2.1
  have hCombOrig : IsCombinatorialModelCategory.{u} (Jᵒᵖ ⥤ SSet.{u}) :=
    IsCombinatorialModelCategory.of_rlp
      (I := projectiveGenerators Jᵒᵖ SSet.modelCategoryQuillen.I.{u})
      (J := projectiveGenerators Jᵒᵖ SSet.modelCategoryQuillen.J.{u})
      (WeakExponentialLimit.Dugger.projectiveBoundary_rlp J)
      (by
        rw [projectiveGenerators_rlp, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp])
  have hLPOrig : IsLeftProper (Jᵒᵖ ⥤ SSet.{u}) :=
    WeakExponentialLimit.Dugger.projectiveLeftProper J
  have hComb : IsCombinatorialModelCategory.{u} (U (Jᵒᵖ ⥤ SSet.{u})) :=
    isCombinatorialModelCategory_forgetEnrichment (Jᵒᵖ ⥤ SSet.{u}) hCombOrig
  have hLP : IsLeftProper (U (Jᵒᵖ ⥤ SSet.{u})) :=
    isLeftProper_forgetEnrichment (Jᵒᵖ ⥤ SSet.{u}) hLPOrig
  let T := transportTensorCotensorToForgetEnrichment.{u, u + 1} (Jᵒᵖ ⥤ SSet.{u})
    (WeakExponentialLimit.Dugger.projectivePresheafTensorCotensor Jᵒᵖ)
  have hT : T.IsModelCompatible :=
    transportTensorCotensorToForgetEnrichment_isModelCompatible (Jᵒᵖ ⥤ SSet.{u})
      (WeakExponentialLimit.Dugger.projectivePresheafTensorCotensor Jᵒᵖ)
      (WeakExponentialLimit.Dugger.projectivePresheafTensorCotensor_isModelCompatible Jᵒᵖ)
  exact ⟨hComb, hLP, ⟨T, hT⟩, fun E _ ↦
    exists_combinatorialSimplicialModel_of_smallEdgeSet T hT hComb hLP E⟩

/-- **`(1) ⇒ (2)` for presented presheaf localizations (HTT A.3.7.6 without refuted 4.2.4.4)**:
given any small simplicial set `K`, a left proper combinatorial simplicial model category `B`
presenting `printedPresheaves K` (via a categorical equivalence `printedPresheaves K ≃ N(B°)`),
and any `u`-small set `E` of edges in `N(B°)`, every ∞-category `𝒞` categorically equivalent to
the localization `E⁻¹ N(B°)` is categorically equivalent to `N((WithModel B loc.model)°)` for a
left proper combinatorial simplicial localization `loc`. -/
theorem exists_combinatorialSimplicialModel_of_presheafLocalization
    (K : SSet.{u}) (B : Type (u + 1)) [EnrichedCategory V B] [original : ModelCategory (U B)]
    (T : SimplicialTensorCotensor (C := U B)) (hT : T.IsModelCompatible)
    (hComb : IsCombinatorialModelCategory.{u} (U B)) (hL : IsLeftProper (U B))
    (_hPres : ∃ p : printedPresheaves K ⟶ nerve (BifibrantCategory B),
      SSet.categoricalEquivalences p)
    (E : Set ((Δ[1] : SSet.{u + 1}) ⟶ nerve (BifibrantCategory B))) [Small.{u} E]
    {𝒞 : SSet.{u + 1}}
    {e : 𝒞 ⟶ (fullSubcategory (nerve (BifibrantCategory B))
      (edgeLocalObjectProperty (A := B) E) : SSet.{u + 1})}
    (he : SSet.categoricalEquivalences e) :
    ∃ loc : LeftBousfieldLocalization (U B),
      IsCombinatorialModelCategory.{u} (U (WithModel B loc.model)) ∧
      IsSimplicialModelCategory.{u} (U (WithModel B loc.model)) ∧
      IsLeftProper (U (WithModel B loc.model)) ∧
      ∃ f : 𝒞 ⟶ nerve (BifibrantCategory (WithModel B loc.model)),
        SSet.categoricalEquivalences f :=
  exists_combinatorialSimplicialModel_of_smallLocalization_equiv T hT hComb hL E he

end ConcreteModels

/-! ### Section 5: Direction `(2) ⇒ (1)` via A.3.7.10 and Dugger presentations -/

section ModelToPresentable

/-- **HTT Corollary A.3.7.10 → nerve equivalence.**
Let `F ⊣ G` be a simplicial Quillen adjunction from a left proper combinatorial simplicial model
category `C` to a combinatorial simplicial model category `D` whose right derived functor is
fully faithful. Then there exists a left proper combinatorial simplicial left Bousfield
localization `loc` of `C` such that `F ⊣ G` descends to a simplicial Quillen equivalence
`WithModel C loc.model ⇄ D`, inducing a categorical equivalence between
`N((WithModel C loc.model)°)` and `N(D°)` (lifted to the common universe `max u v w`). -/
theorem exists_simplicialQuillenLocalization_nerveEquivalence
    {C : Type v} {D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
    [origC : ModelCategory (U C)] [origD : ModelCategory (U D)]
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj)
    (A : SplitUniverseQuillen.ObjectPresentation.Adjunction F G)
    (TC : SimplicialTensorCotensor (C := U C)) (TD : SimplicialTensorCotensor (C := U D))
    (hTC : TC.IsModelCompatible) (hTD : TD.IsModelCompatible)
    (hLC : IsLeftProper (U C))
    (hCombC : IsCombinatorialModelCategory.{u} (U C))
    (hCombD : IsCombinatorialModelCategory.{u} (U D))
    (hEnrAdj : ∀ (X : U C) (Z : U D), IsIso (enrichedAdjunctionHom adj X Z))
    (hRFF : q.rightDerived.Full ∧ q.rightDerived.Faithful) :
    ∃ loc : LeftBousfieldLocalization (U C),
      IsCombinatorialModelCategory.{u} (U (WithModel C loc.model)) ∧
      IsSimplicialModelCategory.{u} (U (WithModel C loc.model)) ∧
      IsLeftProper (U (WithModel C loc.model)) ∧
      ∃ f : (SSet.uliftFunctor.{max u v w, max u v}).obj
          (nerve (BifibrantCategory (WithModel C loc.model))) ⟶
          (SSet.uliftFunctor.{max u v w, max u w}).obj (nerve (BifibrantCategory D)),
        SSet.categoricalEquivalences f := by
  have hLP_C : IsLocallyPresentable.{u} (U C) := hCombC.isLocallyPresentable
  let : IsLocallyPresentable.{u} (U C) := hLP_C
  let : IsLocallyPresentable.{u} (U D) := hCombD.isLocallyPresentable
  obtain ⟨I, -, _, _, hI, -, -, -⟩ := hCombC.exists_generators
  obtain ⟨I', J', _, _, hI', hJ', -, -⟩ := hCombD.exists_generators
  have hWle0 := q.weakEquivalences_le_leftDerivedInverted
  obtain ⟨M, hcofIff, hwIff, -, ⟨K₁, hK₁s, hK₁⟩, ⟨K₂, hK₂s, hK₂⟩, hTM, hLM, qM, hEq⟩ :=
    exists_quillenAdjunctionLocalization.{u} TC TD hTC hTD hLC I hI I' J' hI' hJ' q hEnrAdj
  have hcof : modelCofibrations M = modelCofibrations origC := by
    ext X Y f; exact hcofIff f
  have hWle : modelWeakEquivalences origC ≤ modelWeakEquivalences M :=
    fun _ _ f hf ↦ (hwIff f).2 (hWle0 f hf)
  have hCombM : IsCombinatorialModelCategory.{u} (U (WithModel C M)) :=
    @IsCombinatorialModelCategory.mk (U (WithModel C M)) _ M
      hLP_C ⟨K₁, hK₁s, hK₁⟩ ⟨K₂, hK₂s, hK₂⟩
  have hSimpM : IsSimplicialModelCategory.{u} (U (WithModel C M)) := ⟨TC, hTM⟩
  obtain ⟨f, hf⟩ :=
    @exists_categoricalEquivalence_of_simplicialQuillenEquivalence_ulift.{u, v, w}
      (WithModel C M) D _ _ M origD F G adj qM A hSimpM ⟨TD, hTD⟩ (hEq hRFF)
  exact ⟨@LeftBousfieldLocalization.mk (U C) _ origC M hcof hWle, hCombM, hSimpM, hLM, f, hf⟩

/-- **Dugger presheaf presentation of every combinatorial model category (HTT A.3.6.15 → A.3.7.6).**
Every combinatorial model category `M` is right Quillen equivalent to a left proper, combinatorial,
simplicial left Bousfield localization of the projective Kan–Quillen model category
`Jᵒᵖ ⥤ SSet.{u}` on a small category `J`. -/
theorem exists_duggerPresentation_of_combinatorial
    (M : Type v) [Category.{u} M] [ModelCategory M]
    (hComb : IsCombinatorialModelCategory.{u} M) :
    letI := kanQuillenModelCategory.{u}
    letI := hComb.isLocallyPresentable
    ∃ (J : Type u) (sJ : SmallCategory J),
      letI := sJ
      let N := Jᵒᵖ ⥤ SSet.{u}
      letI : EnrichedOrdinaryCategory SSet.{u} N :=
        WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Jᵒᵖ
      ∃ (F : J × SimplexCategory ⥤ M) (m : ModelCategory N),
        letI := m
        IsCombinatorialModelCategory.{u} N ∧
        IsLeftProper N ∧
        IsSimplicialModelCategory.{u} N ∧
        cofibrations N = projectiveCofibrations Jᵒᵖ SSet.{u} ∧
        ∃ q : IsQuillenAdjunction (WeakExponentialLimit.Dugger.adjunction F),
          q.WeakEquivalenceCriterion := by
  let := kanQuillenModelCategory.{u}
  let : IsLocallyPresentable.{u} M := hComb.isLocallyPresentable
  obtain ⟨I, J₀, _, _, -, -, hI, hJ⟩ := hComb.exists_generators
  obtain ⟨J, sJ, F, m, hLP, -, hSimp, hcof, -, hIrlp, ⟨R, hRs, hRrlp⟩, q, hq⟩ :=
    WeakExponentialLimit.Dugger.exists_unconditionalDuggerPresentation hI hJ
  let := sJ
  let := m
  let : IsLocallyPresentable.{u} (Jᵒᵖ ⥤ SSet.{u}) :=
    WeakExponentialLimit.Dugger.projectiveLocallyPresentable J
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := KanModelStructure.combinatorial.{u}.2.1
  have hCombN : IsCombinatorialModelCategory.{u} (Jᵒᵖ ⥤ SSet.{u}) :=
    IsCombinatorialModelCategory.of_rlp hIrlp hRrlp
  exact ⟨J, sJ, F, m, hCombN, hLP, hSimp, hcof, q, hq⟩

/-- **Presentability transfer along simplicial Quillen equivalences**: if `C` and `D` are
simplicial model categories in the same object universe `v` joined by a simplicial Quillen
equivalence and `N(C°)` is presentable, then `N(D°)` is presentable. -/
theorem isPresentableQuasicategory_of_simplicialQuillenEquivalence
    {C D : Type v} [EnrichedCategory V C] [EnrichedCategory V D]
    [ModelCategory (U C)] [ModelCategory (U D)]
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj)
    (A : SplitUniverseQuillen.ObjectPresentation.Adjunction F G)
    (hC : IsSimplicialModelCategory.{u} (U C)) (hD : IsSimplicialModelCategory.{u} (U D))
    [q.leftDerived.IsEquivalence]
    (hPres : IsPresentableQuasicategory.{w, max u v} (nerve (BifibrantCategory C))) :
    IsPresentableQuasicategory.{w, max u v} (nerve (BifibrantCategory D)) := by
  have : (nerve (BifibrantCategory C)).Quasicategory := bifibrantNerve_quasicategory C hC
  have : (nerve (BifibrantCategory D)).Quasicategory := bifibrantNerve_quasicategory D hD
  obtain ⟨f, hf⟩ := exists_categoricalEquivalence_of_simplicialQuillenEquivalence q A hC hD
  exact hPres.of_categoricalEquivalences hf

end ModelToPresentable

end HigherToposTheory.CombinatorialModelPresentability
