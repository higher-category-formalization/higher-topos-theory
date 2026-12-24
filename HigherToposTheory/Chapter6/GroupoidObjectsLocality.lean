module

public import HigherToposTheory.Chapter5.SmallSetLocalityTransfer
public import HigherToposTheory.Chapter5.StronglySaturatedClosure
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter6.SlicePresentability

import all HigherToposTheory.Chapter6.SimplicialObjectFaceSquare
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter5.LocalizationColimits

/-!
# Small-set locality of groupoid objects (HTT Proposition 6.1.2.9)

Formalization of the small-set locality core of
[HTT Proposition 6.1.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=559)
(April 9, 2017, printed p. 541, §6.1.2) on Book `main`.

Following the printed proof of HTT Proposition 6.1.2.9 via
Proposition 6.1.2.6 / Remark 6.1.2.8 (`isGroupoidObject_iff_compl_edge_faceSquare`) and
the small-set locality parts of HTT Lemmas 5.5.4.17–5.5.4.19 (`SmallSetLocalityTransfer`; their
strong-reflectivity conclusions are not used and not formalized here):

1. `exists_small_local_set_groupoidObjects`: for any quasicategory `C` admitting `w`-small
   colimits and generated under `w`-small colimits by a `w`-small set of vertices
   (`HasSmallColimitGenerators.{u, w} C` — in particular any `κ`-accessible quasicategory via
   `exists_small_local_set_groupoidObjects_of_isKappaAccessible`), there exists a `w`-small set
   `W` of edges in `simplicialObjectCategory C` such that `groupoidObjects C` is literally the
   full subcategory of `W`-local objects (`LocalEquivalences.IsLocal W`).
2. `groupoidObjects_stronglyReflective_of_smallSetLocalization`: given the explicit hypothesis
   `HasAccessibleSmallSetLocalizations (simplicialObjectCategory C)` (a stated interface for the
   conclusions of HTT Proposition 5.5.4.15, which is not on `main`; for presentable `C` it would
   follow from HTT 5.5.3.6 and 5.5.4.15), `groupoidObjects C ⊆ simplicialObjectCategory C` is
   strongly reflective: reflective with left adjoint `L`, presentable
   (`IsPresentableQuasicategory`), with coherent unit in `stronglySaturatedClosure W`,
   accessible inclusion `IsSmallKappaContinuous (groupoidObjects C).ι κ`, small colimits, and
   exact local-equivalence characterization.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.LocalEquivalences HigherToposTheory.SmallSetLocality
open HigherToposTheory.SimplicialObjectRestriction
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

private theorem small_nerve_faceCospan :
    FunctorToTypes.Small.{w} (nerve FaceCospan.{u}) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{w} (ComposableArrows FaceCospan.{u} n)
    have hInj : Function.Injective (fun (c : ComposableArrows FaceCospan.{u} n) (i : Fin (n + 1)) ↦
        (AsSmall.down).obj (c.obj i)) := by
      intro a b h
      refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ Subsingleton.elim _ _)
      exact ULift.down_injective (congrFun h i)
    let : Finite (Fin (n + 1) → WalkingCospan) := inferInstance
    exact small_of_injective hInj

private theorem small_simplexCategoryNerve_op :
    FunctorToTypes.Small.{w} (simplexCategoryNerve.{u}).op := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    have hOp : Small.{w} ((simplexCategoryNerve.{u}) _⦋n⦌) →
        Small.{w} ((simplexCategoryNerve.{u}).op _⦋n⦌) := fun _ ↦
      small_of_injective (SSet.opObjEquiv (X := simplexCategoryNerve.{u}) (n := op ⦋n⦌)).injective
    apply hOp
    change Small.{w} (ComposableArrows (AsSmall.{u} SimplexCategory) n)
    let downArrow : ComposableArrows (AsSmall.{u} SimplexCategory) n →
        ComposableArrows SimplexCategory n :=
      fun c ↦ c ⋙ AsSmall.down
    have hInj : Function.Injective downArrow := fun _ _ h ↦ congrArg (· ⋙ AsSmall.up) h
    exact small_of_injective hInj

private theorem small_faceSquareShape :
    FunctorToTypes.Small.{w} (simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u})) :=
  smallJoin
    (fun _ ↦ small_of_injective (f := SSet.stdSimplex.objEquiv) SSet.stdSimplex.objEquiv.injective)
    small_nerve_faceCospan

private def complEdgeFaceSquareMap (n : ℕ) (i : Fin (n + 3)) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ⟶ (simplexCategoryNerve.{u}).op := by
  have hi : i ∈ ({otherVertex i}ᶜ : Finset (Fin (n + 3))) ∩ {i, otherVertex i} :=
    (compl_otherVertex_inter i).symm ▸ Finset.mem_singleton_self i
  exact squareIndexMap ({otherVertex i}ᶜ : Finset (Fin (n + 3))) {i, otherVertex i} i
    (Finset.mem_inter.1 hi).1 (Finset.mem_inter.1 hi).2 ≫
    SimplicialObjectRestriction.projection (Δ[n + 2] : SSet.{u})

private theorem complEdgeFaceSquareMap_comp {C : SSet.{u}} (U : SimplicialObjectIn C)
    (n : ℕ) (i : Fin (n + 3)) :
    complEdgeFaceSquareMap n i ≫ U =
      faceSquareDiagram U ({otherVertex i}ᶜ : Finset (Fin (n + 3))) {i, otherVertex i} i
        (compl_otherVertex_inter i) := by
  unfold complEdgeFaceSquareMap faceSquareDiagram SimplicialObjectRestriction.diagram
  rw [Category.assoc]

private theorem simplicialObjectVertexEquiv_eq_symm (C : SSet.{u})
    (x : (simplicialObjectCategory C) _⦋0⦌) :
    simplicialObjectVertexEquiv C x =
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op C).symm x :=
  rfl

/-- **Small-set locality core of HTT Proposition 6.1.2.9 (`Gpd(C)` is `W`-local).**
Let `C` be a quasicategory admitting `w`-small colimits with a `w`-small colimit-generating set of
vertices (`HasSmallColimitGenerators.{u, w} C`). Then there exists a `w`-small set `W` of edges
in `simplicialObjectCategory C` (`C^{Δᵒᵖ}`) such that `groupoidObjects C` (`Gpd(C)`) is literally
the full subcategory of `W`-local objects. -/
theorem exists_small_local_set_groupoidObjects {C : SSet.{u}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C)
    (hGen : HasSmallColimitGenerators.{u, w} C) :
    ∃ W : Set ((Δ[1] : SSet.{u}) ⟶ simplicialObjectCategory C),
      Small.{w} W ∧
      groupoidObjectProperty C =
        (fun X ↦ LocalEquivalences.IsLocal W (SSet.HomotopyCategory.objEquiv X)) ∧
      groupoidObjects C =
        fullSubcategory (simplicialObjectCategory C)
          (fun X ↦ LocalEquivalences.IsLocal W (SSet.HomotopyCategory.objEquiv X)) := by
  let : FunctorToTypes.Small.{w} (nerve FaceCospan.{u}) := small_nerve_faceCospan
  let : FunctorToTypes.Small.{w} (simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u})) :=
    small_faceSquareShape
  let : FunctorToTypes.Small.{w} (simplexCategoryNerve.{u}).op := small_simplexCategoryNerve_op
  let : (simplicialObjectCategory C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}))).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  -- Step 1 (locality part of HTT Lemma 5.5.4.19): obtain a `w`-small set `S₀` of edges in `Fun(Δ⁰ ⋆ N(FaceCospan), C)`
  -- whose local objects are precisely the pullback squares (`IsLimitDiagram`).
  obtain ⟨S₀, hS₀small, hS₀⟩ := exists_small_local_set_limitConeObjects.{u, w}
    (K := nerve FaceCospan.{u}) hC hGen
  let : Small.{w} S₀ := hS₀small
  -- Step 2 (left adjoints via HTT Proposition 4.3.3.7 + locality part of Lemma 5.5.4.17): for each face–edge index `⟨n, i⟩`, take a
  -- left Kan extension left adjoint `L ⟨n, i⟩ ⊣ (pre (complEdgeFaceSquareMap n i)).app C` and
  -- push `S₀` forward into `simplicialObjectCategory C`.
  let ι := Σ n : ℕ, Fin (n + 3)
  have hAdj_exists (idx : ι) :
      ∃ L : (ihom (simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}))).obj C ⟶
          simplicialObjectCategory C,
        IsQuasicategoryLeftAdjoint L ((pre (complEdgeFaceSquareMap idx.1 idx.2)).app C) :=
    exists_leftKanExtension_leftAdjoint_of_admitsSmallColimits.{u, w}
      (complEdgeFaceSquareMap idx.1 idx.2) hC
  choose L hL using hAdj_exists
  let Wfam : ι → Set ((Δ[1] : SSet.{u}) ⟶ simplicialObjectCategory C) :=
    fun idx ↦ (· ≫ L idx) '' S₀
  let W : Set ((Δ[1] : SSet.{u}) ⟶ simplicialObjectCategory C) := ⋃ idx, Wfam idx
  have hSmallι : Small.{w} ι := inferInstance
  have hSmallFam (idx : ι) : Small.{w} (Wfam idx) := small_postcomp_image (L idx) S₀
  -- Step 3 (locality part of HTT Lemma 5.5.4.18 + Remark 6.1.2.8): compare `groupoidObjectProperty C` with
  -- `W`-locality vertex by vertex.
  have hProp : groupoidObjectProperty C =
      (fun X ↦ LocalEquivalences.IsLocal W (SSet.HomotopyCategory.objEquiv X)) := by
    funext X
    apply propext
    let x := SSet.HomotopyCategory.objEquiv X
    let U := simplicialObjectVertexEquiv C x
    change IsGroupoidObject U ↔ LocalEquivalences.IsLocal W x
    rw [isGroupoidObject_iff_compl_edge_faceSquare, ← isLocal_iUnion_iff Wfam x]
    constructor
    · intro hU ⟨n, i⟩
      rw [← isLocal_rightAdjoint_iff (hL ⟨n, i⟩) S₀ x]
      have hPre : ((pre (complEdgeFaceSquareMap n i)).app C).app (op ⦋0⦌) x =
          functionSpaceVertexEquiv _ C (complEdgeFaceSquareMap n i ≫ U) := by
        have hx : x = functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op C U :=
          (Equiv.apply_symm_apply _ x).symm
        rw [hx, functionSpaceVertexEquiv_pre]
      rw [hPre, complEdgeFaceSquareMap_comp]
      exact (hS₀ _).1 (hU n i)
    · intro hLoc n i
      have hidx := hLoc ⟨n, i⟩
      rw [← isLocal_rightAdjoint_iff (hL ⟨n, i⟩) S₀ x] at hidx
      have hPre : ((pre (complEdgeFaceSquareMap n i)).app C).app (op ⦋0⦌) x =
          functionSpaceVertexEquiv _ C (complEdgeFaceSquareMap n i ≫ U) := by
        have hx : x = functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op C U :=
          (Equiv.apply_symm_apply _ x).symm
        rw [hx, functionSpaceVertexEquiv_pre]
      rw [hPre, complEdgeFaceSquareMap_comp] at hidx
      exact (hS₀ _).2 hidx
  refine ⟨W, small_iUnion_edges Wfam, hProp, ?_⟩
  unfold groupoidObjects
  rw [hProp]

/-- Specialization of `exists_small_local_set_groupoidObjects` to any `κ`-accessible quasicategory
admitting small colimits (`IsKappaAccessibleQuasicategory`). -/
theorem exists_small_local_set_groupoidObjects_of_isKappaAccessible {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hAcc : IsKappaAccessibleQuasicategory.{u, v, w} C κ)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) :
    ∃ W : Set ((Δ[1] : SSet.{u}) ⟶ simplicialObjectCategory C),
      Small.{w} W ∧
      groupoidObjectProperty C =
        (fun X ↦ LocalEquivalences.IsLocal W (SSet.HomotopyCategory.objEquiv X)) ∧
      groupoidObjects C =
        fullSubcategory (simplicialObjectCategory C)
          (fun X ↦ LocalEquivalences.IsLocal W (SSet.HomotopyCategory.objEquiv X)) :=
  exists_small_local_set_groupoidObjects hC
    (HasSmallColimitGenerators.of_isKappaAccessibleQuasicategory hAcc)

/-- Explicit hypothesis interface for the conclusions of HTT Proposition 5.5.4.15 on an ambient
quasicategory `B` (5.5.4.15 itself is not on `main`). For every `w`-small set `S` of edges, the
full subcategory `D` of `S`-local objects
* is reflective, with left adjoint `L` (clause (1));
* is presentable at smallness universe `w` (`IsPresentableQuasicategory`, clause (2));
* has a unit whose components lie in the strongly saturated closure of `S`, and the edges in
  that closure are exactly the `S`-local equivalences and exactly the edges inverted by `L`
  (clauses (3) and (4));
* has an accessible inclusion (`IsSmallKappaContinuous`), as recorded in the proof of 5.5.4.15.

For presentable `B` HTT proves all of this; this statement is used only as a hypothesis. -/
@[expose]
def HasAccessibleSmallSetLocalizations (B : SSet.{u}) [B.Quasicategory] : Prop :=
  ∀ (S : Set ((Δ[1] : SSet.{u}) ⟶ B)), Small.{w} S →
    let P : ObjectProperty B.HomotopyCategory :=
      fun X ↦ LocalEquivalences.IsLocal S (SSet.HomotopyCategory.objEquiv X)
    let D : SSet.{u} := (fullSubcategory B P : SSet.{u})
    ∃ (L : B ⟶ D),
      IsQuasicategoryLeftAdjoint L (fullSubcategory B P).ι ∧
      IsPresentableQuasicategory.{w, u} D ∧
      (∃ η : AdjunctionUnitTransformation L (fullSubcategory B P).ι,
        η.IsUnit ∧ ∀ x : B _⦋0⦌,
          SSet.yonedaEquiv.symm (η.component x).edge ∈ stronglySaturatedClosure.{u, w} S) ∧
      (∃ κ : Cardinal.{w}, IsSmallKappaContinuous.{u, w, w} (fullSubcategory B P).ι κ) ∧
      ∀ f : (Δ[1] : SSet.{u}) ⟶ B,
        (IsLocalEquivalence S f ↔ f ∈ stronglySaturatedClosure.{u, w} S) ∧
          (f ∈ stronglySaturatedClosure.{u, w} S ↔ IsEquivalenceEdge (f ≫ L))

/-- **HTT Proposition 6.1.2.9, conditional on the explicit hypothesis
`HasAccessibleSmallSetLocalizations`.**
Let `C` be a quasicategory admitting `w`-small colimits with `w`-small colimit generators (in
particular any presentable `∞`-category). Assume `HasAccessibleSmallSetLocalizations` for
`simplicialObjectCategory C` (the conclusions of HTT Proposition 5.5.4.15, which is not on
`main`; for presentable `C` they would follow from HTT 5.5.3.6 and 5.5.4.15). Then the full
subcategory `groupoidObjects C ⊆ simplicialObjectCategory C` is strongly reflective: it is
reflective with a left adjoint `L`, presentable (`IsPresentableQuasicategory`), admits `w`-small
colimits, its inclusion is accessible (`IsSmallKappaContinuous`), and it is the `W`-local
subcategory for a `w`-small set `W` of edges whose strongly saturated closure coincides with the
`L`-equivalences. -/
theorem groupoidObjects_stronglyReflective_of_smallSetLocalization {C : SSet.{u}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C)
    (hGen : HasSmallColimitGenerators.{u, w} C)
    (hLoc : letI : (simplicialObjectCategory C).Quasicategory :=
        functorSimplicialSet_quasicategory _ _
      HasAccessibleSmallSetLocalizations.{u, w} (simplicialObjectCategory C)) :
    letI : (simplicialObjectCategory C).Quasicategory := functorSimplicialSet_quasicategory _ _
    IsReflectiveSubcategory (groupoidObjectProperty C) ∧
    IsPresentableQuasicategory.{w, u} (groupoidObjects C : SSet.{u}) ∧
    PresheafAmbient.AdmitsSmallColimits.{w, u} (groupoidObjects C : SSet.{u}) ∧
    ∃ (W : Set ((Δ[1] : SSet.{u}) ⟶ simplicialObjectCategory C)),
      Small.{w} W ∧
      groupoidObjectProperty C =
        (fun X ↦ LocalEquivalences.IsLocal W (SSet.HomotopyCategory.objEquiv X)) ∧
      ∃ (L : simplicialObjectCategory C ⟶ (groupoidObjects C : SSet.{u})),
        IsQuasicategoryLeftAdjoint L (groupoidObjects C).ι ∧
        (∃ η : AdjunctionUnitTransformation L (groupoidObjects C).ι,
          η.IsUnit ∧ ∀ x : (simplicialObjectCategory C) _⦋0⦌,
            SSet.yonedaEquiv.symm (η.component x).edge ∈ stronglySaturatedClosure.{u, w} W) ∧
        (∃ κ : Cardinal.{w}, IsSmallKappaContinuous.{u, w, w} (groupoidObjects C).ι κ) ∧
        ∀ f : (Δ[1] : SSet.{u}) ⟶ simplicialObjectCategory C,
          (IsLocalEquivalence W f ↔ f ∈ stronglySaturatedClosure.{u, w} W) ∧
            (f ∈ stronglySaturatedClosure.{u, w} W ↔ IsEquivalenceEdge (f ≫ L)) := by
  let : (simplicialObjectCategory C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (groupoidObjects C : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory (groupoidObjectProperty C)
  obtain ⟨W, hWsmall, hProp, hSub⟩ := exists_small_local_set_groupoidObjects.{u, w} hC hGen
  obtain ⟨L₀, hAdj₀, hPres₀, hη₀, hAcc₀, hEqv₀⟩ := hLoc W hWsmall
  have hTransport : ∀ (P : ObjectProperty (simplicialObjectCategory C).HomotopyCategory)
      (hP : P = groupoidObjectProperty C),
      (∃ (L : simplicialObjectCategory C ⟶ (fullSubcategory (simplicialObjectCategory C) P : SSet.{u})),
        IsQuasicategoryLeftAdjoint L (fullSubcategory (simplicialObjectCategory C) P).ι ∧
        IsPresentableQuasicategory.{w, u} (fullSubcategory (simplicialObjectCategory C) P : SSet.{u}) ∧
        (∃ η : AdjunctionUnitTransformation L (fullSubcategory (simplicialObjectCategory C) P).ι,
          η.IsUnit ∧ ∀ x : (simplicialObjectCategory C) _⦋0⦌,
            SSet.yonedaEquiv.symm (η.component x).edge ∈ stronglySaturatedClosure.{u, w} W) ∧
        (∃ κ : Cardinal.{w},
          IsSmallKappaContinuous.{u, w, w} (fullSubcategory (simplicialObjectCategory C) P).ι κ) ∧
        ∀ f : (Δ[1] : SSet.{u}) ⟶ simplicialObjectCategory C,
          (IsLocalEquivalence W f ↔ f ∈ stronglySaturatedClosure.{u, w} W) ∧
            (f ∈ stronglySaturatedClosure.{u, w} W ↔ IsEquivalenceEdge (f ≫ L))) →
      ∃ (L : simplicialObjectCategory C ⟶ (groupoidObjects C : SSet.{u})),
        IsQuasicategoryLeftAdjoint L (groupoidObjects C).ι ∧
        IsPresentableQuasicategory.{w, u} (groupoidObjects C : SSet.{u}) ∧
        (∃ η : AdjunctionUnitTransformation L (groupoidObjects C).ι,
          η.IsUnit ∧ ∀ x : (simplicialObjectCategory C) _⦋0⦌,
            SSet.yonedaEquiv.symm (η.component x).edge ∈ stronglySaturatedClosure.{u, w} W) ∧
        (∃ κ : Cardinal.{w}, IsSmallKappaContinuous.{u, w, w} (groupoidObjects C).ι κ) ∧
        ∀ f : (Δ[1] : SSet.{u}) ⟶ simplicialObjectCategory C,
          (IsLocalEquivalence W f ↔ f ∈ stronglySaturatedClosure.{u, w} W) ∧
            (f ∈ stronglySaturatedClosure.{u, w} W ↔ IsEquivalenceEdge (f ≫ L)) := by
    rintro P rfl h
    exact h
  obtain ⟨L, hAdj, hPres, hη, hAcc, hEqv⟩ :=
    hTransport _ hProp.symm ⟨L₀, hAdj₀, hPres₀, hη₀, hAcc₀, hEqv₀⟩
  have hRefl : IsReflectiveSubcategory (groupoidObjectProperty C) := ⟨L, hAdj⟩
  have hColimAmb : PresheafAmbient.AdmitsSmallColimits.{w, u} (simplicialObjectCategory C) := by
    intro K hK d
    obtain ⟨c, hc, hcol⟩ := exists_colimitDiagram_functorSimplicialSet
      (S := (simplexCategoryNerve.{u}).op) (D := C) d (fun a ↦ @hC K hK (d ≫ evalAtVertex a C))
    exact ⟨c, hc, hcol⟩
  have hColimGpd : PresheafAmbient.AdmitsSmallColimits.{w, u} (groupoidObjects C : SSet.{u}) := by
    intro K hK d
    have hLocF : IsLocalizationFunctor L :=
      ⟨(groupoidObjects C).ι, hAdj, isFullyFaithful_fullSubcategory_ι (groupoidObjectProperty C)⟩
    exact hLocF.hasColimitsOfShape (fun p ↦ @hColimAmb K hK p) d
  exact ⟨hRefl, hPres, hColimGpd, W, hWsmall, hProp, L, hAdj, hη, hAcc, hEqv⟩

end

end HigherToposTheory
