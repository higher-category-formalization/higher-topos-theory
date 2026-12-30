module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafCompactness
public import HigherToposTheory.Chapter5.CompactObjectRetracts
public import HigherToposTheory.Chapter5.CompactSmallColimits
public import HigherToposTheory.Chapter5.IdempotentCompleteness
public import HigherToposTheory.Chapter5.KappaClosed
public import HigherToposTheory.Chapter5.PresheafPresentability
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction

import HigherToposTheory.Chapter4.ColimitSectionCriterion
import HigherToposTheory.Chapter4.RetractInnerAnodyne
import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import HigherToposTheory.Chapter4.StrongRetractionColimit
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CompactIndIdempotentCompletion
import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.LocalizationMorphismColimits
import HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter5.SmallFilteredIdempotentCompleteness
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.SlicePresentability
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Compact objects in presheaf ∞-categories and left adjoints to Yoneda

Formalization of:

- **HTT Proposition 5.3.4.17** (April 9, 2017, printed p. 402, PDF p. 420):
  for a small simplicial set `C : SSet.{u}` and a `u`-small regular cardinal `κ`,
  `κ`-compactness of a presheaf `X : (printedPresheaves C) _⦋0⦌` holds precisely
  when `X` arises as a homotopy-category retract of a colimit of
  `L.map p ≫ printedYonedaEmbedding C` for some `κ`-small diagram `p : K ⟶ C`
  (`isKappaCompactObject_printedPresheaves_iff`).
- **HTT Proposition 5.3.4.18** (April 9, 2017, printed pp. 402–403, PDF pp. 420–421):
  for a small idempotent-complete quasicategory `C : SSet.{u}` and a `u`-small regular
  cardinal `κ`, `IsKappaClosed C κ` holds precisely when the corestricted Yoneda
  embedding `printedYonedaToKappaCompact C hκ : L.obj C ⟶ P_κ(C)` into
  `presheafKappaCompactObjects C κ` has a left adjoint
  (`isKappaClosed_iff_exists_leftAdjoint_printedYonedaToKappaCompact`).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Cardinal CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "HG" => SimplicialGeometricHomotopyCategory
local notation "L_H" => toSimplicialGeometricHomotopyCategory
local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-! ### Section 1: `P_κ(C)` and the corestricted Yoneda embedding -/

/-- The full subcategory `P_κ(C) ⊆ printedPresheaves C` spanned by the `κ`-compact objects. -/
abbrev presheafKappaCompactObjects (C : SSet.{u}) (κ : Cardinal.{u}) :
    (printedPresheaves C).Subcomplex :=
  kappaCompactObjectSubcategory.{u + 1, u, u} (printedPresheaves C) κ

/-- For every small simplicial set `C : SSet.{u}` and `u`-small regular cardinal `κ`,
`printedPresheaves C` has all `u`-small `κ`-filtered colimits. -/
theorem hasSmallKappaFilteredColimits_printedPresheaves_of_regular (C : SSet.{u}) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) :
    HasSmallKappaFilteredColimits.{u + 1, u, u} (printedPresheaves C) κ :=
  ⟨inferInstance, hκ, fun {_} _ _ d ↦ admitsSmallColimits_printedPresheaves C d⟩

/-- The Yoneda embedding `L.obj C ⟶ P_κ(C)` corestricted to the full subcategory of
`κ`-compact presheaves. -/
def printedYonedaToKappaCompact (C : SSet.{u}) {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ (presheafKappaCompactObjects C κ : SSet.{u + 1}) :=
  Subcomplex.lift (printedYonedaEmbedding C)
    (range_le_fullSubcategory_of_vertices _ _ fun a ↦
      isKappaCompactObject_printedYonedaVertex hκ a.down)

@[reassoc (attr := simp)]
theorem printedYonedaToKappaCompact_ι (C : SSet.{u}) {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    printedYonedaToKappaCompact C hκ ≫ (presheafKappaCompactObjects C κ).ι =
      printedYonedaEmbedding C :=
  Subcomplex.lift_ι _ _

private theorem hasSimplicialHomotopyInverse_of_comp_isIso {X Y Z : SSet.{u + 1}}
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex] (a : X ⟶ Y) (b : Y ⟶ Z) [IsIso b]
    (hab : HasSimplicialHomotopyInverse (a ≫ b)) : HasSimplicialHomotopyInverse a :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan a).1
    (categoricalEquivalences.of_postcomp a b (categoricalEquivalences.of_isIso b)
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan (a ≫ b)).2 hab))

set_option backward.isDefEq.respectTransparency false in
/-- The corestricted Yoneda embedding `L.obj C ⟶ P_κ(C)` is fully faithful whenever `C` is a
quasicategory. -/
theorem printedYonedaToKappaCompact_isFullyFaithful (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    SimplicialMap.IsFullyFaithful (printedYonedaToKappaCompact C hκ) := by
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C
  let : U.Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let f := printedYonedaToKappaCompact C hκ
  let i := (presheafKappaCompactObjects C κ).ι
  have hfi : SimplicialMap.IsFullyFaithful (f ≫ i) :=
    (printedYonedaToKappaCompact_ι C hκ).symm ▸ printedYonedaEmbedding_isFullyFaithful C
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
    _).2
  intro x y
  let f₁ := LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y
  let i₁ := LeanFormalizations.Quasicategories.rightMappingSpaceMap i
    (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  let : IsIso i₁ := isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (i.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) (i.app (op ⦋0⦌) (f.app (op ⦋0⦌) y))
  have hm := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
    (f ≫ i)).1 hfi x y
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at hm
  exact hasSimplicialHomotopyInverse_of_comp_isIso f₁ i₁ hm

/-! ### Section 2: HTT Proposition 5.3.4.17 — compact objects of `printedPresheaves C` -/

private theorem hasCardinalLT_ulift_N_iff {X : SSet.{u}} {κ : Cardinal.{u}} :
    HasCardinalLT ((SSet.uliftFunctor.{u + 1, u}).obj X).N κ ↔ HasCardinalLT X.N κ := by
  constructor
  · intro hLift
    refine hLift.of_injective
      (fun x : X.N ↦ SSet.N.mk (ULift.up x.simplex) (by
        intro hdeg
        rcases hdeg with ⟨m, hm, f, y, hy⟩
        exact x.nonDegenerate ⟨m, hm, f, y.down, congrArg ULift.down hy⟩)) ?_
    intro x y h
    obtain ⟨n, x, rfl⟩ := x.mk_surjective
    obtain ⟨m, y, rfl⟩ := y.mk_surjective
    have hdim : n = m :=
      congrArg (fun z : ((SSet.uliftFunctor.{u + 1, u}).obj X).N ↦ z.dim) h
    subst hdim
    have hs := congrArg SSet.N.toS h
    dsimp only at hs
    have hEq := (SSet.S.ext_iff _ _).1 hs
    exact (SSet.N.ext_iff _ _).2 (congrArg SSet.S.mk (ULift.up.inj hEq))
  · intro hX
    refine hX.of_injective
      (fun x : ((SSet.uliftFunctor.{u + 1, u}).obj X).N ↦ SSet.N.mk x.simplex.down (by
        intro hdeg
        rcases hdeg with ⟨m, hm, f, y, hy⟩
        exact x.nonDegenerate ⟨m, hm, f, ULift.up y, congrArg ULift.up hy⟩)) ?_
    intro x y h
    obtain ⟨n, x, rfl⟩ := x.mk_surjective
    obtain ⟨m, y, rfl⟩ := y.mk_surjective
    have hdim : n = m := congrArg (fun z : X.N ↦ z.dim) h
    subst hdim
    have hs := congrArg SSet.N.toS h
    dsimp only at hs
    have hEq : x.val.down = y.val.down := (SSet.S.ext_iff _ _).1 hs
    exact (SSet.N.ext_iff _ _).2 (congrArg SSet.S.mk (ULift.down_injective hEq))

private theorem hasCardinalLT_obj_of_nonDegenerate {L : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hL : HasCardinalLT L.N κ) (d : SimplexCategoryᵒᵖ) :
    HasCardinalLT (L.obj d) κ := by
  let : Fact κ.IsRegular := ⟨hκ⟩
  rcases d with ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let Code := Σ m : Fin (n + 1), (⦋n⦌ ⟶ ⦋m.val⦌) × L.nonDegenerate m.val
    have hFinIdx : HasCardinalLT (Fin (n + 1)) κ :=
      hasCardinalLT_of_finite _ _ hκ.aleph0_le
    have hFiber (m : Fin (n + 1)) :
        HasCardinalLT ((⦋n⦌ ⟶ ⦋m.val⦌) × L.nonDegenerate m.val) κ := by
      let : Finite (⦋n⦌ ⟶ ⦋m.val⦌) :=
        Finite.of_injective
          (fun f : ⦋n⦌ ⟶ ⦋m.val⦌ ↦ (f.toOrderHom : Fin (n + 1) → Fin (m.val + 1)))
          (fun _ _ h ↦ by ext i; exact congrArg Fin.val (congrFun h i))
      have hHom : HasCardinalLT (⦋n⦌ ⟶ ⦋m.val⦌) κ :=
        hasCardinalLT_of_finite _ _ hκ.aleph0_le
      have hND : HasCardinalLT (L.nonDegenerate m.val) κ :=
        hL.of_injective (fun y ↦ SSet.N.mk y.val y.property) (fun _ _ h ↦
          Subtype.ext ((SSet.S.ext_iff _ _).1 (congrArg SSet.N.toS h)))
      exact (hasCardinalLT_sigma (fun _ : ⦋n⦌ ⟶ ⦋m.val⦌ ↦ L.nonDegenerate m.val) κ hHom
        (fun _ ↦ hND)).of_injective (fun p ↦ ⟨p.1, p.2⟩) (fun p₁ p₂ h ↦ by
          cases p₁; cases p₂; cases h; rfl)
    have hCode : HasCardinalLT Code κ := hasCardinalLT_sigma _ κ hFinIdx hFiber
    have hex : ∀ x : L _⦋n⦌, ∃ c : Code, L.map c.2.1.op c.2.2.val = x := by
      intro x
      obtain ⟨m, f, _, y, rfl⟩ := L.exists_nonDegenerate x
      exact ⟨⟨⟨m, Nat.lt_succ_of_le (SimplexCategory.len_le_of_epi f)⟩, f, y⟩, rfl⟩
    choose code hrec using hex
    refine hCode.of_injective code ?_
    intro x₁ x₂ h
    rw [← hrec x₁, ← hrec x₂, h]

private theorem exists_small_model_diagram {C : SSet.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) {L : SSet.{u + 1}} (hL : IsKappaSmall L κ)
    (g : L ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C) :
    ∃ (K : SSet.{u}) (_ : IsKappaSmall K κ) (p : K ⟶ C)
      (e : (SSet.uliftFunctor.{u + 1, u}).obj K ≅ L),
      e.hom ≫ g = (SSet.uliftFunctor.{u + 1, u}).map p := by
  have hEmb (d : SimplexCategoryᵒᵖ) : ∃ ι : L.obj d → κ.out, Function.Injective ι := by
    have hCard := hasCardinalLT_obj_of_nonDegenerate hκ hL d
    have hCardLift : HasCardinalLT (L.obj d) (Cardinal.lift.{u + 1} κ) :=
      (hasCardinalLT_lift_iff (L.obj d) κ).2 hCard
    have hLe : Cardinal.mk (L.obj d) ≤ Cardinal.mk (ULift.{u + 1} κ.out) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_out]
      exact ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hCardLift).le
    obtain ⟨⟨ι, hι⟩⟩ := (Cardinal.le_def (L.obj d) (ULift.{u + 1} κ.out)).1 hLe
    exact ⟨fun x ↦ (ι x).down, ULift.down_injective.comp hι⟩
  choose ι hι using hEmb
  let eqv (d : SimplexCategoryᵒᵖ) : L.obj d ≃ Set.range (ι d) := Equiv.ofInjective (ι d) (hι d)
  let K : SSet.{u} :=
    { obj := fun d ↦ Set.range (ι d)
      map := fun {d e} φ ↦ TypeCat.ofHom fun x ↦ eqv e (L.map φ ((eqv d).symm x))
      map_id := fun d ↦ by ext x; simp [eqv]
      map_comp := fun φ ψ ↦ by ext x; simp [eqv] }
  let eIso : (SSet.uliftFunctor.{u + 1, u}).obj K ≅ L :=
    NatIso.ofComponents (fun d ↦ (Equiv.ulift.trans (eqv d).symm).toIso) (by
      intro d e φ
      ext x
      change (eqv e).symm (eqv e (L.map φ ((eqv d).symm x.down))) =
        L.map φ ((eqv d).symm x.down)
      exact (eqv e).symm_apply_apply _)
  have hKCard : IsKappaSmall K κ :=
    hasCardinalLT_ulift_N_iff.1 (hasCardinalLT_nonDegenerate_of_epi eIso.inv hL)
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  let p : K ⟶ C := ff.preimage (eIso.hom ≫ g)
  exact ⟨K, hKCard, p, eIso, (ff.map_preimage (eIso.hom ≫ g)).symm⟩

private theorem small_smallSubcomplex {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (κ : Cardinal.{u}) : Small.{u} (SmallSubcomplex K κ) := by
  let : ∀ n : ℕ, Small.{u} (Set (K _⦋n⦌)) := fun n ↦
    small_of_injective (f := fun s : Set (K _⦋n⦌) ↦ (equivShrink (K _⦋n⦌)) '' s)
      (Set.image_injective.2 (equivShrink (K _⦋n⦌)).injective)
  have hSub : Small.{u} K.Subcomplex :=
    small_of_injective (f := fun (S : K.Subcomplex) (n : ℕ) ↦ (S.obj (op ⦋n⦌) : Set (K _⦋n⦌)))
      (fun S₁ S₂ h ↦ by
        apply le_antisymm
        · rintro ⟨d⟩ x hx
          induction d using SimplexCategory.rec with
          | _ n => exact (congrFun h n).le hx
        · rintro ⟨d⟩ x hx
          induction d using SimplexCategory.rec with
          | _ n => exact (congrFun h n).ge hx)
  exact small_of_injective Subtype.val_injective

private theorem small_nerve_smallSubcomplex {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (κ : Cardinal.{u}) : FunctorToTypes.Small.{u} (nerve (SmallSubcomplex K κ)) := by
  let : Small.{u} (SmallSubcomplex K κ) := small_smallSubcomplex κ
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    exact small_of_injective
      (f := fun (c : (nerve (SmallSubcomplex K κ)) _⦋n⦌) (i : Fin (n + 1)) ↦ c.obj i)
      (fun _ _ h ↦ ComposableArrows.ext (fun i ↦ congrFun h i) (by subsingleton))

private theorem simplicialUndercategoryProjection_app_symm {K C : SSet.{u + 1}} (p : K ⟶ C)
    (c : { f : simplicialJoin K Δ[0] ⟶ C // simplicialJoinInl K Δ[0] ≫ f = p }) :
    (simplicialUndercategoryProjection p).app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv p).symm c) = colimitConeApex c.1 := by
  have h1 : SSet.yonedaEquiv.symm ((simplicialUndercategoryProjection p).app (op ⦋0⦌)
      ((simplicialUndercategoryVertexEquiv p).symm c)) =
      simplicialRightConePoint.app K ≫ c.1 := by
    rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryVertexEquiv_symm_apply,
      simplicialUndercategoryProjection_homEquiv]
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rfl
  exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm.trans (congrArg SSet.yonedaEquiv h1)

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.3.4.17** (printed p. 402, PDF p. 420).
For a small simplicial set `C : SSet.{u}` and a `u`-small regular cardinal `κ`,
`κ`-compactness of `X` in `printedPresheaves C` holds precisely when some `κ`-small
diagram `p : K ⟶ C` has a colimit cone `q` for `L.map p ≫ printedYonedaEmbedding C` in
`printedPresheaves C` with `X` a homotopy-category retract of `colimitConeApex q`. -/
theorem isKappaCompactObject_printedPresheaves_iff (C : SSet.{u}) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (X : (printedPresheaves C) _⦋0⦌) :
    IsKappaCompactObject.{u + 1, u, u} κ X ↔
      ∃ (K : SSet.{u}) (_ : IsKappaSmall K κ) (p : K ⟶ C)
        (q : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶ printedPresheaves C),
        simplicialRightConeDiagram.app _ ≫ q =
          (SSet.uliftFunctor.{u + 1, u}).map p ≫ printedYonedaEmbedding C ∧
          IsColimitDiagram q ∧
          Nonempty (Retract (SSet.HomotopyCategory.mk X)
            (SSet.HomotopyCategory.mk (colimitConeApex q))) := by
  let P := printedPresheaves C
  have hCol : HasSmallKappaFilteredColimits.{u + 1, u, u} P κ :=
    hasSmallKappaFilteredColimits_printedPresheaves_of_regular C hκ
  constructor
  · intro hX
    let K := printedYonedaDensityIndex C X
    let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall C X
    let p := printedYonedaDensityDiagram C X
    let F := DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily K κ)
    have hAdmits : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} P :=
      admitsSmallColimits_printedPresheaves C
    have hStageEx (I : SmallSubcomplex K κ) :
        ∃ q : simplicialRightCone (F.obj I).left ⟶ P,
          simplicialRightConeDiagram.app (F.obj I).left ≫ q = (F.obj I).hom ≫ p ∧
            IsColimitDiagram q := by
      let : FunctorToTypes.Small.{u} (F.obj I).left :=
        fun _ ↦ small_of_injective Subtype.val_injective
      exact hAdmits ((F.obj I).hom ≫ p)
    choose qStage hqBase hqCol using hStageEx
    obtain ⟨r, hrPrefix, hrCone⟩ :=
      DiagramDecomposition.exists_decomposition_extension F p qStage hqBase hqCol
    have hrStageCol (I : SmallSubcomplex K κ) :
        IsColimitDiagram (DiagramDecomposition.coneMap F I ≫ r) := by
      rw [hrCone I]
      exact hqCol I
    let d : nerve (SmallSubcomplex K κ) ⟶ P := DiagramDecomposition.nerveInclusion F ≫ r
    have hApexDens :
        (simplicialUndercategoryProjection p).app (op ⦋0⦌)
          ((simplicialUndercategoryVertexEquiv p).symm
            ⟨printedYonedaDensityCone C X, printedYonedaDensityCone_diagram C X⟩) = X := by
      rw [simplicialUndercategoryProjection_app_symm]
      exact (congrArg SSet.yonedaEquiv (printedYonedaDensityCone_apex C X)).trans
        (SSet.yonedaEquiv_const X)
    have hInitDens :
        SimplicialMap.IsHInitial
          ((simplicialUndercategoryVertexEquiv p).symm
            ⟨printedYonedaDensityCone C X, printedYonedaDensityCone_diagram C X⟩) := by
      rw [← isInfinityColimit_iff_isHInitial, isInfinityColimit_iff_isColimitDiagram,
        Equiv.apply_symm_apply]
      exact isColimitDiagram_printedYonedaDensityCone C X
    obtain ⟨hnd, hdeg⟩ := smallSubcomplexFamily_simplexLiftConditions K hκ
    obtain ⟨cVert, hcApex, hcInit⟩ :=
      (DiagramDecomposition.exists_colimit_at_iff_of_simplexLiftConditions F p r hrPrefix
        hrStageCol hnd hdeg X).1 ⟨_, hApexDens, hInitDens⟩
    let cPair := simplicialUndercategoryVertexEquiv d cVert
    let c : simplicialRightCone (nerve (SmallSubcomplex K κ)) ⟶ P := cPair.1
    have hcBase : simplicialRightConeDiagram.app (nerve (SmallSubcomplex K κ)) ≫ c = d := cPair.2
    have hcCol : IsColimitDiagram c :=
      (isInfinityColimit_iff_isColimitDiagram d cVert).1
        ((isInfinityColimit_iff_isHInitial d cVert).2 hcInit)
    have hcApexEq : colimitConeApex c = X := by
      have h1 := simplicialUndercategoryProjection_app_symm d cPair
      rw [Equiv.symm_apply_apply] at h1
      exact h1.symm.trans hcApex
    have hPointEq : simplicialRightConePoint.app (nerve (SmallSubcomplex K κ)) ≫ c =
        SSet.const X :=
      SSet.yonedaEquiv.injective (hcApexEq.trans (SSet.yonedaEquiv_const X).symm)
    let : FunctorToTypes.Small.{u} (nerve (SmallSubcomplex K κ)) := small_nerve_smallSubcomplex κ
    have hFilt : IsKappaFiltered (nerve (SmallSubcomplex K κ)) κ :=
      SmallSubcomplex.isKappaFiltered_nerve hκ
    obtain ⟨k, ⟨hRet⟩⟩ := hX.exists_retract_filteredConeVertex hFilt c hcCol hPointEq
    rw [hcBase] at hRet
    let I : SmallSubcomplex K κ := nerveEquiv k
    have hk : nerveEquiv.symm I = k := Equiv.symm_apply_apply nerveEquiv k
    let gI : (F.obj I).left ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C :=
      (F.obj I).hom ≫
        PointwiseKanExtension.linkProjection (printedYonedaEmbedding C) (SSet.const X)
    obtain ⟨K₀, hK₀, p₀, eI, heI⟩ := exists_small_model_diagram hκ I.property gI
    let q₀ : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K₀) ⟶ P :=
      simplicialRightConeFunctor.map eI.hom ≫ (DiagramDecomposition.coneMap F I ≫ r)
    have hq₀Col : IsColimitDiagram q₀ :=
      ((isCofinal_of_isIso eI.hom).isColimitDiagram_reindex_iff _).2 (hrStageCol I)
    have hq₀Base :
        simplicialRightConeDiagram.app _ ≫ q₀ =
          (SSet.uliftFunctor.{u + 1, u}).map p₀ ≫ printedYonedaEmbedding C := by
      dsimp only [q₀]
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality eI.hom, Category.assoc,
        hrCone I]
      change eI.hom ≫ (simplicialRightConeDiagram.app (F.obj I).left ≫ qStage I) = _
      rw [hqBase I, ← Category.assoc, ← Category.assoc]
      change (eI.hom ≫ gI) ≫ printedYonedaEmbedding C = _
      rw [heI]
    have hApexEq : colimitConeApex q₀ = d.app (op ⦋0⦌) k := by
      have hp : simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map eI.hom =
          simplicialRightConePoint.app (F.obj I).left :=
        (simplicialJoinInr_naturality eI.hom (𝟙 (Δ[0] : SSet.{u + 1}))).trans (Category.id_comp _)
      have h1 : colimitConeApex q₀ = colimitConeApex (DiagramDecomposition.coneMap F I ≫ r) :=
        congrArg SSet.yonedaEquiv (by
          change simplicialRightConePoint.app _ ≫
            simplicialRightConeFunctor.map eI.hom ≫ (DiagramDecomposition.coneMap F I ≫ r) = _
          rw [← Category.assoc, hp]; rfl)
      have h2 : colimitConeApex (DiagramDecomposition.coneMap F I ≫ r) =
          r.app (op ⦋0⦌) (DiagramDecomposition.vertex F I) := by
        change r.app (op ⦋0⦌) ((DiagramDecomposition.coneMap F I).app (op ⦋0⦌)
          (simplicialRightConeVertex (F.obj I).left)) = _
        rw [DiagramDecomposition.coneMap_vertex F I]
      have h3 : (DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) (nerveEquiv.symm I) =
          DiagramDecomposition.vertex F I := rfl
      rw [h1, h2, ← hk]
      exact congrArg (r.app (op ⦋0⦌)) h3.symm
    exact ⟨K₀, hK₀, p₀, q₀, hq₀Base, hq₀Col, ⟨hApexEq ▸ hRet⟩⟩
  · rintro ⟨K, hK, p, q, hqBase, hqCol, ⟨hRet⟩⟩
    have hK' : IsKappaSmall ((SSet.uliftFunctor.{u + 1, u}).obj K) κ :=
      hasCardinalLT_ulift_N_iff.2 hK
    have hApexComp : IsKappaCompactObject.{u + 1, u, u} κ (colimitConeApex q) := by
      refine hqCol.isKappaCompactObject_of_vertexwise hCol hK' fun l ↦ ?_
      rw [hqBase]
      exact isKappaCompactObject_printedYonedaVertex hκ (p.app (op ⦋0⦌) l.down)
    exact hApexComp.of_retract hRet

/-- Lifted-shape form of **HTT Proposition 5.3.4.17**, allowing the indexing `κ`-small simplicial
set `K` to live directly in `SSet.{u + 1}`. -/
theorem isKappaCompactObject_printedPresheaves_iff_lifted (C : SSet.{u}) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (X : (printedPresheaves C) _⦋0⦌) :
    IsKappaCompactObject.{u + 1, u, u} κ X ↔
      ∃ (K : SSet.{u + 1}) (_ : IsKappaSmall K κ)
        (p : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C)
        (q : simplicialRightCone K ⟶ printedPresheaves C),
        simplicialRightConeDiagram.app K ≫ q = p ≫ printedYonedaEmbedding C ∧
          IsColimitDiagram q ∧
          Nonempty (Retract (SSet.HomotopyCategory.mk X)
            (SSet.HomotopyCategory.mk (colimitConeApex q))) := by
  constructor
  · intro hX
    obtain ⟨K, hK, p, q, hqBase, hqCol, hRet⟩ :=
      (isKappaCompactObject_printedPresheaves_iff C hκ X).1 hX
    exact ⟨(SSet.uliftFunctor.{u + 1, u}).obj K, hasCardinalLT_ulift_N_iff.2 hK,
      (SSet.uliftFunctor.{u + 1, u}).map p, q, hqBase, hqCol, hRet⟩
  · rintro ⟨K, hK, p, q, hqBase, hqCol, ⟨hRet⟩⟩
    have hCol : HasSmallKappaFilteredColimits.{u + 1, u, u} (printedPresheaves C) κ :=
      hasSmallKappaFilteredColimits_printedPresheaves_of_regular C hκ
    have hApexComp : IsKappaCompactObject.{u + 1, u, u} κ (colimitConeApex q) := by
      refine hqCol.isKappaCompactObject_of_vertexwise hCol hK fun l ↦ ?_
      rw [hqBase]
      exact isKappaCompactObject_printedYonedaVertex hκ (p.app (op ⦋0⦌) l).down
    exact hApexComp.of_retract hRet

/-! ### Section 3: HTT Proposition 5.3.4.18 — left adjoint to `C ⟶ P_κ(C)` -/

section LeftAdjointToYoneda

set_option backward.isDefEq.respectTransparency false in
private theorem liftCone_diagram {K C : SSet.{u}} (c : simplicialRightCone K ⟶ C) :
    simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj K) ≫
        IndAmbient.liftCone.{u, u + 1} c =
      (SSet.uliftFunctor.{u + 1, u}).map (simplicialRightConeDiagram.app K ≫ c) := by
  unfold IndAmbient.liftCone
  rw [← Category.assoc, (SSet.uliftFunctor.{u + 1, u}).map_comp]
  congr 1
  apply (Iso.comp_inv_eq _).2
  exact (uliftJoinStdIso_inl.{u, u + 1} K ⦋0⦌).symm

set_option backward.isDefEq.respectTransparency false in
/-- Direction `(2) ⇒ (1)` of **HTT Proposition 5.3.4.18**: if `j : L.obj C ⟶ P_κ(C)` admits
a left adjoint, then `C` admits all `κ`-small colimits (`IsKappaClosed C κ`). -/
theorem isKappaClosed_of_exists_leftAdjoint_printedYonedaToKappaCompact
    (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hAdj : ∃ L : (presheafKappaCompactObjects C κ : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsQuasicategoryLeftAdjoint L (printedYonedaToKappaCompact C hκ)) :
    IsKappaClosed C κ := by
  obtain ⟨L, hL⟩ := hAdj
  let U := SSet.uliftFunctor.{u + 1, u}
  let : (U.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (presheafKappaCompactObjects C κ : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hjFF : SimplicialMap.IsFullyFaithful (printedYonedaToKappaCompact C hκ) :=
    printedYonedaToKappaCompact_isFullyFaithful C hκ
  have hColP : HasSmallKappaFilteredColimits.{u + 1, u, u} (printedPresheaves C) κ :=
    hasSmallKappaFilteredColimits_printedPresheaves_of_regular C hκ
  refine ⟨inferInstance, hκ, fun {K} hK p ↦ ?_⟩
  let : FunctorToTypes.Small.{u} (U.obj K) := fun _ ↦ small_of_injective ULift.down_injective
  obtain ⟨q, hqBase, hqCol⟩ :=
    admitsSmallColimits_printedPresheaves C (U.map p ≫ printedYonedaEmbedding C)
  have hK' : IsKappaSmall (U.obj K) κ := hasCardinalLT_ulift_N_iff.2 hK
  obtain ⟨_, c, hcι, hcCol⟩ := hqCol.isKappaCompactObject_and_lift_of_vertexwise hColP hK' fun l ↦ by
    rw [hqBase]
    exact isKappaCompactObject_printedYonedaVertex hκ (p.app (op ⦋0⦌) l.down)
  have hcBase : simplicialRightConeDiagram.app (U.obj K) ≫ c =
      U.map p ≫ printedYonedaToKappaCompact C hκ := by
    apply (cancel_mono (presheafKappaCompactObjects C κ).ι).1
    rw [Category.assoc, hcι, hqBase, Category.assoc, printedYonedaToKappaCompact_ι]
  obtain ⟨_, _, _, E, _, _, _, hqLift, hcLiftCol⟩ :=
    hL.localizationColimit hjFF (U.map p) c hcBase hcCol
  let cLift : simplicialRightCone (U.obj K) ⟶ U.obj C := SSet.ι₁ ≫ E
  let cDown : simplicialRightCone K ⟶ C := IndAmbient.descendCone.{u, u + 1} cLift
  have hcDownLift : IndAmbient.liftCone.{u, u + 1} cDown = cLift :=
    IndAmbient.liftCone_descendCone cLift
  have hcDownBase : simplicialRightConeDiagram.app K ≫ cDown = p := by
    apply fullyFaithfulSSetULift.{u, u + 1}.map_injective
    rw [← liftCone_diagram cDown, hcDownLift]
    exact hqLift
  have hcDownCol : IsColimitDiagram cDown :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} cDown).1 (hcDownLift.symm ▸ hcLiftCol)
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨cDown, hcDownBase⟩, ?_⟩
  rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem isIdempotentComplete_ulift {C : SSet.{u}} [C.Quasicategory]
    (hC : IsIdempotentComplete C) :
    IsIdempotentComplete ((SSet.uliftFunctor.{u + 1, u}).obj C) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let : (U.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  let e : U.obj Idem.{u} ≅ Idem.{u + 1} := liftedIdemIso.{u + 1, u}
  intro F
  let F₀ : Idem.{u} ⟶ C := ff.preimage (e.hom ≫ F)
  obtain ⟨c₀, hc₀Base, hc₀Col⟩ := (idempotent_extends_iff_hasColimit F₀).1 (hC F₀)
  let c₀' : simplicialRightCone Idem.{u} ⟶ C := c₀
  refine (idempotent_extends_iff_hasColimit F).2
    ⟨simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u, u + 1} c₀', ?_,
    ((isCofinal_of_isIso e.inv).isColimitDiagram_reindex_iff _).2
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c₀').2 hc₀Col)⟩
  change simplicialRightConeDiagram.app Idem.{u + 1} ≫
    simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u, u + 1} c₀' = F
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality e.inv, Functor.id_map,
    Category.assoc, liftCone_diagram c₀']
  change e.inv ≫ U.map (simplicialJoinInl Idem.{u} Δ[0] ≫ c₀) = F
  rw [hc₀Base]
  change e.inv ≫ U.map (ff.preimage (e.hom ≫ F)) = F
  rw [ff.map_preimage, Iso.inv_hom_id_assoc]

private theorem isIdempotentComplete_of_categoricalEquivalences {A B : SSet.{u + 1}}
    [A.Quasicategory] [B.Quasicategory] {e : A ⟶ B} (he : categoricalEquivalences e)
    (hA : IsIdempotentComplete A) : IsIdempotentComplete B := fun F ↦
  (idempotent_extends_iff_hasColimit F).2 <|
    exists_colimitDiagram_of_categoricalEquivalences he
      (fun d ↦ (idempotent_extends_iff_hasColimit d).1 (hA d)) F

private theorem small_idem_local : FunctorToTypes.Small.{u} (Idem : SSet.{u + 1}) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let arrows (s : ComposableArrows WalkingIdempotent.{u + 1} n)
        (i j : Fin (n + 1)) (h : i ≤ j) : WalkingIdempotentEnd :=
      (s.map (homOfLE h) : ULift WalkingIdempotentEnd).down
    refine small_of_injective (f := arrows) ?_
    intro s t h
    refine CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) ?_
    intro i j f
    apply heq_of_eq
    exact ULift.ext (congrFun (congrFun (congrFun h i) j) (leOfHom f))

/-- Strict isomorphism of section spaces for a full subcategory inclusion `F ⊆ M` and a point
overcategory at a vertex `z₀ ∈ F`. -/
private def sectionSpaceFullSubcategoryOverIso {M B : SSet.{u + 1}}
    (P : ObjectProperty M.HomotopyCategory) (z₀ : (fullSubcategory M P : SSet.{u + 1}) _⦋0⦌)
    (b : B ⟶ (fullSubcategory M P : SSet.{u + 1})) :
    sectionSpace (simplicialOvercategoryProjection (SSet.const z₀ : (Δ[0] : SSet.{u + 1}) ⟶ _)) b ≅
      sectionSpace
        (simplicialOvercategoryProjection (SSet.const z₀.val : (Δ[0] : SSet.{u + 1}) ⟶ M))
        (b ≫ (fullSubcategory M P).ι) := by
  let F := (fullSubcategory M P : SSet.{u + 1})
  let ι := (fullSubcategory M P).ι
  let pF := simplicialOvercategoryProjection (SSet.const z₀ : (Δ[0] : SSet.{u + 1}) ⟶ F)
  let pM := simplicialOvercategoryProjection (SSet.const z₀.val : (Δ[0] : SSet.{u + 1}) ⟶ M)
  let post : simplicialOvercategory (SSet.const z₀ : (Δ[0] : SSet.{u + 1}) ⟶ F) ⟶
      simplicialOvercategory (SSet.const z₀.val : (Δ[0] : SSet.{u + 1}) ⟶ M) :=
    simplicialOvercategoryChange (r := SSet.const z₀.val) (SSet.const z₀) (𝟙 Δ[0]) ι
      (by rw [Category.id_comp]; exact SSet.const_comp z₀ ι)
  have hpost_proj : post ≫ pM = pF ≫ ι :=
    simplicialOvercategoryChange_projection (r := SSet.const z₀.val) (SSet.const z₀) (𝟙 Δ[0]) ι _
  let toM : sectionSpace pF b ⟶ sectionSpace pM (b ≫ ι) :=
    (sectionSpaceHomEquiv pM (b ≫ ι) (sectionSpace pF b)).symm
      ⟨(sectionSpaceHomEquiv pF b (sectionSpace pF b) (𝟙 _)).val ≫ post, by
        rw [Category.assoc, hpost_proj, ← Category.assoc,
          (sectionSpaceHomEquiv pF b (sectionSpace pF b) (𝟙 _)).property, Category.assoc]⟩
  -- Backward map: any section over `b ≫ ι` lifts into `F` because `F` is a full subcategory!
  let sM := (sectionSpaceHomEquiv pM (b ≫ ι) (sectionSpace pM (b ≫ ι)) (𝟙 _)).val
  have hsM_proj : sM ≫ pM = fst B _ ≫ b ≫ ι :=
    (sectionSpaceHomEquiv pM (b ≫ ι) (sectionSpace pM (b ≫ ι)) (𝟙 _)).property
  let extM : simplicialJoin (B ⊗ sectionSpace pM (b ≫ ι)) (Δ[0] : SSet.{u + 1}) ⟶ M :=
    (simplicialOvercategoryHomEquiv (SSet.const z₀.val) _ sM).val
  have hextM_inr : simplicialJoinInr _ Δ[0] ≫ extM = SSet.const z₀.val :=
    (simplicialOvercategoryHomEquiv (SSet.const z₀.val) _ sM).property
  have hextM_inl : simplicialJoinInl _ Δ[0] ≫ extM = fst B _ ≫ b ≫ ι :=
    (simplicialOvercategoryProjection_homEquiv (SSet.const z₀.val) sM).symm.trans hsM_proj
  let extF : simplicialJoin (B ⊗ sectionSpace pM (b ≫ ι)) (Δ[0] : SSet.{u + 1}) ⟶ F :=
    Subcomplex.lift extM (by
      apply range_le_fullSubcategory_of_vertices
      intro v
      rcases simplicialJoin_vertex_mem_range _ (Δ[0] : SSet.{u + 1}) v with ⟨w, rfl⟩ | ⟨a, rfl⟩
      · have h := ConcreteCategory.congr_hom (NatTrans.congr_app hextM_inl (op ⦋0⦌)) w
        change extM.app (op ⦋0⦌) ((simplicialJoinInl _ _).app _ w) = (b.app (op ⦋0⦌) w.1).val at h
        rw [h]
        exact (mem_fullSubcategory_obj_zero P _).1 (b.app (op ⦋0⦌) w.1).property
      · have h := ConcreteCategory.congr_hom (NatTrans.congr_app hextM_inr (op ⦋0⦌)) a
        have hconst : (SSet.const z₀.val : (Δ[0] : SSet.{u + 1}) ⟶ M).app (op ⦋0⦌) a = z₀.val := by
          have ha : a = stdSimplex.obj₀Equiv.symm 0 :=
            stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
          subst ha
          exact SSet.yonedaEquiv_const z₀.val
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hconst] at h
        rw [h]
        exact (mem_fullSubcategory_obj_zero P _).1 z₀.property)
  have hextF_inr : simplicialJoinInr _ Δ[0] ≫ extF = SSet.const z₀ := by
    apply (cancel_mono ι).1
    rw [Category.assoc, Subcomplex.lift_ι, hextM_inr, SSet.const_comp]
    rfl
  let sF : B ⊗ sectionSpace pM (b ≫ ι) ⟶ simplicialOvercategory (SSet.const z₀) :=
    (simplicialOvercategoryHomEquiv (SSet.const z₀) _).symm ⟨extF, hextF_inr⟩
  have hsF_proj : sF ≫ pF = fst B _ ≫ b := by
    apply (cancel_mono ι).1
    rw [Category.assoc, Category.assoc]
    have h1 : sF ≫ pF ≫ ι = fst B _ ≫ b ≫ ι := by
      rw [← Category.assoc, simplicialOvercategoryProjection_homEquiv]
      dsimp only [sF]
      rw [Equiv.apply_symm_apply, Category.assoc, Subcomplex.lift_ι, hextM_inl]
    exact h1
  let fromM : sectionSpace pM (b ≫ ι) ⟶ sectionSpace pF b :=
    (sectionSpaceHomEquiv pF b (sectionSpace pM (b ≫ ι))).symm ⟨sF, hsF_proj⟩
  refine ⟨toM, fromM, ?_, ?_⟩
  · apply (sectionSpaceHomEquiv pF b _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    apply (simplicialOvercategoryHomEquiv (SSet.const z₀) _).injective
    apply Subtype.ext
    apply (cancel_mono ι).1
    rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, Category.assoc,
      Subcomplex.lift_ι]
    have h1 : simplicialJoinBifunctor.map ((B ◁ toM) ×ₘ 𝟙 Δ[0]) ≫ extM =
        (simplicialOvercategoryHomEquiv (SSet.const z₀.val) _ ((B ◁ toM) ≫ sM)).val :=
      (simplicialOvercategoryHomEquiv_naturality (SSet.const z₀.val) (B ◁ toM) sM).symm
    rw [h1]
    have h2 : (B ◁ toM) ≫ sM = (sectionSpaceHomEquiv pF b _ (𝟙 _)).val ≫ post := by
      have := (sectionSpaceHomEquiv_comp_parameter pM (b ≫ ι) (𝟙 _) toM).symm
      rw [Category.comp_id] at this
      exact this.trans (congrArg Subtype.val (Equiv.apply_symm_apply _ _))
    rw [h2, simplicialOvercategoryHomEquiv_change]
    have hid : simplicialJoinBifunctor.map (𝟙 (B ⊗ sectionSpace pF b) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) =
        𝟙 _ := by
      change simplicialJoinBifunctor.map (𝟙 (B ⊗ sectionSpace pF b, (Δ[0] : SSet.{u + 1}))) = 𝟙 _
      exact simplicialJoinBifunctor.map_id _
    rw [hid, Category.id_comp]
  · apply (sectionSpaceHomEquiv pM (b ≫ ι) _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply, ← Category.assoc]
    have h1 : (B ◁ fromM) ≫ (sectionSpaceHomEquiv pF b _ (𝟙 _)).val = sF := by
      have := (sectionSpaceHomEquiv_comp_parameter pF b (𝟙 _) fromM).symm
      rw [Category.comp_id] at this
      exact this.trans (congrArg Subtype.val (Equiv.apply_symm_apply _ _))
    rw [h1]
    apply (simplicialOvercategoryHomEquiv (SSet.const z₀.val) _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_change]
    dsimp only [sF]
    rw [Equiv.apply_symm_apply]
    dsimp only [extF]
    rw [Subcomplex.lift_ι]
    have hid : simplicialJoinBifunctor.map
        (𝟙 (B ⊗ sectionSpace pM (b ≫ ι)) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) = 𝟙 _ := by
      change simplicialJoinBifunctor.map
        (𝟙 (B ⊗ sectionSpace pM (b ≫ ι), (Δ[0] : SSet.{u + 1}))) = 𝟙 _
      exact simplicialJoinBifunctor.map_id _
    rw [hid, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem sectionSpaceFullSubcategoryOverIso_natural {M A B : SSet.{u + 1}}
    (P : ObjectProperty M.HomotopyCategory) (z₀ : (fullSubcategory M P : SSet.{u + 1}) _⦋0⦌)
    (b : B ⟶ (fullSubcategory M P : SSet.{u + 1})) (i : A ⟶ B) :
    sectionSpaceRestriction i
        (simplicialOvercategoryProjection (SSet.const z₀ : (Δ[0] : SSet.{u + 1}) ⟶ _)) b ≫
      (sectionSpaceFullSubcategoryOverIso P z₀ (i ≫ b)).hom =
      (sectionSpaceFullSubcategoryOverIso P z₀ b).hom ≫
        sectionSpaceRestriction i
          (simplicialOvercategoryProjection (SSet.const z₀.val : (Δ[0] : SSet.{u + 1}) ⟶ M))
          (b ≫ (fullSubcategory M P).ι) ≫
        eqToHom (by rw [Category.assoc]) := by
  let ι := (fullSubcategory M P).ι
  let pF := simplicialOvercategoryProjection (SSet.const z₀ : (Δ[0] : SSet.{u + 1}) ⟶ _)
  let pM := simplicialOvercategoryProjection (SSet.const z₀.val : (Δ[0] : SSet.{u + 1}) ⟶ M)
  apply (sectionSpaceHomEquiv pM ((i ≫ b) ≫ ι) _).injective
  apply Subtype.ext
  have hLHS : (sectionSpaceHomEquiv pM ((i ≫ b) ≫ ι) _
      (sectionSpaceRestriction i pF b ≫ (sectionSpaceFullSubcategoryOverIso P z₀ (i ≫ b)).hom)).val =
      ((A ◁ sectionSpaceRestriction i pF b) ≫
        (sectionSpaceHomEquiv pF (i ≫ b) _ (𝟙 _)).val) ≫
        simplicialOvercategoryChange (r := SSet.const z₀.val) (SSet.const z₀) (𝟙 Δ[0]) ι
          (by rw [Category.id_comp]; exact SSet.const_comp z₀ ι) := by
    rw [sectionSpaceHomEquiv_comp_parameter]
    dsimp only [sectionSpaceFullSubcategoryOverIso]
    rw [Equiv.apply_symm_apply]
    exact (Category.assoc _ _ _).symm
  have hLHS2 : (A ◁ sectionSpaceRestriction i pF b) ≫
      (sectionSpaceHomEquiv pF (i ≫ b) _ (𝟙 _)).val =
      (i ▷ sectionSpace pF b) ≫ (sectionSpaceHomEquiv pF b _ (𝟙 _)).val := by
    have := (sectionSpaceHomEquiv_comp_parameter pF (i ≫ b) (𝟙 _) (sectionSpaceRestriction i pF b)).symm
    rw [Category.comp_id] at this
    exact this.trans (by
      have hr := sectionSpaceHomEquiv_comp_restriction pF b i (𝟙 (sectionSpace pF b))
      simpa only [Category.id_comp] using hr)
  rw [hLHS, hLHS2, Category.assoc]
  have hRHS : ∀ {c : A ⟶ M} (hc : i ≫ b ≫ ι = c),
      (sectionSpaceHomEquiv pM c _
        ((sectionSpaceFullSubcategoryOverIso P z₀ b).hom ≫
          sectionSpaceRestriction i pM (b ≫ ι) ≫
          eqToHom (congrArg (sectionSpace pM) hc))).val =
        (i ▷ sectionSpace pF b) ≫ (sectionSpaceHomEquiv pF b _ (𝟙 _)).val ≫
          simplicialOvercategoryChange (r := SSet.const z₀.val) (SSet.const z₀) (𝟙 Δ[0]) ι
            (by rw [Category.id_comp]; exact SSet.const_comp z₀ ι) := by
    rintro _ rfl
    simp only [eqToHom_refl, Category.comp_id]
    rw [sectionSpaceHomEquiv_comp_restriction]
    dsimp only [sectionSpaceFullSubcategoryOverIso]
    rw [Equiv.apply_symm_apply]
  exact (hRHS (Category.assoc i b ι).symm).symm

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition naturality in `SimplicialGeometricHomotopyCategory` along a simplicial map `g`. -/
private theorem homotopyEnrichment_preWhisker_natural {A B : SSet.{u + 1}} (g : A ⟶ B)
    (f : (Δ[1] : SSet.{u + 1}) ⟶ A) (z : A _⦋0⦌) :
    eHomWhiskerRight HG (ForgetEnrichment.homOf HG (SimplicialMap.homotopyEnrichmentEdge f))
        (ForgetEnrichment.of HG (SimplicialMap.homotopyEnrichmentVertex A z)) ≫
      (L_H).map (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
        coherentRealization coherentRealizationObjectsIso g
        (x := f.app (op ⦋0⦌) (iv 0)) (y := z) rfl rfl) =
    (L_H).map (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
        coherentRealization coherentRealizationObjectsIso g
        (x := f.app (op ⦋0⦌) (iv 1)) (y := z) rfl rfl) ≫
      eHomWhiskerRight HG
        (ForgetEnrichment.homOf HG (SimplicialMap.homotopyEnrichmentEdge (f ≫ g)))
        (ForgetEnrichment.of HG
          (SimplicialMap.homotopyEnrichmentVertex B (g.app (op ⦋0⦌) z))) := by
  let F := SimplicialMap.homotopyEnrichedFunctor g
  let a := f.app (op ⦋0⦌) (iv 0)
  let b := f.app (op ⦋0⦌) (iv 1)
  have h1 : SimplicialMap.homotopyEnrichmentEdge (f ≫ g) =
      SimplicialMap.homotopyEnrichmentEdge f ≫
        (L_H).map (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
          coherentRealization coherentRealizationObjectsIso g
          (x := a) (y := b) rfl rfl) := by
    rw [SimplicialMap.homotopyEnrichmentEdge_eq (f ≫ g)
      (SimplicialMap.homotopyEnrichmentEdge (𝟙 (Δ[1] : SSet.{u + 1})))]
    rw [SimplicialMap.homotopyEnrichmentEdge_eq f
      (SimplicialMap.homotopyEnrichmentEdge (𝟙 (Δ[1] : SSet.{u + 1})))]
    rw [Category.assoc, ← Functor.map_comp]
    congr 2
    exact (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap_comp
      coherentRealization coherentRealizationObjectsIso
      (rfl : f ≫ g = f ≫ g) rfl rfl rfl rfl rfl rfl).symm
  have hEq : ∀ {x y : A _⦋0⦌},
      (L_H).map (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
        coherentRealization coherentRealizationObjectsIso g (x := x) (y := y) rfl rfl) =
      F.map (SimplicialMap.homotopyEnrichmentVertex A x)
        (SimplicialMap.homotopyEnrichmentVertex A y) ≫
        eqToHom (congrArg₂ (fun s t ↦ (s ⟶[HG] t))
          (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
            coherentRealization coherentRealizationObjectsIso g x)
          (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
            coherentRealization coherentRealizationObjectsIso g y)) := by
    intro x y
    unfold LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap
      F SimplicialMap.homotopyEnrichedFunctor
    rw [Functor.map_comp, eqToHom_map]
    rfl
  have hPre : ∀ {C₁ C₂ : Type (u + 1)}
      [EnrichedCategory SimplicialGeometricHomotopyCategory.{u + 1} C₁]
      [EnrichedCategory SimplicialGeometricHomotopyCategory.{u + 1} C₂]
      (G : EnrichedFunctor SimplicialGeometricHomotopyCategory.{u + 1} C₁ C₂)
      {x y w : C₁} {x' y' w' : C₂} (hx : G.obj x = x') (hy : G.obj y = y') (hw : G.obj w = w')
      (u : 𝟙_ SimplicialGeometricHomotopyCategory.{u + 1} ⟶
        (x ⟶[SimplicialGeometricHomotopyCategory.{u + 1}] y)),
      eHomWhiskerRight SimplicialGeometricHomotopyCategory.{u + 1}
          (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory.{u + 1} (X := x) (Y := y) u)
          (ForgetEnrichment.of SimplicialGeometricHomotopyCategory.{u + 1} w) ≫
          G.map x w ≫ eqToHom (by rw [hx, hw]; rfl) =
        (G.map y w ≫ eqToHom (by rw [hy, hw]; rfl)) ≫
          eHomWhiskerRight SimplicialGeometricHomotopyCategory.{u + 1}
            (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory.{u + 1} (X := x') (Y := y')
              (u ≫ G.map x y ≫ eqToHom (by rw [hx, hy])))
            (ForgetEnrichment.of SimplicialGeometricHomotopyCategory.{u + 1} w') := by
    intro C₁ C₂ _ _ G x y w x' y' w' hx hy hw u
    subst hx hy hw
    simp only [eqToHom_refl, Category.comp_id]
    change ((λ_ _).inv ≫ u ▷ _ ≫ eComp SimplicialGeometricHomotopyCategory.{u + 1} x y w) ≫
        G.map x w =
      G.map y w ≫ (λ_ _).inv ≫ (u ≫ G.map x y) ▷ _ ≫
        eComp SimplicialGeometricHomotopyCategory.{u + 1} (G.obj x) (G.obj y) (G.obj w)
    simp only [Category.assoc]
    rw [G.map_comp, ← Category.assoc, ← Category.assoc, comp_whiskerRight_assoc]
    have hlu : (λ_ (y ⟶[SimplicialGeometricHomotopyCategory.{u + 1}] w)).inv ≫
          u ▷ (y ⟶[SimplicialGeometricHomotopyCategory.{u + 1}] w) ≫
            (G.map x y ⊗ₘ G.map y w) =
        G.map y w ≫ (λ_ (G.obj y ⟶[SimplicialGeometricHomotopyCategory.{u + 1}] G.obj w)).inv ≫
          u ▷ (G.obj y ⟶[SimplicialGeometricHomotopyCategory.{u + 1}] G.obj w) ≫
          G.map x y ▷ (G.obj y ⟶[SimplicialGeometricHomotopyCategory.{u + 1}] G.obj w) := by
      rw [tensorHom_def', ← MonoidalCategory.whisker_exchange_assoc,
        ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
    rw [← Category.assoc ((λ_ _).inv), ← Category.assoc ((λ_ _).inv ≫ _)]
    have hlu' : ((λ_ (y ⟶[SimplicialGeometricHomotopyCategory.{u + 1}] w)).inv ≫
          u ▷ (y ⟶[SimplicialGeometricHomotopyCategory.{u + 1}] w)) ≫
            (G.map x y ⊗ₘ G.map y w) =
        G.map y w ≫ (λ_ (G.obj y ⟶[SimplicialGeometricHomotopyCategory.{u + 1}] G.obj w)).inv ≫
          u ▷ (G.obj y ⟶[SimplicialGeometricHomotopyCategory.{u + 1}] G.obj w) ≫
          G.map x y ▷ (G.obj y ⟶[SimplicialGeometricHomotopyCategory.{u + 1}] G.obj w) := by
      simpa only [Category.assoc] using hlu
    rw [hlu']
    simp only [Category.assoc]
  rw [hEq, hEq, h1, hEq]
  exact hPre F
    (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
      coherentRealization coherentRealizationObjectsIso g a)
    (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
      coherentRealization coherentRealizationObjectsIso g b)
    (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
      coherentRealization coherentRealizationObjectsIso g z)
    (SimplicialMap.homotopyEnrichmentEdge f)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Direction `(1) ⇒ (2)` of **HTT Proposition 5.3.4.18**: if `C` is a small idempotent-complete
`κ`-closed quasicategory, then the corestricted Yoneda embedding `L.obj C ⟶ P_κ(C)` admits a
left adjoint. -/
theorem exists_leftAdjoint_printedYonedaToKappaCompact_of_isKappaClosed
    (C : SSet.{u}) [C.Quasicategory] (hIdem : IsIdempotentComplete C)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hClosed : IsKappaClosed C κ) :
    ∃ L : (presheafKappaCompactObjects C κ : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsQuasicategoryLeftAdjoint L (printedYonedaToKappaCompact C hκ) := by
  let M := printedPresheaves C
  let U := SSet.uliftFunctor.{u + 1, u}
  let : (U.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : M.Quasicategory := inferInstance
  have hAdmits : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} M :=
    admitsSmallColimits_printedPresheaves C
  -- Essential image `P_j` of Yoneda in `M = printedPresheaves C`.
  let P_j : ObjectProperty M.HomotopyCategory :=
    fun v ↦ ∃ a : C _⦋0⦌, Nonempty (v ≅ SSet.HomotopyCategory.mk (printedYonedaVertex a))
  let F_j := fullSubcategory M P_j
  let : F_j.toSSet.Quasicategory := fullSubcategory_quasicategory P_j
  let e_j : U.obj C ⟶ F_j.toSSet :=
    Subcomplex.lift (printedYonedaEmbedding C)
      (range_le_fullSubcategory_of_vertices P_j _ fun a ↦ ⟨a.down, ⟨Iso.refl _⟩⟩)
  have he_j_ι : e_j ≫ F_j.ι = printedYonedaEmbedding C := Subcomplex.lift_ι _ _
  have he_j_cat : categoricalEquivalences e_j := by
    rw [categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse]
    refine ⟨⟨fun v ↦ ?_⟩, fun x y ↦ ?_⟩
    · let vM := SSet.HomotopyCategory.objEquiv v
      obtain ⟨a, ⟨ea⟩⟩ := (mem_fullSubcategory_obj_zero P_j vM.val).1 vM.property
      obtain ⟨hFF⟩ := (isFullyFaithful_fullSubcategory_ι P_j).ordinary
      refine ⟨SSet.HomotopyCategory.mk (ULift.up a), ⟨?_⟩⟩
      have h1 : (SSet.mapHomotopyCategory F_j.ι).obj
          ((SSet.mapHomotopyCategory e_j).obj (SSet.HomotopyCategory.mk (ULift.up a))) =
          SSet.HomotopyCategory.mk (printedYonedaVertex a) := rfl
      have h2 : (SSet.mapHomotopyCategory F_j.ι).obj v = SSet.HomotopyCategory.mk vM.val := by
        have hv' : v = SSet.HomotopyCategory.mk vM :=
          (SSet.HomotopyCategory.objEquiv.symm_apply_apply v).symm
        rw [hv']; rfl
      exact hFF.preimageIso (eqToIso h1 ≪≫ ea.symm ≪≫ eqToIso h2.symm)
    · have hFF := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
        (printedYonedaEmbedding C)).1 (printedYonedaEmbedding_isFullyFaithful C) x y
      rw [← he_j_ι, LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at hFF
      let : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap F_j.ι
        (e_j.app (op ⦋0⦌) x) (e_j.app (op ⦋0⦌) y)) :=
        isIso_rightMappingSpaceMap_fullSubcategory_ι P_j _ _
      let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
      let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
        (e_j.app (op ⦋0⦌) x) (e_j.app (op ⦋0⦌) y)
      let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
        ((e_j ≫ F_j.ι).app (op ⦋0⦌) x) ((e_j ≫ F_j.ι).app (op ⦋0⦌) y)
      exact hasSimplicialHomotopyInverse_of_comp_isIso _ _ hFF
  have hFj_idem : IsIdempotentComplete F_j.toSSet :=
    isIdempotentComplete_of_categoricalEquivalences he_j_cat (isIdempotentComplete_ulift hIdem)
  -- Helper: any object in `P_j` trivially has a `P_j`-localization morphism.
  have hSelfLoc (x : M _⦋0⦌) (hx : P_j (SSet.HomotopyCategory.mk x)) :
      LocalizationMorphismColimits.HasLocalizationMorphism P_j x :=
    LocalizationMorphismColimits.hasLocalizationMorphism_of_mem hAdmits hx
  -- Helper: `P_j` is closed under `Idem`-indexed colimits in `M` because `F_j` is idempotent complete.
  have hPj_idemClosed : ∀ q : simplicialRightCone Idem.{u + 1} ⟶ M, IsColimitDiagram q →
      (∀ k, P_j (SSet.HomotopyCategory.mk
        ((simplicialRightConeDiagram.app Idem.{u + 1} ≫ q).app (op ⦋0⦌) k))) →
      P_j (SSet.HomotopyCategory.mk (colimitConeApex q)) := by
    intro q hq hk
    let baseF : Idem.{u + 1} ⟶ F_j.toSSet :=
      Subcomplex.lift (simplicialRightConeDiagram.app Idem.{u + 1} ≫ q)
        (range_le_fullSubcategory_of_vertices P_j _ hk)
    obtain ⟨S, hS⟩ := hFj_idem baseF
    let qS : simplicialRightCone Idem.{u + 1} ⟶ M := strongRetractionCone ≫ (S ≫ F_j.ι)
    have hqS_col : IsColimitDiagram qS := isColimitDiagram_strongRetractionCone (S ≫ F_j.ι)
    have hSameBase : AreHomotopic (simplicialRightConeDiagram.app Idem.{u + 1} ≫ q)
        (simplicialRightConeDiagram.app Idem.{u + 1} ≫ qS) := by
      have h1 : simplicialRightConeDiagram.app Idem.{u + 1} ≫ qS =
          simplicialRightConeDiagram.app Idem.{u + 1} ≫ q := by
        change simplicialJoinInl Idem.{u + 1} Δ[0] ≫ strongRetractionCone ≫ S ≫ F_j.ι = _
        rw [← Category.assoc, strongRetractionCone_inl, ← Category.assoc, hS]
        exact Subcomplex.lift_ι _ _
      rw [h1]
      exact AreHomotopic.refl _
    obtain ⟨eApex⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base hq hqS_col hSameBase
    have hqS_apex : colimitConeApex qS = (S.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y)).val := by
      change SSet.yonedaEquiv
        (simplicialJoinInr Idem.{u + 1} Δ[0] ≫ strongRetractionCone ≫ S ≫ F_j.ι) = _
      rw [← Category.assoc, strongRetractionCone_inr, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    obtain ⟨a, ⟨ea⟩⟩ :=
      (mem_fullSubcategory_obj_zero P_j _).1 (S.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y)).property
    rw [hqS_apex] at eApex
    exact ⟨a, ⟨eApex ≪≫ ea⟩⟩
  -- Every `κ`-compact presheaf `X ∈ P_κ(C)` admits a `P_j`-localization morphism in `M`!
  have hCompactLoc (X : M _⦋0⦌) (hX : IsKappaCompactObject.{u + 1, u, u} κ X) :
      LocalizationMorphismColimits.HasLocalizationMorphism P_j X := by
    obtain ⟨K, hK, p, q, hqBase, hqCol, ⟨hRet⟩⟩ :=
      (isKappaCompactObject_printedPresheaves_iff C hκ X).1 hX
    -- Step A: `colimitConeApex q` has a `P_j`-localization morphism via `hasLocalizationMorphism_colimitConeApex_of_cone`.
    obtain ⟨c_C, hcC_base, hcC_col⟩ := hClosed.exists_colimitDiagram hK p
    let c_j : simplicialRightCone (U.obj K) ⟶ F_j.toSSet :=
      IndAmbient.liftCone.{u, u + 1} c_C ≫ e_j
    have hcj_col : IsColimitDiagram c_j :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences he_j_cat _).2
        ((IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c_C).2 hcC_col)
    have hcj_base : simplicialRightConeDiagram.app (U.obj K) ≫ q =
        simplicialRightConeDiagram.app (U.obj K) ≫ (c_j ≫ F_j.ι) := by
      rw [hqBase]
      dsimp only [c_j]
      rw [Category.assoc, he_j_ι, ← Category.assoc, liftCone_diagram c_C]
      change U.map p ≫ printedYonedaEmbedding C =
        U.map (simplicialJoinInl K Δ[0] ≫ c_C) ≫ printedYonedaEmbedding C
      rw [hcC_base]
    have hcj_test (z : M _⦋0⦌) (hz : P_j (SSet.HomotopyCategory.mk z)) :
        simplicialGeometricWeakEquivalences
          (sectionSpaceRestriction (simplicialJoinInl (U.obj K) Δ[0])
            (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ M))
            (c_j ≫ F_j.ι)) := by
      let z₀ : F_j.toSSet _⦋0⦌ := ⟨z, (mem_fullSubcategory_obj_zero P_j z).2 hz⟩
      have hInvF : HasSimplicialHomotopyInverse
          (sectionSpaceRestriction (simplicialJoinInl (U.obj K) Δ[0])
            (simplicialOvercategoryProjection (SSet.const z₀ : (Δ[0] : SSet.{u + 1}) ⟶ F_j.toSSet))
            c_j) :=
        (isColimitDiagram_iff_representableSectionRestriction c_j).1 hcj_col z₀
      have hGeomF : simplicialGeometricWeakEquivalences
          (sectionSpaceRestriction (simplicialJoinInl (U.obj K) Δ[0])
            (simplicialOvercategoryProjection (SSet.const z₀ : (Δ[0] : SSet.{u + 1}) ⟶ F_j.toSSet))
            c_j) :=
        simplicialGeometricWeakEquivalences_of_homotopyInverse hInvF
      have hNat := sectionSpaceFullSubcategoryOverIso_natural P_j z₀ c_j
        (simplicialJoinInl (U.obj K) Δ[0])
      have hComp : simplicialGeometricWeakEquivalences
          ((sectionSpaceFullSubcategoryOverIso P_j z₀ c_j).hom ≫
            sectionSpaceRestriction (simplicialJoinInl (U.obj K) Δ[0])
              (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ M))
              (c_j ≫ F_j.ι) ≫
            eqToHom (by rw [Category.assoc])) := by
        rw [← hNat]
        exact simplicialGeometricWeakEquivalences.comp_mem _ _ hGeomF
          (simplicialGeometricWeakEquivalences.of_isIso _)
      have h1 := (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso
        (sectionSpaceFullSubcategoryOverIso P_j z₀ c_j).hom _).1 hComp
      exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
        (eqToHom (by rw [Category.assoc]))).1 h1
    have hApexSelf : LocalizationMorphismColimits.HasLocalizationMorphism P_j
        (colimitConeApex (c_j ≫ F_j.ι)) := by
      apply hSelfLoc
      have hAp : colimitConeApex (c_j ≫ F_j.ι) = (colimitConeApex c_j).val :=
        (congrArg SSet.yonedaEquiv (Category.assoc _ c_j F_j.ι).symm).trans
          (SSet.yonedaEquiv_comp _ F_j.ι)
      rw [hAp]
      exact (mem_fullSubcategory_obj_zero P_j _).1 (colimitConeApex c_j).property
    have hApexLoc : LocalizationMorphismColimits.HasLocalizationMorphism P_j (colimitConeApex q) :=
      LocalizationMorphismColimits.hasLocalizationMorphism_colimitConeApex_of_cone hAdmits
        hqCol hcj_base hcj_test hApexSelf
    -- Step B: `X` is a retract of `colimitConeApex q`, hence an `Idem`-colimit of `colimitConeApex q`.
    obtain ⟨(ei : M.Edge X (colimitConeApex q)), hei⟩ :=
      exists_edge_of_homotopyCategory_hom hRet.i
    obtain ⟨(er : M.Edge (colimitConeApex q) X), her⟩ :=
      exists_edge_of_homotopyCategory_hom hRet.r
    have hCompRet : SSet.HomotopyCategory.homMk ei ≫ SSet.HomotopyCategory.homMk er =
        SSet.HomotopyCategory.homMk (Edge.id X) :=
      (congrArg₂ (· ≫ ·) hei her).trans (hRet.retract.trans (SSet.HomotopyCategory.homMk_id X).symm)
    obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hCompRet
    let w : WeakRetractionSimplex M := ⟨t.simplex, X, t.d₁⟩
    let W : WeakRetractionDiagram M := (weakRetractionDiagramEquiv M).symm w
    obtain ⟨R, hR⟩ := exists_strongRetractionDiagram_extending W
    have hSimp : SSet.yonedaEquiv (retractSimplexToRet ≫ Ret.{u + 1}.ι ≫ R) = t.simplex := by
      rw [hR, ← weakRetractionDiagramEquiv_simplex M W]
      change (weakRetractionDiagramEquiv M ((weakRetractionDiagramEquiv M).symm w)).simplex = _
      rw [Equiv.apply_symm_apply]
    have hRY : R.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y) = X := by
      have h0 : M.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op t.simplex = X := by
        have hd2 : (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 : ⦋0⦌ ⟶ ⦋2⦌) =
            SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by decide
        rw [hd2, op_comp, M.map_comp]
        change M.δ (1 : Fin 2) (M.δ (2 : Fin 3) t.simplex) = X
        rw [t.d₂, ei.src_eq]
      rw [← h0, ← hSimp, SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp]
      change R.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y) =
        R.app (op ⦋0⦌) ((stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫
          retractSimplexToRet ≫ Ret.{u + 1}.ι).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _)))
      congr 1
    have hRX : R.app (op ⦋0⦌) (nerveVertex WalkingRetract.X) = colimitConeApex q := by
      have h1 : M.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op t.simplex = colimitConeApex q := by
        have hd2 : (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 : ⦋0⦌ ⟶ ⦋2⦌) =
            SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by decide
        rw [hd2, op_comp, M.map_comp]
        change M.δ (0 : Fin 2) (M.δ (2 : Fin 3) t.simplex) = colimitConeApex q
        rw [t.d₂, ei.tgt_eq]
      rw [← h1, ← hSimp, SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp]
      change R.app (op ⦋0⦌) (nerveVertex WalkingRetract.X) =
        R.app (op ⦋0⦌) ((stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫
          retractSimplexToRet ≫ Ret.{u + 1}.ι).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _)))
      congr 1
    let qR : simplicialRightCone Idem.{u + 1} ⟶ M := strongRetractionCone ≫ R
    have hqR_col : IsColimitDiagram qR := isColimitDiagram_strongRetractionCone R
    have hqR_apex : colimitConeApex qR = X := by
      change SSet.yonedaEquiv (simplicialJoinInr Idem.{u + 1} Δ[0] ≫ strongRetractionCone ≫ R) = X
      rw [← Category.assoc, strongRetractionCone_inr, SSet.const_comp, SSet.yonedaEquiv_const, hRY]
    let : FunctorToTypes.Small.{u} (Idem : SSet.{u + 1}) := small_idem_local.{u}
    have hXLoc : LocalizationMorphismColimits.HasLocalizationMorphism P_j (colimitConeApex qR) :=
      LocalizationMorphismColimits.hasLocalizationMorphism_colimitConeApex hAdmits hPj_idemClosed
        hqR_col fun k ↦ by
          have hkEq : (simplicialRightConeDiagram.app Idem.{u + 1} ≫ qR).app (op ⦋0⦌) k =
              colimitConeApex q := by
            have h1 : simplicialRightConeDiagram.app Idem.{u + 1} ≫ qR = idemToIdemPlus ≫ R := by
              change simplicialJoinInl Idem.{u + 1} Δ[0] ≫ strongRetractionCone ≫ R = _
              rw [← Category.assoc, strongRetractionCone_inl]
            rw [h1]
            have hv : idemToIdemPlus.app (op ⦋0⦌) k =
                (nerveVertex WalkingRetract.X : IdemPlus.{u + 1} _⦋0⦌) :=
              nerveEquiv.injective rfl
            change R.app (op ⦋0⦌) (idemToIdemPlus.app (op ⦋0⦌) k) = _
            rw [hv, hRX]
          rw [hkEq]
          exact hApexLoc
    rwa [hqR_apex] at hXLoc
  -- Restrict to `P_κ(C)`: the essential image of `printedYonedaToKappaCompact C hκ` is reflective!
  let PK := presheafKappaCompactObjects C κ
  let : PK.toSSet.Quasicategory := fullSubcategory_quasicategory _
  let P_jK : ObjectProperty PK.toSSet.HomotopyCategory :=
    fun v ↦ P_j (SSet.HomotopyCategory.mk (SSet.HomotopyCategory.objEquiv v).val)
  have hLocK : ∀ z : PK.toSSet _⦋0⦌, ∃ f : (Δ[1] : SSet.{u + 1}) ⟶ PK.toSSet,
      f.app (op ⦋0⦌) (iv 0) = z ∧ IsLocalizationMorphism P_jK f := by
    intro z
    have hzComp : IsKappaCompactObject.{u + 1, u, u} κ z.val :=
      (mem_fullSubcategory_obj_zero _ z.val).1 z.property
    obtain ⟨fM, hf0, hfLoc⟩ := hCompactLoc z.val hzComp
    have hfRange : Subcomplex.range fM ≤ PK := by
      apply range_le_fullSubcategory_of_vertices
      intro t
      have ht : t = iv 0 ∨ t = iv 1 := by
        have h : stdSimplex.obj₀Equiv t = 0 ∨ stdSimplex.obj₀Equiv t = 1 := by
          generalize hb : stdSimplex.obj₀Equiv t = b; fin_cases b <;> simp
        rcases h with h0 | h1
        · left; exact stdSimplex.obj₀Equiv.injective (h0.trans (Equiv.apply_symm_apply _ _).symm)
        · right; exact stdSimplex.obj₀Equiv.injective (h1.trans (Equiv.apply_symm_apply _ _).symm)
      rcases ht with rfl | rfl
      · rw [hf0]; exact hzComp
      · obtain ⟨a, ⟨ea⟩⟩ := hfLoc.1
        exact (isKappaCompactObject_printedYonedaVertex hκ a).of_iso ea.symm
    let fK : (Δ[1] : SSet.{u + 1}) ⟶ PK.toSSet := Subcomplex.lift fM hfRange
    have hfKι : fK ≫ PK.ι = fM := Subcomplex.lift_ι _ _
    refine ⟨fK, Subtype.ext hf0, (isLocalizationMorphism_iff P_jK fK).2 ⟨hfLoc.1, fun e he ↦ ?_⟩⟩
    have hPreM : IsIso (eHomWhiskerRight HG
        (ForgetEnrichment.homOf HG (SimplicialMap.homotopyEnrichmentEdge (fK ≫ PK.ι)))
        (ForgetEnrichment.of HG (SimplicialMap.homotopyEnrichmentVertex M e.val))) :=
      ((isLocalizationMorphism_iff P_j (fK ≫ PK.ι)).1 (hfKι.symm ▸ hfLoc)).2 e.val he
    have hffK := (SimplicialMap.isFullyFaithful_iff L_H PK.ι).1 (isFullyFaithful_fullSubcategory_ι _)
    have hIso0 := hffK (fK.app (op ⦋0⦌) (iv 0)) e
    have hIso1 := hffK (fK.app (op ⦋0⦌) (iv 1)) e
    have hNat := homotopyEnrichment_preWhisker_natural PK.ι fK e
    have hComp : IsIso (eHomWhiskerRight HG
        (ForgetEnrichment.homOf HG (SimplicialMap.homotopyEnrichmentEdge fK))
        (ForgetEnrichment.of HG (SimplicialMap.homotopyEnrichmentVertex PK.toSSet e)) ≫
        (L_H).map (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
          coherentRealization coherentRealizationObjectsIso PK.ι
          (x := fK.app (op ⦋0⦌) (iv 0)) (y := e) rfl rfl)) := by
      rw [hNat]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hIso1 hPreM
    exact IsIso.of_isIso_comp_right _
      ((L_H).map (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
        coherentRealization coherentRealizationObjectsIso PK.ι
        (x := fK.app (op ⦋0⦌) (iv 0)) (y := e) rfl rfl))
  obtain ⟨L₀, hL₀⟩ := isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism P_jK hLocK
  -- Transport `L₀ ⊣ (fullSubcategory PK P_jK).ι` along `e_jK : U.obj C ⟶ fullSubcategory PK P_jK`.
  let F_jK := fullSubcategory PK.toSSet P_jK
  let : F_jK.toSSet.Quasicategory := fullSubcategory_quasicategory P_jK
  let e_jK : U.obj C ⟶ F_jK.toSSet :=
    Subcomplex.lift (printedYonedaToKappaCompact C hκ)
      (range_le_fullSubcategory_of_vertices P_jK _ fun a ↦ ⟨a.down, ⟨Iso.refl _⟩⟩)
  have he_jK_ι : e_jK ≫ F_jK.ι = printedYonedaToKappaCompact C hκ := Subcomplex.lift_ι _ _
  have he_jK_cat : categoricalEquivalences e_jK := by
    let isoK : F_jK.toSSet ≅ F_j.toSSet :=
      { hom := Subcomplex.lift (F_jK.ι ≫ PK.ι) (by
          apply range_le_fullSubcategory_of_vertices
          intro x
          exact (mem_fullSubcategory_obj_zero P_jK x.val).1 x.property)
        inv := Subcomplex.lift (Subcomplex.lift F_j.ι (by
            apply range_le_fullSubcategory_of_vertices
            intro x
            obtain ⟨a, ⟨ea⟩⟩ := (mem_fullSubcategory_obj_zero P_j x.val).1 x.property
            exact (isKappaCompactObject_printedYonedaVertex hκ a).of_iso ea.symm)) (by
          apply range_le_fullSubcategory_of_vertices
          intro x
          exact (mem_fullSubcategory_obj_zero P_j x.val).1 x.property)
        hom_inv_id := by
          apply (cancel_mono F_jK.ι).1; apply (cancel_mono PK.ι).1
          simp only [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
        inv_hom_id := by
          apply (cancel_mono F_j.ι).1
          rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
            Subcomplex.lift_ι, Category.id_comp] }
    have hComp : e_jK ≫ isoK.hom = e_j := by
      apply (cancel_mono F_j.ι).1
      dsimp only [isoK]
      rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, he_jK_ι,
        printedYonedaToKappaCompact_ι, he_j_ι]
    have : IsIso isoK.hom := Iso.isIso_hom isoK
    exact categoricalEquivalences.of_postcomp e_jK isoK.hom
      (categoricalEquivalences.of_isIso isoK.hom) (hComp ▸ he_j_cat)
  obtain ⟨g_jK, _, hg2⟩ := (categoricalEquivalences_iff_exists_inverse e_jK).1 he_jK_cat
  refine ⟨L₀ ≫ g_jK, hL₀.of_categoricalEquivalences (categoricalEquivalences.id_mem _)
    he_jK_cat ?_ ?_⟩
  · rw [Category.id_comp, Category.assoc]
    have h1 := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg2).comp_left L₀
    rw [Category.comp_id] at h1
    exact h1
  · rw [Category.comp_id, he_jK_ι]
    exact AreHomotopic.refl _

/-- **HTT Proposition 5.3.4.18** (printed pp. 402–403, PDF pp. 420–421).
For a small idempotent-complete quasicategory `C : SSet.{u}` and a `u`-small regular cardinal `κ`,
`IsKappaClosed C κ` holds precisely when the corestricted Yoneda embedding
`printedYonedaToKappaCompact C hκ : L.obj C ⟶ P_κ(C)` has a left adjoint. -/
theorem isKappaClosed_iff_exists_leftAdjoint_printedYonedaToKappaCompact
    (C : SSet.{u}) [C.Quasicategory] (hIdem : IsIdempotentComplete C)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaClosed C κ ↔
      ∃ L : (presheafKappaCompactObjects C κ : SSet.{u + 1}) ⟶
        (SSet.uliftFunctor.{u + 1, u}).obj C,
        IsQuasicategoryLeftAdjoint L (printedYonedaToKappaCompact C hκ) :=
  ⟨exists_leftAdjoint_printedYonedaToKappaCompact_of_isKappaClosed C hIdem hκ,
    isKappaClosed_of_exists_leftAdjoint_printedYonedaToKappaCompact C hκ⟩

end LeftAdjointToYoneda

end

end HigherToposTheory
