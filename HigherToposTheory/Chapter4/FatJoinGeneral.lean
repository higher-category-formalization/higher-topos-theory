/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

The following pieces are adapted from Keima Akasaka's files in lean-formalizations at revision
261fbe0d5ea05b761b6a225f94ef5c19ac00d99f. The adaptation replaces the fat and ordinary joins with
a point by an arbitrary natural transformation `η : F ⟶ G`.
* `categoricalEquivalences_app_of_iso`, `categoricalEquivalences_app_skeleton` and
  `categoricalEquivalences_app_of_stdSimplex`, from the private `comparison_of_iso` and
  `comparison_skeleton` and from `categoricalEquivalences_pointFatJoinComparison` in
  `LeanFormalizations/Quasicategories/GeneralFatPointJoinEquivalence.lean`.
* The comparison of `η` with the map of pushouts in `categoricalEquivalences_app_of_isPushout`,
  from `categoricalEquivalences_pointFatJoinComparison_of_isPushout` in
  `LeanFormalizations/Quasicategories/PointFatJoinAttachment.lean`.
The statement of `fatJoin_range_inf` follows `simplicialJoin_range_inf` in
`LeanFormalizations/Quasicategories/SimplicialJoinSubcomplexPushout.lean` at the same revision,
with the fat join in place of the join. Its proof uses the normal forms of this file.
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter4.FatJoinSimplices
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.SimplicialSetInduction
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CategoricalEquivalenceSequential
import LeanFormalizations.Quasicategories.CategoricalPushoutSpanEquivalences
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Connected

/-!
# The fat join and the join of arbitrary simplicial sets

[HTT Proposition 4.2.1.2, printed p. 240](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=258)
asserts that the comparison `φ : X ⋄ Y ⟶ X ⋆ Y` is a categorical equivalence for all simplicial
sets `X` and `Y`. Here `categoricalEquivalences_fatJoinComparison` proves it for the shared test
`SSet.categoricalEquivalences`, and `isCategoricalEquivalence_fatJoinComparison` in the sense of
HTT Definition 1.1.5.14. The case of two standard simplices is
`categoricalEquivalences_fatJoinComparison_stdSimplex`.

## Cellular induction

`categoricalEquivalences_app_of_stdSimplex` is a general induction principle. Let `F` and `G` be
endofunctors of simplicial sets that preserve pushouts, sequential colimits and wide pushouts,
and send every boundary inclusion `∂Δ[n] ⊆ Δ[n]` to a monomorphism. A natural transformation
`η : F ⟶ G` in `SSet.categoricalEquivalences` at the initial simplicial sets and at every
`Δ[n]` lies in it at every simplicial set. The skeleta are Mathlib's relative cell complex of
`∅ ⟶ X`: the `n + 1`-skeleton is a pushout of the `n`-skeleton along a coproduct of boundary
inclusions.

The functors of interest do not preserve coproducts, since `∅ ⋄ Y` is `Y`. They preserve wide
pushouts, and `F (∐ Aᵢ)` is the pushout of `∐ F Aᵢ` along the fold map `∐ F ∅ ⟶ F ∅`
(`isPushout_map_sigma`). Hence `F` sends a cell attachment to a pushout along the ordinary
coproduct of copies of `F (∂Δ[n]) ⟶ F (Δ[n])`. Left properness
(`SSet.categoricalEquivalences_pushout_map_of_mono_left`) and the coproduct lemma
`SSet.categoricalEquivalences_sigmaMap` glue `η` across it. The colimit of the skeleta is handled
by `SSet.categoricalEquivalences_colimMap_of_sequence`.

## The fat join

Both `X ↦ X ⋄ Y` and `Y ↦ X ⋄ Y` preserve connected colimits
(`fatJoinFixedRight_preservesConnectedColimits`, `fatJoinFixedLeft_preservesConnectedColimits`):
the cylinder `X × Y × Δ¹` and the glued ends do, and the fixed factor is a constant diagram.
`fatJoin.map f g` is a monomorphism when `f` and `g` are (`mono_fatJoin_map`). The proof sorts
the simplices of `X ⋄ Y` into normal forms: a simplex of `X`, a simplex of `Y`, or a cylinder
simplex whose time coordinate is not constant. The same normal forms show that the images of
`fatJoin.map k (𝟙 Y)` and `fatJoin.map (𝟙 X) j` meet in the image of `fatJoin.map k j`
(`fatJoin_range_inf`). With an initial factor the comparison is an
isomorphism (`isIso_fatJoinComparison_of_isInitial_left`,
`isIso_fatJoinComparison_of_isInitial_right`). The joins satisfy the same hypotheses by the
shared library.

The induction runs twice. With `Y = Δ[n]` fixed it reaches every `X` from the case of two
standard simplices. With `X` fixed it then reaches every `Y`.

**HTT Corollary 4.2.1.3** follows for the shared test
(`categoricalEquivalences_simplicialJoin_map`): the fat join preserves categorical equivalences
(`categoricalEquivalences_fatJoin_map`), so the join does too. The printed hypotheses are
categorical equivalences in the sense of Definition 1.1.5.14. Turning them into the shared test
is the converse of HTT Proposition 2.2.5.8.

## Source

The printed proof restricts to finite `X` through filtered colimits and attaches one simplex at
a time. It then reduces from `Δ[n]` to `Δ⁰` and `Δ¹` with spine inclusions. Here all cells of a
dimension are attached at once, the colimit of the skeleta replaces the filtered colimit, and
the case of two standard simplices is proved directly in
`HigherToposTheory.Chapter4.FatJoinSimplices`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section Induction

/-- A functor that preserves wide pushouts sends a coproduct `∐ Aᵢ` to the pushout of
`∐ F(∅) ⟶ ∐ F(Aᵢ)` along the fold map `∐ F(∅) ⟶ F(∅)`. -/
private theorem isPushout_map_sigma (F : SSet.{u} ⥤ SSet.{u})
    [∀ I : Type u, PreservesColimitsOfShape (WidePushoutShape I) F] {I : Type u}
    (A : I → SSet.{u}) :
    IsPushout (Sigma.desc fun _ ↦ 𝟙 (F.obj (⊥_ SSet.{u})))
      (Limits.Sigma.map fun i ↦ F.map (initial.to (A i))) (F.map (initial.to (∐ A)))
      (Sigma.desc fun i ↦ F.map (Sigma.ι A i)) := by
  let W := WidePushoutShape.wideSpan (⊥_ SSet.{u}) A (fun i ↦ initial.to (A i))
  let c : Cocone W := WidePushoutShape.mkCocone (initial.to (∐ A)) (Sigma.ι A)
    (fun _ ↦ initial.hom_ext _ _)
  let hc : IsColimit c :=
    { desc s := Sigma.desc fun i ↦ s.ι.app (some i)
      fac s j := by
        cases j
        · exact initial.hom_ext _ _
        · exact Sigma.ι_comp_desc _ _
      uniq s m hm := Sigma.hom_ext _ _ fun i ↦ by
        rw [Sigma.ι_comp_desc]
        exact hm (some i) }
  let hF := isColimitOfPreserves F hc
  refine ⟨⟨Sigma.hom_ext _ _ fun i ↦ ?_⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ hF.desc (WidePushoutShape.mkCocone s.inl
      (fun i ↦ Sigma.ι (fun i ↦ F.obj (A i)) i ≫ s.inr) (fun i ↦ ?_)))
    (fun s ↦ ?_) (fun s ↦ ?_) ?_⟩⟩
  · simp only [Sigma.ι_comp_desc_assoc, Category.id_comp, Limits.Sigma.ι_map_assoc,
      Sigma.ι_comp_desc, ← F.map_comp]
    exact congrArg F.map (initial.hom_ext _ _)
  · have h := Sigma.ι (fun _ ↦ F.obj (⊥_ SSet.{u})) i ≫= s.condition
    simp only [Sigma.ι_comp_desc_assoc, Category.id_comp, Limits.Sigma.ι_map_assoc] at h
    exact h.symm
  · exact hF.fac _ none
  · exact Sigma.hom_ext _ _ fun i ↦ by
      rw [Sigma.ι_comp_desc_assoc]
      exact hF.fac _ (some i)
  · intro s m h₁ h₂
    refine hF.hom_ext fun j ↦ ?_
    rw [hF.fac]
    cases j with
    | none => exact h₁
    | some i =>
      have h := Sigma.ι (fun i ↦ F.obj (A i)) i ≫= h₂
      rw [Sigma.ι_comp_desc_assoc] at h
      exact h

/-- The image of a pushout along a coproduct of copies of `i : K ⟶ L` is a pushout along the
coproduct of copies of `F(i)`: the base point `F(∅)` of the summands cancels. -/
private theorem isPushout_map_sigma_attach (F : SSet.{u} ⥤ SSet.{u})
    [PreservesColimitsOfShape WalkingSpan F]
    [∀ I : Type u, PreservesColimitsOfShape (WidePushoutShape I) F] {I : Type u}
    {K L S P : SSet.{u}} (i : K ⟶ L) {t : (∐ fun _ : I ↦ K) ⟶ S} {r : S ⟶ P}
    {b : (∐ fun _ : I ↦ L) ⟶ P} (h : IsPushout t (Limits.Sigma.map fun _ ↦ i) r b) :
    IsPushout ((Sigma.desc fun j ↦ F.map (Sigma.ι (fun _ : I ↦ K) j)) ≫ F.map t)
      (Limits.Sigma.map fun _ ↦ F.map i) (F.map r)
      ((Sigma.desc fun j ↦ F.map (Sigma.ι (fun _ : I ↦ L) j)) ≫ F.map b) := by
  refine IsPushout.paste_horiz (IsPushout.of_top ?_ ?_ (isPushout_map_sigma F _)) (h.map F)
  · convert isPushout_map_sigma F (fun _ : I ↦ L) using 2
    · refine Sigma.hom_ext _ _ fun j ↦ ?_
      rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, Limits.Sigma.ι_map, ← Category.assoc,
        ← F.map_comp, initial.to_comp]
    · rw [← F.map_comp, initial.to_comp]
  · refine Sigma.hom_ext _ _ fun j ↦ ?_
    simp only [Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc, Sigma.ι_comp_desc,
      ← F.map_comp, Limits.Sigma.ι_map]

variable {F G : SSet.{u} ⥤ SSet.{u}} (η : F ⟶ G)

/-- `η` is a categorical equivalence at an object isomorphic to one where it is. -/
private theorem categoricalEquivalences_app_of_iso {X Y : SSet.{u}} (e : X ≅ Y)
    (h : categoricalEquivalences (η.app X)) : categoricalEquivalences (η.app Y) := by
  have he : η.app Y = F.map e.inv ≫ η.app X ≫ G.map e.hom := by
    rw [← η.naturality e.hom, ← Category.assoc, ← F.map_comp, e.inv_hom_id, F.map_id,
      Category.id_comp]
  rw [he]
  exact categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (categoricalEquivalences.comp_mem _ _ h (MorphismProperty.of_isIso _ _))

/-- The maps from the coproduct of the images of the summands commute with `η`. -/
private theorem sigmaDesc_naturality {I : Type u} (A : I → SSet.{u}) :
    (Sigma.desc fun j ↦ F.map (Sigma.ι A j)) ≫ η.app (∐ A) =
      (Limits.Sigma.map fun j ↦ η.app (A j)) ≫ Sigma.desc fun j ↦ G.map (Sigma.ι A j) :=
  Sigma.hom_ext _ _ fun j ↦ by simp [η.naturality]

variable [PreservesColimitsOfShape WalkingSpan F] [PreservesColimitsOfShape WalkingSpan G]
  [∀ I : Type u, PreservesColimitsOfShape (WidePushoutShape I) F]
  [∀ I : Type u, PreservesColimitsOfShape (WidePushoutShape I) G]

/-- **The attachment step.** If `F(i)` and `G(i)` are monomorphisms, then `η` is a categorical
equivalence at a pushout along a coproduct of copies of `i : K ⟶ L` once it is one at `K`, at
`L` and at the base. -/
private theorem categoricalEquivalences_app_of_isPushout {I : Type u} {K L S P : SSet.{u}}
    (i : K ⟶ L) [Mono (F.map i)] [Mono (G.map i)] {t : (∐ fun _ : I ↦ K) ⟶ S} {r : S ⟶ P}
    {b : (∐ fun _ : I ↦ L) ⟶ P} (h : IsPushout t (Limits.Sigma.map fun _ ↦ i) r b)
    (hK : categoricalEquivalences (η.app K)) (hL : categoricalEquivalences (η.app L))
    (hS : categoricalEquivalences (η.app S)) : categoricalEquivalences (η.app P) := by
  have hF := (isPushout_map_sigma_attach F i h).flip
  have hG := (isPushout_map_sigma_attach G i h).flip
  have eb : (Limits.Sigma.map fun _ ↦ F.map i) ≫ (Limits.Sigma.map fun _ ↦ η.app L) =
      (Limits.Sigma.map fun _ ↦ η.app K) ≫ Limits.Sigma.map fun _ : I ↦ G.map i :=
    Sigma.hom_ext _ _ fun j ↦ by simp
  have ec : ((Sigma.desc fun j ↦ F.map (Sigma.ι (fun _ : I ↦ K) j)) ≫ F.map t) ≫ η.app S =
      (Limits.Sigma.map fun _ ↦ η.app K) ≫
        (Sigma.desc fun j ↦ G.map (Sigma.ι (fun _ : I ↦ K) j)) ≫ G.map t := by
    rw [Category.assoc, η.naturality, reassoc_of% sigmaDesc_naturality]
  have hm := categoricalEquivalences_pushout_map_of_mono_left _ _ _ _ _ _ _ eb ec
    (categoricalEquivalences_sigmaMap _ fun _ ↦ hK)
    (categoricalEquivalences_sigmaMap _ fun _ ↦ hL) hS
  have compare : η.app P = hF.isoPushout.hom ≫ pushout.map _ _ _ _ _ _ _ eb ec ≫
      hG.isoPushout.inv := by
    apply hF.hom_ext
    · rw [Category.assoc, η.naturality, reassoc_of% sigmaDesc_naturality,
        ← Category.assoc _ hF.isoPushout.hom, hF.inl_isoPushout_hom, pushout.inl_desc_assoc,
        Category.assoc, hG.inl_isoPushout_inv]
    · rw [η.naturality, ← Category.assoc _ hF.isoPushout.hom, hF.inr_isoPushout_hom,
        pushout.inr_desc_assoc, Category.assoc, hG.inr_isoPushout_inv]
  rw [compare]
  exact categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (categoricalEquivalences.comp_mem _ _ hm (MorphismProperty.of_isIso _ _))

private abbrev emptyInclusion (X : SSet.{u}) : ((⊥ : X.Subcomplex) : SSet.{u}) ⟶ X :=
  Subcomplex.ι ⊥

open SSet.relativeCellComplexOfMono in
/-- `η` is a categorical equivalence at every skeleton. -/
private theorem categoricalEquivalences_app_skeleton
    (hF : ∀ n, Mono (F.map ∂Δ[n].ι)) (hG : ∀ n, Mono (G.map ∂Δ[n].ι))
    (h₀ : ∀ E : SSet.{u}, IsInitial E → categoricalEquivalences (η.app E))
    (hΔ : ∀ n : ℕ, categoricalEquivalences (η.app Δ[n])) (n : ℕ) (X : SSet.{u}) :
    categoricalEquivalences (η.app (skeletonOfMono (emptyInclusion X) n)) := by
  induction n generalizing X with
  | zero => exact h₀ _ (Subcomplex.isInitialBot.ofIso (SSet.relativeCellComplex X).isoBot.symm)
  | succ n ih =>
    let D := (∂Δ[n] : SSet.{u})
    have hD := categoricalEquivalences_app_of_iso η
      (skeletonOfMonoIsoOfHasDimensionLT (emptyInclusion D) n) (ih D)
    have := hF n
    have := hG n
    exact categoricalEquivalences_app_of_isPushout η ∂Δ[n].ι
      (isPushout (emptyInclusion X) n) hD (hΔ n) (ih X)

/-- **Cellular induction for a comparison of join-like functors.** Let `F` and `G` be
endofunctors of simplicial sets that preserve pushouts, sequential colimits and wide pushouts,
and send each boundary inclusion `∂Δ[n] ⊆ Δ[n]` to a monomorphism. A natural transformation
`η : F ⟶ G` lies in `SSet.categoricalEquivalences` at every simplicial set once it does at the
initial simplicial sets and at the standard simplices. -/
theorem categoricalEquivalences_app_of_stdSimplex
    [PreservesColimitsOfShape ℕ F] [PreservesColimitsOfShape ℕ G]
    (hF : ∀ n, Mono (F.map ∂Δ[n].ι)) (hG : ∀ n, Mono (G.map ∂Δ[n].ι))
    (h₀ : ∀ E : SSet.{u}, IsInitial E → categoricalEquivalences (η.app E))
    (hΔ : ∀ n : ℕ, categoricalEquivalences (η.app Δ[n])) (X : SSet.{u}) :
    categoricalEquivalences (η.app X) := by
  let S := SSet.relativeCellComplex X
  let ηS := Functor.whiskerLeft S.F η
  have hS : categoricalEquivalences (colimMap ηS) := categoricalEquivalences_colimMap_of_sequence
    ηS (fun n ↦ categoricalEquivalences_app_skeleton η hF hG h₀ hΔ n X)
  let hFc := isColimitOfPreserves F S.isColimit
  let hGc := isColimitOfPreserves G S.isColimit
  let eF := hFc.coconePointUniqueUpToIso (colimit.isColimit (S.F ⋙ F))
  let eG := (colimit.isColimit (S.F ⋙ G)).coconePointUniqueUpToIso hGc
  have compare : η.app X = eF.hom ≫ colimMap ηS ≫ eG.hom := by
    apply hFc.hom_ext
    intro n
    change F.map (S.incl.app n) ≫ η.app X = F.map (S.incl.app n) ≫ eF.hom ≫ colimMap ηS ≫ eG.hom
    have hn : F.map (S.incl.app n) ≫ η.app X = η.app (S.F.obj n) ≫ G.map (S.incl.app n) :=
      η.naturality (S.incl.app n)
    have hf : F.map (S.incl.app n) ≫ eF.hom = colimit.ι (S.F ⋙ F) n :=
      hFc.comp_coconePointUniqueUpToIso_hom _ n
    have hg : colimit.ι (S.F ⋙ G) n ≫ eG.hom = G.map (S.incl.app n) :=
      (colimit.isColimit (S.F ⋙ G)).comp_coconePointUniqueUpToIso_hom hGc n
    rw [hn, reassoc_of% hf, ι_colimMap_assoc, hg]
    rfl
  rw [compare]
  exact categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (categoricalEquivalences.comp_mem _ _ hS (MorphismProperty.of_isIso _ _))

end Induction

section Colimits

variable {J : Type*} [Category* J] {K : J ⥤ SSet.{u} × SSet.{u}}

/-- The fat join of a diagram of pairs is a colimit when the two factors and their products
are. The cylinder is then a colimit too, since `- ⊗ Δ¹` preserves colimits. -/
private def isColimitFatJoinMapCocone (c : Cocone K)
    (h₁ : IsColimit ((CategoryTheory.Prod.fst SSet.{u} SSet.{u}).mapCocone c))
    (h₂ : IsColimit ((CategoryTheory.Prod.snd SSet.{u} SSet.{u}).mapCocone c))
    (h₁₂ : IsColimit ((tensor SSet.{u}).mapCocone c)) :
    IsColimit (fatJoinBifunctor.mapCocone c) := by
  let h₃ := isColimitOfPreserves (tensorRight (Δ[1] : SSet.{u})) h₁₂
  let a (s : Cocone (K ⋙ fatJoinBifunctor)) : Cocone (K ⋙ CategoryTheory.Prod.fst _ _) :=
    ⟨s.pt, ⟨fun j ↦ fatJoinInl _ _ ≫ s.ι.app j, fun j j' f ↦ by
      dsimp
      rw [Category.comp_id]
      exact (fatJoin.inl_map_assoc _ _ (s.ι.app j')).symm.trans (fatJoinInl _ _ ≫= s.w f)⟩⟩
  let b (s : Cocone (K ⋙ fatJoinBifunctor)) : Cocone (K ⋙ CategoryTheory.Prod.snd _ _) :=
    ⟨s.pt, ⟨fun j ↦ fatJoinInr _ _ ≫ s.ι.app j, fun j j' f ↦ by
      dsimp
      rw [Category.comp_id]
      exact (fatJoin.inr_map_assoc _ _ (s.ι.app j')).symm.trans (fatJoinInr _ _ ≫= s.w f)⟩⟩
  let k (s : Cocone (K ⋙ fatJoinBifunctor)) : Cocone ((K ⋙ tensor _) ⋙ tensorRight Δ[1]) :=
    ⟨s.pt, ⟨fun j ↦ fatJoinCylinder _ _ ≫ s.ι.app j, fun j j' f ↦ by
      dsimp
      rw [Category.comp_id]
      exact (fatJoin.cylinder_map_assoc _ _ (s.ι.app j')).symm.trans
        (fatJoinCylinder _ _ ≫= s.w f)⟩⟩
  refine
    { desc s := fatJoin.desc (h₁.desc (a s)) (h₃.desc (k s)) (h₂.desc (b s)) ?_ ?_
      fac s j := ?_
      uniq s m hm := ?_ }
  · refine h₁₂.hom_ext fun j ↦ ?_
    have := h₃.fac (k s) j
    have := h₁.fac (a s) j
    simp_all [← SSet.ι₀_comp_assoc]
    exact ι₀_fatJoinCylinder_assoc _ _ _
  · refine h₁₂.hom_ext fun j ↦ ?_
    have := h₃.fac (k s) j
    have := h₂.fac (b s) j
    simp_all [← SSet.ι₁_comp_assoc]
    exact ι₁_fatJoinCylinder_assoc _ _ _
  · apply fatJoin.hom_ext
    · exact (fatJoin.inl_map_assoc _ _ _).trans
        (((c.ι.app j).1 ≫= fatJoin.inl_desc _ _ _ _ _).trans (h₁.fac (a s) j))
    · exact (fatJoin.cylinder_map_assoc _ _ _).trans
        ((_ ≫= fatJoin.cylinder_desc _ _ _ _ _).trans (h₃.fac (k s) j))
    · exact (fatJoin.inr_map_assoc _ _ _).trans
        (((c.ι.app j).2 ≫= fatJoin.inr_desc _ _ _ _ _).trans (h₂.fac (b s) j))
  · apply fatJoin.hom_ext
    · refine (h₁.hom_ext fun j ↦ ?_).trans (fatJoin.inl_desc _ _ _ _ _).symm
      exact ((fatJoin.inl_map_assoc _ _ _).symm.trans (fatJoinInl _ _ ≫= hm j)).trans
        (h₁.fac (a s) j).symm
    · refine (h₃.hom_ext fun j ↦ ?_).trans (fatJoin.cylinder_desc _ _ _ _ _).symm
      exact ((fatJoin.cylinder_map_assoc _ _ _).symm.trans (fatJoinCylinder _ _ ≫= hm j)).trans
        (h₃.fac (k s) j).symm
    · refine (h₂.hom_ext fun j ↦ ?_).trans (fatJoin.inr_desc _ _ _ _ _).symm
      exact ((fatJoin.inr_map_assoc _ _ _).symm.trans (fatJoinInr _ _ ≫= hm j)).trans
        (h₂.fac (b s) j).symm

/-- The fat join with the right factor held fixed. -/
abbrev fatJoinFixedRight (Y : SSet.{u}) : SSet.{u} ⥤ SSet.{u} :=
  (𝟭 SSet.{u}).prod' ((Functor.const SSet.{u}).obj Y) ⋙ fatJoinBifunctor

/-- The fat join with the left factor held fixed. -/
abbrev fatJoinFixedLeft (X : SSet.{u}) : SSet.{u} ⥤ SSet.{u} :=
  ((Functor.const SSet.{u}).obj X).prod' (𝟭 SSet.{u}) ⋙ fatJoinBifunctor

/-- Joining with a fixed right factor preserves connected colimits. -/
instance fatJoinFixedRight_preservesConnectedColimits (Y : SSet.{u}) (J : Type*) [Category* J]
    [IsConnected J] : PreservesColimitsOfShape J (fatJoinFixedRight Y) :=
  ⟨⟨fun {c} hc ↦ ⟨isColimitFatJoinMapCocone
    (((𝟭 SSet.{u}).prod' ((Functor.const SSet.{u}).obj Y)).mapCocone c) hc
    (isColimitConstCocone J Y) (isColimitOfPreserves (tensorRight Y) hc)⟩⟩⟩

/-- Joining with a fixed left factor preserves connected colimits. -/
instance fatJoinFixedLeft_preservesConnectedColimits (X : SSet.{u}) (J : Type*) [Category* J]
    [IsConnected J] : PreservesColimitsOfShape J (fatJoinFixedLeft X) :=
  ⟨⟨fun {c} hc ↦ ⟨isColimitFatJoinMapCocone
    ((((Functor.const SSet.{u}).obj X).prod' (𝟭 SSet.{u})).mapCocone c)
    (isColimitConstCocone J X) hc (isColimitOfPreserves (tensorLeft X) hc)⟩⟩⟩

end Colimits

section Mono

/-! A simplex of `X ⋄ Y` is a simplex of `X`, a simplex of `Y`, or a cylinder simplex whose time
coordinate is not constant. These normal forms detect monomorphisms of fat joins. -/

/-- The constant `n`-simplex of `Δ¹` at the vertex `i`. -/
private abbrev constEdge (n : SimplexCategoryᵒᵖ) (i : Fin 2) : (Δ[1] : SSet.{u}).obj n :=
  (Δ[1] : SSet.{u}).map (n.unop.const _ 0).op (stdSimplex.obj₀Equiv.symm i)

private theorem constEdge_zero_ne_one (n : SimplexCategoryᵒᵖ) :
    constEdge.{u} n 0 ≠ constEdge n 1 := by
  intro h
  have := congrArg ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ n.unop 0).op) h
  simp only [constEdge, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    Subsingleton.elim (SimplexCategory.const ⦋0⦌ n.unop 0 ≫ n.unop.const _ 0) (𝟙 _),
    op_id] at this
  have := congrArg (fun t : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ t 0) this
  simp [stdSimplex.const] at this

variable {X Y X' Y' : SSet.{u}} {n : SimplexCategoryᵒᵖ}

/-- Normal forms of the `n`-simplices of `X ⋄ Y`. -/
private abbrev Code (X Y : SSet.{u}) (n : SimplexCategoryᵒᵖ) : Type u :=
  X.obj n ⊕ Y.obj n ⊕ ((X ⊗ Y) ⊗ Δ[1] : SSet.{u}).obj n

open Classical in
/-- A cylinder simplex at the constant time `0` is a simplex of `X`, and one at the constant
time `1` is a simplex of `Y`. -/
private def cylinderCode (c : ((X ⊗ Y) ⊗ Δ[1] : SSet.{u}).obj n) : Code X Y n :=
  if c.2 = constEdge n 0 then .inl c.1.1
  else if c.2 = constEdge n 1 then .inr (.inl c.1.2) else .inr (.inr c)

private theorem lowerSquare (X Y : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    IsPushout ((SSet.ι₀ : X ⊗ Y ⟶ _).app n) ((fst X Y).app n)
      ((pushout.inl (SSet.ι₀ : X ⊗ Y ⟶ _) (fst X Y)).app n)
      ((pushout.inr (SSet.ι₀ : X ⊗ Y ⟶ _) (fst X Y)).app n) :=
  (IsPushout.of_hasPushout (SSet.ι₀ : X ⊗ Y ⟶ _) (fst X Y)).map ((evaluation _ (Type u)).obj n)

private theorem upperSquare (X Y : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    IsPushout ((fatJoinUpperEnd X Y).app n) ((snd X Y).app n)
      ((pushout.inl (fatJoinUpperEnd X Y) (snd X Y)).app n)
      ((pushout.inr (fatJoinUpperEnd X Y) (snd X Y)).app n) :=
  (IsPushout.of_hasPushout (fatJoinUpperEnd X Y) (snd X Y)).map ((evaluation _ (Type u)).obj n)

/-- The normal form of a simplex of `X ⋄ Y`. -/
private def code (X Y : SSet.{u}) (n : SimplexCategoryᵒᵖ) : (fatJoin X Y).obj n ⟶ Code X Y n :=
  (upperSquare X Y n).desc
    ((lowerSquare X Y n).desc (↾cylinderCode) (↾Sum.inl)
      (ConcreteCategory.hom_ext _ _ fun _ ↦ ite_eq_left rfl))
    (↾fun y ↦ .inr (.inl y)) (ConcreteCategory.hom_ext _ _ fun p ↦ by
      have h := ConcreteCategory.congr_hom ((lowerSquare X Y n).inl_desc (↾cylinderCode)
        (↾Sum.inl) (ConcreteCategory.hom_ext _ _ fun _ ↦ ite_eq_left rfl)) (SSet.ι₁.app n p)
      refine h.trans ?_
      change cylinderCode ((p, constEdge n 1) : ((X ⊗ Y) ⊗ Δ[1] : SSet.{u}).obj n) = _
      dsimp only [cylinderCode]
      rw [ite_eq_right (constEdge_zero_ne_one n).symm, ite_eq_left rfl]
      rfl)

private theorem code_cylinder (c : ((X ⊗ Y) ⊗ Δ[1] : SSet.{u}).obj n) :
    code X Y n ((fatJoinCylinder X Y).app n c) = cylinderCode c :=
  (ConcreteCategory.congr_hom ((upperSquare X Y n).inl_desc _ _ _) _).trans
    (ConcreteCategory.congr_hom ((lowerSquare X Y n).inl_desc _ _ _) c)

private theorem code_inl (x : X.obj n) : code X Y n ((fatJoinInl X Y).app n x) = .inl x :=
  (ConcreteCategory.congr_hom ((upperSquare X Y n).inl_desc _ _ _) _).trans
    (ConcreteCategory.congr_hom ((lowerSquare X Y n).inr_desc _ _ _) x)

private theorem code_inr (y : Y.obj n) : code X Y n ((fatJoinInr X Y).app n y) = .inr (.inl y) :=
  ConcreteCategory.congr_hom ((upperSquare X Y n).inr_desc _ _ _) y

/-- Every simplex of `X ⋄ Y` comes from `X`, from `Y` or from the cylinder. -/
private theorem fatJoin_cases (p : (fatJoin X Y).obj n) :
    (∃ x, (fatJoinInl X Y).app n x = p) ∨ (∃ y, (fatJoinInr X Y).app n y = p) ∨
      ∃ c, (fatJoinCylinder X Y).app n c = p := by
  obtain ⟨l, rfl⟩ | ⟨y, rfl⟩ := Types.eq_or_eq_of_isPushout (upperSquare X Y n) p
  · obtain ⟨c, rfl⟩ | ⟨x, rfl⟩ := Types.eq_or_eq_of_isPushout (lowerSquare X Y n) l
    · exact .inr (.inr ⟨c, rfl⟩)
    · exact .inl ⟨x, rfl⟩
  · exact .inr (.inl ⟨y, rfl⟩)

/-- The simplex with a given normal form. -/
private def decode : Code X Y n → (fatJoin X Y).obj n :=
  Sum.elim ((fatJoinInl X Y).app n)
    (Sum.elim ((fatJoinInr X Y).app n) ((fatJoinCylinder X Y).app n))

private theorem decode_code (p : (fatJoin X Y).obj n) : decode (code X Y n p) = p := by
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨c, rfl⟩ := fatJoin_cases p
  · rw [code_inl]; rfl
  · rw [code_inr]; rfl
  · rw [code_cylinder, cylinderCode]
    split_ifs with h₀ h₁
    · have hc : c = SSet.ι₀.app n c.1 := Prod.ext rfl h₀
      conv_rhs => rw [hc]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_fatJoinCylinder X Y) n) c.1).symm
    · have hc : c = SSet.ι₁.app n c.1 := Prod.ext rfl h₁
      conv_rhs => rw [hc]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_fatJoinCylinder X Y) n) c.1).symm
    · rfl

private theorem app_apply_of_eq {A B C D : SSet.{u}} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C}
    {d : C ⟶ D} (h : a ≫ b = c ≫ d) (x : A.obj n) : b.app n (a.app n x) = d.app n (c.app n x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h n) x

/-- `fatJoin.map f g` acts on normal forms componentwise. -/
private theorem code_map (f : X ⟶ X') (g : Y ⟶ Y') (p : (fatJoin X Y).obj n) :
    code X' Y' n ((fatJoin.map f g).app n p) =
      Sum.map (f.app n) (Sum.map (g.app n) (((f ⊗ₘ g) ▷ Δ[1]).app n)) (code X Y n p) := by
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨c, rfl⟩ := fatJoin_cases p
  · rw [app_apply_of_eq (fatJoin.inl_map f g), code_inl, code_inl]
    rfl
  · rw [app_apply_of_eq (fatJoin.inr_map f g), code_inr, code_inr]
    rfl
  · rw [app_apply_of_eq (fatJoin.cylinder_map f g), code_cylinder, code_cylinder]
    change cylinderCode (((f.app n c.1.1, g.app n c.1.2), c.2) :
      ((X' ⊗ Y') ⊗ Δ[1] : SSet.{u}).obj n) = _
    simp only [cylinderCode]
    split_ifs <;> rfl

/-- **The fat join preserves monomorphisms** in both factors. -/
instance mono_fatJoin_map (f : X ⟶ X') (g : Y ⟶ Y') [Mono f] [Mono g] :
    Mono (fatJoin.map f g) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  have hf := (mono_iff_injective (f.app n)).1 inferInstance
  have hg := (mono_iff_injective (g.app n)).1 inferInstance
  have hc : Function.Injective (((f ⊗ₘ g) ▷ Δ[1]).app n) := fun a b h ↦
    Prod.ext (Prod.ext (hf (congrArg (·.1.1) h)) (hg (congrArg (·.1.2) h))) (congrArg (·.2) h)
  intro p q h
  have h' := congrArg (code X' Y' n) h
  rw [code_map, code_map] at h'
  rw [← decode_code p, ← decode_code q, hf.sumMap (hg.sumMap hc) h']

/-- The images of `A ⋄ Y` and `X ⋄ B` in `X ⋄ Y` meet in the image of `A ⋄ B`. -/
theorem fatJoin_range_inf {A B X Y : SSet.{u}} (k : A ⟶ X) (j : B ⟶ Y) :
    Subcomplex.range (fatJoin.map k (𝟙 Y)) ⊓ Subcomplex.range (fatJoin.map (𝟙 X) j) =
      Subcomplex.range (fatJoin.map k j) := by
  apply le_antisymm
  · rintro n z ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    have h := congrArg (code X Y n) hb
    rw [code_map, code_map] at h
    obtain ⟨ca, hca⟩ : ∃ ca, code A Y n a = ca := ⟨_, rfl⟩
    obtain ⟨cb, hcb⟩ : ∃ cb, code X B n b = cb := ⟨_, rfl⟩
    have ha := decode_code a
    rw [hca] at ha h
    rw [hcb] at h
    subst ha
    rcases ca with x | y | c
    · exact ⟨(fatJoinInl A B).app n x, (app_apply_of_eq (fatJoin.inl_map k j) x).trans
        (app_apply_of_eq (fatJoin.inl_map k (𝟙 Y)) x).symm⟩
    · rcases cb with x' | y' | c'
      · cases h
      · have hy : (𝟙 Y : Y ⟶ Y).app n y = j.app n y' := by
          simpa only [Sum.map_inr, Sum.map_inl, Sum.inr.injEq, Sum.inl.injEq] using h.symm
        exact ⟨(fatJoinInr A B).app n y', (app_apply_of_eq (fatJoin.inr_map k j) y').trans
          (hy ▸ (app_apply_of_eq (fatJoin.inr_map k (𝟙 Y)) y).symm)⟩
      · cases h
    · rcases cb with x' | y' | c'
      · cases h
      · cases h
      · have hc : ((k ⊗ₘ 𝟙 Y) ▷ Δ[1]).app n c = ((𝟙 X ⊗ₘ j) ▷ Δ[1]).app n c' := by
          simpa only [Sum.map_inr, Sum.inr.injEq] using h.symm
        refine ⟨(fatJoinCylinder A B).app n ((c.1.1, c'.1.2), c.2),
          (app_apply_of_eq (fatJoin.cylinder_map k j) _).trans
            (Eq.trans ?_ (app_apply_of_eq (fatJoin.cylinder_map k (𝟙 Y)) c).symm)⟩
        have h₂ := congrArg (fun w : ((X ⊗ Y) ⊗ Δ[1] : SSet.{u}).obj n ↦ w.1.2) hc
        change (fatJoinCylinder X Y).app n ((k.app n c.1.1, j.app n c'.1.2), c.2) =
          (fatJoinCylinder X Y).app n ((k.app n c.1.1, (𝟙 Y : Y ⟶ Y).app n c.1.2), c.2)
        rw [show (𝟙 Y : Y ⟶ Y).app n c.1.2 = j.app n c'.1.2 from h₂]
  · rintro n z ⟨w, rfl⟩
    refine ⟨⟨(fatJoin.map (𝟙 A) j).app n w, ?_⟩, ⟨(fatJoin.map k (𝟙 B)).app n w, ?_⟩⟩
    · exact app_apply_of_eq (show fatJoin.map (𝟙 A) j ≫ fatJoin.map k (𝟙 Y) =
        𝟙 _ ≫ fatJoin.map k j by rw [← fatJoin.map_comp]; simp) w
    · exact app_apply_of_eq (show fatJoin.map k (𝟙 B) ≫ fatJoin.map (𝟙 X) j =
        𝟙 _ ≫ fatJoin.map k j by rw [← fatJoin.map_comp]; simp) w

end Mono

section Initial

variable {E : SSet.{u}} (hE : IsInitial E)
include hE

/-- With an initial left factor, `Y ⟶ E ⋄ Y` is an isomorphism. -/
theorem isIso_fatJoinInr_of_isInitial (Y : SSet.{u}) : IsIso (fatJoinInr E Y) := by
  have h₁ : IsInitial (E ⊗ Y) := hE.ofIso (mulZero hE).symm
  have : IsIso (SSet.ι₀ : E ⊗ Y ⟶ _) := isIso_of_isInitial h₁ (h₁.ofIso (mulZero h₁).symm) _
  have : IsIso (fatJoinUpperEnd E Y) :=
    isIso_of_isInitial h₁ (hE.ofIso (asIso (pushout.inr _ _))) _
  exact inferInstanceAs (IsIso (pushout.inr _ _))

/-- With an initial right factor, `X ⟶ X ⋄ E` is an isomorphism. -/
theorem isIso_fatJoinInl_of_isInitial (X : SSet.{u}) : IsIso (fatJoinInl X E) := by
  have h₁ : IsInitial (X ⊗ E) := hE.ofIso (zeroMul hE).symm
  have : IsIso (SSet.ι₀ : X ⊗ E ⟶ _) := isIso_of_isInitial h₁ (h₁.ofIso (mulZero h₁).symm) _
  have : IsIso (snd X E) := isIso_of_isInitial h₁ hE _
  exact inferInstanceAs (IsIso (pushout.inr _ _ ≫ pushout.inl _ _))

/-- With an initial left factor, the comparison `E ⋄ Y ⟶ E ⋆ Y` is an isomorphism. -/
theorem isIso_fatJoinComparison_of_isInitial_left (Y : SSet.{u}) :
    IsIso (fatJoinComparison E Y) := by
  have := isIso_fatJoinInr_of_isInitial hE Y
  have : IsIso (fatJoinInr E Y ≫ fatJoinComparison E Y) := by
    rw [fatJoinInr_comparison]
    exact (simplicialJoinLeftUnitIso hE Y).isIso_hom
  exact IsIso.of_isIso_comp_left (fatJoinInr E Y) _

/-- With an initial right factor, the comparison `X ⋄ E ⟶ X ⋆ E` is an isomorphism. -/
theorem isIso_fatJoinComparison_of_isInitial_right (X : SSet.{u}) :
    IsIso (fatJoinComparison X E) := by
  have := isIso_fatJoinInl_of_isInitial hE X
  have : IsIso (fatJoinInl X E ≫ fatJoinComparison X E) := by
    rw [fatJoinInl_comparison]
    exact (simplicialJoinRightUnitIso hE X).isIso_hom
  exact IsIso.of_isIso_comp_left (fatJoinInl X E) _

end Initial

/-- The comparison `X ⋄ Y ⟶ X ⋆ Y` with the right factor held fixed. -/
@[expose, simps]
def fatJoinComparisonFixedRight (Y : SSet.{u}) :
    fatJoinFixedRight Y ⟶ simplicialJoinFixedRight Y where
  app X := fatJoinComparison X Y
  naturality _ _ f := fatJoinComparison_naturality f (𝟙 Y)

/-- The comparison `X ⋄ Y ⟶ X ⋆ Y` with the left factor held fixed. -/
@[expose, simps]
def fatJoinComparisonFixedLeft (X : SSet.{u}) :
    fatJoinFixedLeft X ⟶ simplicialJoinFixedLeft X where
  app Y := fatJoinComparison X Y
  naturality _ _ g := fatJoinComparison_naturality (𝟙 X) g

/-- **HTT Proposition 4.2.1.2**, for the shared test: for all simplicial sets `X` and `Y`, the
comparison `X ⋄ Y ⟶ X ⋆ Y` lies in `SSet.categoricalEquivalences`. -/
theorem categoricalEquivalences_fatJoinComparison (X Y : SSet.{u}) :
    categoricalEquivalences (fatJoinComparison X Y) := by
  have hR (n : ℕ) (X : SSet.{u}) : categoricalEquivalences (fatJoinComparison X Δ[n]) := by
    let := simplicialJoinFixedRight_preservesConnectedColimits WalkingSpan (Δ[n] : SSet.{u})
    let := simplicialJoinFixedRight_preservesConnectedColimits ℕ (Δ[n] : SSet.{u})
    let (I : Type u) := simplicialJoinFixedRight_preservesConnectedColimits (WidePushoutShape I)
      (Δ[n] : SSet.{u})
    exact categoricalEquivalences_app_of_stdSimplex (fatJoinComparisonFixedRight Δ[n])
      (fun k ↦ mono_fatJoin_map ∂Δ[k].ι (𝟙 _))
      (fun k ↦ simplicialJoin_map_mono ∂Δ[k].ι (𝟙 _))
      (fun _ hE ↦ have := isIso_fatJoinComparison_of_isInitial_left hE Δ[n]
        MorphismProperty.of_isIso _ (fatJoinComparison _ _))
      (fun m ↦ categoricalEquivalences_fatJoinComparison_stdSimplex m n) X
  let := simplicialJoinFixedLeft_preservesConnectedColimits WalkingSpan X
  let := simplicialJoinFixedLeft_preservesConnectedColimits ℕ X
  let (I : Type u) := simplicialJoinFixedLeft_preservesConnectedColimits (WidePushoutShape I) X
  exact categoricalEquivalences_app_of_stdSimplex (fatJoinComparisonFixedLeft X)
    (fun k ↦ mono_fatJoin_map (𝟙 _) ∂Δ[k].ι)
    (fun k ↦ simplicialJoin_map_mono (𝟙 _) ∂Δ[k].ι)
    (fun _ hE ↦ have := isIso_fatJoinComparison_of_isInitial_right hE X
      MorphismProperty.of_isIso _ (fatJoinComparison _ _))
    (fun n ↦ hR n X) Y

/-- **HTT Proposition 4.2.1.2** in the sense of HTT Definition 1.1.5.14, through the proved
direction of HTT Proposition 2.2.5.8. -/
theorem isCategoricalEquivalence_fatJoinComparison (X Y : SSet.{u}) :
    SimplicialMap.IsCategoricalEquivalence (fatJoinComparison X Y) :=
  SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_fatJoinComparison X Y)

/-- **HTT Corollary 4.2.1.3**, for the shared test: categorical equivalences `X ⟶ X'` and
`Y ⟶ Y'` induce a categorical equivalence `X ⋆ Y ⟶ X' ⋆ Y'`. The fat join has this property
(`categoricalEquivalences_fatJoin_map`), and the comparisons are categorical equivalences. -/
theorem categoricalEquivalences_simplicialJoin_map {X Y X' Y' : SSet.{u}} {f : X ⟶ X'}
    {g : Y ⟶ Y'} (hf : categoricalEquivalences f) (hg : categoricalEquivalences g) :
    categoricalEquivalences (simplicialJoinBifunctor.map (f ×ₘ g)) := by
  refine categoricalEquivalences.of_precomp _ _ (categoricalEquivalences_fatJoinComparison X Y) ?_
  rw [← fatJoinComparison_naturality]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_fatJoin_map hf hg)
    (categoricalEquivalences_fatJoinComparison X' Y')

/-- The conclusion of `categoricalEquivalences_simplicialJoin_map` in the sense of HTT
Definition 1.1.5.14. The hypotheses remain the shared test; the printed hypotheses need the
converse direction of HTT Proposition 2.2.5.8. -/
theorem isCategoricalEquivalence_simplicialJoin_map {X Y X' Y' : SSet.{u}} {f : X ⟶ X'}
    {g : Y ⟶ Y'} (hf : categoricalEquivalences f) (hg : categoricalEquivalences g) :
    SimplicialMap.IsCategoricalEquivalence (simplicialJoinBifunctor.map (f ×ₘ g)) :=
  SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_simplicialJoin_map hf hg)

end

end HigherToposTheory
