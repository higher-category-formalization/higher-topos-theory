/-
`mono_map_sigmaMap` and `emptyInclusion` are the private declarations of the same names,
`isRightCofinal_app_sigma` follows the private `kanTest_coproduct`, and the proofs of
`isRightCofinal_app_skeleton` and `isRightCofinal_app_of_isRightCofinal_app_stdSimplex` follow
those of the private `kanTest_skeleton` and of `isIso_toKanHomotopyCategory_map_iff_simplex_tests`,
all in LeanFormalizations/Quasicategories/KanSimplexTests.lean at
196e5d653bad65d020346d2adf1568ccaca0bd6b.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter4.Cofinality
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter2.SimplicialSetInduction
import LeanFormalizations.Quasicategories.CofinalComposition
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Cofinality of a natural transformation from its values on simplices

Let `F : SSet ⥤ SSet` preserve colimits and send each boundary inclusion `∂Δ[n] ⊆ Δ[n]` to a
monomorphism, and let `η : F ⟶ 𝟭` be a natural transformation. If every component
`η_{Δ[n]} : F Δ[n] ⟶ Δ[n]` is cofinal in the sense of
[HTT Definition 4.1.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=241)
(April 9, 2017, printed p. 223, PDF p. 241), then so is every component `η_K : F K ⟶ K`
(`isCofinal_app_of_isCofinal_app_stdSimplex`). The same statement for the shared predicate is
`isRightCofinal_app_of_isRightCofinal_app_stdSimplex`.

## The proof

We follow the skeletal induction of the shared simplex tests
(`LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_simplex_tests`). The
skeleta of `K` are those of the relative cell complex `∅ ⟶ K` from Mathlib. The `n + 1`-skeleton
is the pushout of the `n`-skeleton along the coproduct of the boundary inclusions of the
nondegenerate `n`-simplices of `K`. The gluing statements of
`HigherToposTheory.Chapter4.SectionSpaceGluing` replace the Kan homotopy category arguments of
the shared tests. The same assembly route was also sketched by the independent reviewer of
Book #272.

* The `0`-skeleton is empty, and `F` preserves the initial object. So `η` is an isomorphism
  there, and isomorphisms are cofinal.
* By induction, `η` is cofinal at every `n`-skeleton. The `n`-skeleton of `∂Δ[n]` is all of
  `∂Δ[n]`, so `η` is cofinal at `∂Δ[n]`. It is cofinal at `Δ[n]` by hypothesis.
* Cofinal maps glue along coproducts (`isRightCofinal_of_isColimit_of_isDiscrete`). So `η` is
  cofinal at the coproducts of copies of `∂Δ[n]` and of `Δ[n]`.
* Cofinal maps glue along pushouts of monomorphisms (`isRightCofinal_of_isPushout`). The
  coproduct of boundary inclusions is a monomorphism, and so is its image under `F`, because `F`
  preserves coproducts and coproducts of monomorphisms of simplicial sets are monomorphisms.
  Since `F` also preserves the pushout, `η` is cofinal at the `n + 1`-skeleton.
* Cofinal maps glue along sequential colimits of monomorphisms
  (`isRightCofinal_of_isColimit_nat`). The skeleton inclusions are monomorphisms. Their images
  under `F` are pushouts of the image of the coproduct of boundary inclusions, so they are
  monomorphisms as well. Hence `η` is cofinal at `K`, the colimit of its skeleta.

## Source

HTT does not state this result. It is unit G-U2 of hub tracker #1940, which proves HTT
Proposition 4.2.3.14 by a **non-source route**. `HigherToposTheory.Chapter4.CofinalNerve` (G-U3)
applies the statement here to the last-vertex maps `categoryOfSimplicesLastVertexNatTrans` of the
functor `categoryOfSimplicesNerve`, which preserves colimits and monomorphisms. HTT's own proof of
Proposition 4.2.3.14 goes through Lemma 4.2.3.13 instead. Nothing here depends on HTT beyond
Definition 4.1.1.1, so the module is a candidate for upstreaming to lean-formalizations (hub
#1898), together with `HigherToposTheory.Chapter4.SectionSpaceGluing`.
-/

public section

open CategoryTheory Limits MorphismProperty
open LeanFormalizations.Quasicategories (IsRightCofinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

open SSet

/-- A colimit-preserving endofunctor of simplicial sets sends a coproduct of maps to a
monomorphism if it sends each of them to a monomorphism. -/
private theorem mono_map_sigmaMap (F : SSet.{u} ⥤ SSet.{u}) [PreservesColimits F]
    {I : Type u} {A B : I → SSet.{u}} (f : ∀ i, A i ⟶ B i) (h : ∀ i, Mono (F.map (f i))) :
    Mono (F.map (Limits.Sigma.map f)) := by
  let α : Discrete.functor A ⟶ Discrete.functor B := Discrete.natTrans fun i ↦ f i.as
  refine IsStableUnderColimitsOfShape.condition (W := monomorphisms SSet.{u}) _ _ _ _
    (isColimitOfPreserves F (coproductIsCoproduct A))
    (isColimitOfPreserves F (coproductIsCoproduct B)) (Functor.whiskerRight α F)
    (fun i ↦ h i.as) (F.map (Limits.Sigma.map f)) ?_
  intro i
  change F.map (Sigma.ι A i.as) ≫ F.map (Limits.Sigma.map f) =
    F.map (f i.as) ≫ F.map (Sigma.ι B i.as)
  rw [← Functor.map_comp, ← Functor.map_comp, Sigma.ι_map]

/-- Isomorphisms are right cofinal. -/
private theorem isRightCofinal_of_isIso {S T : SSet.{u}} (f : S ⟶ T) [IsIso f] :
    IsRightCofinal f :=
  (isCofinal_iff_isRightCofinal f).1 (isCofinal_of_isIso f)

variable {F : SSet.{u} ⥤ SSet.{u}} [PreservesColimits F]

/-- A natural transformation to the identity is right cofinal at a coproduct if it is right
cofinal at each summand. -/
private theorem isRightCofinal_app_sigma (η : F ⟶ 𝟭 SSet.{u}) {I : Type u} (A : I → SSet.{u})
    (h : ∀ i, IsRightCofinal (η.app (A i))) : IsRightCofinal (η.app (∐ A)) :=
  isRightCofinal_of_isColimit_of_isDiscrete (coproductIsCoproduct A)
    (isColimitOfPreserves F (coproductIsCoproduct A))
    (Functor.whiskerLeft (Discrete.functor A) η) (η.app (∐ A))
    (fun i ↦ η.naturality (Sigma.ι A i.as)) (fun i ↦ h i.as)

private abbrev emptyInclusion (X : SSet.{u}) : ((⊥ : X.Subcomplex) : SSet.{u}) ⟶ X :=
  Subcomplex.ι ⊥

open SSet.relativeCellComplexOfMono in
/-- The image under `F` of the inclusion of the `n`-skeleton into the `n + 1`-skeleton is a
monomorphism. It is a pushout of the image of the coproduct of boundary inclusions. -/
private theorem mono_map_skeletonInclusion (hF : ∀ n, Mono (F.map (boundary n).ι))
    (X : SSet.{u}) (n : ℕ) : Mono (F.map (r (emptyInclusion X) n)) := by
  let k := emptyInclusion X
  have : Mono (F.map (l k n)) :=
    mono_map_sigmaMap F (fun _ : Cell k n ↦ (boundary n).ι) (fun _ ↦ hF n)
  exact (monomorphisms SSet.{u}).of_isPushout (F.map_isPushout (isPushout k n)) this

open SSet.relativeCellComplexOfMono in
/-- A natural transformation to the identity that is right cofinal at every standard simplex is
right cofinal at every skeleton. -/
private theorem isRightCofinal_app_skeleton (hF : ∀ n, Mono (F.map (boundary n).ι))
    (η : F ⟶ 𝟭 SSet.{u}) (h : ∀ n : ℕ, IsRightCofinal (η.app Δ[n])) (n : ℕ) (X : SSet.{u}) :
    IsRightCofinal (η.app (skeletonOfMono (emptyInclusion X) n)) := by
  induction n generalizing X with
  | zero =>
    have e := Subcomplex.isInitialBot.ofIso (SSet.relativeCellComplex X).isoBot.symm
    have : IsIso (η.app (skeletonOfMono (emptyInclusion X) 0)) :=
      isIso_of_isInitial (e.isInitialObj F) e _
    exact isRightCofinal_of_isIso _
  | succ n ih =>
    -- The n-boundary is already its skeleton in degrees strictly below n.
    let D := (∂Δ[n] : SSet.{u})
    let e := skeletonOfMonoIsoOfHasDimensionLT (emptyInclusion D) n
    have hd : IsRightCofinal (η.app D) := by
      have he : η.app D = F.map e.inv ≫ η.app _ ≫ e.hom := by
        rw [← Functor.id_map e.hom, ← η.naturality, ← Functor.map_comp_assoc, e.inv_hom_id,
          F.map_id, Category.id_comp]
      rw [he]
      exact (isRightCofinal_of_isIso _).comp ((ih D).comp (isRightCofinal_of_isIso _))
    let k := emptyInclusion X
    have : Mono (l k n) := inferInstanceAs (Mono (Limits.Sigma.map _))
    have : Mono (F.map (l k n)) :=
      mono_map_sigmaMap F (fun _ : Cell k n ↦ (boundary n).ι) (fun _ ↦ hF n)
    exact isRightCofinal_of_isPushout (isPushout k n) (F.map_isPushout (isPushout k n))
      (η.app _) (η.naturality _) (η.naturality _) (η.naturality _) (η.naturality _)
      (isRightCofinal_app_sigma η (fun _ : Cell k n ↦ D) (fun _ ↦ hd))
      (isRightCofinal_app_sigma η (fun _ : Cell k n ↦ Δ[n]) (fun _ ↦ h n)) (ih X)

/-- Let `F` be a colimit-preserving endofunctor of simplicial sets that sends each boundary
inclusion `∂Δ[n] ⊆ Δ[n]` to a monomorphism. A natural transformation `η : F ⟶ 𝟭` that is right
cofinal at every standard simplex is right cofinal at every simplicial set. -/
theorem isRightCofinal_app_of_isRightCofinal_app_stdSimplex
    (hF : ∀ n, Mono (F.map (boundary n).ι)) (η : F ⟶ 𝟭 SSet.{u})
    (h : ∀ n : ℕ, IsRightCofinal (η.app Δ[n])) (K : SSet.{u}) : IsRightCofinal (η.app K) := by
  let := preservesSmallestColimits_of_preservesColimits F
  let S := SSet.relativeCellComplex K
  exact isRightCofinal_of_isColimit_nat S.isColimit (isColimitOfPreserves F S.isColimit)
    (fun n ↦ inferInstanceAs (Mono (relativeCellComplexOfMono.r (emptyInclusion K) n)))
    (fun n ↦ mono_map_skeletonInclusion hF K n)
    (Functor.whiskerLeft S.F η) (η.app K) (fun n ↦ η.naturality (S.incl.app n))
    (fun n ↦ isRightCofinal_app_skeleton hF η h n K)

/-- Let `F` be a colimit-preserving endofunctor of simplicial sets that sends each boundary
inclusion `∂Δ[n] ⊆ Δ[n]` to a monomorphism. A natural transformation `η : F ⟶ 𝟭` whose
components `F Δ[n] ⟶ Δ[n]` at the standard simplices are cofinal (HTT Definition 4.1.1.1) has
cofinal components `F K ⟶ K` at every simplicial set `K`. -/
theorem isCofinal_app_of_isCofinal_app_stdSimplex
    (hF : ∀ n, Mono (F.map (boundary n).ι)) (η : F ⟶ 𝟭 SSet.{u})
    (h : ∀ n : ℕ, IsCofinal (η.app Δ[n])) (K : SSet.{u}) : IsCofinal (η.app K) :=
  (isCofinal_iff_isRightCofinal _).2 <| isRightCofinal_app_of_isRightCofinal_app_stdSimplex hF η
    (fun n ↦ (isCofinal_iff_isRightCofinal _).1 (h n)) K

end HigherToposTheory
