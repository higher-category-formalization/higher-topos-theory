module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.RelativeSliceFibrations
public import HigherToposTheory.Chapter4.InfinityColimitComparison
public import LeanFormalizations.Quasicategories.CategoricalInverses

import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.SimplicialJoinPushouts
import all HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter4.CofinalComposition
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase
import LeanFormalizations.Quasicategories.UndercategoryRelativeBaseChange

/-!
# Relative colimits

[HTT §4.3.1, Definition 4.3.1.1, Examples 4.3.1.3–4.3.1.4, and Proposition 4.3.1.5,
April 9, 2017, printed pp. 261–262](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=279).

## Definition 4.3.1.1

For a map `f : C ⟶ D` of simplicial sets and a cone `p : K ⋆ Δ⁰ ⟶ C` restricting to
`p₀ = simplicialJoinInl K Δ⁰ ≫ p`, the Book predicate `IsRelativeColimitDiagram f p`
asserts that the relative undercategory comparison
`C_{p/} ⟶ C_{p₀/} ×_{D_{f ∘ p₀/}} D_{f ∘ p/}` is a trivial Kan fibration.
`IsPRelativeColimitDiagram f p` restricts this predicate to an inner fibration `f`.
Via `simplicialUndercategoryRelativeComparisonIsoShared`, this agrees with the shared
monomorphism lifting test on `LeanFormalizations.Quasicategories.joinExtensionsRelativeComparison`.

## Examples 4.3.1.3 and 4.3.1.4

- **Example 4.3.1.3**: When `D` is terminal (`IsTerminal D`, in particular `⊤_ SSet` or `Δ[0]`),
  the undercategories of `D` are terminal, so the relative comparison identifies with the
  restriction `C_{p/} ⟶ C_{p₀/}`. By join associativity, `C_{p/} ⟶ C_{p₀/}` is isomorphic to
  the point-undercategory projection `(C_{p₀/})_{c/} ⟶ C_{p₀/}` at the vertex `c` represented
  by `p`, so `IsRelativeColimitDiagram f p ↔ IsColimitDiagram p`.
- **Example 4.3.1.4**: Under the canonical isomorphism `Δ[0] ⋆ Δ[0] ≅ Δ[1]`
  (`simplicialJoinStdIso 0 0`), the left factor inclusion `simplicialJoinInl Δ[0] Δ[0]` matches
  the initial-vertex inclusion `stdSimplex.δ (1 : Fin 2) : Δ[0] ⟶ Δ[1]`. Hence an edge
  `e : Δ[1] ⟶ C` yields an `f`-colimit diagram `(simplicialJoinStdIso 0 0).hom ≫ e` exactly
  when `e` is `f`-coCartesian (`IsCocartesianEdge f e`).

## Proposition 4.3.1.5

1. Every cone is an `f`-colimit when `f` is a trivial Kan fibration: by
   `mono_of_isPushout_join`, the pushout-join of `simplicialJoinInl K Δ[0]` with any
   monomorphism is monic, so `f` lifts against it.
2. For inner fibrations `f : C ⟶ D` and `g : D ⟶ E` with `p ≫ f` a `g`-colimit, the relative
   comparison for `f ≫ g` factors as the relative comparison for `f` followed by a pullback of
   the relative comparison for `g`. Since the first factor is a left fibration (HTT 2.1.2.1),
   left-fibration fiber cancellation (`trivialKanFibrations_of_isLeftFibration_of_comp_right`)
   yields `IsRelativeColimitDiagram f p ↔ IsRelativeColimitDiagram (f ≫ g) p`.
3. For an inner fibration `f : C ⟶ D` of quasicategories and diagrams `p, q : K ⋆ Δ⁰ ⟶ C`
   equivalent in `Fun(K ⋆ Δ⁰, C)`, `exists_coherentCylinder_of_functionSpaceIsoClass_eq`
   provides a coherent cylinder `H : (K ⋆ Δ⁰) ⊗ J ⟶ C` restricting to `p` and `q` at the two
   vertices of the walking isomorphism `J = coherentIso`. Both endpoint inclusions
   `X ⟶ X ⊗ J` are right anodyne, so by HTT 2.1.2.5 the vertical restriction maps from the
   cylinder relative comparison to the endpoint relative comparisons are trivial Kan fibrations.
   Since both horizontal comparisons are left fibrations, left-fibration cancellation transfers
   trivial Kan fibrancy between `p`, `H`, and `q`.
4. Pullback stability directly reuses the pinned shared theorem
   `LeanFormalizations.Quasicategories.relativeColimit_of_isPullback` through
   `isRelativeColimitDiagram_iff_shared`.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  joinExtensions joinExtensionsRestrict joinExtensionsRestrictTo
  joinExtensionsPostcomp joinExtensionsAssocIso joinExtensionsRelativeComparison
  joinExtensionsRelativeComparison_fst joinExtensionsRelativeComparison_snd
  joinExtensionsRestrict_postcomp
  fibration_of_leftFibrations_of_kanComplex fibration_of_rightFibrations_of_kanComplex
  exists_coherentCylinder_of_functionSpaceIsoClass_eq
  mono_rightConeInclusion
  relativeColimit_of_isPullback)

/-! ### Internal helpers for undercategory changes and pullback isomorphisms -/

private def pullbackIsoOfIsos {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : SSet.{u}}
    {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) (eZ : Z₁ ≅ Z₂)
    (hf : f₁ ≫ eZ.hom = eX.hom ≫ f₂) (hg : g₁ ≫ eZ.hom = eY.hom ≫ g₂) :
    pullback f₁ g₁ ≅ pullback f₂ g₂ where
  hom := pullback.map f₁ g₁ f₂ g₂ eX.hom eY.hom eZ.hom hf hg
  inv := pullback.map f₂ g₂ f₁ g₁ eX.inv eY.inv eZ.inv
    (by rw [Iso.comp_inv_eq, Category.assoc, hf, Iso.inv_hom_id_assoc])
    (by rw [Iso.comp_inv_eq, Category.assoc, hg, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    apply pullback.hom_ext <;> simp
  inv_hom_id := by
    apply pullback.hom_ext <;> simp

private theorem undercategoryChange_comp
    {A B C X Y Z : SSet.{u}} (p : C ⟶ X) {r : B ⟶ Y} {s : A ⟶ Z}
    (i : B ⟶ C) (q : X ⟶ Y) (h₁ : i ≫ p ≫ q = r)
    (j : A ⟶ B) (u : Y ⟶ Z) (h₂ : j ≫ r ≫ u = s) :
    simplicialUndercategoryChange p i q h₁ ≫ simplicialUndercategoryChange r j u h₂ =
      simplicialUndercategoryChange p (j ≫ i) (q ≫ u)
        (by
          calc (j ≫ i) ≫ p ≫ q ≫ u = j ≫ (i ≫ p ≫ q) ≫ u := by simp only [Category.assoc]
            _ = s := by rw [h₁, h₂]) := by
  have hcomp : (j ≫ i) ≫ p ≫ q ≫ u = s := by
    calc (j ≫ i) ≫ p ≫ q ≫ u = j ≫ (i ≫ p ≫ q) ≫ u := by simp only [Category.assoc]
      _ = s := by rw [h₁, h₂]
  apply (simplicialUndercategoryHomEquiv s _).injective
  apply Subtype.ext
  have hL := simplicialUndercategoryHomEquiv_change r j u h₂
    (simplicialUndercategoryChange p i q h₁)
  have hM := simplicialUndercategoryHomEquiv_change p i q h₁ (𝟙 _)
  have hR := simplicialUndercategoryHomEquiv_change p (j ≫ i) (q ≫ u) hcomp (𝟙 _)
  rw [Category.id_comp] at hM hR
  rw [hL, hM, hR]
  simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]

private theorem simplicialUndercategoryChange_id {A X : SSet.{u}} (p : A ⟶ X) :
    simplicialUndercategoryChange (r := p) p (𝟙 A) (𝟙 X) (by simp) =
      𝟙 (simplicialUndercategory p) := by
  apply (simplicialUndercategoryHomEquiv p _).injective
  apply Subtype.ext
  have h := simplicialUndercategoryHomEquiv_change (r := p) p (𝟙 A) (𝟙 X) (by simp) (𝟙 _)
  rw [Category.id_comp] at h
  have hid : simplicialJoinBifunctor.map (𝟙 A ×ₘ 𝟙 (simplicialUndercategory p)) =
      𝟙 (simplicialJoin A (simplicialUndercategory p)) := by
    change simplicialJoinBifunctor.map (𝟙 (A, simplicialUndercategory p)) = _
    exact CategoryTheory.Functor.map_id simplicialJoinBifunctor (A, simplicialUndercategory p)
  exact h.trans ((congrArg (· ≫ _) hid).trans ((Category.id_comp _).trans (Category.comp_id _)))

private theorem simplicialUndercategoryChange_eq {A B X Y : SSet.{u}}
    (p : B ⟶ X) {r : A ⟶ Y} (i i' : A ⟶ B) (q q' : X ⟶ Y)
    (hi : i = i') (hq : q = q') (h : i ≫ p ≫ q = r) :
    simplicialUndercategoryChange p i q h =
      simplicialUndercategoryChange p i' q' (by rwa [← hi, ← hq]) := by
  subst hi hq
  rfl

private theorem simplicialUndercategoryChange_eq_right {A B X Y : SSet.{u}}
    (p : B ⟶ X) {r r' : A ⟶ Y} (hr : r = r') (i : A ⟶ B) (q : X ⟶ Y) (h : i ≫ p ≫ q = r) :
    simplicialUndercategoryChange p i q h ≫ eqToHom (congrArg simplicialUndercategory hr) =
      simplicialUndercategoryChange p i q (h.trans hr) := by
  subst hr
  simp

private theorem simplicialUndercategoryChange_eq_left {A B X Y : SSet.{u}}
    {p p' : B ⟶ X} (hp : p = p') {r : A ⟶ Y} (i : A ⟶ B) (q : X ⟶ Y) (h : i ≫ p ≫ q = r) :
    eqToHom (congrArg simplicialUndercategory hp.symm) ≫ simplicialUndercategoryChange p i q h =
      simplicialUndercategoryChange p' i q (by rwa [← hp]) := by
  subst hp
  simp

/-! ### Comparison with the shared relative undercategory comparison -/

private theorem simplicialUndercategoryIsoShared_restrict'
    {A K C : SSet.{u}} (p : K ⟶ C) (k : A ⟶ K) :
    simplicialUndercategoryChange (r := k ≫ p) p k (𝟙 C) (by simp) ≫
      (simplicialUndercategoryIsoShared (k ≫ p)).hom =
    (simplicialUndercategoryIsoShared p).hom ≫ joinExtensionsRestrict k p := by
  have h := simplicialUndercategoryIsoShared_restrict p k rfl
  simp only [joinExtensionsRestrictTo, eqToHom_refl, Category.comp_id] at h
  exact h

private theorem simplicialUndercategoryIsoShared_postcomp_assoc
    {A K C D : SSet.{u}} (k : A ⟶ K) (p : K ⟶ C) (q : C ⟶ D) :
    simplicialUndercategoryChange (r := k ≫ p ≫ q) (k ≫ p) (𝟙 A) q (by simp) ≫
      (simplicialUndercategoryIsoShared (k ≫ p ≫ q)).hom =
    (simplicialUndercategoryIsoShared (k ≫ p)).hom ≫
      joinExtensionsPostcomp (k ≫ p) q ≫ (joinExtensionsAssocIso k p q).hom := by
  have hPost := simplicialUndercategoryIsoShared_postcomp (k ≫ p) q
  have hAssoc : simplicialUndercategoryChange (r := k ≫ p ≫ q) (k ≫ p) (𝟙 A) q (by simp) =
      simplicialUndercategoryChange (r := (k ≫ p) ≫ q) (k ≫ p) (𝟙 A) q (by simp) ≫
        eqToHom (congrArg simplicialUndercategory (Category.assoc k p q)) :=
    (simplicialUndercategoryChange_eq_right (k ≫ p) (Category.assoc k p q) (𝟙 A) q (by simp)).symm
  have hEq : eqToHom (congrArg simplicialUndercategory (Category.assoc k p q)) ≫
        (simplicialUndercategoryIsoShared (k ≫ p ≫ q)).hom =
      (simplicialUndercategoryIsoShared ((k ≫ p) ≫ q)).hom ≫
        (joinExtensionsAssocIso k p q).hom := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro f
    apply Under.UnderMorphism.ext
    have hEq' : (k ≫ p) ≫ q = k ≫ p ≫ q := Category.assoc k p q
    generalize hEq' = hE
    cases hE
    change f.right = f.right ≫ 𝟙 D
    exact (Category.comp_id _).symm
  calc simplicialUndercategoryChange (r := k ≫ p ≫ q) (k ≫ p) (𝟙 A) q (by simp) ≫
        (simplicialUndercategoryIsoShared (k ≫ p ≫ q)).hom
      = simplicialUndercategoryChange (r := (k ≫ p) ≫ q) (k ≫ p) (𝟙 A) q (by simp) ≫
          eqToHom (congrArg simplicialUndercategory (Category.assoc k p q)) ≫
          (simplicialUndercategoryIsoShared (k ≫ p ≫ q)).hom :=
        (congrArg (· ≫ _) hAssoc).trans (Category.assoc _ _ _)
    _ = (simplicialUndercategoryChange (r := (k ≫ p) ≫ q) (k ≫ p) (𝟙 A) q (by simp) ≫
          (simplicialUndercategoryIsoShared ((k ≫ p) ≫ q)).hom) ≫
          (joinExtensionsAssocIso k p q).hom :=
        (congrArg (_ ≫ ·) hEq).trans (Category.assoc _ _ _).symm
    _ = (simplicialUndercategoryIsoShared (k ≫ p)).hom ≫
          joinExtensionsPostcomp (k ≫ p) q ≫ (joinExtensionsAssocIso k p q).hom :=
        (congrArg (· ≫ _) hPost).trans (Category.assoc _ _ _)

/-- The Book relative undercategory comparison is isomorphic as an arrow to the shared
`joinExtensionsRelativeComparison`. -/
def simplicialUndercategoryRelativeComparisonIsoShared {K L X Y : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) :
    Arrow.mk (simplicialUndercategoryRelativeComparison k p q) ≅
      Arrow.mk (joinExtensionsRelativeComparison k p q) := by
  let eL := simplicialUndercategoryIsoShared p
  let eR : relativeSimplicialUndercategory k p q ≅
      pullback (joinExtensionsPostcomp (k ≫ p) q ≫ (joinExtensionsAssocIso k p q).hom)
        (joinExtensionsRestrict k (p ≫ q)) :=
    pullbackIsoOfIsos
      (simplicialUndercategoryIsoShared (k ≫ p))
      (simplicialUndercategoryIsoShared (p ≫ q))
      (simplicialUndercategoryIsoShared (k ≫ p ≫ q))
      (simplicialUndercategoryIsoShared_postcomp_assoc k p q)
      (simplicialUndercategoryIsoShared_restrict' (p ≫ q) k)
  refine Arrow.isoMk eL eR ?_
  dsimp only [Arrow.mk_hom]
  apply pullback.hom_ext
  · simp only [eL, eR, pullbackIsoOfIsos, Category.assoc, pullback.lift_fst,
      simplicialUndercategoryRelativeComparison_fst_assoc, joinExtensionsRelativeComparison_fst]
    exact (simplicialUndercategoryIsoShared_restrict' p k).symm
  · simp only [eL, eR, pullbackIsoOfIsos, Category.assoc, pullback.lift_snd,
      simplicialUndercategoryRelativeComparison_snd_assoc, joinExtensionsRelativeComparison_snd]
    exact (simplicialUndercategoryIsoShared_postcomp p q).symm

/-- The Book relative undercategory comparison is a trivial Kan fibration exactly when the
shared `joinExtensionsRelativeComparison` lifts against all monomorphisms. -/
theorem trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared
    {K L X Y : SSet.{u}} (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison k p q) ↔
      (monomorphisms SSet.{u}).rlp (joinExtensionsRelativeComparison k p q) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact (monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (simplicialUndercategoryRelativeComparisonIsoShared k p q)

/-! ### Definition 4.3.1.1 -/

/-- **HTT Definition 4.3.1.1.** A cone `p : K ⋆ Δ⁰ ⟶ C` is an `f`-colimit diagram for
`f : C ⟶ D` when the relative undercategory comparison
`C_{p/} ⟶ C_{(p|_K)/} ×_{D_{(f ∘ p|_K)/}} D_{(f ∘ p)/}` is a trivial Kan fibration.
HTT uses this definition for an inner fibration `f`, exposed as `IsPRelativeColimitDiagram`. -/
@[expose]
def IsRelativeColimitDiagram {K C D : SSet.{u}} (f : C ⟶ D)
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) : Prop :=
  trivialKanFibrations
    (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) p f)

/-- **HTT Definition 4.3.1.1** restricted to an inner fibration `f : C ⟶ D`. -/
abbrev IsPRelativeColimitDiagram {K C D : SSet.{u}} (f : C ⟶ D) [SSet.InnerFibration f]
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) : Prop :=
  IsRelativeColimitDiagram f p

/-- `IsRelativeColimitDiagram` agrees with the shared monomorphism lifting test on
`joinExtensionsRelativeComparison`. -/
theorem isRelativeColimitDiagram_iff_shared {K C D : SSet.{u}} (f : C ⟶ D)
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsRelativeColimitDiagram f p ↔
      (monomorphisms SSet.{u}).rlp
        (joinExtensionsRelativeComparison (simplicialJoinInl K Δ[0]) p f) :=
  trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared _ p f

/-! ### Example 4.3.1.3: Relative colimits over a point -/

section ExampleTerminal

private def undercategoryConeProbeEquiv {K C Y : SSet.{u}}
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    (Y ⟶ simplicialUndercategory p) ≃
      (Y ⟶ simplicialUndercategory
        (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ p)).symm
          ⟨p, rfl⟩) :
          (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ p))) := by
  let p₀ := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ p
  let c := (simplicialUndercategoryVertexEquiv p₀).symm ⟨p, rfl⟩
  let constC : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p₀ := SSet.const c
  have hconstC : (simplicialUndercategoryHomEquiv p₀ Δ[0] constC).val = p := by
    have hconst : constC = (simplicialUndercategoryHomEquiv p₀ Δ[0]).symm ⟨p, rfl⟩ := by
      dsimp only [constC, c]
      rw [simplicialUndercategoryVertexEquiv_symm_apply]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
    rw [hconst, Equiv.apply_symm_apply]
  refine (simplicialUndercategoryHomEquiv p Y).trans
    (Equiv.trans ?_ (simplicialUndercategoryHomEquiv constC Y).symm)
  refine
    { toFun := fun ⟨g, hg⟩ ↦
        ⟨(simplicialUndercategoryHomEquiv p₀ (simplicialJoin Δ[0] Y)).symm
          ⟨(simplicialJoinAssocIso K Δ[0] Y).inv ≫ g, by
            rw [← Category.assoc, inl_simplicialJoinAssocIso_inv, Category.assoc, hg]⟩, ?_⟩
      invFun := fun ⟨h, hh⟩ ↦
        ⟨(simplicialJoinAssocIso K Δ[0] Y).hom ≫
          (simplicialUndercategoryHomEquiv p₀ (simplicialJoin Δ[0] Y) h).val, ?_⟩
      left_inv := fun ⟨g, hg⟩ ↦ by
        apply Subtype.ext
        change (simplicialJoinAssocIso K Δ[0] Y).hom ≫
          (simplicialUndercategoryHomEquiv p₀ (simplicialJoin Δ[0] Y)
            ((simplicialUndercategoryHomEquiv p₀ (simplicialJoin Δ[0] Y)).symm
              ⟨(simplicialJoinAssocIso K Δ[0] Y).inv ≫ g, _⟩)).val = g
        rw [Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]
      right_inv := fun ⟨h, hh⟩ ↦ by
        apply Subtype.ext
        apply (simplicialUndercategoryHomEquiv p₀ (simplicialJoin Δ[0] Y)).injective
        apply Subtype.ext
        have hstep :
            (simplicialUndercategoryHomEquiv p₀ (simplicialJoin Δ[0] Y)
              ((simplicialUndercategoryHomEquiv p₀ (simplicialJoin Δ[0] Y)).symm
                ⟨(simplicialJoinAssocIso K Δ[0] Y).inv ≫ (simplicialJoinAssocIso K Δ[0] Y).hom ≫
                  (simplicialUndercategoryHomEquiv p₀ (simplicialJoin Δ[0] Y) h).val, by
                  rw [Iso.inv_hom_id_assoc,
                    (simplicialUndercategoryHomEquiv p₀ (simplicialJoin Δ[0] Y) h).property]⟩)).val =
              (simplicialJoinAssocIso K Δ[0] Y).inv ≫ (simplicialJoinAssocIso K Δ[0] Y).hom ≫
                (simplicialUndercategoryHomEquiv p₀ (simplicialJoin Δ[0] Y) h).val := by
          rw [Equiv.apply_symm_apply]
        exact hstep.trans (Iso.inv_hom_id_assoc _ _) }
  · apply (simplicialUndercategoryHomEquiv p₀ Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply, hconstC,
      ← Category.assoc, ← inl_simplicialJoinAssocIso_hom, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, hg]
  · rw [← Category.assoc, inl_simplicialJoinAssocIso_hom,
      ← simplicialUndercategoryHomEquiv_naturality, hh, hconstC]

private theorem undercategoryConeProbeEquiv_naturality {K C Y Y' : SSet.{u}}
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (u : Y' ⟶ Y)
    (x : Y ⟶ simplicialUndercategory p) :
    undercategoryConeProbeEquiv p (u ≫ x) = u ≫ undercategoryConeProbeEquiv p x := by
  let p₀ := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ p
  let c := (simplicialUndercategoryVertexEquiv p₀).symm ⟨p, rfl⟩
  let constC : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p₀ := SSet.const c
  apply (simplicialUndercategoryHomEquiv constC Y').injective
  apply Subtype.ext
  apply (simplicialUndercategoryHomEquiv p₀ (simplicialJoin Δ[0] Y')).injective
  apply Subtype.ext
  have hl : (simplicialUndercategoryHomEquiv constC Y' (undercategoryConeProbeEquiv p (u ≫ x))).val =
      (simplicialUndercategoryHomEquiv p₀ (simplicialJoin Δ[0] Y')).symm
        ⟨(simplicialJoinAssocIso K Δ[0] Y').inv ≫
          (simplicialUndercategoryHomEquiv p Y' (u ≫ x)).val, by
          rw [← Category.assoc, inl_simplicialJoinAssocIso_inv, Category.assoc,
            (simplicialUndercategoryHomEquiv p Y' (u ≫ x)).property]⟩ := by
    simp only [undercategoryConeProbeEquiv, Equiv.trans_apply, constC, c, p₀]
    rw [Equiv.apply_symm_apply]
    rfl
  have hr : (simplicialUndercategoryHomEquiv constC Y (undercategoryConeProbeEquiv p x)).val =
      (simplicialUndercategoryHomEquiv p₀ (simplicialJoin Δ[0] Y)).symm
        ⟨(simplicialJoinAssocIso K Δ[0] Y).inv ≫
          (simplicialUndercategoryHomEquiv p Y x).val, by
          rw [← Category.assoc, inl_simplicialJoinAssocIso_inv, Category.assoc,
            (simplicialUndercategoryHomEquiv p Y x).property]⟩ := by
    simp only [undercategoryConeProbeEquiv, Equiv.trans_apply, constC, c, p₀]
    rw [Equiv.apply_symm_apply]
    rfl
  have hLHS :
      (simplicialUndercategoryHomEquiv p₀ (simplicialJoin Δ[0] Y')
        (simplicialUndercategoryHomEquiv constC Y'
          (undercategoryConeProbeEquiv p (u ≫ x))).val).val =
        (simplicialJoinAssocIso K Δ[0] Y').inv ≫
          simplicialJoinBifunctor.map (𝟙 (simplicialJoin K Δ[0]) ×ₘ u) ≫
            (simplicialUndercategoryHomEquiv p Y x).val := by
    have h1 : (simplicialUndercategoryHomEquiv p₀ (simplicialJoin Δ[0] Y')
        (simplicialUndercategoryHomEquiv constC Y'
          (undercategoryConeProbeEquiv p (u ≫ x))).val).val =
        (simplicialJoinAssocIso K Δ[0] Y').inv ≫
          (simplicialUndercategoryHomEquiv p Y' (u ≫ x)).val := by
      rw [hl, Equiv.apply_symm_apply]
    exact h1.trans (congrArg ((simplicialJoinAssocIso K Δ[0] Y').inv ≫ ·)
      (simplicialUndercategoryHomEquiv_naturality p u x))
  have hRHS :
      (simplicialUndercategoryHomEquiv p₀ (simplicialJoin Δ[0] Y')
        (simplicialUndercategoryHomEquiv constC Y'
          (u ≫ undercategoryConeProbeEquiv p x)).val).val =
        simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ u)) ≫
          (simplicialJoinAssocIso K Δ[0] Y).inv ≫ (simplicialUndercategoryHomEquiv p Y x).val := by
    have h1 : (simplicialUndercategoryHomEquiv constC Y'
        (u ≫ undercategoryConeProbeEquiv p x)).val =
        simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ u) ≫
          (simplicialUndercategoryHomEquiv constC Y (undercategoryConeProbeEquiv p x)).val :=
      simplicialUndercategoryHomEquiv_naturality constC u (undercategoryConeProbeEquiv p x)
    rw [h1, simplicialUndercategoryHomEquiv_naturality, hr, Equiv.apply_symm_apply]
  have hnat : (simplicialJoinAssocIso K Δ[0] Y').inv ≫
      simplicialJoinBifunctor.map (𝟙 (simplicialJoin K Δ[0]) ×ₘ u) =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ u)) ≫
        (simplicialJoinAssocIso K Δ[0] Y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← simplicialJoinAssocIso_naturality (𝟙 K) (𝟙 Δ[0]) u,
      simplicialJoin_map_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact hLHS.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat).trans
    ((Category.assoc _ _ _).trans hRHS.symm)))

/-- For a cone `p : K ⋆ Δ⁰ ⟶ C` with restriction `p₀ = p|_K` and corresponding vertex `c` of
`C_{p₀/}`, join associativity identifies `C_{p/}` with `(C_{p₀/})_{c/}`. -/
def simplicialUndercategoryConeIso {K C : SSet.{u}}
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialUndercategory p ≅
      simplicialUndercategory
        (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ p)).symm
          ⟨p, rfl⟩) :
          (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ p)) where
  hom := undercategoryConeProbeEquiv p (𝟙 _)
  inv := (undercategoryConeProbeEquiv p).symm (𝟙 _)
  hom_inv_id := by
    apply (undercategoryConeProbeEquiv p).injective
    rw [undercategoryConeProbeEquiv_naturality, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← undercategoryConeProbeEquiv_naturality, Category.comp_id, Equiv.apply_symm_apply]

/-- Under `simplicialUndercategoryConeIso`, the point-undercategory projection
`(C_{p₀/})_{c/} ⟶ C_{p₀/}` matches diagram restriction `C_{p/} ⟶ C_{p₀/}`. -/
theorem simplicialUndercategoryConeIso_projection {K C : SSet.{u}}
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    (simplicialUndercategoryConeIso p).hom ≫
        simplicialUndercategoryProjection
          (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ p)).symm
            ⟨p, rfl⟩)) =
      simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ p) p
        (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp) := by
  let p₀ := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ p
  let U := simplicialUndercategory p
  apply (simplicialUndercategoryHomEquiv p₀ U).injective
  apply Subtype.ext
  rw [simplicialUndercategoryProjection_homEquiv]
  have h1 : (simplicialUndercategoryHomEquiv _ U (simplicialUndercategoryConeIso p).hom).val =
      (simplicialUndercategoryHomEquiv p₀ (simplicialJoin Δ[0] U)).symm
        ⟨(simplicialJoinAssocIso K Δ[0] U).inv ≫
          (simplicialUndercategoryHomEquiv p U (𝟙 U)).val, by
          rw [← Category.assoc, inl_simplicialJoinAssocIso_inv, Category.assoc,
            (simplicialUndercategoryHomEquiv p U (𝟙 U)).property]⟩ := by
    simp only [simplicialUndercategoryConeIso, undercategoryConeProbeEquiv, Equiv.trans_apply,
      p₀, U]
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h1, simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
  have h2 := simplicialUndercategoryHomEquiv_change (r := p₀) p (simplicialJoinInl K Δ[0]) (𝟙 C)
    (by simp [p₀]) (𝟙 U)
  rw [Category.id_comp] at h2
  have h2' : (simplicialUndercategoryHomEquiv p₀ U
      (simplicialUndercategoryChange (r := p₀) p (simplicialJoinInl K Δ[0]) (𝟙 C)
        (by simp [p₀]))).val =
      simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 U) ≫
        (simplicialUndercategoryHomEquiv p U (𝟙 U)).val :=
    h2.trans (congrArg (_ ≫ ·) (Category.comp_id _))
  rw [h2', ← mapInl_simplicialJoinAssocIso_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- A cone `p : K ⋆ Δ⁰ ⟶ C` is a colimit diagram exactly when the restriction map
`C_{p/} ⟶ C_{(p|_K)/}` is a trivial Kan fibration. -/
theorem isColimitDiagram_iff_trivialKanFibrations_restrict {K C : SSet.{u}}
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram p ↔
      trivialKanFibrations
        (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ p) p
          (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp)) := by
  rw [IsColimitDiagram, isInfinityColimit_iff_trivialKanFibrations]
  let e : Arrow.mk (simplicialUndercategoryProjection
        (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ p)).symm
          ⟨p, rfl⟩))) ≅
      Arrow.mk (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ p) p
        (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp)) :=
    Arrow.isoMk (simplicialUndercategoryConeIso p).symm (Iso.refl _) (by
      dsimp only [Arrow.mk_hom, Iso.symm_hom, Iso.refl_hom]
      exact (Iso.inv_comp_eq _).2 ((simplicialUndercategoryConeIso_projection p).symm.trans
        (Category.comp_id _).symm))
  exact trivialKanFibrations.arrow_mk_iso_iff e

private def isTerminal_simplicialUndercategory_of_isTerminal {K D : SSet.{u}}
    (hD : IsTerminal D) (p : K ⟶ D) : IsTerminal (simplicialUndercategory p) := by
  refine IsTerminal.ofUniqueHom
    (fun T ↦ (simplicialUndercategoryHomEquiv p T).symm ⟨hD.from _, hD.hom_ext _ _⟩)
    fun T z ↦ ?_
  apply (simplicialUndercategoryHomEquiv p T).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact hD.hom_ext _ _

/-- **HTT Example 4.3.1.3** for any terminal simplicial set `D`: a diagram `p : K ⋆ Δ⁰ ⟶ C`
is an `f`-colimit for `f : C ⟶ D` exactly when it is a colimit diagram in `C`. -/
theorem isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal {K C D : SSet.{u}}
    (hD : IsTerminal D) (f : C ⟶ D) (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsRelativeColimitDiagram f p ↔ IsColimitDiagram p := by
  rw [IsRelativeColimitDiagram, isColimitDiagram_iff_trivialKanFibrations_restrict]
  let l := simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ p ≫ f)
    (simplicialJoinInl K Δ[0] ≫ p) (𝟙 K) f (by simp)
  let r := simplicialUndercategoryChange
    (r := simplicialJoinInl K Δ[0] ≫ p ≫ f) (p ≫ f) (simplicialJoinInl K Δ[0]) (𝟙 D) (by simp)
  have : IsIso r := isIso_of_isTerminal
    (isTerminal_simplicialUndercategory_of_isTerminal hD (p ≫ f))
    (isTerminal_simplicialUndercategory_of_isTerminal hD (simplicialJoinInl K Δ[0] ≫ p ≫ f)) r
  have : IsIso (pullback.fst l r) := inferInstance
  let e : Arrow.mk (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) p f) ≅
      Arrow.mk (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ p) p
        (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp)) :=
    Arrow.isoMk (Iso.refl _) (asIso (pullback.fst l r)) (by
      dsimp only [Arrow.mk_hom, Iso.refl_hom, asIso_hom]
      rw [Category.id_comp]
      exact (simplicialUndercategoryRelativeComparison_fst (simplicialJoinInl K Δ[0]) p f).symm)
  exact trivialKanFibrations.arrow_mk_iso_iff e

/-- **HTT Example 4.3.1.3** over the terminal simplicial set `⊤_ SSet`: a diagram
`p : K ⋆ Δ⁰ ⟶ C` is a `(terminal.from C)`-colimit iff it is a colimit diagram in `C`. -/
theorem isRelativeColimitDiagram_terminal_iff {K C : SSet.{u}}
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsRelativeColimitDiagram (terminal.from C) p ↔ IsColimitDiagram p :=
  isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal terminalIsTerminal _ p

/-- **HTT Example 4.3.1.3** over `Δ[0]`: a diagram `p : K ⋆ Δ⁰ ⟶ C` is a relative colimit
for `C ⟶ Δ[0]` iff it is a colimit diagram in `C`. -/
theorem isRelativeColimitDiagram_stdSimplexZero_iff {K C : SSet.{u}}
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsRelativeColimitDiagram (SSet.stdSimplex.isTerminalObj₀.from C) p ↔ IsColimitDiagram p :=
  isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal SSet.stdSimplex.isTerminalObj₀ _ p

/-- **HTT Example 4.3.1.3** in the printed sense of Definition 1.2.13.4: for a quasicategory `C`
and terminal `D`, `p : K ⋆ Δ⁰ ⟶ C` is an `f`-colimit iff it is initial in `C_{(p|_K)/}` in the
sense of the dual of Definition 1.2.12.1 (`SimplicialMap.IsHInitial`). -/
theorem isRelativeColimitDiagram_iff_isHInitial_of_isTerminal {K C D : SSet.{u}}
    [C.Quasicategory] (hD : IsTerminal D) (f : C ⟶ D)
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsRelativeColimitDiagram f p ↔ SimplicialMap.IsHInitial
      ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ p)).symm ⟨p, rfl⟩) :=
  (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hD f p).trans
    (isColimitDiagram_iff_isHInitial p)

/-- **HTT Example 4.3.1.3** in the printed sense of Definition 1.2.13.4 over `⊤_ SSet`. -/
theorem isRelativeColimitDiagram_terminal_iff_isHInitial {K C : SSet.{u}} [C.Quasicategory]
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsRelativeColimitDiagram (terminal.from C) p ↔ SimplicialMap.IsHInitial
      ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ p)).symm ⟨p, rfl⟩) :=
  isRelativeColimitDiagram_iff_isHInitial_of_isTerminal terminalIsTerminal _ p

/-- **HTT Example 4.3.1.3** in the printed sense of Definition 1.2.13.4 over `Δ[0]`. -/
theorem isRelativeColimitDiagram_stdSimplexZero_iff_isHInitial {K C : SSet.{u}} [C.Quasicategory]
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsRelativeColimitDiagram (SSet.stdSimplex.isTerminalObj₀.from C) p ↔ SimplicialMap.IsHInitial
      ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ p)).symm ⟨p, rfl⟩) :=
  isRelativeColimitDiagram_iff_isHInitial_of_isTerminal SSet.stdSimplex.isTerminalObj₀ _ p

end ExampleTerminal

/-! ### Example 4.3.1.4: Relative colimits of edges are coCartesian edges -/

section ExampleCocartesian

private theorem simplicialJoinInl_stdSimplexZero_iso :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
  rw [simplicialJoinStdIso_inl 0 0]
  congr 1
  apply SimplexCategory.Hom.ext
  ext i
  fin_cases i
  rfl

/-- Reindexing an undercategory along an isomorphism of diagram shapes. -/
@[expose] def simplicialUndercategoryReindexIso {K K' C : SSet.{u}} (e : K' ≅ K)
    {p : K ⟶ C} {r : K' ⟶ C} (hr : e.hom ≫ p = r) :
    simplicialUndercategory p ≅ simplicialUndercategory r where
  hom := simplicialUndercategoryChange p e.hom (𝟙 C) (by rw [Category.comp_id, hr])
  inv := simplicialUndercategoryChange r e.inv (𝟙 C) (by rw [Category.comp_id, ← hr]; simp)
  hom_inv_id := by
    rw [undercategoryChange_comp]
    rw [simplicialUndercategoryChange_eq p _ (𝟙 K) _ (𝟙 C) e.inv_hom_id (Category.comp_id _)]
    exact simplicialUndercategoryChange_id p
  inv_hom_id := by
    rw [undercategoryChange_comp]
    rw [simplicialUndercategoryChange_eq r _ (𝟙 K') _ (𝟙 C) e.hom_inv_id (Category.comp_id _)]
    exact simplicialUndercategoryChange_id r

/-- Reindexing a right-cone diagram along an isomorphism `K' ≅ K` preserves `IsColimitDiagram`. -/
theorem isColimitDiagram_iff_of_iso {K K' C : SSet.{u}} (e : K' ≅ K)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram f ↔
      IsColimitDiagram (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ f) := by
  let kIso : simplicialJoin K' (Δ[0] : SSet.{u}) ≅ simplicialJoin K (Δ[0] : SSet.{u}) :=
    simplicialJoinBifunctor.mapIso (e.prod (Iso.refl (Δ[0] : SSet.{u})))
  let g := kIso.hom ≫ f
  have hcomp : simplicialJoinInl K' (Δ[0] : SSet.{u}) ≫ g = e.hom ≫ simplicialJoinInl K Δ[0] ≫ f := by
    dsimp only [g, kIso, Functor.mapIso_hom]
    change simplicialJoinInl K' Δ[0] ≫ simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0]) ≫ f = _
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  rw [isColimitDiagram_iff_trivialKanFibrations_restrict,
    isColimitDiagram_iff_trivialKanFibrations_restrict]
  let aIso := simplicialUndercategoryReindexIso kIso (r := g) rfl
  let bIso := simplicialUndercategoryReindexIso e (r := simplicialJoinInl K' Δ[0] ≫ g) hcomp.symm
  let sqIso : Arrow.mk (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ f) f
      (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp)) ≅
      Arrow.mk (simplicialUndercategoryChange (r := simplicialJoinInl K' Δ[0] ≫ g) g
      (simplicialJoinInl K' Δ[0]) (𝟙 C) (by simp)) :=
    Arrow.isoMk aIso bIso (by
      apply Yoneda.fullyFaithful.map_injective; ext T x
      change (x ≫ aIso.hom) ≫ _ = (x ≫ _) ≫ bIso.hom
      apply (simplicialUndercategoryHomEquiv (simplicialJoinInl K' Δ[0] ≫ g) T.unop).injective
      apply Subtype.ext
      simp only [aIso, bIso, kIso, simplicialUndercategoryReindexIso, Arrow.mk_hom,
        simplicialUndercategoryHomEquiv_change, Category.comp_id, Functor.mapIso_hom]
      have hL : simplicialJoinBifunctor.map (simplicialJoinInl K' Δ[0] ×ₘ 𝟙 T.unop) ≫
          simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0]) ×ₘ 𝟙 T.unop) =
          simplicialJoinBifunctor.map ((simplicialJoinInl K' Δ[0] ≫
            simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0])) ×ₘ 𝟙 T.unop) := by
        rw [simplicialJoin_map_comp_map, Category.id_comp]
      have hR : simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 T.unop) ≫
          simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 T.unop) =
          simplicialJoinBifunctor.map ((e.hom ≫ simplicialJoinInl K Δ[0]) ×ₘ 𝟙 T.unop) := by
        rw [simplicialJoin_map_comp_map, Category.id_comp]
      change simplicialJoinBifunctor.map (simplicialJoinInl K' Δ[0] ×ₘ 𝟙 T.unop) ≫
          simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0]) ×ₘ 𝟙 T.unop) ≫ _ =
        simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 T.unop) ≫
          simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 T.unop) ≫ _
      rw [← Category.assoc, hL, ← Category.assoc, hR, simplicialJoinInl_naturality])
  exact trivialKanFibrations.arrow_mk_iso_iff sqIso

private def simplicialUndercategoryRelativeComparisonIsoOfIso {K L L' C D : SSet.{u}}
    (e : L ≅ L') (k : K ⟶ L) (k' : K ⟶ L') (hk : k ≫ e.hom = k')
    (p : L' ⟶ C) (f : C ⟶ D) :
    Arrow.mk (simplicialUndercategoryRelativeComparison k (e.hom ≫ p) f) ≅
      Arrow.mk (simplicialUndercategoryRelativeComparison k' p f) := by
  subst hk
  let eL := (simplicialUndercategoryReindexIso e (p := p) rfl).symm
  let eP : simplicialUndercategory (k ≫ e.hom ≫ p) ≅ simplicialUndercategory ((k ≫ e.hom) ≫ p) :=
    eqToIso (congrArg simplicialUndercategory (Category.assoc k e.hom p).symm)
  let eQ : simplicialUndercategory ((e.hom ≫ p) ≫ f) ≅ simplicialUndercategory (p ≫ f) :=
    eqToIso (congrArg simplicialUndercategory (Category.assoc e.hom p f)) ≪≫
      (simplicialUndercategoryReindexIso e (p := p ≫ f) rfl).symm
  let hB : k ≫ (e.hom ≫ p) ≫ f = (k ≫ e.hom) ≫ p ≫ f := by simp only [Category.assoc]
  let eB : simplicialUndercategory (k ≫ (e.hom ≫ p) ≫ f) ≅
      simplicialUndercategory ((k ≫ e.hom) ≫ p ≫ f) :=
    eqToIso (congrArg simplicialUndercategory hB)
  have h1 : simplicialUndercategoryChange (r := k ≫ (e.hom ≫ p) ≫ f) (k ≫ e.hom ≫ p) (𝟙 K) f
        (by simp) ≫ eB.hom =
      eP.hom ≫ simplicialUndercategoryChange (r := (k ≫ e.hom) ≫ p ≫ f) ((k ≫ e.hom) ≫ p)
        (𝟙 K) f (by simp) := by
    change simplicialUndercategoryChange (r := k ≫ (e.hom ≫ p) ≫ f) (k ≫ e.hom ≫ p) (𝟙 K) f
        (by simp) ≫ eqToHom (congrArg simplicialUndercategory hB) =
      eqToHom (congrArg simplicialUndercategory (Category.assoc k e.hom p).symm) ≫
        simplicialUndercategoryChange (r := (k ≫ e.hom) ≫ p ≫ f) ((k ≫ e.hom) ≫ p)
          (𝟙 K) f (by simp)
    exact (simplicialUndercategoryChange_eq_right (k ≫ e.hom ≫ p) hB (𝟙 K) f (by simp)).trans
      (simplicialUndercategoryChange_eq_left (Category.assoc k e.hom p) (𝟙 K) f (by simp)).symm
  have h2 : simplicialUndercategoryChange (r := k ≫ (e.hom ≫ p) ≫ f) ((e.hom ≫ p) ≫ f) k (𝟙 D)
        (by simp) ≫ eB.hom =
      eQ.hom ≫ simplicialUndercategoryChange (r := (k ≫ e.hom) ≫ p ≫ f) (p ≫ f) (k ≫ e.hom)
        (𝟙 D) (by simp) := by
    change simplicialUndercategoryChange (r := k ≫ (e.hom ≫ p) ≫ f) ((e.hom ≫ p) ≫ f) k (𝟙 D)
        (by simp) ≫ eqToHom (congrArg simplicialUndercategory hB) =
      (eqToHom (congrArg simplicialUndercategory (Category.assoc e.hom p f)) ≫
        simplicialUndercategoryChange (e.hom ≫ p ≫ f) e.inv (𝟙 D) (by simp)) ≫
        simplicialUndercategoryChange (r := (k ≫ e.hom) ≫ p ≫ f) (p ≫ f) (k ≫ e.hom)
          (𝟙 D) (by simp)
    have hL := simplicialUndercategoryChange_eq_right ((e.hom ≫ p) ≫ f) hB k (𝟙 D) (by simp)
    have hR1 :
        simplicialUndercategoryChange (e.hom ≫ p ≫ f) e.inv (𝟙 D) (by simp) ≫
          simplicialUndercategoryChange (r := (k ≫ e.hom) ≫ p ≫ f) (p ≫ f) (k ≫ e.hom) (𝟙 D)
            (by simp) =
        simplicialUndercategoryChange (r := (k ≫ e.hom) ≫ p ≫ f) (e.hom ≫ p ≫ f) k (𝟙 D)
          (by simp) :=
      (undercategoryChange_comp _ _ _ _ _ _ _).trans
        (simplicialUndercategoryChange_eq (e.hom ≫ p ≫ f) _ k _ (𝟙 D) (by simp) (Category.comp_id _) _)
    have hR2 := simplicialUndercategoryChange_eq_left (Category.assoc e.hom p f).symm k (𝟙 D)
      (by simp : k ≫ (e.hom ≫ p ≫ f) ≫ 𝟙 D = (k ≫ e.hom) ≫ p ≫ f)
    exact hL.trans (hR2.symm.trans ((congrArg (_ ≫ ·) hR1.symm).trans (Category.assoc _ _ _).symm))
  let eR : relativeSimplicialUndercategory k (e.hom ≫ p) f ≅
      relativeSimplicialUndercategory (k ≫ e.hom) p f :=
    pullbackIsoOfIsos eP eQ eB h1 h2
  refine Arrow.isoMk eL eR ?_
  dsimp only [Arrow.mk_hom]
  apply pullback.hom_ext
  · simp only [eL, eR, eP, pullbackIsoOfIsos, Category.assoc, pullback.lift_fst,
      simplicialUndercategoryRelativeComparison_fst_assoc,
      simplicialUndercategoryRelativeComparison_fst]
    change simplicialUndercategoryChange (e.hom ≫ p) e.inv (𝟙 C) (by simp) ≫
        simplicialUndercategoryChange p (k ≫ e.hom) (𝟙 C) (by simp) =
      simplicialUndercategoryChange (e.hom ≫ p) k (𝟙 C) (by simp) ≫
        eqToHom (congrArg simplicialUndercategory (Category.assoc k e.hom p).symm)
    exact (undercategoryChange_comp _ _ _ _ _ _ _).trans
      ((simplicialUndercategoryChange_eq (e.hom ≫ p) _ k _ (𝟙 C) (by simp) (Category.comp_id _) _).trans
        (simplicialUndercategoryChange_eq_right (e.hom ≫ p) (Category.assoc k e.hom p).symm k (𝟙 C)
          (by simp)).symm)
  · simp only [eL, eR, eQ, pullbackIsoOfIsos, Category.assoc, pullback.lift_snd,
      simplicialUndercategoryRelativeComparison_snd_assoc,
      simplicialUndercategoryRelativeComparison_snd]
    change simplicialUndercategoryChange (e.hom ≫ p) e.inv (𝟙 C) (by simp) ≫
        simplicialUndercategoryChange p (𝟙 L') f (by simp) =
      simplicialUndercategoryChange (e.hom ≫ p) (𝟙 L) f (by simp) ≫
        eqToHom (congrArg simplicialUndercategory (Category.assoc e.hom p f)) ≫
        simplicialUndercategoryChange (e.hom ≫ p ≫ f) e.inv (𝟙 D) (by simp)
    have hL := (undercategoryChange_comp (e.hom ≫ p) (r := p) (s := p ≫ f)
      e.inv (𝟙 C) (by simp) (𝟙 L') f (by simp)).trans
      (simplicialUndercategoryChange_eq (e.hom ≫ p) _ (e.inv ≫ 𝟙 L) _ (f ≫ 𝟙 D)
        (by simp) (by simp) _)
    have hR := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (simplicialUndercategoryChange_eq_right (e.hom ≫ p)
        (Category.assoc e.hom p f) (𝟙 L) f (by simp))).trans
        (undercategoryChange_comp (e.hom ≫ p) (r := e.hom ≫ p ≫ f) (s := p ≫ f)
          (𝟙 L) f (by simp) e.inv (𝟙 D) (by simp)))
    exact hL.trans hR.symm

/-- **HTT Example 4.3.1.4.** Under the canonical isomorphism `Δ[0] ⋆ Δ[0] ≅ Δ[1]`, an edge
`e : Δ[1] ⟶ C` defines an `f`-colimit diagram exactly when `e` is `f`-coCartesian. -/
theorem isRelativeColimitDiagram_iff_isCocartesianEdge {C D : SSet.{u}} (f : C ⟶ D)
    (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsRelativeColimitDiagram f ((simplicialJoinStdIso 0 0).hom ≫ e) ↔
      IsCocartesianEdge f e := by
  rw [IsRelativeColimitDiagram,
    trivialKanFibrations.arrow_mk_iso_iff
      (simplicialUndercategoryRelativeComparisonIsoOfIso (simplicialJoinStdIso 0 0)
        (simplicialJoinInl Δ[0] Δ[0]) (stdSimplex.δ (1 : Fin 2))
        simplicialJoinInl_stdSimplexZero_iso e f),
    trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared,
    isCocartesianEdge_iff_shared]
  rfl

/-- **HTT Example 4.3.1.4** for an inner fibration `f : C ⟶ D`, matching `IsPCocartesianEdge`. -/
theorem isPRelativeColimitDiagram_iff_isPCocartesianEdge {C D : SSet.{u}} (f : C ⟶ D)
    [SSet.InnerFibration f] (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsPRelativeColimitDiagram f ((simplicialJoinStdIso 0 0).hom ≫ e) ↔
      IsPCocartesianEdge f e :=
  isRelativeColimitDiagram_iff_isCocartesianEdge f e

/-- **HTT Example 4.3.1.4** stated directly on a cone `p : Δ[0] ⋆ Δ[0] ⟶ C`. -/
theorem isRelativeColimitDiagram_pointCone_iff_isCocartesianEdge {C D : SSet.{u}} (f : C ⟶ D)
    (p : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ C) :
    IsRelativeColimitDiagram f p ↔
      IsCocartesianEdge f ((simplicialJoinStdIso 0 0).inv ≫ p) := by
  rw [← isRelativeColimitDiagram_iff_isCocartesianEdge, Iso.hom_inv_id_assoc]

end ExampleCocartesian

/-! ### Left-fibration cancellation helpers -/

section LeftFibrationCancellation

private theorem trivialKanFibrations_of_retract {A B C D : SSet.{u}}
    {f : A ⟶ B} {g : C ⟶ D} (r : RetractArrow f g) (hg : trivialKanFibrations g) :
    trivialKanFibrations f := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hg ⊢
  exact (monomorphisms SSet.{u}).rlp.of_retract r hg

private theorem rlp_monomorphisms_of_trivialKanFibrations {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) : (monomorphisms SSet.{u}).rlp f := by
  rwa [trivialKanFibrations_eq_rlp_monomorphisms] at hf

private theorem kanComplex_of_trivialKanFibrations_terminal_from {X : SSet.{u}}
    (h : trivialKanFibrations (terminal.from X)) : X.KanComplex := by
  change HomotopicalAlgebra.Fibration (terminal.from X)
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  exact rlp_monomorphisms_of_trivialKanFibrations h j
    (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj)

private theorem isPullback_fiberMap {X Y Z W : SSet.{u}}
    (u : X ⟶ Y) (v : Y ⟶ Z) (w : W ⟶ Z) :
    IsPullback (pullback.fst (u ≫ v) w)
      (pullback.lift (f := v) (g := w) (pullback.fst (u ≫ v) w ≫ u) (pullback.snd (u ≫ v) w)
        (by rw [Category.assoc, pullback.condition]))
      u (pullback.fst v w) := by
  let m : pullback (u ≫ v) w ⟶ pullback v w :=
    pullback.lift (pullback.fst (u ≫ v) w ≫ u) (pullback.snd (u ≫ v) w)
      (by rw [Category.assoc, pullback.condition])
  have hComm : pullback.fst (u ≫ v) w ≫ u = m ≫ pullback.fst v w := by
    simp only [m, pullback.lift_fst]
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk (pullback.fst (u ≫ v) w) m hComm) fun s ↦ ?_)
  have hCond : s.fst ≫ u ≫ v = (s.snd ≫ pullback.snd v w) ≫ w := by
    rw [← Category.assoc, s.condition, Category.assoc, pullback.condition, ← Category.assoc]
  refine ⟨pullback.lift s.fst (s.snd ≫ pullback.snd v w) hCond, pullback.lift_fst _ _ _, ?_, ?_⟩
  · dsimp only [PullbackCone.mk_π_app_right]
    apply pullback.hom_ext
    · simp only [m, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, s.condition]
    · simp only [m, Category.assoc, pullback.lift_snd]
  · intro k hk₁ hk₂
    dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app_left, PullbackCone.mk_π_app_right] at *
    exact pullback.hom_ext
      (hk₁.trans (pullback.lift_fst s.fst (s.snd ≫ pullback.snd v w) hCond).symm)
      (by
        have h := congrArg (· ≫ pullback.snd v w) hk₂
        simp only [m, Category.assoc, pullback.lift_snd] at h
        exact h.trans (pullback.lift_snd s.fst (s.snd ≫ pullback.snd v w) hCond).symm)

/-- If `u : X ⟶ Y` is a left fibration, `v : Y ⟶ Z` is a trivial Kan fibration, and `u ≫ v`
is a trivial Kan fibration, then `u` is a trivial Kan fibration. -/
theorem trivialKanFibrations_of_isLeftFibration_of_comp_right {X Y Z : SSet.{u}}
    {u : X ⟶ Y} {v : Y ⟶ Z} (hu : IsLeftFibration u)
    (hv : trivialKanFibrations v) (huv : trivialKanFibrations (u ≫ v)) :
    trivialKanFibrations u := by
  refine trivialKanFibrations_of_isLeftFibration_of_contractibleFibers u hu fun y ↦ ?_
  let z : (Δ[0] : SSet.{u}) ⟶ Z := y ≫ v
  let Yz := pullback v z
  let Xz := pullback (u ≫ v) z
  let u_z : Xz ⟶ Yz := pullback.lift (pullback.fst (u ≫ v) z ≫ u) (pullback.snd (u ≫ v) z)
    (by rw [Category.assoc, pullback.condition])
  have hsq_u : IsPullback (pullback.fst (u ≫ v) z) u_z u (pullback.fst v z) :=
    isPullback_fiberMap u v z
  have hYzHom : HasSimplicialHomotopyInverse (terminal.from Yz) :=
    hasSimplicialHomotopyInverse_terminal_from_pullback_of_trivialKanFibrations hv z
  have hXzHom : HasSimplicialHomotopyInverse (terminal.from Xz) :=
    hasSimplicialHomotopyInverse_terminal_from_pullback_of_trivialKanFibrations huv z
  have hYzTriv : trivialKanFibrations (terminal.from Yz) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    have hPointIso : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
    rw [show terminal.from Yz = pullback.snd v z ≫ terminal.from _ from terminal.hom_ext _ _]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      ((monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback v z)
        (rlp_monomorphisms_of_trivialKanFibrations hv))
      (MorphismProperty.of_isIso _ _)
  have hXzTriv : trivialKanFibrations (terminal.from Xz) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    have hPointIso : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
    rw [show terminal.from Xz = pullback.snd (u ≫ v) z ≫ terminal.from _ from terminal.hom_ext _ _]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      ((monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback (u ≫ v) z)
        (rlp_monomorphisms_of_trivialKanFibrations huv))
      (MorphismProperty.of_isIso _ _)
  have hYzKan : Yz.KanComplex := kanComplex_of_trivialKanFibrations_terminal_from hYzTriv
  have hXzKan : Xz.KanComplex := kanComplex_of_trivialKanFibrations_terminal_from hXzTriv
  have hu_z_left : LeanFormalizations.Quasicategories.leftFibrations u_z :=
    LeanFormalizations.Quasicategories.leftFibrations.of_isPullback hsq_u
      ((isLeftFibration_iff_leftFibrations u).1 hu)
  have hFib_uz : HomotopicalAlgebra.Fibration u_z :=
    fibration_of_leftFibrations_of_kanComplex u_z hu_z_left
  have huz_hom : HasSimplicialHomotopyInverse u_z := by
    let A : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} := ⟨Xz, hXzKan⟩
    let B : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} := ⟨Yz, hYzKan⟩
    let P : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} :=
      ⟨⊤_ SSet.{u}, by
        change HomotopicalAlgebra.Fibration (terminal.from (⊤_ SSet.{u}))
        rw [show terminal.from (⊤_ SSet.{u}) = 𝟙 _ from terminal.hom_ext _ _]
        infer_instance⟩
    have : IsIso (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
        (X := B) (Y := P) (terminal.from Yz)) :=
      (LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
        (X := B) (Y := P) (terminal.from Yz)).2 hYzHom
    have : IsIso (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
        (X := A) (Y := B) u_z ≫
        LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
          (X := B) (Y := P) (terminal.from Yz)) := by
      rw [← LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf_comp,
        show u_z ≫ terminal.from Yz = terminal.from Xz from terminal.hom_ext _ _]
      exact (LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
        (X := A) (Y := P) (terminal.from Xz)).2 hXzHom
    have : IsIso (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
        (X := A) (Y := B) u_z) :=
      IsIso.of_isIso_comp_right
        (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf (X := A) (Y := B) u_z)
        (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf (X := B) (Y := P)
          (terminal.from Yz))
    exact (LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := A) (Y := B) u_z).1 inferInstance
  have huz_triv : trivialKanFibrations u_z := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := huz_hom
    exact LeanFormalizations.Quasicategories.rlp_monomorphisms_of_fibration_of_homotopyInverse
      u_z g H₁ H₂
  let y' : (Δ[0] : SSet.{u}) ⟶ Yz := pullback.lift y (𝟙 Δ[0]) (by simp [z])
  have hy' : y' ≫ pullback.fst v z = y := pullback.lift_fst _ _ _
  have hPb : IsPullback (pullback.fst u_z y' ≫ pullback.fst (u ≫ v) z) (pullback.snd u_z y') u y := by
    have h1 := (IsPullback.of_hasPullback u_z y').paste_horiz hsq_u
    rwa [hy'] at h1
  let eFib : pullback u_z y' ≅ pullback u y := hPb.isoPullback
  have hTrivFib : (monomorphisms SSet.{u}).rlp (terminal.from (pullback u_z y')) := by
    have hPointIso : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
    rw [show terminal.from (pullback u_z y') = pullback.snd u_z y' ≫ terminal.from _ from
      terminal.hom_ext _ _]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      ((monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback u_z y')
        (rlp_monomorphisms_of_trivialKanFibrations huz_triv))
      (MorphismProperty.of_isIso _ _)
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
      (Arrow.isoMk eFib (Iso.refl _) (terminal.hom_ext _ _))).1 hTrivFib)

/-- If `r : X' ⟶ X` is a trivial Kan fibration, `u : X ⟶ Y` is a left fibration, and `r ≫ u`
is a trivial Kan fibration, then `u` is a trivial Kan fibration. -/
theorem trivialKanFibrations_of_isLeftFibration_of_comp_left {X' X Y : SSet.{u}}
    {r : X' ⟶ X} {u : X ⟶ Y} (hr : trivialKanFibrations r) (hu : IsLeftFibration u)
    (hru : trivialKanFibrations (r ≫ u)) :
    trivialKanFibrations u := by
  refine trivialKanFibrations_of_isLeftFibration_of_contractibleFibers u hu fun y ↦ ?_
  let X'y := pullback (r ≫ u) y
  let Xy := pullback u y
  let r_y : X'y ⟶ Xy := pullback.lift (pullback.fst (r ≫ u) y ≫ r) (pullback.snd (r ≫ u) y)
    (by rw [Category.assoc, pullback.condition])
  have hsq_r : IsPullback (pullback.fst (r ≫ u) y) r_y r (pullback.fst u y) :=
    isPullback_fiberMap r u y
  have hry_triv : (monomorphisms SSet.{u}).rlp r_y :=
    (monomorphisms SSet.{u}).rlp.of_isPullback hsq_r
      (rlp_monomorphisms_of_trivialKanFibrations hr)
  have hBotInit : IsInitial ((⊥ : Xy.Subcomplex) : SSet.{u}) := Subcomplex.isInitialBot
  have hLift := (hry_triv (⊥ : Xy.Subcomplex).ι
    (monomorphisms.infer_property _)).sq_hasLift
    (CommSq.mk (hBotInit.hom_ext (hBotInit.to X'y ≫ r_y) ((⊥ : Xy.Subcomplex).ι ≫ 𝟙 Xy)))
  let s : Xy ⟶ X'y := hLift.exists_lift.some.l
  have hs : s ≫ r_y = 𝟙 Xy := hLift.exists_lift.some.fac_right
  have hX'y_triv : trivialKanFibrations (terminal.from X'y) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    have hPointIso : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
    rw [show terminal.from X'y = pullback.snd (r ≫ u) y ≫ terminal.from _ from
      terminal.hom_ext _ _]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      ((monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback (r ≫ u) y)
        (rlp_monomorphisms_of_trivialKanFibrations hru))
      (MorphismProperty.of_isIso _ _)
  have hRet : RetractArrow (terminal.from Xy) (terminal.from X'y) :=
    { i := Arrow.homMk s (𝟙 _) (terminal.hom_ext _ _)
      r := Arrow.homMk r_y (𝟙 _) (terminal.hom_ext _ _)
      retract := by
        apply Arrow.hom_ext
        · exact hs
        · exact Category.id_comp _ }
  have hXy_triv : trivialKanFibrations (terminal.from Xy) :=
    trivialKanFibrations_of_retract hRet hX'y_triv
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (rlp_monomorphisms_of_trivialKanFibrations hXy_triv)

end LeftFibrationCancellation

/-! ### Proposition 4.3.1.5(1): Trivial fibrations -/

/-- **HTT Proposition 4.3.1.5(1).** If `f : C ⟶ D` is a trivial Kan fibration, then every
diagram `p : K ⋆ Δ⁰ ⟶ C` is an `f`-colimit. -/
theorem isRelativeColimitDiagram_of_trivialKanFibrations {K C D : SSet.{u}}
    {f : C ⟶ D} (hf : trivialKanFibrations f)
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsRelativeColimitDiagram f p := by
  rw [IsRelativeColimitDiagram, trivialKanFibrations_eq_rlp_monomorphisms]
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  intro A B j hj
  have : Mono j := hj
  let k := simplicialJoinInl K (Δ[0] : SSet.{u})
  have : Mono k := mono_rightConeInclusion K
  let s := simplicialJoinBifunctor.map (k ×ₘ 𝟙 A)
  let t := simplicialJoinBifunctor.map (𝟙 K ×ₘ j)
  let left := simplicialJoinBifunctor.map (𝟙 (simplicialJoin K Δ[0]) ×ₘ j)
  let right := simplicialJoinBifunctor.map (k ×ₘ 𝟙 B)
  have w : s ≫ left = t ≫ right := by
    dsimp only [s, t, left, right]
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg simplicialJoinBifunctor.map
      (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm))
  let v := pushout.desc left right w
  have hs : pushout.inl s t ≫ v = left := pushout.inl_desc _ _ _
  have ht : pushout.inr s t ≫ v = right := pushout.inr_desc _ _ _
  let po := IsPushout.of_hasPushout s t
  have : Mono v := mono_of_isPushout_join k j po.flip ht hs
  exact (hasLiftingProperty_join_iff_relativeUndercategory j k f po hs ht).1
    (hf v (monomorphisms.infer_property v)) p

/-! ### Proposition 4.3.1.5(2): Composition of inner fibrations -/

section Composition

private def relativeComparisonFactorMap {K L C D E : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ C) (f : C ⟶ D) (g : D ⟶ E) :
    relativeSimplicialUndercategory k p f ⟶ relativeSimplicialUndercategory k p (f ≫ g) :=
  pullback.lift
    (pullback.fst _ _)
    (pullback.snd _ _ ≫ simplicialUndercategoryChange (r := p ≫ f ≫ g) (p ≫ f) (𝟙 L) g (by simp))
    (by
      have h1 :
          simplicialUndercategoryChange (r := k ≫ p ≫ f ≫ g) (k ≫ p) (𝟙 K) (f ≫ g) (by simp) =
          simplicialUndercategoryChange (r := k ≫ p ≫ f) (k ≫ p) (𝟙 K) f (by simp) ≫
            simplicialUndercategoryChange (r := k ≫ p ≫ f ≫ g) (k ≫ p ≫ f) (𝟙 K) g (by simp) := by
        rw [undercategoryChange_comp]
        exact (simplicialUndercategoryChange_eq (k ≫ p) _ (𝟙 K) _ (f ≫ g)
          (Category.id_comp _) rfl _).symm
      have h2 :
          simplicialUndercategoryChange (r := p ≫ f ≫ g) (p ≫ f) (𝟙 L) g (by simp) ≫
            simplicialUndercategoryChange (r := k ≫ p ≫ f ≫ g) (p ≫ f ≫ g) k (𝟙 E) (by simp) =
          simplicialUndercategoryChange (r := k ≫ p ≫ f) (p ≫ f) k (𝟙 D) (by simp) ≫
            simplicialUndercategoryChange (r := k ≫ p ≫ f ≫ g) (k ≫ p ≫ f) (𝟙 K) g (by simp) := by
        rw [undercategoryChange_comp, undercategoryChange_comp]
        exact simplicialUndercategoryChange_eq (p ≫ f) _ (𝟙 K ≫ k) _ (𝟙 D ≫ g)
          (by simp) (by simp) _
      calc pullback.fst _ _ ≫
            simplicialUndercategoryChange (r := k ≫ p ≫ f ≫ g) (k ≫ p) (𝟙 K) (f ≫ g) (by simp)
          = (pullback.fst _ _ ≫
              simplicialUndercategoryChange (r := k ≫ p ≫ f) (k ≫ p) (𝟙 K) f (by simp)) ≫
            simplicialUndercategoryChange (r := k ≫ p ≫ f ≫ g) (k ≫ p ≫ f) (𝟙 K) g (by simp) :=
              (congrArg (pullback.fst _ _ ≫ ·) h1).trans (Category.assoc _ _ _).symm
        _ = (pullback.snd _ _ ≫
              simplicialUndercategoryChange (r := k ≫ p ≫ f) (p ≫ f) k (𝟙 D) (by simp)) ≫
            simplicialUndercategoryChange (r := k ≫ p ≫ f ≫ g) (k ≫ p ≫ f) (𝟙 K) g (by simp) :=
              congrArg (· ≫ _) pullback.condition
        _ = (pullback.snd _ _ ≫
              simplicialUndercategoryChange (r := p ≫ f ≫ g) (p ≫ f) (𝟙 L) g (by simp)) ≫
            simplicialUndercategoryChange (r := k ≫ p ≫ f ≫ g) (p ≫ f ≫ g) k (𝟙 E) (by simp) :=
              (Category.assoc _ _ _).trans
                ((congrArg (pullback.snd _ _ ≫ ·) h2.symm).trans (Category.assoc _ _ _).symm))

private theorem relativeComparison_comp_eq {K L C D E : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ C) (f : C ⟶ D) (g : D ⟶ E) :
    simplicialUndercategoryRelativeComparison k p f ≫ relativeComparisonFactorMap k p f g =
      simplicialUndercategoryRelativeComparison k p (f ≫ g) := by
  apply pullback.hom_ext
  · simp only [relativeComparisonFactorMap, Category.assoc, pullback.lift_fst,
      simplicialUndercategoryRelativeComparison_fst]
  · simp only [relativeComparisonFactorMap, Category.assoc, pullback.lift_snd,
      simplicialUndercategoryRelativeComparison_snd_assoc,
      simplicialUndercategoryRelativeComparison_snd]
    rw [undercategoryChange_comp]
    exact simplicialUndercategoryChange_eq p _ (𝟙 L) _ (f ≫ g) (Category.id_comp _) rfl _

private theorem isPullback_relativeComparisonFactorMap {K L C D E : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ C) (f : C ⟶ D) (g : D ⟶ E) :
    IsPullback
      (pullback.snd _ _)
      (relativeComparisonFactorMap k p f g)
      (simplicialUndercategoryRelativeComparison k (p ≫ f) g)
      (pullback.map
        (simplicialUndercategoryChange (r := k ≫ p ≫ f ≫ g) (k ≫ p) (𝟙 K) (f ≫ g) (by simp))
        (simplicialUndercategoryChange (r := k ≫ p ≫ f ≫ g) (p ≫ f ≫ g) k (𝟙 E) (by simp))
        (simplicialUndercategoryChange (r := k ≫ (p ≫ f) ≫ g) (k ≫ p ≫ f) (𝟙 K) g (by simp))
        (simplicialUndercategoryChange (r := k ≫ (p ≫ f) ≫ g) ((p ≫ f) ≫ g) k (𝟙 E) (by simp))
        (simplicialUndercategoryChange (r := k ≫ p ≫ f) (k ≫ p) (𝟙 K) f (by simp))
        (eqToHom (congrArg simplicialUndercategory (Category.assoc p f g).symm))
        (eqToHom (congrArg simplicialUndercategory (by simp only [Category.assoc])))
        (by
          exact (simplicialUndercategoryChange_eq_right (k ≫ p) (by simp only [Category.assoc])
            (𝟙 K) (f ≫ g) (by simp)).trans
            ((undercategoryChange_comp (k ≫ p) (𝟙 K) f (by simp) (𝟙 K) g (by simp)).trans
              (simplicialUndercategoryChange_eq (k ≫ p) _ (𝟙 K) _ (f ≫ g)
                (Category.id_comp _) rfl _)).symm)
        (by
          exact (simplicialUndercategoryChange_eq_right (p ≫ f ≫ g) (by simp only [Category.assoc])
            k (𝟙 E) (by simp)).trans
            (simplicialUndercategoryChange_eq_left (Category.assoc p f g) k (𝟙 E)
              (by simp : k ≫ ((p ≫ f) ≫ g) ≫ 𝟙 E = k ≫ (p ≫ f) ≫ g)).symm)) := by
  let ψ := relativeComparisonFactorMap k p f g
  let hE1 : p ≫ f ≫ g = (p ≫ f) ≫ g := (Category.assoc p f g).symm
  let hE2 : k ≫ p ≫ f ≫ g = k ≫ (p ≫ f) ≫ g := by simp only [Category.assoc]
  let α : relativeSimplicialUndercategory k p (f ≫ g) ⟶
      relativeSimplicialUndercategory k (p ≫ f) g :=
    pullback.map
      (simplicialUndercategoryChange (r := k ≫ p ≫ f ≫ g) (k ≫ p) (𝟙 K) (f ≫ g) (by simp))
      (simplicialUndercategoryChange (r := k ≫ p ≫ f ≫ g) (p ≫ f ≫ g) k (𝟙 E) (by simp))
      (simplicialUndercategoryChange (r := k ≫ (p ≫ f) ≫ g) (k ≫ p ≫ f) (𝟙 K) g (by simp))
      (simplicialUndercategoryChange (r := k ≫ (p ≫ f) ≫ g) ((p ≫ f) ≫ g) k (𝟙 E) (by simp))
      (simplicialUndercategoryChange (r := k ≫ p ≫ f) (k ≫ p) (𝟙 K) f (by simp))
      (eqToHom (congrArg simplicialUndercategory hE1))
      (eqToHom (congrArg simplicialUndercategory hE2))
      (by
        exact (simplicialUndercategoryChange_eq_right (k ≫ p) hE2 (𝟙 K) (f ≫ g) (by simp)).trans
          ((undercategoryChange_comp (k ≫ p) (𝟙 K) f (by simp) (𝟙 K) g (by simp)).trans
            (simplicialUndercategoryChange_eq (k ≫ p) _ (𝟙 K) _ (f ≫ g)
              (Category.id_comp _) rfl _)).symm)
      (by
        exact (simplicialUndercategoryChange_eq_right (p ≫ f ≫ g) hE2 k (𝟙 E) (by simp)).trans
          (simplicialUndercategoryChange_eq_left hE1.symm k (𝟙 E)
            (by simp : k ≫ ((p ≫ f) ≫ g) ≫ 𝟙 E = k ≫ (p ≫ f) ≫ g)).symm)
  have hComm : pullback.snd _ _ ≫ simplicialUndercategoryRelativeComparison k (p ≫ f) g = ψ ≫ α := by
    apply pullback.hom_ext
    · simp only [ψ, α, relativeComparisonFactorMap, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, simplicialUndercategoryRelativeComparison_fst, pullback.condition]
    · simp only [ψ, α, relativeComparisonFactorMap, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, simplicialUndercategoryRelativeComparison_snd]
      exact (congrArg (pullback.snd _ _ ≫ ·)
        (simplicialUndercategoryChange_eq_right (p ≫ f) hE1 (𝟙 L) g (by simp))).symm
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk (pullback.snd _ _) ψ hComm) fun s ↦ ?_)
  have hFst : (s.snd ≫ pullback.fst _ _) ≫
        simplicialUndercategoryChange (r := k ≫ p ≫ f) (k ≫ p) (𝟙 K) f (by simp) =
      s.fst ≫ simplicialUndercategoryChange (r := k ≫ p ≫ f) (p ≫ f) k (𝟙 D) (by simp) := by
    have h := congrArg (· ≫ pullback.fst _ _) s.condition
    simp only [Category.assoc, simplicialUndercategoryRelativeComparison_fst, α,
      pullback.lift_fst] at h
    exact h.symm
  refine ⟨pullback.lift (s.snd ≫ pullback.fst _ _) s.fst hFst, ?_, ?_, ?_⟩
  · dsimp only [PullbackCone.mk_π_app_left]
    exact pullback.lift_snd _ _ _
  · dsimp only [PullbackCone.mk_π_app_right]
    apply pullback.hom_ext
    · simp only [ψ, relativeComparisonFactorMap, Category.assoc, pullback.lift_fst]
    · simp only [ψ, relativeComparisonFactorMap, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc]
      have h := congrArg (· ≫ pullback.snd _ _) s.condition
      simp only [Category.assoc, simplicialUndercategoryRelativeComparison_snd, α,
        pullback.lift_snd] at h
      have h' : (s.fst ≫ simplicialUndercategoryChange (r := p ≫ f ≫ g) (p ≫ f) (𝟙 L) g (by simp)) ≫
            eqToHom (congrArg simplicialUndercategory hE1) =
          (s.snd ≫ pullback.snd _ _) ≫ eqToHom (congrArg simplicialUndercategory hE1) :=
        (Category.assoc _ _ _).trans
          ((congrArg (s.fst ≫ ·)
            (simplicialUndercategoryChange_eq_right (p ≫ f) hE1 (𝟙 L) g (by simp))).trans
            (h.trans (Category.assoc _ _ _).symm))
      exact (cancel_mono (eqToHom (congrArg simplicialUndercategory hE1))).1 h'
  · intro m hm₁ hm₂
    dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app_left, PullbackCone.mk_π_app_right] at *
    exact pullback.hom_ext
      (by
        have h := congrArg (· ≫ pullback.fst _ _) hm₂
        simp only [ψ, relativeComparisonFactorMap, Category.assoc, pullback.lift_fst] at h
        exact h.trans (pullback.lift_fst _ _ _).symm)
      (hm₁.trans (pullback.lift_snd _ _ _).symm)

/-- **HTT Proposition 4.3.1.5(2).** Let `f : C ⟶ D` and `g : D ⟶ E` be inner fibrations and
`p : K ⋆ Δ⁰ ⟶ C` a diagram such that `p ≫ f` is a `g`-colimit. Then `p` is an `f`-colimit
exactly when `p` is an `(f ≫ g)`-colimit. -/
theorem isRelativeColimitDiagram_iff_comp {K C D E : SSet.{u}}
    (f : C ⟶ D) (g : D ⟶ E) [SSet.InnerFibration f] [SSet.InnerFibration g]
    {p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C}
    (hg : IsRelativeColimitDiagram g (p ≫ f)) :
    IsRelativeColimitDiagram f p ↔ IsRelativeColimitDiagram (f ≫ g) p := by
  let k := simplicialJoinInl K (Δ[0] : SSet.{u})
  have : Mono k := mono_rightConeInclusion K
  have hFactor : trivialKanFibrations (relativeComparisonFactorMap k p f g) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact (monomorphisms SSet.{u}).rlp.of_isPullback
      (isPullback_relativeComparisonFactorMap k p f g)
      (rlp_monomorphisms_of_trivialKanFibrations hg)
  have hComp := relativeComparison_comp_eq k p f g
  constructor
  · intro hf
    rw [IsRelativeColimitDiagram, ← hComp]
    exact trivialKanFibrations.comp_mem _ _ hf hFactor
  · intro hfg
    rw [IsRelativeColimitDiagram, ← hComp] at hfg
    exact trivialKanFibrations_of_isLeftFibration_of_comp_right
      (isLeftFibration_simplicialUndercategoryRelativeComparison k p f) hFactor hfg

end Composition

/-! ### Proposition 4.3.1.5(3): Invariance under equivalence in `Fun(K ⋆ Δ⁰, C)` -/

section EquivalenceInvariance

private theorem rightAnodyneExtensions_of_anodyneExtensions_of_kanComplex {A B : SSet.{u}}
    [B.KanComplex] {i : A ⟶ B} (hi : SSet.anodyneExtensions i) :
    LeanFormalizations.Quasicategories.rightAnodyneExtensions i := by
  intro X Y p hp
  refine ⟨fun {a b} sq ↦ ?_⟩
  let q := pullback.snd p b
  have hq : LeanFormalizations.Quasicategories.rightFibrations q :=
    MorphismProperty.pullback_snd (P := LeanFormalizations.Quasicategories.rightFibrations) _ _ hp
  have hKan := fibration_of_rightFibrations_of_kanComplex q hq
  have pullbackSq : CommSq (pullback.lift a i sq.w) i q (𝟙 B) := ⟨by simp [q]⟩
  obtain ⟨l⟩ := ((hi q ((SSet.modelCategoryQuillen.fibration_iff _).1 hKan)).sq_hasLift
    pullbackSq).exists_lift
  refine ⟨⟨⟨l.l ≫ pullback.fst p b, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, l.fac_left, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (l.l ≫ q) ≫ b = b
    rw [l.fac_right, Category.id_comp]

private theorem anodyneExtensions_stdSimplex_δ_zero :
    SSet.anodyneExtensions (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rw [stdSimplex.δ_zero_eq_const]
  exact LeanFormalizations.Quasicategories.rightAnodyneExtensions_le_anodyneExtensions _
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_const_stdSimplex_last 1))

private theorem isRightAnodyne_coherentIso_vertex (v : SSet.coherentIso.{u} _⦋0⦌) :
    IsRightAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u}) := by
  rw [isRightAnodyne_iff_rightAnodyneExtensions]
  have : SSet.coherentIso.{u}.KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ j hj ↦ SSet.coherentIso.rlp_terminal_from j
      (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj))
  apply rightAnodyneExtensions_of_anodyneExtensions_of_kanComplex
  let edge : (Δ[1] : SSet.{u}) ⟶ SSet.coherentIso.{u} :=
    SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge
  have hv : v = SSet.coherentIso.x₀ ∨ v = SSet.coherentIso.x₁ := by
    have h := WalkingIso.equivBool.symm_apply_apply (v.obj 0)
    cases hb : WalkingIso.equivBool (v.obj 0)
    · left
      apply ComposableArrows.ext₀
      change v.obj 0 = SSet.coherentIso.x₀.obj 0
      rw [← h, hb]
      rfl
    · right
      apply ComposableArrows.ext₀
      change v.obj 0 = SSet.coherentIso.x₁.obj 0
      rw [← h, hb]
      rfl
  rcases hv with rfl | rfl
  · have hEq : stdSimplex.δ (1 : Fin 2) ≫ edge = SSet.const SSet.coherentIso.x₀ := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact SSet.coherentIso.hom.src_eq
    rw [← hEq]
    exact SSet.anodyneExtensions.comp_mem _ _
      LeanFormalizations.CompleteSegalSpaces.anodyneExtensions_initialVertexStdSimplexOne
      LeanFormalizations.Quasicategories.anodyneExtensions_coherentIso_forwardEdge
  · have hEq : stdSimplex.δ (0 : Fin 2) ≫ edge = SSet.const SSet.coherentIso.x₁ := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact SSet.coherentIso.hom.tgt_eq
    rw [← hEq]
    exact SSet.anodyneExtensions.comp_mem _ _
      anodyneExtensions_stdSimplex_δ_zero
      LeanFormalizations.Quasicategories.anodyneExtensions_coherentIso_forwardEdge

private theorem isRightAnodyne_comp_of_isIso {A B C : SSet.{u}}
    {i : A ⟶ B} [IsIso i] {j : B ⟶ C} (hj : IsRightAnodyne j) :
    IsRightAnodyne (i ≫ j) := by
  intro X Y p hp
  have : HasLiftingProperty j p := hj p hp
  infer_instance

/-- The endpoint inclusion `X ⟶ X ⊗ coherentIso` at either vertex of the walking isomorphism
is right anodyne. -/
theorem isRightAnodyne_coherentIso_endpoint (X : SSet.{u}) (v : SSet.coherentIso.{u} _⦋0⦌) :
    IsRightAnodyne (lift (𝟙 X) (SSet.const v)) := by
  let ePt : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  let v' : 𝟙_ SSet.{u} ⟶ SSet.coherentIso.{u} := ePt.inv ≫ SSet.const v
  have hv' : IsRightAnodyne v' :=
    isRightAnodyne_comp_of_isIso (isRightAnodyne_coherentIso_vertex v)
  have hIso : lift (𝟙 X) (SSet.const v) = (ρ_ X).inv ≫ (X ◁ v') := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [v', CartesianMonoidalCategory.lift_snd, Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_snd]
      rw [← Category.assoc, ← Category.assoc]
      exact (SSet.comp_const _ v).symm
  rw [hIso]
  exact isRightAnodyne_comp_of_isIso (IsRightAnodyne.whiskerLeft hv' X)

/-- First factor `C_{H₀/} ×_{D_{f H₀/}} D_{f H/} ⟶ C_{p₀/} ×_{D_{f p₀/}} D_{f H/}` of the
restriction on relative undercategories along a square `k ≫ u = u₀ ≫ k'`. -/
private abbrev relativeRestrictionMid {K K' L L' C D : SSet.{u}}
    (k : K ⟶ L) (k' : K' ⟶ L') (u₀ : K ⟶ K') (u : L ⟶ L') (hsq : k ≫ u = u₀ ≫ k')
    (H : L' ⟶ C) (f : C ⟶ D) : SSet.{u} :=
  pullback
    (simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (k ≫ u ≫ H) (𝟙 K) f (by simp))
    (simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (H ≫ f) (u₀ ≫ k') (𝟙 D)
      (by
        calc (u₀ ≫ k') ≫ (H ≫ f) ≫ 𝟙 D = (k ≫ u) ≫ H ≫ f := by rw [← hsq, Category.comp_id]
          _ = k ≫ (u ≫ H) ≫ f := by simp only [Category.assoc]))

private def relativeRestrictionMap₁ {K K' L L' C D : SSet.{u}}
    (k : K ⟶ L) (k' : K' ⟶ L') (u₀ : K ⟶ K') (u : L ⟶ L') (hsq : k ≫ u = u₀ ≫ k')
    (H : L' ⟶ C) (f : C ⟶ D) :
    relativeSimplicialUndercategory k' H f ⟶ relativeRestrictionMid k k' u₀ u hsq H f := by
  have hp₀ : u₀ ≫ (k' ≫ H) ≫ 𝟙 C = k ≫ u ≫ H := by
    rw [Category.comp_id, ← Category.assoc, ← hsq, Category.assoc]
  have hBaseEq : u₀ ≫ (k' ≫ H ≫ f) ≫ 𝟙 D = k ≫ (u ≫ H) ≫ f := by
    rw [Category.comp_id, ← Category.assoc, ← hsq, Category.assoc, Category.assoc]
  have hEq1 :
      simplicialUndercategoryChange (r := k ≫ u ≫ H) (k' ≫ H) u₀ (𝟙 C) hp₀ ≫
        simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (k ≫ u ≫ H) (𝟙 K) f (by simp) =
      simplicialUndercategoryChange (r := k' ≫ H ≫ f) (k' ≫ H) (𝟙 K') f (by simp) ≫
        simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (k' ≫ H ≫ f) u₀ (𝟙 D) hBaseEq := by
    rw [undercategoryChange_comp, undercategoryChange_comp]
    exact simplicialUndercategoryChange_eq (k' ≫ H) _ (u₀ ≫ 𝟙 K') _ (f ≫ 𝟙 D)
      (by simp) (by simp) _
  have hEq2 :
      simplicialUndercategoryChange (r := k' ≫ H ≫ f) (H ≫ f) k' (𝟙 D) (by simp) ≫
        simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (k' ≫ H ≫ f) u₀ (𝟙 D) hBaseEq =
      simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (H ≫ f) (u₀ ≫ k') (𝟙 D)
        (by
          calc (u₀ ≫ k') ≫ (H ≫ f) ≫ 𝟙 D = (k ≫ u) ≫ H ≫ f := by rw [← hsq, Category.comp_id]
            _ = k ≫ (u ≫ H) ≫ f := by simp only [Category.assoc]) := by
    rw [undercategoryChange_comp]
    exact simplicialUndercategoryChange_eq (H ≫ f) _ (u₀ ≫ k') _ (𝟙 D) rfl (Category.comp_id _) _
  refine pullback.lift
    (pullback.fst _ _ ≫ simplicialUndercategoryChange (r := k ≫ u ≫ H) (k' ≫ H) u₀ (𝟙 C) hp₀)
    (pullback.snd _ _) ?_
  calc (pullback.fst _ _ ≫
          simplicialUndercategoryChange (r := k ≫ u ≫ H) (k' ≫ H) u₀ (𝟙 C) hp₀) ≫
        simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (k ≫ u ≫ H) (𝟙 K) f (by simp)
      = (pullback.fst _ _ ≫
          simplicialUndercategoryChange (r := k' ≫ H ≫ f) (k' ≫ H) (𝟙 K') f (by simp)) ≫
        simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (k' ≫ H ≫ f) u₀ (𝟙 D) hBaseEq :=
          (Category.assoc _ _ _).trans
            ((congrArg (pullback.fst _ _ ≫ ·) hEq1).trans (Category.assoc _ _ _).symm)
    _ = (pullback.snd _ _ ≫
          simplicialUndercategoryChange (r := k' ≫ H ≫ f) (H ≫ f) k' (𝟙 D) (by simp)) ≫
        simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (k' ≫ H ≫ f) u₀ (𝟙 D) hBaseEq :=
          congrArg (· ≫ _) pullback.condition
    _ = pullback.snd _ _ ≫
        simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (H ≫ f) (u₀ ≫ k') (𝟙 D) _ :=
          (Category.assoc _ _ _).trans (congrArg (pullback.snd _ _ ≫ ·) hEq2)

private theorem trivialKanFibrations_relativeRestrictionMap₁ {K K' L L' C D : SSet.{u}}
    (k : K ⟶ L) (k' : K' ⟶ L') (u₀ : K ⟶ K') (hu₀ : IsRightAnodyne u₀)
    (u : L ⟶ L') (hsq : k ≫ u = u₀ ≫ k')
    (H : L' ⟶ C) (f : C ⟶ D) [SSet.InnerFibration f] :
    trivialKanFibrations (relativeRestrictionMap₁ k k' u₀ u hsq H f) := by
  have hTop := trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_rightAnodyne
    u₀ hu₀ (k' ≫ H) f
  have hEqC : k ≫ u ≫ H = u₀ ≫ k' ≫ H := by rw [← Category.assoc, hsq, Category.assoc]
  have hEqD : k' ≫ H ≫ f = (k' ≫ H) ≫ f := (Category.assoc k' H f).symm
  have hEqB : k ≫ (u ≫ H) ≫ f = u₀ ≫ (k' ≫ H) ≫ f := by
    rw [← Category.assoc, ← Category.assoc, hsq, Category.assoc, Category.assoc, Category.assoc]
  have h1 :
      eqToHom (congrArg simplicialUndercategory hEqC) ≫
        simplicialUndercategoryChange (r := u₀ ≫ (k' ≫ H) ≫ f) (u₀ ≫ k' ≫ H) (𝟙 K) f (by simp) =
      simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (k ≫ u ≫ H) (𝟙 K) f (by simp) ≫
        eqToHom (congrArg simplicialUndercategory hEqB) :=
    (simplicialUndercategoryChange_eq_left hEqC.symm (𝟙 K) f (by simp)).trans
      (simplicialUndercategoryChange_eq_right (k ≫ u ≫ H) hEqB (𝟙 K) f (by simp)).symm
  have h2 :
      simplicialUndercategoryChange (r := (k' ≫ H) ≫ f) (H ≫ f) k' (𝟙 D) (by simp) ≫
        simplicialUndercategoryChange (r := u₀ ≫ (k' ≫ H) ≫ f) ((k' ≫ H) ≫ f) u₀ (𝟙 D) (by simp) =
      simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (H ≫ f) (u₀ ≫ k') (𝟙 D)
        (by
          calc (u₀ ≫ k') ≫ (H ≫ f) ≫ 𝟙 D = (k ≫ u) ≫ H ≫ f := by rw [← hsq, Category.comp_id]
            _ = k ≫ (u ≫ H) ≫ f := by simp only [Category.assoc]) ≫
        eqToHom (congrArg simplicialUndercategory hEqB) := by
    exact (undercategoryChange_comp _ _ _ _ _ _ _).trans
      ((simplicialUndercategoryChange_eq (H ≫ f) _ (u₀ ≫ k') _ (𝟙 D) rfl (Category.comp_id _) _).trans
        (simplicialUndercategoryChange_eq_right (H ≫ f) hEqB (u₀ ≫ k') (𝟙 D) _).symm)
  let bot : relativeRestrictionMid k k' u₀ u hsq H f ⟶
      relativeSimplicialUndercategory u₀ (k' ≫ H) f :=
    pullback.lift
      (pullback.fst _ _ ≫ eqToHom (congrArg simplicialUndercategory hEqC))
      (pullback.snd _ _ ≫
        simplicialUndercategoryChange (r := (k' ≫ H) ≫ f) (H ≫ f) k' (𝟙 D) (by simp))
      (by
        calc (pullback.fst _ _ ≫ eqToHom (congrArg simplicialUndercategory hEqC)) ≫
              simplicialUndercategoryChange (r := u₀ ≫ (k' ≫ H) ≫ f) (u₀ ≫ k' ≫ H) (𝟙 K) f
                (by simp)
            = (pullback.fst _ _ ≫
                simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (k ≫ u ≫ H) (𝟙 K) f
                  (by simp)) ≫
              eqToHom (congrArg simplicialUndercategory hEqB) :=
                (Category.assoc _ _ _).trans
                  ((congrArg (pullback.fst _ _ ≫ ·) h1).trans (Category.assoc _ _ _).symm)
          _ = (pullback.snd _ _ ≫
                simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (H ≫ f) (u₀ ≫ k') (𝟙 D) _) ≫
              eqToHom (congrArg simplicialUndercategory hEqB) :=
                congrArg (· ≫ _) pullback.condition
          _ = (pullback.snd _ _ ≫
                simplicialUndercategoryChange (r := (k' ≫ H) ≫ f) (H ≫ f) k' (𝟙 D) (by simp)) ≫
              simplicialUndercategoryChange (r := u₀ ≫ (k' ≫ H) ≫ f) ((k' ≫ H) ≫ f) u₀ (𝟙 D)
                (by simp) :=
                (Category.assoc _ _ _).trans
                  ((congrArg (pullback.snd _ _ ≫ ·) h2.symm).trans (Category.assoc _ _ _).symm))
  have hComm : pullback.fst _ _ ≫ simplicialUndercategoryRelativeComparison u₀ (k' ≫ H) f =
      relativeRestrictionMap₁ k k' u₀ u hsq H f ≫ bot := by
    apply pullback.hom_ext
    · simp only [relativeRestrictionMap₁, bot, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, simplicialUndercategoryRelativeComparison_fst]
      exact (congrArg (pullback.fst _ _ ≫ ·)
        (simplicialUndercategoryChange_eq_right (k' ≫ H) hEqC u₀ (𝟙 C) _)).symm
    · simp only [relativeRestrictionMap₁, bot, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, simplicialUndercategoryRelativeComparison_snd]
      calc pullback.fst _ _ ≫
            simplicialUndercategoryChange (r := (k' ≫ H) ≫ f) (k' ≫ H) (𝟙 K') f (by simp)
          = (pullback.fst _ _ ≫
              simplicialUndercategoryChange (r := k' ≫ H ≫ f) (k' ≫ H) (𝟙 K') f (by simp)) ≫
            eqToHom (congrArg simplicialUndercategory hEqD) :=
              (congrArg (pullback.fst _ _ ≫ ·)
                (simplicialUndercategoryChange_eq_right (k' ≫ H) hEqD (𝟙 K') f (by simp)).symm).trans
                (Category.assoc _ _ _).symm
        _ = (pullback.snd _ _ ≫
              simplicialUndercategoryChange (r := k' ≫ H ≫ f) (H ≫ f) k' (𝟙 D) (by simp)) ≫
            eqToHom (congrArg simplicialUndercategory hEqD) :=
              congrArg (· ≫ _) pullback.condition
        _ = pullback.snd _ _ ≫
              simplicialUndercategoryChange (r := (k' ≫ H) ≫ f) (H ≫ f) k' (𝟙 D) (by simp) :=
              (Category.assoc _ _ _).trans
                (congrArg (pullback.snd _ _ ≫ ·)
                  (simplicialUndercategoryChange_eq_right (H ≫ f) hEqD k' (𝟙 D) (by simp)))
  have hPb : IsPullback (pullback.fst _ _) (relativeRestrictionMap₁ k k' u₀ u hsq H f)
      (simplicialUndercategoryRelativeComparison u₀ (k' ≫ H) f) bot := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (pullback.fst _ _) (relativeRestrictionMap₁ k k' u₀ u hsq H f) hComm)
      fun s ↦ ?_)
    have hCond :
        s.fst ≫ simplicialUndercategoryChange (r := k' ≫ H ≫ f) (k' ≫ H) (𝟙 K') f (by simp) =
        (s.snd ≫ pullback.snd _ _) ≫
          simplicialUndercategoryChange (r := k' ≫ H ≫ f) (H ≫ f) k' (𝟙 D) (by simp) := by
      have h := congrArg (· ≫ pullback.snd _ _) s.condition
      simp only [Category.assoc, simplicialUndercategoryRelativeComparison_snd, bot,
        pullback.lift_snd] at h
      have h' :
          (s.fst ≫ simplicialUndercategoryChange (r := k' ≫ H ≫ f) (k' ≫ H) (𝟙 K') f (by simp)) ≫
            eqToHom (congrArg simplicialUndercategory hEqD) =
          ((s.snd ≫ pullback.snd _ _) ≫
            simplicialUndercategoryChange (r := k' ≫ H ≫ f) (H ≫ f) k' (𝟙 D) (by simp)) ≫
            eqToHom (congrArg simplicialUndercategory hEqD) := by
        calc _ = s.fst ≫ simplicialUndercategoryChange (r := (k' ≫ H) ≫ f) (k' ≫ H) (𝟙 K') f
                (by simp) :=
              (Category.assoc _ _ _).trans
                (congrArg (s.fst ≫ ·)
                  (simplicialUndercategoryChange_eq_right (k' ≫ H) hEqD (𝟙 K') f (by simp)))
          _ = s.snd ≫ pullback.snd _ _ ≫
                simplicialUndercategoryChange (r := (k' ≫ H) ≫ f) (H ≫ f) k' (𝟙 D) (by simp) := h
          _ = _ := by
              simp only [Category.assoc]
              exact congrArg (s.snd ≫ pullback.snd _ _ ≫ ·)
                (simplicialUndercategoryChange_eq_right (H ≫ f) hEqD k' (𝟙 D) (by simp)).symm
      exact (cancel_mono (eqToHom (congrArg simplicialUndercategory hEqD))).1 h'
    refine ⟨pullback.lift s.fst (s.snd ≫ pullback.snd _ _) hCond, ?_, ?_, ?_⟩
    · dsimp only [PullbackCone.mk_π_app_left]
      exact pullback.lift_fst _ _ _
    · dsimp only [PullbackCone.mk_π_app_right]
      apply pullback.hom_ext
      · simp only [relativeRestrictionMap₁, Category.assoc, pullback.lift_fst,
          pullback.lift_fst_assoc]
        have h := congrArg (· ≫ pullback.fst _ _) s.condition
        simp only [Category.assoc, simplicialUndercategoryRelativeComparison_fst, bot,
          pullback.lift_fst] at h
        have h' :
            (s.fst ≫ simplicialUndercategoryChange (r := k ≫ u ≫ H) (k' ≫ H) u₀ (𝟙 C)
              (by rw [Category.comp_id, hEqC])) ≫
              eqToHom (congrArg simplicialUndercategory hEqC) =
            (s.snd ≫ pullback.fst _ _) ≫ eqToHom (congrArg simplicialUndercategory hEqC) := by
          calc _ = s.fst ≫ simplicialUndercategoryChange (r := u₀ ≫ k' ≫ H) (k' ≫ H) u₀ (𝟙 C)
                  (by simp) :=
                (Category.assoc _ _ _).trans
                  (congrArg (s.fst ≫ ·)
                    (simplicialUndercategoryChange_eq_right (k' ≫ H) hEqC u₀ (𝟙 C)
                      (by rw [Category.comp_id, hEqC])))
            _ = _ := (h.trans (Category.assoc _ _ _).symm)
        exact (cancel_mono (eqToHom (congrArg simplicialUndercategory hEqC))).1 h'
      · simp only [relativeRestrictionMap₁, Category.assoc, pullback.lift_snd]
    · intro m hm₁ hm₂
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app_left, PullbackCone.mk_π_app_right] at *
      exact pullback.hom_ext
        (hm₁.trans (pullback.lift_fst s.fst (s.snd ≫ pullback.snd _ _) hCond).symm)
        (by
          have h := congrArg (· ≫ pullback.snd _ _) hm₂
          simp only [relativeRestrictionMap₁, Category.assoc, pullback.lift_snd] at h
          exact h.trans (pullback.lift_snd s.fst (s.snd ≫ pullback.snd _ _) hCond).symm)
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact (monomorphisms SSet.{u}).rlp.of_isPullback hPb
    (rlp_monomorphisms_of_trivialKanFibrations hTop)

private def relativeRestrictionMap₂ {K K' L L' C D : SSet.{u}}
    (k : K ⟶ L) (k' : K' ⟶ L') (u₀ : K ⟶ K') (u : L ⟶ L') (hsq : k ≫ u = u₀ ≫ k')
    (H : L' ⟶ C) (f : C ⟶ D) :
    relativeRestrictionMid k k' u₀ u hsq H f ⟶ relativeSimplicialUndercategory k (u ≫ H) f := by
  have hEq :
      simplicialUndercategoryChange (r := (u ≫ H) ≫ f) (H ≫ f) u (𝟙 D) (by simp) ≫
        simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) ((u ≫ H) ≫ f) k (𝟙 D) (by simp) =
      simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (H ≫ f) (u₀ ≫ k') (𝟙 D)
        (by
          calc (u₀ ≫ k') ≫ (H ≫ f) ≫ 𝟙 D = (k ≫ u) ≫ H ≫ f := by rw [← hsq, Category.comp_id]
            _ = k ≫ (u ≫ H) ≫ f := by simp only [Category.assoc]) := by
    rw [undercategoryChange_comp]
    exact simplicialUndercategoryChange_eq (H ≫ f) _ (u₀ ≫ k') _ (𝟙 D) hsq (Category.comp_id _) _
  refine pullback.lift
    (pullback.fst _ _)
    (pullback.snd _ _ ≫
      simplicialUndercategoryChange (r := (u ≫ H) ≫ f) (H ≫ f) u (𝟙 D) (by simp)) ?_
  exact pullback.condition.trans
    ((congrArg (pullback.snd _ _ ≫ ·) hEq.symm).trans (Category.assoc _ _ _).symm)

private theorem trivialKanFibrations_relativeRestrictionMap₂ {K K' L L' C D : SSet.{u}}
    [D.Quasicategory] (k : K ⟶ L) (k' : K' ⟶ L') (u₀ : K ⟶ K') (u : L ⟶ L')
    (hu : IsRightAnodyne u) (hsq : k ≫ u = u₀ ≫ k') (H : L' ⟶ C) (f : C ⟶ D) :
    trivialKanFibrations (relativeRestrictionMap₂ k k' u₀ u hsq H f) := by
  have hTop := trivialKanFibrations_simplicialUndercategoryRestrict u hu (H ≫ f)
  have hTop' : trivialKanFibrations
      (simplicialUndercategoryChange (r := (u ≫ H) ≫ f) (H ≫ f) u (𝟙 D) (by simp)) := by
    have hEq := simplicialUndercategoryChange_eq_right (H ≫ f) (Category.assoc u H f).symm u (𝟙 D)
      (by simp : u ≫ (H ≫ f) ≫ 𝟙 D = u ≫ H ≫ f)
    have : IsIso (eqToHom (congrArg simplicialUndercategory (Category.assoc u H f).symm)) :=
      inferInstance
    rw [← hEq]
    exact trivialKanFibrations.comp_mem _ _ hTop (MorphismProperty.of_isIso _ _)
  have hComm : pullback.snd _ _ ≫
        simplicialUndercategoryChange (r := (u ≫ H) ≫ f) (H ≫ f) u (𝟙 D) (by simp) =
      relativeRestrictionMap₂ k k' u₀ u hsq H f ≫ pullback.snd _ _ := by
    simp only [relativeRestrictionMap₂, pullback.lift_snd]
  have hPb : IsPullback (pullback.snd _ _) (relativeRestrictionMap₂ k k' u₀ u hsq H f)
      (simplicialUndercategoryChange (r := (u ≫ H) ≫ f) (H ≫ f) u (𝟙 D) (by simp))
      (pullback.snd _ _) := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (pullback.snd _ _) (relativeRestrictionMap₂ k k' u₀ u hsq H f) hComm)
      fun s ↦ ?_)
    have hEq :
        simplicialUndercategoryChange (r := (u ≫ H) ≫ f) (H ≫ f) u (𝟙 D) (by simp) ≫
          simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) ((u ≫ H) ≫ f) k (𝟙 D) (by simp) =
        simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (H ≫ f) (u₀ ≫ k') (𝟙 D)
          (by
            calc (u₀ ≫ k') ≫ (H ≫ f) ≫ 𝟙 D = (k ≫ u) ≫ H ≫ f := by rw [← hsq, Category.comp_id]
              _ = k ≫ (u ≫ H) ≫ f := by simp only [Category.assoc]) := by
      rw [undercategoryChange_comp]
      exact simplicialUndercategoryChange_eq (H ≫ f) _ (u₀ ≫ k') _ (𝟙 D) hsq (Category.comp_id _) _
    have hCond :
        (s.snd ≫ pullback.fst _ _) ≫
          simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (k ≫ u ≫ H) (𝟙 K) f (by simp) =
        s.fst ≫ simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (H ≫ f) (u₀ ≫ k') (𝟙 D) _ :=
      calc (s.snd ≫ pullback.fst _ _) ≫
            simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (k ≫ u ≫ H) (𝟙 K) f (by simp)
          = (s.snd ≫ pullback.snd _ _) ≫
            simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) ((u ≫ H) ≫ f) k (𝟙 D) (by simp) :=
              (Category.assoc _ _ _).trans
                ((congrArg (s.snd ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)
        _ = (s.fst ≫ simplicialUndercategoryChange (r := (u ≫ H) ≫ f) (H ≫ f) u (𝟙 D) (by simp)) ≫
            simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) ((u ≫ H) ≫ f) k (𝟙 D) (by simp) :=
              congrArg (· ≫ _) s.condition.symm
        _ = s.fst ≫ simplicialUndercategoryChange (r := k ≫ (u ≫ H) ≫ f) (H ≫ f) (u₀ ≫ k') (𝟙 D) _ :=
              (Category.assoc _ _ _).trans (congrArg (s.fst ≫ ·) hEq)
    refine ⟨pullback.lift (s.snd ≫ pullback.fst _ _) s.fst hCond, ?_, ?_, ?_⟩
    · dsimp only [PullbackCone.mk_π_app_left]
      exact pullback.lift_snd _ _ _
    · dsimp only [PullbackCone.mk_π_app_right]
      apply pullback.hom_ext
      · simp only [relativeRestrictionMap₂, Category.assoc, pullback.lift_fst]
      · simp only [relativeRestrictionMap₂, Category.assoc, pullback.lift_snd,
          pullback.lift_snd_assoc]
        exact s.condition
    · intro m hm₁ hm₂
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app_left, PullbackCone.mk_π_app_right] at *
      exact pullback.hom_ext
        (by
          have h := congrArg (· ≫ pullback.fst _ _) hm₂
          simp only [relativeRestrictionMap₂, Category.assoc, pullback.lift_fst] at h
          exact h.trans (pullback.lift_fst (s.snd ≫ pullback.fst _ _) s.fst hCond).symm)
        (hm₁.trans (pullback.lift_snd (s.snd ≫ pullback.fst _ _) s.fst hCond).symm)
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact (monomorphisms SSet.{u}).rlp.of_isPullback hPb
    (rlp_monomorphisms_of_trivialKanFibrations hTop')

/-- Pullback comparison along right-anodyne maps `u₀ : K ⟶ K'` and `u : L ⟶ L'` fitting in a
square `k ≫ u = u₀ ≫ k'` transfers trivial Kan fibrancy of relative undercategory comparisons
when `C` and `D` are quasicategories and `f : C ⟶ D` is an inner fibration. -/
private theorem trivialKanFibrations_relativeComparison_iff_of_rightAnodyne_square
    {K K' L L' C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (k : K ⟶ L) [Mono k] (k' : K' ⟶ L') [Mono k']
    (u₀ : K ⟶ K') (hu₀ : IsRightAnodyne u₀)
    (u : L ⟶ L') (hu : IsRightAnodyne u)
    (hsq : k ≫ u = u₀ ≫ k')
    (H : L' ⟶ C) (f : C ⟶ D) [SSet.InnerFibration f] :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison k (u ≫ H) f) ↔
      trivialKanFibrations (simplicialUndercategoryRelativeComparison k' H f) := by
  let rL : simplicialUndercategory H ⟶ simplicialUndercategory (u ≫ H) :=
    simplicialUndercategoryChange (r := u ≫ H) H u (𝟙 C) (by simp)
  have hrL : trivialKanFibrations rL :=
    trivialKanFibrations_simplicialUndercategoryRestrict u hu H
  let rR : relativeSimplicialUndercategory k' H f ⟶ relativeSimplicialUndercategory k (u ≫ H) f :=
    relativeRestrictionMap₁ k k' u₀ u hsq H f ≫ relativeRestrictionMap₂ k k' u₀ u hsq H f
  have hrR : trivialKanFibrations rR :=
    trivialKanFibrations.comp_mem _ _
      (trivialKanFibrations_relativeRestrictionMap₁ k k' u₀ hu₀ u hsq H f)
      (trivialKanFibrations_relativeRestrictionMap₂ k k' u₀ u hu hsq H f)
  have hSq : simplicialUndercategoryRelativeComparison k' H f ≫ rR =
      rL ≫ simplicialUndercategoryRelativeComparison k (u ≫ H) f := by
    apply pullback.hom_ext
    · simp only [rL, rR, relativeRestrictionMap₁, relativeRestrictionMap₂, Category.assoc,
        pullback.lift_fst,
        simplicialUndercategoryRelativeComparison_fst_assoc,
        simplicialUndercategoryRelativeComparison_fst]
      rw [undercategoryChange_comp, undercategoryChange_comp]
      exact simplicialUndercategoryChange_eq H _ (k ≫ u) _ (𝟙 C ≫ 𝟙 C) hsq.symm rfl _
    · simp only [rL, rR, relativeRestrictionMap₁, relativeRestrictionMap₂, Category.assoc,
        pullback.lift_snd, pullback.lift_snd_assoc,
        simplicialUndercategoryRelativeComparison_snd_assoc,
        simplicialUndercategoryRelativeComparison_snd]
      rw [undercategoryChange_comp, undercategoryChange_comp]
      exact simplicialUndercategoryChange_eq H _ (𝟙 L ≫ u) _ (𝟙 C ≫ f) (by simp) (by simp) _
  have hLeftTop := isLeftFibration_simplicialUndercategoryRelativeComparison k' H f
  have hLeftBot := isLeftFibration_simplicialUndercategoryRelativeComparison k (u ≫ H) f
  constructor
  · intro hp
    have hComp : trivialKanFibrations (simplicialUndercategoryRelativeComparison k' H f ≫ rR) := by
      rw [hSq]
      exact trivialKanFibrations.comp_mem _ _ hrL hp
    exact trivialKanFibrations_of_isLeftFibration_of_comp_right hLeftTop hrR hComp
  · intro hH
    have hComp : trivialKanFibrations (rL ≫ simplicialUndercategoryRelativeComparison k (u ≫ H) f) := by
      rw [← hSq]
      exact trivialKanFibrations.comp_mem _ _ hH hrR
    exact trivialKanFibrations_of_isLeftFibration_of_comp_left hrL hLeftBot hComp

/-- **HTT Proposition 4.3.1.5(3).** Let `f : C ⟶ D` be an inner fibration of quasicategories
and let `p, q : K ⋆ Δ⁰ ⟶ C` be equivalent as objects of `Fun(K ⋆ Δ⁰, C)`. Then `p` is an
`f`-colimit exactly when `q` is an `f`-colimit. -/
theorem isRelativeColimitDiagram_iff_of_functionSpaceIsoClass_eq {K C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) [SSet.InnerFibration f]
    {p q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C}
    (h : SSet.functionSpaceIsoClass p = SSet.functionSpaceIsoClass q) :
    IsRelativeColimitDiagram f p ↔ IsRelativeColimitDiagram f q := by
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
  let k := simplicialJoinInl K (Δ[0] : SSet.{u})
  have : Mono k := mono_rightConeInclusion K
  let k' := k ▷ SSet.coherentIso.{u}
  have : Mono k' := ⟨fun {Z} g₁ g₂ hEq ↦ by
    apply CartesianMonoidalCategory.hom_ext
    · have h1 := congrArg (· ≫ fst _ _) hEq
      simp only [k', Category.assoc, CartesianMonoidalCategory.whiskerRight_fst] at h1
      exact (cancel_mono k).1 h1
    · have h2 := congrArg (· ≫ snd _ _) hEq
      simpa only [k', Category.assoc, CartesianMonoidalCategory.whiskerRight_snd] using h2⟩
  have hsq₀ : k ≫ lift (𝟙 (simplicialJoin K Δ[0])) (SSet.const SSet.coherentIso.x₀) =
      lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) ≫ k' := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [k']
  have hsq₁ : k ≫ lift (𝟙 (simplicialJoin K Δ[0])) (SSet.const SSet.coherentIso.x₁) =
      lift (𝟙 K) (SSet.const SSet.coherentIso.x₁) ≫ k' := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [k']
  have h0 := trivialKanFibrations_relativeComparison_iff_of_rightAnodyne_square
    k k' (lift (𝟙 K) (SSet.const SSet.coherentIso.x₀))
    (isRightAnodyne_coherentIso_endpoint K SSet.coherentIso.x₀)
    (lift (𝟙 (simplicialJoin K Δ[0])) (SSet.const SSet.coherentIso.x₀))
    (isRightAnodyne_coherentIso_endpoint (simplicialJoin K Δ[0]) SSet.coherentIso.x₀)
    hsq₀ H f
  have h1 := trivialKanFibrations_relativeComparison_iff_of_rightAnodyne_square
    k k' (lift (𝟙 K) (SSet.const SSet.coherentIso.x₁))
    (isRightAnodyne_coherentIso_endpoint K SSet.coherentIso.x₁)
    (lift (𝟙 (simplicialJoin K Δ[0])) (SSet.const SSet.coherentIso.x₁))
    (isRightAnodyne_coherentIso_endpoint (simplicialJoin K Δ[0]) SSet.coherentIso.x₁)
    hsq₁ H f
  rw [h₀] at h0
  rw [h₁] at h1
  exact h0.trans h1.symm

/-- **HTT Proposition 4.3.1.5(3)** stated directly from an isomorphism in the homotopy category
of `Fun(K ⋆ Δ⁰, C)`. -/
theorem isRelativeColimitDiagram_iff_of_homotopyIso {K C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) [SSet.InnerFibration f]
    {p q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C}
    (e : SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ _ p) ≅
      SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ _ q)) :
    IsRelativeColimitDiagram f p ↔ IsRelativeColimitDiagram f q :=
  isRelativeColimitDiagram_iff_of_functionSpaceIsoClass_eq f (Quotient.sound ⟨e⟩)

end EquivalenceInvariance

/-! ### Proposition 4.3.1.5(4): Stability under simplicial pullback -/

/-- **HTT Proposition 4.3.1.5(4).** Given a pullback square of simplicial sets in which
`f : C ⟶ D` is an inner fibration, the pulled back map `f' : C' ⟶ D'` is an inner fibration,
and if `p ≫ g` is an `f`-colimit then `p` is an `f'`-colimit. Reuses the pinned shared
`LeanFormalizations.Quasicategories.relativeColimit_of_isPullback`. -/
theorem innerFibration_and_isRelativeColimitDiagram_of_isPullback
    {K C C' D D' : SSet.{u}} {g : C' ⟶ C} {f' : C' ⟶ D'} {f : C ⟶ D} {b : D' ⟶ D}
    (pull : IsPullback g f' f b) [SSet.InnerFibration f]
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C')
    (h : IsRelativeColimitDiagram f (p ≫ g)) :
    SSet.InnerFibration f' ∧ IsRelativeColimitDiagram f' p := by
  have hShared := relativeColimit_of_isPullback pull p ((isRelativeColimitDiagram_iff_shared f _).1 h)
  exact ⟨hShared.1, (isRelativeColimitDiagram_iff_shared f' p).2 hShared.2⟩

/-- **HTT Proposition 4.3.1.5(4)** returning the `f'`-colimit conclusion directly. -/
theorem isRelativeColimitDiagram_of_isPullback
    {K C C' D D' : SSet.{u}} {g : C' ⟶ C} {f' : C' ⟶ D'} {f : C ⟶ D} {b : D' ⟶ D}
    (pull : IsPullback g f' f b) [SSet.InnerFibration f]
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C')
    (h : IsRelativeColimitDiagram f (p ≫ g)) :
    IsRelativeColimitDiagram f' p :=
  (innerFibration_and_isRelativeColimitDiagram_of_isPullback pull p h).2

end

end HigherToposTheory
