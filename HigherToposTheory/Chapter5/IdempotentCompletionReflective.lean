module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter5.IdempotentCompletion
public import HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter3.CovariantMappingSimplexMixedHoms
import HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomTransport
import HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import HigherToposTheory.Chapter5.IndIdempotentCompletion
import HigherToposTheory.Chapter5.SmallIdempotentCompletion
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.FilteredUniverseJoin
import LeanFormalizations.Quasicategories.RightMappingSpaces

/-!
# Reflectivity of idempotent-complete ∞-categories

[HTT Proposition 5.4.2.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=445)
(April 9, 2017, printed p. 427): let `Cat∞∨` denote the full subcategory of `Cat∞` spanned by the
idempotent-complete small ∞-categories. Then the inclusion `Cat∞∨ ⊆ Cat∞` admits a left adjoint
(the *idempotent completion functor*).

## Proof outline

Following Lurie's proof strategy, we combine:
1. **Existence and smallness of idempotent completions** (HTT Proposition 5.1.4.2 and
   Remark 5.1.4.10, `printedYonedaToIdempotentCompletion_isIdempotentCompletion` and
   `IsIdempotentCompletion.locallySmall_and_essentiallySmall`): every small quasicategory
   `C : SSet.{u}` admits an idempotent completion `f : C ⟶ D` with `D : SSet.{u}` small
   (`exists_small_idempotentCompletion`).
2. **Universal property and mapping-space identification in `Cat∞`** (HTT Proposition 5.1.4.9,
   `isCategoricalEquivalence_pre_idempotentCompletion`, together with `catInfinity`'s enriched
   mapping spaces and the coherent nerve counit equivalence of HTT Theorem 2.2.0.1): for every
   idempotent-complete small ∞-category `E`, precomposition with `f` induces a categorical
   equivalence `Fun(D, E) ⟶ Fun(C, E)`, hence a geometric weak equivalence on equivalence cores
   and therefore an isomorphism on mapping spaces in `Cat∞`. Thus `f` defines a
   `Cat∞∨`-localization morphism in `Cat∞` (`isLocalizationMorphism_idempotentCompletion`).
3. **Reflective subcategory criterion** (HTT Proposition 5.2.7.8,
   `isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism`): since every vertex of
   `Cat∞` admits a `Cat∞∨`-localization morphism, `Cat∞∨ ⊆ Cat∞` is a reflective subcategory
   (`isReflectiveSubcategory_catInfinityIdempotentComplete`), and its left adjoint is a
   localization functor (`exists_idempotentCompletionFunctor`).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpace_kanComplex
  rightMappingSpaceMap rightMappingSpaceHomEquiv
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

local notation "Ho" => SimplicialGeometricHomotopyCategory
local notation "L_H" => toSimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex
local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-! ### Section 1: Small idempotent completions (HTT 5.1.4.2 + 5.1.4.10) -/

/-- Idempotent completeness is preserved by categorical equivalences of quasicategories. -/
theorem IsIdempotentComplete.of_categoricalEquivalence {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {q : C ⟶ D}
    (hq : SimplicialMap.IsCategoricalEquivalence q) (hC : IsIdempotentComplete C) :
    IsIdempotentComplete D :=
  idempotentComplete_of_equivalence hq hC

/-- Idempotent completeness is invariant under categorical equivalences of quasicategories. -/
theorem isIdempotentComplete_iff_of_categoricalEquivalence {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {q : C ⟶ D}
    (hq : SimplicialMap.IsCategoricalEquivalence q) :
    IsIdempotentComplete C ↔ IsIdempotentComplete D := by
  refine ⟨fun hC ↦ hC.of_categoricalEquivalence hq, fun hD ↦ ?_⟩
  obtain ⟨r, hrq, hqr⟩ := (categoricalEquivalences_iff_exists_inverse q).1 hq.categoricalEquivalences
  have hr : SimplicialMap.IsCategoricalEquivalence r :=
    .of_categoricalEquivalences r ((categoricalEquivalences_iff_exists_inverse r).2 ⟨q, hqr, hrq⟩)
  exact hD.of_categoricalEquivalence hr

private theorem quasicategory_of_iso {X Y : SSet.{v}} (e : X ≅ Y) [Y.Quasicategory] :
    X.Quasicategory := by
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso e.hom)
  exact quasicategory_of_innerFibration e.hom

private def shrinkULiftIso (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    (SSet.uliftFunctor.{u + 1, u}).obj (FunctorToTypes.shrink.{u} K) ≅ K :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ (equivShrink.{u} (K.obj d)).symm x.down
      invFun := fun x ↦ ULift.up (equivShrink.{u} (K.obj d) x)
      left_inv := fun x ↦ by
        rcases x with ⟨y⟩
        exact congrArg ULift.up (Equiv.apply_symm_apply _ y)
      right_inv := fun x ↦ Equiv.symm_apply_apply _ x })
    (fun {d e} f ↦ by
      ext x
      change (equivShrink (K.obj e)).symm ((FunctorToTypes.shrink K).map f x.down) =
        K.map f ((equivShrink (K.obj d)).symm x.down)
      exact Equiv.symm_apply_apply (equivShrink (K.obj e)) _)

private def uliftStdJoinIso (d : SimplexCategory) :
    (SSet.uliftFunctor.{u + 1, u}).obj
        (LeanFormalizations.Quasicategories.simplicialJoin (stdSimplex.obj d) (Δ[0] : SSet.{u})) ≅
      LeanFormalizations.Quasicategories.simplicialJoin (stdSimplex.obj d) (Δ[0] : SSet.{u + 1}) :=
  uliftJoinIso (stdSimplex.obj d) (Δ[0] : SSet.{u}) ≪≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
      ((uliftStdIso.{u, u + 1} d).prod (uliftStdIso.{u, u + 1} ⦋0⦌))

private theorem uliftStdJoinIso_inl (d : SimplexCategory) :
    (SSet.uliftFunctor.{u + 1, u}).map
        (LeanFormalizations.Quasicategories.simplicialJoinInl (stdSimplex.obj d) (Δ[0] : SSet.{u})) ≫
        (uliftStdJoinIso.{u} d).hom =
      (uliftStdIso.{u, u + 1} d).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinInl (stdSimplex.obj d) (Δ[0] : SSet.{u + 1}) := by
  dsimp only [uliftStdJoinIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, uliftJoinIso_inl]
  exact simplicialJoinInl_naturality _ _

private theorem uliftStdJoinIso_inr (d : SimplexCategory) :
    (SSet.uliftFunctor.{u + 1, u}).map
        (LeanFormalizations.Quasicategories.simplicialJoinInr (stdSimplex.obj d) (Δ[0] : SSet.{u})) ≫
        (uliftStdJoinIso.{u} d).hom =
      (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinInr (stdSimplex.obj d) (Δ[0] : SSet.{u + 1}) := by
  dsimp only [uliftStdJoinIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, uliftJoinIso_inr]
  exact simplicialJoinInr_naturality _ _

private theorem uliftStdJoinIso_naturality {d e : SimplexCategory} (α : d ⟶ e) :
    (SSet.uliftFunctor.{u + 1, u}).map
        (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.map α ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        (uliftStdJoinIso.{u} e).hom =
      (uliftStdJoinIso.{u} d).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.map α ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) := by
  dsimp only [uliftStdJoinIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, uliftJoinIso_naturality, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  congr 1

private theorem yonedaEquiv_symm_map_eq {X : SSet.{v}} {d e : SimplexCategoryᵒᵖ} (α : d ⟶ e)
    (s : X.obj d) :
    SSet.yonedaEquiv.symm (X.map α s) = stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm s :=
  SSet.yonedaEquiv.injective (by
    rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    rfl)

private theorem yonedaEquiv_symm_app_eq {X Y : SSet.{v}} (g : X ⟶ Y) {d : SimplexCategoryᵒᵖ}
    (t : X.obj d) :
    SSet.yonedaEquiv.symm (g.app d t) = SSet.yonedaEquiv.symm t ≫ g :=
  SSet.yonedaEquiv.injective (by
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])

private def uliftVtx {C : SSet.{u}} (x : C _⦋0⦌) :
    ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌ :=
  ULift.up x

set_option backward.isDefEq.respectTransparency false in
private def uliftRightMappingSpaceEquiv {C : SSet.{u}} (x y : C _⦋0⦌) (d : SimplexCategory) :
    ((SSet.uliftFunctor.{u + 1, u}).obj
      (LeanFormalizations.Quasicategories.rightMappingSpace x y)).obj (op d) ≃
      (LeanFormalizations.Quasicategories.rightMappingSpace
        (X := (SSet.uliftFunctor.{u + 1, u}).obj C)
        (uliftVtx x) (uliftVtx y)).obj (op d) := by
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  have hconst (T : SSet.{u}) (z : C _⦋0⦌) :
      (SSet.uliftFunctor.{u + 1, u}).map (SSet.const (X := T) z) =
        SSet.const (X := (SSet.uliftFunctor.{u + 1, u}).obj T) (uliftVtx z) := by
    ext _ _; rfl
  let mid :
      { g : LeanFormalizations.Quasicategories.simplicialJoin (stdSimplex.obj d) (Δ[0] : SSet.{u}) ⟶ C //
        LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫ g = SSet.const x ∧
        LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫ g = SSet.const y } ≃
      { g : LeanFormalizations.Quasicategories.simplicialJoin (stdSimplex.obj d) (Δ[0] : SSet.{u + 1}) ⟶
          (SSet.uliftFunctor.{u + 1, u}).obj C //
        LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫ g = SSet.const (uliftVtx x) ∧
        LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫ g = SSet.const (uliftVtx y) } :=
    { toFun := fun ⟨g, hl, hr⟩ ↦
        ⟨(uliftStdJoinIso.{u} d).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map g,
          by
            rw [← cancel_epi (uliftStdIso.{u, u + 1} d).hom, ← Category.assoc,
              ← uliftStdJoinIso_inl, Category.assoc, Iso.hom_inv_id_assoc,
              ← CategoryTheory.Functor.map_comp, hl, hconst, SSet.comp_const],
          by
            rw [← cancel_epi (uliftStdIso.{u, u + 1} ⦋0⦌).hom, ← Category.assoc,
              ← uliftStdJoinIso_inr, Category.assoc, Iso.hom_inv_id_assoc,
              ← CategoryTheory.Functor.map_comp, hr, hconst, SSet.comp_const]⟩
      invFun := fun ⟨g, hl, hr⟩ ↦
        ⟨ff.preimage ((uliftStdJoinIso.{u} d).hom ≫ g),
          ff.map_injective (by
            rw [CategoryTheory.Functor.map_comp, ff.map_preimage, ← Category.assoc,
              uliftStdJoinIso_inl, Category.assoc, hl, SSet.comp_const, hconst]),
          ff.map_injective (by
            rw [CategoryTheory.Functor.map_comp, ff.map_preimage, ← Category.assoc,
              uliftStdJoinIso_inr, Category.assoc, hr, SSet.comp_const, hconst])⟩
      left_inv := fun ⟨g, _, _⟩ ↦ Subtype.ext (ff.map_injective (by
        rw [ff.map_preimage, Iso.hom_inv_id_assoc]))
      right_inv := fun ⟨g, _, _⟩ ↦ Subtype.ext (by
        change (uliftStdJoinIso.{u} d).inv ≫
          (SSet.uliftFunctor.{u + 1, u}).map (ff.preimage ((uliftStdJoinIso.{u} d).hom ≫ g)) = g
        rw [ff.map_preimage, Iso.inv_hom_id_assoc]) }
  exact Equiv.ulift.trans <| SSet.yonedaEquiv.symm.trans <|
    (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (stdSimplex.obj d) x y).trans <|
    mid.trans <|
    (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (stdSimplex.obj d)
      (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (uliftVtx x) (uliftVtx y)).symm.trans
      SSet.yonedaEquiv

set_option backward.isDefEq.respectTransparency false in
private theorem uliftRightMappingSpaceEquiv_homVal {C : SSet.{u}} (x y : C _⦋0⦌)
    (d : SimplexCategory)
    (s : ((SSet.uliftFunctor.{u + 1, u}).obj
      (LeanFormalizations.Quasicategories.rightMappingSpace x y)).obj (op d)) :
    (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (stdSimplex.obj d)
        (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (uliftVtx x) (uliftVtx y)
        (SSet.yonedaEquiv.symm (uliftRightMappingSpaceEquiv x y d s))).val =
      (uliftStdJoinIso.{u} d).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
            (stdSimplex.obj d) x y (SSet.yonedaEquiv.symm s.down)).val := by
  unfold uliftRightMappingSpaceEquiv
  dsimp only [Equiv.trans_apply, Equiv.ulift_apply]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def uliftRightMappingSpaceIso {C : SSet.{u}} (x y : C _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}).obj
        (LeanFormalizations.Quasicategories.rightMappingSpace x y) ≅
      LeanFormalizations.Quasicategories.rightMappingSpace
        (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (uliftVtx x) (uliftVtx y) := by
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso (uliftRightMappingSpaceEquiv x y d.unop)) ?_
  intro d e α
  ext s
  apply SSet.yonedaEquiv.symm.injective
  apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (stdSimplex.obj e.unop)
    (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (uliftVtx x) (uliftVtx y)).injective
  apply Subtype.ext
  let s₀ : (LeanFormalizations.Quasicategories.rightMappingSpace x y).obj d := s.down
  let s₁ : ((SSet.uliftFunctor.{u + 1, u}).obj
      (LeanFormalizations.Quasicategories.rightMappingSpace x y)).obj e :=
    ((SSet.uliftFunctor.{u + 1, u}).obj
      (LeanFormalizations.Quasicategories.rightMappingSpace x y)).map α s
  let t : (LeanFormalizations.Quasicategories.rightMappingSpace
      (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (uliftVtx x) (uliftVtx y)).obj d :=
    uliftRightMappingSpaceEquiv x y d.unop s
  have h1 : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (stdSimplex.obj e.unop)
        (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (uliftVtx x) (uliftVtx y)
        (SSet.yonedaEquiv.symm (uliftRightMappingSpaceEquiv x y e.unop s₁))).val =
      (uliftStdJoinIso.{u} e.unop).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (stdSimplex.obj e.unop) x y
            (stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm s₀)).val := by
    refine (uliftRightMappingSpaceEquiv_homVal x y e.unop s₁).trans ?_
    congr 2
    exact congrArg Subtype.val
      (congrArg (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ x y)
        (yonedaEquiv_symm_map_eq α s₀))
  have h2 : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (stdSimplex.obj e.unop)
        (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (uliftVtx x) (uliftVtx y)
        (SSet.yonedaEquiv.symm ((LeanFormalizations.Quasicategories.rightMappingSpace
          (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (uliftVtx x) (uliftVtx y)).map α t))).val =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.map α.unop ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        ((uliftStdJoinIso.{u} d.unop).inv ≫
          (SSet.uliftFunctor.{u + 1, u}).map
            (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
              (stdSimplex.obj d.unop) x y (SSet.yonedaEquiv.symm s₀)).val) := by
    rw [yonedaEquiv_symm_map_eq α t]
    exact (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality
      (uliftVtx x) (uliftVtx y) (stdSimplex.map α.unop) (SSet.yonedaEquiv.symm t)).trans
      (congrArg _ (uliftRightMappingSpaceEquiv_homVal x y d.unop s))
  change (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (stdSimplex.obj e.unop)
        (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (uliftVtx x) (uliftVtx y)
        (SSet.yonedaEquiv.symm (uliftRightMappingSpaceEquiv x y e.unop s₁))).val =
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (stdSimplex.obj e.unop)
        (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (uliftVtx x) (uliftVtx y)
        (SSet.yonedaEquiv.symm ((LeanFormalizations.Quasicategories.rightMappingSpace
          (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (uliftVtx x) (uliftVtx y)).map α t))).val
  rw [h1, h2, LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality x y
    (stdSimplex.map α.unop) (SSet.yonedaEquiv.symm s₀), CategoryTheory.Functor.map_comp,
    Iso.inv_comp_eq, ← Category.assoc, ← uliftStdJoinIso_naturality α.unop, Category.assoc,
    Iso.hom_inv_id_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem uliftRightMappingSpaceIso_naturality {C D : SSet.{u}} (f : C ⟶ D)
    (x y : C _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}).map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y) ≫
        (uliftRightMappingSpaceIso (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).hom =
      (uliftRightMappingSpaceIso x y).hom ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap
          ((SSet.uliftFunctor.{u + 1, u}).map f) (uliftVtx x) (uliftVtx y) := by
  ext d s
  apply SSet.yonedaEquiv.symm.injective
  apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (stdSimplex.obj d.unop)
    (X := (SSet.uliftFunctor.{u + 1, u}).obj D)
    (uliftVtx (f.app (op ⦋0⦌) x)) (uliftVtx (f.app (op ⦋0⦌) y))).injective
  apply Subtype.ext
  let s₀ : (LeanFormalizations.Quasicategories.rightMappingSpace x y).obj d := s.down
  let s₁ : ((SSet.uliftFunctor.{u + 1, u}).obj
      (LeanFormalizations.Quasicategories.rightMappingSpace
        (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))).obj d :=
    ((SSet.uliftFunctor.{u + 1, u}).map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y)).app d s
  let t : (LeanFormalizations.Quasicategories.rightMappingSpace
      (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (uliftVtx x) (uliftVtx y)).obj d :=
    uliftRightMappingSpaceEquiv x y d.unop s
  have h1 : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (stdSimplex.obj d.unop)
        (X := (SSet.uliftFunctor.{u + 1, u}).obj D)
        (uliftVtx (f.app (op ⦋0⦌) x)) (uliftVtx (f.app (op ⦋0⦌) y))
        (SSet.yonedaEquiv.symm
          (uliftRightMappingSpaceEquiv (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) d.unop s₁))).val =
      (uliftStdJoinIso.{u} d.unop).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          ((LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (stdSimplex.obj d.unop) x y
            (SSet.yonedaEquiv.symm s₀)).val ≫ f) := by
    refine (uliftRightMappingSpaceEquiv_homVal (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) d.unop s₁).trans ?_
    congr 2
    have hm : SSet.yonedaEquiv.symm s₁.down =
        SSet.yonedaEquiv.symm s₀ ≫ LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y :=
      yonedaEquiv_symm_app_eq (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y) s₀
    rw [hm]
    exact LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv f x y
      (SSet.yonedaEquiv.symm s₀)
  have h2 : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (stdSimplex.obj d.unop)
        (X := (SSet.uliftFunctor.{u + 1, u}).obj D)
        (((SSet.uliftFunctor.{u + 1, u}).map f).app (op ⦋0⦌) (uliftVtx x))
        (((SSet.uliftFunctor.{u + 1, u}).map f).app (op ⦋0⦌) (uliftVtx y))
        (SSet.yonedaEquiv.symm ((LeanFormalizations.Quasicategories.rightMappingSpaceMap
          ((SSet.uliftFunctor.{u + 1, u}).map f) (uliftVtx x) (uliftVtx y)).app d t))).val =
      ((uliftStdJoinIso.{u} d.unop).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (stdSimplex.obj d.unop) x y
            (SSet.yonedaEquiv.symm s₀)).val) ≫ (SSet.uliftFunctor.{u + 1, u}).map f := by
    have hm2 : SSet.yonedaEquiv.symm
        ((LeanFormalizations.Quasicategories.rightMappingSpaceMap
          ((SSet.uliftFunctor.{u + 1, u}).map f) (uliftVtx x) (uliftVtx y)).app d t) =
        SSet.yonedaEquiv.symm t ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceMap
            ((SSet.uliftFunctor.{u + 1, u}).map f) (uliftVtx x) (uliftVtx y) :=
      yonedaEquiv_symm_app_eq
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap
          ((SSet.uliftFunctor.{u + 1, u}).map f) (uliftVtx x) (uliftVtx y)) t
    rw [hm2]
    exact (LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv
      ((SSet.uliftFunctor.{u + 1, u}).map f) (uliftVtx x) (uliftVtx y)
      (SSet.yonedaEquiv.symm t)).trans
      (congrArg (· ≫ _) (uliftRightMappingSpaceEquiv_homVal x y d.unop s))
  exact (h1.trans (by rw [CategoryTheory.Functor.map_comp, ← Category.assoc])).trans h2.symm

private theorem isFullyFaithful_ulift_iff {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) :
    SimplicialMap.IsFullyFaithful ((SSet.uliftFunctor.{u + 1, u}).map f) ↔
      SimplicialMap.IsFullyFaithful f := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap,
    SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
  have hdeg (x y : C _⦋0⦌) :
      HasSimplicialHomotopyInverse (LeanFormalizations.Quasicategories.rightMappingSpaceMap
          ((SSet.uliftFunctor.{u + 1, u}).map f) (uliftVtx x) (uliftVtx y)) ↔
        HasSimplicialHomotopyInverse
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y) := by
    let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (uliftVtx x) (uliftVtx y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (X := (SSet.uliftFunctor.{u + 1, u}).obj D)
        (((SSet.uliftFunctor.{u + 1, u}).map f).app (op ⦋0⦌) (uliftVtx x))
        (((SSet.uliftFunctor.{u + 1, u}).map f).app (op ⦋0⦌) (uliftVtx y))).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    rw [← isIso_toKanHomotopyCategory_map_iff_of_kan,
      ← isIso_toKanHomotopyCategory_map_iff_of_kan,
      ← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
      ← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    have hsq := uliftRightMappingSpaceIso_naturality f x y
    have hgeo := simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
      (Arrow.isoMk (uliftRightMappingSpaceIso x y)
        (uliftRightMappingSpaceIso (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)) hsq.symm)
    exact hgeo.symm.trans (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _)
  constructor
  · intro h x y
    exact (hdeg x y).1 (h (uliftVtx x) (uliftVtx y))
  · intro h x y
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    exact (hdeg x y).2 (h x y)

private theorem retract_ulift_iff {C : SSet.{u}} [C.Quasicategory] {y x : C _⦋0⦌} :
    Nonempty (Retract
        (HomotopyCategory.mk (show ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌ from ULift.up y))
        (HomotopyCategory.mk (show ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌ from ULift.up x))) ↔
      Nonempty (Retract (HomotopyCategory.mk y) (HomotopyCategory.mk x)) := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  let down : ((SSet.uliftFunctor.{u + 1, u}).obj C).HomotopyCategory ⥤ C.HomotopyCategory :=
    Truncated.HomotopyCategory.lift (fun a ↦ HomotopyCategory.mk a.down)
      (fun e ↦ HomotopyCategory.homMk
        (Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)))
      (fun _ ↦ by
        change HomotopyCategory.homMk (Edge.id _) = 𝟙 _
        exact HomotopyCategory.homMk_id _)
      (fun {a b c e₀₁ e₁₂ e₀₂} t ↦ by
        let t' : Edge.CompStruct
            (Edge.mk e₀₁.edge.down (congrArg ULift.down e₀₁.src_eq)
              (congrArg ULift.down e₀₁.tgt_eq))
            (Edge.mk e₁₂.edge.down (congrArg ULift.down e₁₂.src_eq)
              (congrArg ULift.down e₁₂.tgt_eq))
            (Edge.mk e₀₂.edge.down (congrArg ULift.down e₀₂.src_eq)
              (congrArg ULift.down e₀₂.tgt_eq)) :=
          Edge.CompStruct.mk t.simplex.down (congrArg ULift.down t.d₂)
            (congrArg ULift.down t.d₀) (congrArg ULift.down t.d₁)
        exact HomotopyCategory.homMk_comp_homMk t')
  let up : C.HomotopyCategory ⥤ ((SSet.uliftFunctor.{u + 1, u}).obj C).HomotopyCategory :=
    Truncated.HomotopyCategory.lift
      (fun a ↦ HomotopyCategory.mk (show ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌ from ULift.up a))
      (fun e ↦ HomotopyCategory.homMk
        (Edge.mk (show ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋1⦌ from ULift.up e.edge)
          (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)))
      (fun _ ↦ by
        change HomotopyCategory.homMk (Edge.id _) = 𝟙 _
        exact HomotopyCategory.homMk_id _)
      (fun {a b c e₀₁ e₁₂ e₀₂} t ↦ by
        let t' : Edge.CompStruct
            (Edge.mk (show ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋1⦌ from ULift.up e₀₁.edge)
              (congrArg ULift.up e₀₁.src_eq) (congrArg ULift.up e₀₁.tgt_eq))
            (Edge.mk (show ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋1⦌ from ULift.up e₁₂.edge)
              (congrArg ULift.up e₁₂.src_eq) (congrArg ULift.up e₁₂.tgt_eq))
            (Edge.mk (show ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋1⦌ from ULift.up e₀₂.edge)
              (congrArg ULift.up e₀₂.src_eq) (congrArg ULift.up e₀₂.tgt_eq)) :=
          Edge.CompStruct.mk
            (show ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋2⦌ from ULift.up t.simplex)
            (congrArg ULift.up t.d₂) (congrArg ULift.up t.d₀) (congrArg ULift.up t.d₁)
        exact HomotopyCategory.homMk_comp_homMk t')
  exact ⟨fun ⟨r⟩ ↦ ⟨r.map down⟩, fun ⟨r⟩ ↦ ⟨r.map up⟩⟩

/-- **HTT Proposition 5.1.4.2 + Remark 5.1.4.10**: every small quasicategory `C : SSet.{u}` admits
a small idempotent completion `f : C ⟶ D` in the same universe `SSet.{u}`. -/
theorem exists_small_idempotentCompletion (C : SSet.{u}) [C.Quasicategory] :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory) (f : C ⟶ D), IsIdempotentCompletion f := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  let j := printedYonedaToIdempotentCompletion C
  have hj : IsIdempotentCompletion j := printedYonedaToIdempotentCompletion_isIdempotentCompletion C
  obtain ⟨_, K, hsK, hqK, l, hl⟩ := hj.locallySmall_and_essentiallySmall C
  let : FunctorToTypes.Small.{u} K := hsK
  let : K.Quasicategory := hqK
  let D : SSet.{u} := FunctorToTypes.shrink.{u} K
  let e : (SSet.uliftFunctor.{u + 1, u}).obj D ≅ K := shrinkULiftIso K
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D).Quasicategory := quasicategory_of_iso e
  let : D.Quasicategory := (quasicategory_ulift_iff D).1 inferInstance
  let q : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶ (idempotentCompletion C : SSet.{u + 1}) :=
    e.hom ≫ l
  have hq : categoricalEquivalences q :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso e.hom) hl
  obtain ⟨r, hrq, hqr⟩ := (categoricalEquivalences_iff_exists_inverse q).1 hq
  have hrCat : SimplicialMap.IsCategoricalEquivalence r :=
    .of_categoricalEquivalences r ((categoricalEquivalences_iff_exists_inverse r).2 ⟨q, hqr, hrq⟩)
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  let f : C ⟶ D := ff.preimage (j ≫ r)
  have hf_map : (SSet.uliftFunctor.{u + 1, u}).map f = j ≫ r := ff.map_preimage (j ≫ r)
  have hfFF : SimplicialMap.IsFullyFaithful f := by
    rw [← isFullyFaithful_ulift_iff, hf_map]
    exact SimplicialMap.IsFullyFaithful.comp hj.isFullyFaithful
      ((SimplicialMap.isGeometricEquivalence_iff r).1 hrCat).1
  have hDIdem : IsIdempotentComplete D :=
    (isIdempotentComplete_ulift_iff D).1 (hj.isIdempotentComplete.of_categoricalEquivalence hrCat)
  have hDense : ∀ y : D _⦋0⦌, ∃ x : C _⦋0⦌, Nonempty
      (Retract (HomotopyCategory.mk y) (HomotopyCategory.mk (f.app (op ⦋0⦌) x))) := by
    intro y
    have := hrCat.isEquivalence_mapHomotopyCategory
    obtain ⟨z, ⟨iso⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory r)
      (HomotopyCategory.mk (show ((SSet.uliftFunctor.{u + 1, u}).obj D) _⦋0⦌ from ULift.up y))
    obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    obtain ⟨⟨x⟩, ⟨ret⟩⟩ := hj.retractDense z
    have hret' : Retract
        (HomotopyCategory.mk (show ((SSet.uliftFunctor.{u + 1, u}).obj D) _⦋0⦌ from ULift.up y))
        (HomotopyCategory.mk ((j ≫ r).app (op ⦋0⦌)
          (show ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌ from ULift.up x))) := by
      have h1 : Retract ((mapHomotopyCategory r).obj (HomotopyCategory.mk z))
          ((mapHomotopyCategory r).obj (HomotopyCategory.mk (j.app (op ⦋0⦌)
            (show ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌ from ULift.up x)))) :=
        ret.map (mapHomotopyCategory r)
      have h2 : Retract
          (HomotopyCategory.mk (show ((SSet.uliftFunctor.{u + 1, u}).obj D) _⦋0⦌ from ULift.up y))
          ((mapHomotopyCategory r).obj (HomotopyCategory.mk z)) :=
        { i := iso.inv, r := iso.hom, retract := iso.inv_hom_id }
      exact h2.trans h1
    have hfx : (j ≫ r).app (op ⦋0⦌)
        (show ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌ from ULift.up x) =
        (show ((SSet.uliftFunctor.{u + 1, u}).obj D) _⦋0⦌ from ULift.up (f.app (op ⦋0⦌) x)) :=
      congrArg (fun g : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶
          (SSet.uliftFunctor.{u + 1, u}).obj D ↦
        g.app (op ⦋0⦌) (show ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌ from ULift.up x))
        hf_map.symm
    rw [hfx] at hret'
    exact ⟨x, retract_ulift_iff.1 ⟨hret'⟩⟩
  exact ⟨D, inferInstance, f, ⟨hfFF, hDIdem, hDense⟩⟩

/-! ### Section 2: The full subcategory `Cat∞∨ ⊆ Cat∞` -/

/-- The object property on `catInfinity.{u}.HomotopyCategory` selecting the idempotent-complete
small ∞-categories (HTT §5.4.2, p. 427). -/
@[expose]
def idempotentCompleteProperty : ObjectProperty catInfinity.{u}.HomotopyCategory := fun X ↦
  IsIdempotentComplete (catInfinity.vertexEquiv (HomotopyCategory.objEquiv X)).1

@[simp]
theorem idempotentCompleteProperty_mk (x : catInfinity.{u} _⦋0⦌) :
    idempotentCompleteProperty.{u} (HomotopyCategory.mk x) ↔
      IsIdempotentComplete (catInfinity.vertexEquiv x).1 :=
  Iff.rfl

/-- **HTT §5.4.2 (p. 427)**: the full subcategory `Cat∞∨ ⊆ Cat∞` spanned by the
idempotent-complete small ∞-categories. -/
abbrev catInfinityIdempotentComplete : catInfinity.{u}.Subcomplex :=
  fullSubcategory catInfinity.{u} idempotentCompleteProperty.{u}

instance catInfinityIdempotentComplete.quasicategory :
    (catInfinityIdempotentComplete.{u} : SSet.{u + 1}).Quasicategory :=
  fullSubcategory_quasicategory _

/-! ### Section 3: Precomposition in `Cat∞` and functor quasicategories -/

private theorem edgeVertex_zero_eq_yoneda {X : SSet.{v}} (g : (Δ[1] : SSet.{v}) ⟶ X) :
    g.app (op ⦋0⦌) (iv 0) = SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫ g) := by
  rw [show stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) =
      (SSet.const (iv 0) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) from stdSimplex.δ_one_eq_const,
    SSet.const_comp, SSet.yonedaEquiv_const]

private theorem edgeVertex_one_eq_yoneda {X : SSet.{v}} (g : (Δ[1] : SSet.{v}) ⟶ X) :
    g.app (op ⦋0⦌) (iv 1) = SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ g) := by
  rw [show stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) =
      (SSet.const (iv 1) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) from stdSimplex.δ_zero_eq_const,
    SSet.const_comp, SSet.yonedaEquiv_const]

/-- The source vertex of the edge in `Cat∞` corresponding to a functor `f : C ⟶ D`. -/
theorem catInfinity_edge_vertex_zero {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    ((catInfinity.edgeEquiv C D).symm f).val.app (op ⦋0⦌) (iv 0) =
      catInfinity.vertexEquiv.symm C := by
  let e := (catInfinity.edgeEquiv C D).symm f
  apply catInfinity.vertexEquiv.injective
  rw [Equiv.apply_symm_apply, edgeVertex_zero_eq_yoneda]
  exact e.property.1

/-- The target vertex of the edge in `Cat∞` corresponding to a functor `f : C ⟶ D`. -/
theorem catInfinity_edge_vertex_one {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    ((catInfinity.edgeEquiv C D).symm f).val.app (op ⦋0⦌) (iv 1) =
      catInfinity.vertexEquiv.symm D := by
  let e := (catInfinity.edgeEquiv C D).symm f
  apply catInfinity.vertexEquiv.injective
  rw [Equiv.apply_symm_apply, edgeVertex_one_eq_yoneda]
  exact e.property.2

set_option backward.isDefEq.respectTransparency false in
private theorem counit_realizedEdge_eq {C : SmallSimplicialCategory.{v}} {x y : C}
    (e : CoherentNerveEdge x y)
    (h0 : (coherentRealizationAdjunction.counit.app C).obj
        (vertex coherentRealization coherentRealizationVerticesIso
          (CovariantMappingSimplexMixedHoms.edgeVertex e.val 0)) = x)
    (h1 : (coherentRealizationAdjunction.counit.app C).obj
        (vertex coherentRealization coherentRealizationVerticesIso
          (CovariantMappingSimplexMixedHoms.edgeVertex e.val 1)) = y) :
    CovariantMappingSimplexMixedHoms.realizedEdge e.val ≫
        homMap (coherentRealizationAdjunction.counit.app C) h0 h1 =
      (SSet.unitHomEquiv _).symm (coherentNerveEdgeEquiv x y e) := by
  have hgen : (coherentRealizationStdSimplexIso.app ⦋1⦌).inv ≫
      coherentRealization.map e.val ≫ coherentRealizationAdjunction.counit.app C =
      SSet.yonedaEquiv e.val := by
    have h := coherentRealizationAdjunction_generator
      (coherentRealizationAdjunction.counit.app C) e.val
    have hc : coherentRealizationAdjunction.homEquiv (simplicialNerveFunctor.obj C) C
        (coherentRealizationAdjunction.counit.app C) = 𝟙 (simplicialNerveFunctor.obj C) :=
      (coherentRealizationAdjunction.homEquiv (simplicialNerveFunctor.obj C) C).symm.injective (by
        rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id,
          Category.id_comp])
    change (coherentRealizationAdjunction.homEquiv (simplicialNerveFunctor.obj C) C
        (coherentRealizationAdjunction.counit.app C)).app (op ⦋1⦌) (SSet.yonedaEquiv e.val) = _ at h
    rw [hc] at h
    exact h.symm
  rw [coherentNerveEdgeEquiv_apply, Equiv.symm_apply_apply, coherentIntervalPathIso_hom]
  unfold CovariantMappingSimplexMixedHoms.realizedEdge
    CovariantMappingSimplexMixedHoms.intervalPoint
  rw [Category.assoc, Category.assoc]
  congr 1
  have hv0 : (coherentRealizationAdjunction.counit.app C).obj
      ((coherentRealization.map e.val).obj
        (vertex coherentRealization coherentRealizationVerticesIso
          (CovariantMappingSimplexMixedHoms.intervalVertex 0))) = x := by
    rw [vertex_map coherentRealization coherentRealizationVerticesIso e.val
      (CovariantMappingSimplexMixedHoms.intervalVertex 0)]
    exact h0
  have hv1 : (coherentRealizationAdjunction.counit.app C).obj
      ((coherentRealization.map e.val).obj
        (vertex coherentRealization coherentRealizationVerticesIso
          (CovariantMappingSimplexMixedHoms.intervalVertex 1))) = y := by
    rw [vertex_map coherentRealization coherentRealizationVerticesIso e.val
      (CovariantMappingSimplexMixedHoms.intervalVertex 1)]
    exact h1
  have hcomp₁ := homMap_comp
    (F := coherentRealization.map e.val)
    (G := coherentRealizationAdjunction.counit.app C)
    (H := coherentRealization.map e.val ≫ coherentRealizationAdjunction.counit.app C)
    rfl
    (vertex_map coherentRealization coherentRealizationVerticesIso e.val
      (CovariantMappingSimplexMixedHoms.intervalVertex 0))
    (vertex_map coherentRealization coherentRealizationVerticesIso e.val
      (CovariantMappingSimplexMixedHoms.intervalVertex 1))
    h0 h1 hv0 hv1
  have hcomp₂ := homMap_comp
    (F := (coherentRealizationStdSimplexIso.app ⦋1⦌).inv)
    (G := coherentRealization.map e.val ≫ coherentRealizationAdjunction.counit.app C)
    (H := SSet.yonedaEquiv e.val)
    hgen
    (CovariantMappingSimplexMixedHoms.interval_realizedVertex_inv 0)
    (CovariantMappingSimplexMixedHoms.interval_realizedVertex_inv 1)
    hv0 hv1
    ((coherentNerveEdge_source e.val).symm.trans e.property.1)
    ((coherentNerveEdge_target e.val).symm.trans e.property.2)
  exact (congrArg _ hcomp₁).trans hcomp₂

private theorem pre_eq_whiskerRight_comp {A B C : SSet.{v}} (g : A ⟶ B) :
    (λ_ ((ihom B).obj C)).inv ≫ curry' g ▷ ((ihom B).obj C) ≫ MonoidalClosed.comp A B C =
      (pre g).app C := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left]
  have hcomp : uncurry (MonoidalClosed.comp A B C) =
      (α_ A ((ihom A).obj B) ((ihom B).obj C)).inv ≫
        ((ihom.ev A).app B ▷ ((ihom B).obj C)) ≫ (ihom.ev B).app C := by
    rw [MonoidalClosed.comp_eq, uncurry_curry, MonoidalClosed.compTranspose_eq]
  rw [hcomp]
  have h1 : A ◁ (λ_ ((ihom B).obj C)).inv ≫ A ◁ curry' g ▷ ((ihom B).obj C) ≫
      (α_ A ((ihom A).obj B) ((ihom B).obj C)).inv ≫ ((ihom.ev A).app B ▷ ((ihom B).obj C)) =
      g ▷ ((ihom B).obj C) := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight]
    have hcur : (A ◁ curry' g) ≫ (ihom.ev A).app B = (ρ_ A).hom ≫ g := by
      unfold curry'
      exact uncurry_curry ((ρ_ A).hom ≫ g)
    rw [hcur, comp_whiskerRight, ← Category.assoc, ← Category.assoc]
    have htri : (A ◁ (λ_ ((ihom B).obj C)).inv) ≫ (α_ A (𝟙_ SSet.{v}) ((ihom B).obj C)).inv ≫
        ((ρ_ A).hom ▷ (ihom B).obj C) = 𝟙 (A ⊗ (ihom B).obj C) := by
      rw [← MonoidalCategory.triangle, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
        whiskerLeft_id]
    rw [Category.assoc (A ◁ (λ_ _).inv), htri, Category.id_comp]
  calc
    A ◁ (λ_ ((ihom B).obj C)).inv ≫ A ◁ curry' g ▷ ((ihom B).obj C) ≫
        (α_ A ((ihom A).obj B) ((ihom B).obj C)).inv ≫
        ((ihom.ev A).app B ▷ ((ihom B).obj C)) ≫ (ihom.ev B).app C
      = (A ◁ (λ_ ((ihom B).obj C)).inv ≫ A ◁ curry' g ▷ ((ihom B).obj C) ≫
          (α_ A ((ihom A).obj B) ((ihom B).obj C)).inv ≫
          ((ihom.ev A).app B ▷ ((ihom B).obj C))) ≫ (ihom.ev B).app C := by
        simp only [Category.assoc]
    _ = g ▷ ((ihom B).obj C) ≫ (ihom.ev B).app C := by rw [h1]
    _ = uncurry ((pre g).app C) := by
        change g ▷ ((ihom B).obj C) ≫ (ihom.ev B).app C =
          uncurry (curry (g ▷ ((ihom B).obj C) ≫ (ihom.ev B).app C))
        exact (uncurry_curry _).symm

private theorem catInfinity_eHomWhiskerRight_homInclusion
    {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) (E : SmallQuasicategory.{u}) :
    eHomWhiskerRight SSet.{u + 1}
        (ForgetEnrichment.homOf SSet.{u + 1} (catInfinity.homPointEquiv C D f))
        (ForgetEnrichment.of SSet.{u + 1} E) ≫ catInfinity.homInclusion C E =
      catInfinity.homInclusion D E ≫
        (pre ((SSet.uliftFunctor.{u + 1, u}).map f)).app (catInfinity.lift E) := by
  change ((λ_ _).inv ≫ catInfinity.homPointEquiv C D f ▷ _ ≫ eComp SSet.{u + 1} C D E) ≫
      catInfinity.homInclusion C E = _
  rw [Category.assoc, Category.assoc, catInfinity.eComp_homInclusion,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, catInfinity.homPointEquiv_homInclusion,
    Category.id_comp, tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc,
    pre_eq_whiskerRight_comp]

private theorem uliftExpComparison_pre {C D E : SSet.{u}} (f : C ⟶ D) :
    (SSet.uliftFunctor.{u + 1, u}).map ((pre f).app E) ≫
        simplicialULiftExpComparison.{u, u + 1} C E =
      simplicialULiftExpComparison.{u, u + 1} D E ≫
        (pre ((SSet.uliftFunctor.{u + 1, u}).map f)).app ((SSet.uliftFunctor.{u + 1, u}).obj E) := by
  apply uncurry_injective
  have hL : uncurry ((SSet.uliftFunctor.{u + 1, u}).map ((pre f).app E) ≫
        simplicialULiftExpComparison.{u, u + 1} C E) =
      Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} C ((ihom D).obj E) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (f ▷ ((ihom D).obj E) ≫ (ihom.ev D).app E) := by
    rw [uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry,
      Functor.LaxMonoidal.μ_natural_right_assoc, ← CategoryTheory.Functor.map_comp, ← uncurry_eq]
    congr 1
  have hR : uncurry (simplicialULiftExpComparison.{u, u + 1} D E ≫
        (pre ((SSet.uliftFunctor.{u + 1, u}).map f)).app ((SSet.uliftFunctor.{u + 1, u}).obj E)) =
      ((SSet.uliftFunctor.{u + 1, u}).map f ▷
          (SSet.uliftFunctor.{u + 1, u}).obj ((ihom D).obj E)) ≫
        Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} D ((ihom D).obj E) ≫
        (SSet.uliftFunctor.{u + 1, u}).map ((ihom.ev D).app E) := by
    rw [uncurry_natural_left]
    change ((SSet.uliftFunctor.{u + 1, u}).obj C ◁ simplicialULiftExpComparison.{u, u + 1} D E) ≫
        uncurry (curry ((SSet.uliftFunctor.{u + 1, u}).map f ▷
          ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj D)).obj ((SSet.uliftFunctor.{u + 1, u}).obj E)) ≫
          (ihom.ev ((SSet.uliftFunctor.{u + 1, u}).obj D)).app ((SSet.uliftFunctor.{u + 1, u}).obj E))) = _
    rw [uncurry_curry, whisker_exchange_assoc]
    have hev : ((SSet.uliftFunctor.{u + 1, u}).obj D ◁ simplicialULiftExpComparison.{u, u + 1} D E) ≫
        (ihom.ev ((SSet.uliftFunctor.{u + 1, u}).obj D)).app ((SSet.uliftFunctor.{u + 1, u}).obj E) =
        Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} D ((ihom D).obj E) ≫
          (SSet.uliftFunctor.{u + 1, u}).map ((ihom.ev D).app E) := by
      rw [← uncurry_eq, simplicialULiftExpComparison, uncurry_curry]
    rw [hev]
  rw [hL, hR, CategoryTheory.Functor.map_comp, Functor.LaxMonoidal.μ_natural_left_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- If precomposition by a functor `f : C ⟶ D` between small ∞-categories induces a categorical
equivalence `Fun(D, E) ⟶ Fun(C, E)`, then precomposition by the corresponding edge in `Cat∞`
induces an isomorphism on mapping spaces into `E` in the homotopy category `H`. -/
theorem isIso_eHomWhiskerRight_catInfinity_of_pre_categoricalEquivalence
    {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) (E : SmallQuasicategory.{u})
    (hpre : categoricalEquivalences ((pre f).app E.1)) :
    IsIso (eHomWhiskerRight Ho
      (ForgetEnrichment.homOf Ho
        (SimplicialMap.homotopyEnrichmentEdge ((catInfinity.edgeEquiv C D).symm f).val))
      (ForgetEnrichment.of Ho (vtx catInfinity.{u} (catInfinity.vertexEquiv.symm E)))) := by
  let e : CoherentNerveEdge (show catInfinitySimplicial.{u} from C) D :=
    (catInfinity.edgeEquiv C D).symm f
  let z : catInfinity.{u} _⦋0⦌ := catInfinity.vertexEquiv.symm E
  rw [← map_edgePrecomp_eq_eHomWhiskerRight e.val z]
  -- Step 1: Precomposition on lifted functor quasicategories is a categorical equivalence.
  have hpreLifted : categoricalEquivalences
      ((pre ((SSet.uliftFunctor.{u + 1, u}).map f)).app (catInfinity.lift E)) := by
    have hU := categoricalEquivalences_uliftFunctor_map.{u, u + 1} hpre
    have := isIso_simplicialULiftExpComparison.{u, u + 1} C.1 E.1
    have := isIso_simplicialULiftExpComparison.{u, u + 1} D.1 E.1
    have hsq := uliftExpComparison_pre (E := E.1) f
    exact (categoricalEquivalences.arrow_mk_iso_iff
      (Arrow.isoMk (asIso (simplicialULiftExpComparison.{u, u + 1} D.1 E.1))
        (asIso (simplicialULiftExpComparison.{u, u + 1} C.1 E.1)) hsq.symm)).1 hU
  -- Step 2: Restricting to equivalence cores yields a geometric weak equivalence on `Cat∞^Δ` homs.
  have hcoreGeo : simplicialGeometricWeakEquivalences
      (equivalenceCoreMap ((pre ((SSet.uliftFunctor.{u + 1, u}).map f)).app (catInfinity.lift E))) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hpreLifted)
  let wCat : (D ⟶[SSet.{u + 1}] E) ⟶ (C ⟶[SSet.{u + 1}] E) :=
    eHomWhiskerRight SSet.{u + 1}
      (ForgetEnrichment.homOf SSet.{u + 1} (catInfinity.homPointEquiv C D f))
      (ForgetEnrichment.of SSet.{u + 1} E)
  have hcoreSq : (catInfinity.homIsoEquivalenceCore D E).hom ≫
        equivalenceCoreMap ((pre ((SSet.uliftFunctor.{u + 1, u}).map f)).app (catInfinity.lift E)) =
      wCat ≫ (catInfinity.homIsoEquivalenceCore C E).hom := by
    apply (cancel_mono (equivalenceCore (catInfinity.funSpace C E)).ι).1
    rw [Category.assoc, Category.assoc, catInfinity.homIsoEquivalenceCore_hom_ι,
      equivalenceCoreMap_ι, catInfinity.homIsoEquivalenceCore_hom_ι_assoc]
    exact (catInfinity_eHomWhiskerRight_homInclusion f E).symm
  have hwCatGeo : simplicialGeometricWeakEquivalences wCat :=
    (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
      (Arrow.isoMk (catInfinity.homIsoEquivalenceCore D E)
        (catInfinity.homIsoEquivalenceCore C E) hcoreSq)).2 hcoreGeo
  -- Step 3: Transport from `C[Cat∞]` to `Cat∞^Δ` along the coherent nerve counit (HTT 2.2.0.1).
  let ε := coherentRealizationAdjunction.counit.app catInfinitySimplicial.{u}
  have h0 : ε.obj (vertex coherentRealization coherentRealizationVerticesIso
      (CovariantMappingSimplexMixedHoms.edgeVertex e.val 0)) = C := by
    rw [← coherentNerveVertexEquiv_apply]
    change coherentNerveVertexEquiv catInfinitySimplicial.{u} (e.val.app (op ⦋0⦌) (iv 0)) = C
    rw [edgeVertex_zero_eq_yoneda]
    exact e.property.1
  have h1 : ε.obj (vertex coherentRealization coherentRealizationVerticesIso
      (CovariantMappingSimplexMixedHoms.edgeVertex e.val 1)) = D := by
    rw [← coherentNerveVertexEquiv_apply]
    change coherentNerveVertexEquiv catInfinitySimplicial.{u} (e.val.app (op ⦋0⦌) (iv 1)) = D
    rw [edgeVertex_one_eq_yoneda]
    exact e.property.2
  have hz : ε.obj (vertex coherentRealization coherentRealizationVerticesIso z) = E := by
    rw [← coherentNerveVertexEquiv_apply]
    exact catInfinity.vertexEquiv.apply_symm_apply E
  have hedgeEq : CovariantMappingSimplexMixedHoms.realizedEdge e.val ≫ homMap ε h0 h1 =
      catInfinity.homPointEquiv C D f := by
    refine (counit_realizedEdge_eq e h0 h1).trans ?_
    have hEdge : coherentNerveEdgeEquiv (C := catInfinitySimplicial.{u}) C D e =
        (catInfinity.homVertexEquiv C D).symm f := by
      have h := (catInfinity.edgeEquiv C D).apply_symm_apply f
      dsimp only [catInfinity.edgeEquiv, Equiv.trans_apply] at h
      exact (catInfinity.homVertexEquiv C D).injective (h.trans
        ((catInfinity.homVertexEquiv C D).apply_symm_apply f).symm)
    rw [hEdge, catInfinity.homVertexEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply]
    rfl
  have hunit : CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.toUnit
        (realizedHom coherentRealization coherentRealizationVerticesIso
          (CovariantMappingSimplexMixedHoms.edgeVertex e.val 1) z)) (𝟙 _) = (λ_ _).inv := by
    rw [← cancel_mono (λ_ _).hom]; simp
  have hedgePrecomp : CovariantMappingSimplexMixedHoms.edgePrecomp e.val z =
      eHomWhiskerRight SSet.{u + 1}
        (ForgetEnrichment.homOf SSet.{u + 1} (CovariantMappingSimplexMixedHoms.realizedEdge e.val))
        (ForgetEnrichment.of SSet.{u + 1}
          (vertex coherentRealization coherentRealizationVerticesIso z)) := by
    rw [CovariantMappingSimplexMixedHoms.edgePrecomp_eq,
      ← CartesianMonoidalCategory.lift_whiskerRight_assoc, hunit]
    rfl
  have hnatRaw := EnrichedModel.EnrichedHomTransport.whiskerRight_natural ε
    (ForgetEnrichment.homOf SSet.{u + 1} (CovariantMappingSimplexMixedHoms.realizedEdge e.val))
    (y := ForgetEnrichment.of SSet.{u + 1}
      (vertex coherentRealization coherentRealizationVerticesIso z))
  have hnatSq : CovariantMappingSimplexMixedHoms.edgePrecomp e.val z ≫ homMap ε h0 hz =
      homMap ε h1 hz ≫ wCat := by
    rw [hedgePrecomp]
    have htransport : ∀ {a b c a' b' c' : catInfinitySimplicial.{u}}
        (ha : a = a') (hb : b = b') (hc : c = c')
        (g : 𝟙_ SSet.{u + 1} ⟶ (a ⟶[SSet.{u + 1}] b))
        (g' : 𝟙_ SSet.{u + 1} ⟶ (a' ⟶[SSet.{u + 1}] b')),
        g ≫ eqToHom (congrArg₂ (fun p q : catInfinitySimplicial.{u} ↦ p ⟶[SSet.{u + 1}] q) ha hb) = g' →
        eHomWhiskerRight SSet.{u + 1} (ForgetEnrichment.homOf SSet.{u + 1} g)
            (ForgetEnrichment.of SSet.{u + 1} c) ≫
          eqToHom (congrArg₂ (fun p q : catInfinitySimplicial.{u} ↦ p ⟶[SSet.{u + 1}] q) ha hc) =
        eqToHom (congrArg₂ (fun p q : catInfinitySimplicial.{u} ↦ p ⟶[SSet.{u + 1}] q) hb hc) ≫
          eHomWhiskerRight SSet.{u + 1} (ForgetEnrichment.homOf SSet.{u + 1} g')
            (ForgetEnrichment.of SSet.{u + 1} c') := by
      rintro a b c _ _ _ rfl rfl rfl g g' rfl
      simp
    have hstep := htransport h0 h1 hz
      (CovariantMappingSimplexMixedHoms.realizedEdge e.val ≫ ε.map _ _)
      (catInfinity.homPointEquiv C D f)
      (by simpa only [homMap, Category.assoc] using hedgeEq)
    calc
      eHomWhiskerRight SSet.{u + 1}
            (ForgetEnrichment.homOf SSet.{u + 1} (CovariantMappingSimplexMixedHoms.realizedEdge e.val))
            (ForgetEnrichment.of SSet.{u + 1}
              (vertex coherentRealization coherentRealizationVerticesIso z)) ≫
          homMap ε h0 hz
        = (eHomWhiskerRight SSet.{u + 1}
            (ForgetEnrichment.homOf SSet.{u + 1} (CovariantMappingSimplexMixedHoms.realizedEdge e.val))
            (ForgetEnrichment.of SSet.{u + 1}
              (vertex coherentRealization coherentRealizationVerticesIso z)) ≫
            ε.map _ _) ≫
          eqToHom (congrArg₂ (fun a b : catInfinitySimplicial.{u} ↦ a ⟶[SSet.{u + 1}] b) h0 hz) := by
            simp only [homMap, Category.assoc]
      _ = ε.map _ _ ≫
          (eHomWhiskerRight SSet.{u + 1}
            (ForgetEnrichment.homOf SSet.{u + 1}
              (CovariantMappingSimplexMixedHoms.realizedEdge e.val ≫ ε.map _ _))
            (ForgetEnrichment.of SSet.{u + 1}
              (ε.obj (vertex coherentRealization coherentRealizationVerticesIso z))) ≫
            eqToHom (congrArg₂ (fun a b : catInfinitySimplicial.{u} ↦ a ⟶[SSet.{u + 1}] b) h0 hz)) := by
            rw [hnatRaw, Category.assoc]; rfl
      _ = homMap ε h1 hz ≫ wCat := by
            rw [hstep, ← Category.assoc]; rfl
  let : ∀ a b : catInfinitySimplicial.{u}, (a ⟶[SSet.{u + 1}] b).KanComplex :=
    catInfinity.kanComplex_hom
  have hgeo0 : simplicialGeometricWeakEquivalences (homMap ε h0 hz) := by
    have h0' : CovariantMappingSimplexMixedHoms.edgeVertex e.val 0 =
        catInfinity.vertexEquiv.symm C := catInfinity_edge_vertex_zero f
    have hmap : simplicialGeometricWeakEquivalences
        (ε.map (vertex coherentRealization coherentRealizationVerticesIso
          (CovariantMappingSimplexMixedHoms.edgeVertex e.val 0))
          (vertex coherentRealization coherentRealizationVerticesIso z)) := by
      rw [h0']
      exact coherentNerveCounit_geometricWeakEquivalence catInfinitySimplicial.{u} C E
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hmap
      (simplicialGeometricWeakEquivalences.of_isIso _)
  have hgeo1 : simplicialGeometricWeakEquivalences (homMap ε h1 hz) := by
    have h1' : CovariantMappingSimplexMixedHoms.edgeVertex e.val 1 =
        catInfinity.vertexEquiv.symm D := catInfinity_edge_vertex_one f
    have hmap : simplicialGeometricWeakEquivalences
        (ε.map (vertex coherentRealization coherentRealizationVerticesIso
          (CovariantMappingSimplexMixedHoms.edgeVertex e.val 1))
          (vertex coherentRealization coherentRealizationVerticesIso z)) := by
      rw [h1']
      exact coherentNerveCounit_geometricWeakEquivalence catInfinitySimplicial.{u} D E
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hmap
      (simplicialGeometricWeakEquivalences.of_isIso _)
  have hIso0 : IsIso ((L_H).map (homMap ε h0 hz)) :=
    Localization.inverts L_H simplicialGeometricWeakEquivalences _ hgeo0
  have hIso1 : IsIso ((L_H).map (homMap ε h1 hz)) :=
    Localization.inverts L_H simplicialGeometricWeakEquivalences _ hgeo1
  have hIsoW : IsIso ((L_H).map wCat) :=
    Localization.inverts L_H simplicialGeometricWeakEquivalences _ hwCatGeo
  have hmapSq : (L_H).map (CovariantMappingSimplexMixedHoms.edgePrecomp e.val z) ≫
      (L_H).map (homMap ε h0 hz) = (L_H).map (homMap ε h1 hz) ≫ (L_H).map wCat := by
    rw [← Functor.map_comp, ← Functor.map_comp, hnatSq]
  have hCompIso : IsIso ((L_H).map (CovariantMappingSimplexMixedHoms.edgePrecomp e.val z) ≫
      (L_H).map (homMap ε h0 hz)) := by
    rw [hmapSq]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((L_H).map (homMap ε h0 hz))

/-! ### Section 4: Reflectivity of `Cat∞∨ ⊆ Cat∞` (HTT Proposition 5.4.2.16) -/

set_option backward.isDefEq.respectTransparency false in
/-- Any idempotent completion `f : C ⟶ D` between small ∞-categories represents a
`Cat∞∨`-localization morphism in `Cat∞`. -/
theorem isLocalizationMorphism_idempotentCompletion {C D : SmallQuasicategory.{u}}
    {f : C.1 ⟶ D.1} (hf : IsIdempotentCompletion f) :
    IsLocalizationMorphism idempotentCompleteProperty.{u}
      ((catInfinity.edgeEquiv C D).symm f).val := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  rw [isLocalizationMorphism_iff]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [catInfinity_edge_vertex_one f, idempotentCompleteProperty_mk, Equiv.apply_symm_apply]
    exact hf.isIdempotentComplete
  · let E : SmallQuasicategory.{u} := catInfinity.vertexEquiv z
    let : E.1.Quasicategory := E.2
    have hE : IsIdempotentComplete E.1 := hz
    have hpre : categoricalEquivalences ((pre f).app E.1) :=
      (isCategoricalEquivalence_pre_idempotentCompletion f
        hf.isFullyFaithful hf.isIdempotentComplete hE hf.retractDense).categoricalEquivalences
    have hzEq : catInfinity.vertexEquiv.symm E = z := catInfinity.vertexEquiv.symm_apply_apply z
    have h := isIso_eHomWhiskerRight_catInfinity_of_pre_categoricalEquivalence f E hpre
    rwa [hzEq] at h

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.4.2.16**
([April 9, 2017, printed p. 427](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=445)).
The full subcategory `Cat∞∨ ⊆ Cat∞` spanned by the idempotent-complete small ∞-categories is a
reflective subcategory of `Cat∞`: its inclusion admits a left adjoint. -/
theorem isReflectiveSubcategory_catInfinityIdempotentComplete :
    IsReflectiveSubcategory idempotentCompleteProperty.{u} := by
  rw [isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism]
  intro c
  let C : SmallQuasicategory.{u} := catInfinity.vertexEquiv c
  let : C.1.Quasicategory := C.2
  obtain ⟨D, hD, f, hf⟩ := exists_small_idempotentCompletion C.1
  let D' : SmallQuasicategory.{u} := ⟨D, hD⟩
  exact ⟨((catInfinity.edgeEquiv C D').symm f).val,
    (catInfinity_edge_vertex_zero (C := C) (D := D') f).trans (catInfinity.vertexEquiv.symm_apply_apply c),
    isLocalizationMorphism_idempotentCompletion (C := C) (D := D') hf⟩

/-- Explicit form of **HTT Proposition 5.4.2.16**: there exists an idempotent completion functor
`L : Cat∞ ⟶ Cat∞∨` left adjoint to the inclusion `Cat∞∨ ⊆ Cat∞`, which is a localization functor. -/
theorem exists_idempotentCompletionFunctor :
    ∃ L : catInfinity.{u} ⟶ (catInfinityIdempotentComplete.{u} : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L catInfinityIdempotentComplete.{u}.ι ∧
        IsLocalizationFunctor L := by
  obtain ⟨L, hAdj⟩ := isReflectiveSubcategory_catInfinityIdempotentComplete.{u}
  exact ⟨L, hAdj, isLocalizationFunctor_of_leftAdjoint_fullSubcategory _ hAdj⟩

end

end HigherToposTheory
