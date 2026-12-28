module

public import HigherToposTheory.Chapter7.SmallEtaleAffineModelGraphs
public import Mathlib.CategoryTheory.Sites.Sheafification

/-! Sheafification and the native hypersheaf corestriction on the actual affine inclusion. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite SSet MonoidalClosed MonoidalCategory
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure HigherToposTheory.StrictHypercoverMapping
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite

universe u v w

variable (X : Scheme.{u})

/-- Restriction of ordinary sheaves is an equivalence, using the actual affine inclusion.
This includes set-valued and strict simplicial sheaves. -/
def restrictAffineSheaves (A : Type v) [Category.{w} A] [HasLimitsOfSize.{u, u} A] :
    Sheaf (topology X) A ≌ Sheaf (smallAffineTopology X) A :=
  let F := (smallAffineInclusion X).sheafPushforwardContinuous A
    (smallAffineTopology X) (topology X)
  have : F.IsEquivalence := Functor.isEquivalence_of_isOneHypercoverDense _ _ _ _
  F.asEquivalence

/-- The original sheafification commutes with the literal affine restriction. -/
def restrictAffineSheafificationIso (A : Type v) [Category.{w} A] [HasLimitsOfSize.{u, u} A]
    [HasWeakSheafify (smallAffineTopology X) A] [HasWeakSheafify (topology X) A] :
    (Functor.whiskeringLeft _ _ A).obj (smallAffineInclusion X).op ⋙
      presheafToSheaf (smallAffineTopology X) A ≅
    presheafToSheaf (topology X) A ⋙ (restrictAffineSheaves X A).functor :=
  let := Functor.isEquivalence_of_isOneHypercoverDense (smallAffineInclusion X)
    (smallAffineTopology X) (topology X) A
  Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility
    (smallAffineTopology X) (topology X) (smallAffineInclusion X) A

/-- Literal space-valued presheaf restriction on the nerve of the same inclusion. -/
def restrictAffineSpaces :
    presheaves (nerve (Site X)) ⟶ presheaves (nerve (AffineSite X)) :=
  presheaves.restrict (nerveMap (smallAffineInclusion X))

/-- Evaluation of the native restriction is evaluation at the actual affine image. -/
theorem restrictAffineSpaces_eval (A : AffineSite X) :
    restrictAffineSpaces X ≫
      evalAtVertex (printedYonedaEvaluationVertex (nerveObj A)) spaces.{u} =
    evalAtVertex (printedYonedaEvaluationVertex (nerveObj ((smallAffineInclusion X).obj A)))
      spaces.{u} := by
  let U := presheaves.oppositeLift (nerveMap (smallAffineInclusion X))
  let v := printedYonedaEvaluationVertex (nerveObj A)
  let z := printedYonedaEvaluationVertex (nerveObj ((smallAffineInclusion X).obj A))
  change (pre U).app spaces.{u} ≫ evalAtVertex v spaces.{u} = evalAtVertex z spaces.{u}
  have h : (nerveMap (smallAffineInclusion X)).app (op ⦋0⦌) (nerveObj A) =
      nerveObj ((smallAffineInclusion X).obj A) :=
    ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ hi ↦ by simp at hi)
  have hv : U.app (op ⦋0⦌) v = z :=
    congrArg (fun x ↦ ULift.up (SSet.opObjEquiv.symm x)) h
  rw [← hv, comp_evalAtVertex, uncurry_pre, ← Category.assoc, lift_whiskerRight, SSet.const_comp,
    ← Category.id_comp (evalAtVertex _ spaces.{u}), comp_evalAtVertex, uncurry_id_eq_ev]

/-- The two inclusions of the hypercomplete sheaves of an ordinary small site into presheaves. -/
abbrev hypersheavesToPresheaves {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) :
    Hypersheaves J ⟶ presheaves (nerve C) :=
  (hypercompletion (Sheaves J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι

set_option backward.isDefEq.respectTransparency false in
/-- Native restriction corestricts uniquely to affine hypersheaves if it takes each hypersheaf
vertex into the literal image of the two affine inclusions. -/
theorem existsUnique_restrictAffineHypersheaves_iff :
    (∃! r : Hypersheaves (topology X) ⟶ affineHypersheaves X,
      r ≫ hypersheavesToPresheaves (smallAffineTopology X) =
        hypersheavesToPresheaves (topology X) ≫ restrictAffineSpaces X) ↔
    ∀ x : (Hypersheaves (topology X) : SSet.{u + 1}) _⦋0⦌,
      ∃ y : (affineHypersheaves X) _⦋0⦌,
        (hypersheavesToPresheaves (smallAffineTopology X)).app (op ⦋0⦌) y =
          (hypersheavesToPresheaves (topology X) ≫ restrictAffineSpaces X).app (op ⦋0⦌) x := by
  let J := smallAffineTopology X
  let Sh := SiteSheaves.sheavesOnSite (nerveTopology J)
  let H := hypercompletion Sh.toSSet
  let f := hypersheavesToPresheaves (topology X) ≫ restrictAffineSpaces X
  constructor
  · rintro ⟨r, hr, -⟩ x
    exact ⟨r.app (op ⦋0⦌) x, congrArg (fun k ↦ k.app (op ⦋0⦌) x) hr⟩
  · intro h
    have hs : Subcomplex.range f ≤ Sh := by
      apply range_le_fullSubcategory_of_vertices
      intro x
      obtain ⟨y, hy⟩ := h x
      change y.val.val = f.app (op ⦋0⦌) x at hy
      exact (mem_fullSubcategory_obj_zero _ _).1 (hy ▸ y.val.property)
    let g := Subcomplex.lift f hs
    have hg : g ≫ Sh.ι = f := Subcomplex.lift_ι _ _
    have hh : Subcomplex.range g ≤ H := by
      apply range_le_fullSubcategory_of_vertices
      intro x
      obtain ⟨y, hy⟩ := h x
      have he : g.app (op ⦋0⦌) x = y.val := by
        apply Subtype.ext
        change y.val.val = f.app (op ⦋0⦌) x at hy
        have hgx := congrArg (fun k ↦ k.app (op ⦋0⦌) x) hg
        change (g.app (op ⦋0⦌) x).val = f.app (op ⦋0⦌) x at hgx
        exact hgx.trans hy.symm
      exact (mem_fullSubcategory_obj_zero _ _).1 (he.symm ▸ y.property)
    let r := Subcomplex.lift g hh
    have hr : r ≫ hypersheavesToPresheaves J = f := by
      rw [← Category.assoc, Subcomplex.lift_ι, hg]
    refine ⟨r, hr, fun r' hr' ↦ ?_⟩
    have : Mono (hypersheavesToPresheaves J) := by
      unfold hypersheavesToPresheaves
      infer_instance
    exact (cancel_mono (hypersheavesToPresheaves J)).1 (hr'.trans hr.symm)

end HigherToposTheory.SmallEtaleLimitSite
