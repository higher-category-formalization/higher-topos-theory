module

public import HigherToposTheory.Chapter7.DisjointEtaleBoundedClassicalIndex
public import HigherToposTheory.Chapter7.EnrichedSimplicialPresheafColimit

/-! The canonical map from the geometric scheme components on the charts to the
literal affine presheaf colimit. The adjunction evaluates a finite test on the
same original chart sections. -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.HypercoverColimit

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

/-- The comparison sends each scheme component to its original chart simplex
in the full affine colimit. -/
def schemeToAffineColimit (a : OriginalHypercover K) :
    (originalSchemeComponents K).obj a ⟶ colimit a.obj.left where
  app n := TypeCat.ofHom fun z ↦
    let x := (originalSchemeLabel K a n).symm z
    (colimit.ι a.obj.left (op (smallAffineSummand K x.1))).app n x.2
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨⟨i, x⟩, rfl⟩ := (originalSchemeLabel K a n).surjective z
    let leg := colimit.ι a.obj.left (op (smallAffineSummand K i))
    let send (m : SimplexCategoryᵒᵖ)
        (y : Σ j, ((originalSummandDiagram K j).obj a).obj m) :=
      (colimit.ι a.obj.left (op (smallAffineSummand K y.1))).app m y.2
    change send m ((originalSchemeLabel K a m).symm
        (((originalSchemeComponents K).obj a).map g (originalSchemeLabel K a n ⟨i, x⟩))) =
      (colimit a.obj.left).map g (send n ((originalSchemeLabel K a n).symm (originalSchemeLabel K a n ⟨i, x⟩)))
    rw [originalSchemeLabel_operator, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact ConcreteCategory.congr_hom (leg.naturality g) x

/-- Compute the comparison on the component specified by a chart simplex. -/
theorem schemeToAffineColimit_label (a : OriginalHypercover K) (n : SimplexCategoryᵒᵖ)
    (i : I) (x : ((originalSummandDiagram K i).obj a).obj n) :
    (schemeToAffineColimit K a).app n (originalSchemeLabel K a n ⟨i, x⟩) =
      (colimit.ι a.obj.left (op (smallAffineSummand K i))).app n x := by
  change (let y := (originalSchemeLabel K a n).symm (originalSchemeLabel K a n ⟨i, x⟩)
          (colimit.ι a.obj.left (op (smallAffineSummand K y.1))).app n y.2) = _
  rw [Equiv.symm_apply_apply]

/-- The target transition is the colimit of the original refinement. -/
theorem schemeToAffineColimit_naturality {a b : OriginalHypercover K} (r : a ⟶ b) :
    (originalSchemeComponents K).map r ≫ schemeToAffineColimit K b =
      schemeToAffineColimit K a ≫ colimMap r.hom.left := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨⟨i, x⟩, rfl⟩ := (originalSchemeLabel K a n).surjective z
  let T := op (smallAffineSummand K i)
  change (schemeToAffineColimit K b).app n
      (((originalSchemeComponents K).map r).app n (originalSchemeLabel K a n ⟨i, x⟩)) =
    (colimMap r.hom.left).app n ((schemeToAffineColimit K a).app n (originalSchemeLabel K a n ⟨i, x⟩))
  rw [originalSchemeLabel_refinement, schemeToAffineColimit_label, schemeToAffineColimit_label]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (ι_colimMap r.hom.left T).symm n) x

/-- Precomposition on a parameterized test uses the actual section adjoint to
the affine-colimit test. This applies in particular to finite parameters and
to both endpoints of an interval probe. -/
theorem schemeToAffineColimit_test (a : OriginalHypercover K) {L Y : SSet.{u}}
    (f : colimit a.obj.left ⊗ L ⟶ Y) (n : SimplexCategoryᵒᵖ)
    (i : I) (x : ((originalSummandDiagram K i).obj a).obj n) (t : L.obj n) :
    ((schemeToAffineColimit K a ▷ L) ≫ f).app n (originalSchemeLabel K a n ⟨i, x⟩, t) =
      ((tensorColimitHomEquiv a.obj.left L Y f).app (op (smallAffineSummand K i))).app n (x, t) := by
  let T := op (smallAffineSummand K i)
  have h : (tensorColimitHomEquiv a.obj.left L Y f).app T = (colimit.ι a.obj.left T ▷ L) ≫ f := by
    rw [tensorColimitHomEquiv_apply]
    change (tensorColimitUnit a.obj.left L).app T ≫ f = _
    rw [tensorColimitUnit_app]
    rfl
  rw [h]
  change f.app n ((schemeToAffineColimit K a).app n (originalSchemeLabel K a n ⟨i, x⟩), t) =
    f.app n ((colimit.ι a.obj.left T).app n x, t)
  rw [schemeToAffineColimit_label]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
