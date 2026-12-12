import HigherToposTheory
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-! Ambient change on both actual Book slices, including a nonmonic diagram. -/

open CategoryTheory Limits MorphismProperty SSet HigherToposTheory
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories (kanComplex_standardPoint)

namespace SliceEquivalenceWitness
noncomputable section
universe u

example {K C D T : SSet.{u}} (p : K ⟶ C) (q : C ⟶ D)
    (x : T ⟶ simplicialOvercategory p) (y : T ⟶ simplicialUndercategory p) :
    let over := simplicialOvercategoryChange (r := p ≫ q) p (𝟙 K) q (Category.id_comp _)
    let under := simplicialUndercategoryChange (r := p ≫ q) p (𝟙 K) q (Category.id_comp _)
    (simplicialOvercategoryHomEquiv (p ≫ q) T (x ≫ over)).val =
        (simplicialOvercategoryHomEquiv p T x).val ≫ q ∧
    (simplicialUndercategoryHomEquiv (p ≫ q) T (y ≫ under)).val =
        (simplicialUndercategoryHomEquiv p T y).val ≫ q ∧
    over ≫ simplicialOvercategoryProjection (p ≫ q) = simplicialOvercategoryProjection p ≫ q ∧
    under ≫ simplicialUndercategoryProjection (p ≫ q) = simplicialUndercategoryProjection p ≫ q := by
  refine ⟨simplicialOvercategoryHomEquiv_postcomp p q x, ?_,
    simplicialOvercategoryChange_projection p (𝟙 K) q (Category.id_comp _),
    simplicialUndercategoryChange_projection p (𝟙 K) q (Category.id_comp _)⟩
  rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

local instance : Quasicategory (Δ[0] : SSet.{u}) := by
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  infer_instance

private theorem bothAtSource {K : SSet.{u}} (p : K ⟶ (Δ[0] : SSet.{u})) :
    let q := coherentIso.sourceInclusion.{u}
    categoricalEquivalences
      (simplicialOvercategoryChange (r := p ≫ q) p (𝟙 K) q (Category.id_comp _)) ∧
    categoricalEquivalences
      (simplicialUndercategoryChange (r := p ≫ q) p (𝟙 K) q (Category.id_comp _)) :=
  ⟨categoricalEquivalences_simplicialOvercategoryPostcomp p _
     coherentIso.categoricalEquivalence_sourceInclusion,
   categoricalEquivalences_simplicialUndercategoryChange p _
     coherentIso.categoricalEquivalence_sourceInclusion⟩

#check bothAtSource (initial.to (Δ[0] : SSet.{0}))
#check bothAtSource (stdSimplex.isTerminalObj₀.from (Λ[2, 1] : SSet.{0}))

private theorem distinctEnds :
    (coherentIso.sourceInclusion.{u} : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ≠ SSet.const coherentIso.x₁ := by
  intro h
  have e := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u} ↦ WalkingIso.equivBool
    ((SSet.yonedaEquiv f).obj 0)) h
  rw [coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
  exact Bool.false_ne_true e

example :
    let p := stdSimplex.isTerminalObj₀.from coherentIso.{u}
    let q := coherentIso.sourceInclusion.{u}
    ¬ Mono p ∧ categoricalEquivalences (simplicialOvercategoryPostcomp p q) ∧
      categoricalEquivalences
        (simplicialUndercategoryChange (r := p ≫ q) p (𝟙 _) q (Category.id_comp _)) := by
  intro p q
  refine ⟨?_, bothAtSource p⟩
  intro h
  exact distinctEnds ((cancel_mono p).1 (stdSimplex.isTerminalObj₀.hom_ext _ _))

example : ¬ (monomorphisms SSet.{u}).rlp coherentIso.sourceInclusion := by
  intro h
  let i := coherentIso.sourceInclusion.{u}
  let : HasLiftingProperty i i := h i (stdSimplex.isTerminalObj₀.mono_from i)
  have sq : CommSq (𝟙 (Δ[0] : SSet.{u})) i i (𝟙 _) := ⟨by simp⟩
  have he : (𝟙 (Δ[0] : SSet.{u})) = (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ≫ sq.lift :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  apply distinctEnds.{u}
  calc
    i = 𝟙 (Δ[0] : SSet.{u}) ≫ i := (Category.id_comp _).symm
    _ = SSet.const coherentIso.x₁ := by rw [he, Category.assoc, sq.fac_right, Category.comp_id]

end
end SliceEquivalenceWitness
