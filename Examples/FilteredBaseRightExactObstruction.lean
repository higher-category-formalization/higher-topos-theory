module

import HigherToposTheory.Chapter5.FilteredBaseRightExactObstruction
import HigherToposTheory.Chapter5.IndYonedaColimits

/-!
Examples for the filtered-base counterexample to the printed proof step in
[HTT Proposition 5.3.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=427)
and the converse of
[HTT Remark 5.3.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=411)
(`HigherToposTheory.Chapter5.FilteredBaseRightExactObstruction`, Hub `#3590`, `#4719`).

These examples import only the specific Chapter 5 modules (never the root `HigherToposTheory`) and
exercise the actual exported Book theorems on `FilteredFork = {a, c, t}`:

1. **Category structure and terminal/filtered witness**: `arrF ≠ arrG : objA ⟶ objC` with
   `arrF ≫ arrH = arrK = arrG ≫ arrH`, strong finality of `objT`, and `κ`-filteredness of
   `nerve FilteredFork` at both `κ = ℵ₀` (`IsFiltered`) and `κ = ℵ₁`.
2. **Strict discrete representable `strictRepresentableOp`**: explicit Kan-complex values at
   `objA`, `objC`, `objT`, failure of `κ`-filteredness of the point-overcategory pullback at
   `twoPointSpaceOp` (`K = Bool`), and failure of `IsRightExact` / `IsKappaRightExact` and
   `IsLeftExact`.
3. **Literal Book `Ind_κ`-object `yonedaObjCVertex` and `yonedaPresheafOp`**:
   membership in `indObjects (nerve FilteredFork) κ`, `κ`-filteredness of the classified total
   space, preservation of every existing `κ`-small colimit (`isColimitDiagram_comp_yonedaPresheafOp`),
   yet unconditional failure of `IsRightExact` / `IsKappaRightExact` at both `κ = ℵ₀` and `κ = ℵ₁`,
   and failure of `IsLeftExact` on `printedPresheafMap`.
4. **Right-fibration classifier `classifiedObjC`**: direct strengthening of
   `ClassifiedRightExactness` with both base and total space `κ`-filtered (`exists_isFinal_isKappaFiltered_not_isKappaRightExact_classifier`).
5. **Positive contrast on the same category `FilteredFork`**: the actual Yoneda embedding
   `J : N(FilteredFork)↑ ⟶ Ind_κ(N(FilteredFork))` **is** `κ`-right exact and preserves all
   `κ`-small colimits (`prop_5_3_5_14_printed_step_counterexample_with_final_base`,
   `existsUnique_yoneda_indObjects`).
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.FilteredBaseRightExactObstruction
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.FilteredBaseRightExactObstruction

/-! ### 1. Category structure and `κ`-filteredness via terminal `objT` -/

/-- The parallel arrows `arrF, arrG : objA ⟶ objC` are distinct and coequalized by `arrH : objC ⟶ objT`. -/
example : arrF.{u} ≠ arrG.{u} ∧ arrF.{u} ≫ arrH.{u} = arrG.{u} ≫ arrH.{u} :=
  ⟨arrF_ne_arrG, arrF_comp_arrH.trans arrG_comp_arrH.symm⟩

/-- `nerve FilteredFork` has strongly final vertex `objT` and is both `ω`-filtered (`IsFiltered`)
and `ℵ₁`-filtered. -/
example :
    LeanFormalizations.Quasicategories.IsFinal (nerve FilteredFork.{u})
      (ComposableArrows.mk₀ objT.{u}) ∧
    IsFiltered (nerve FilteredFork.{u}) ∧
    IsKappaFiltered (nerve FilteredFork.{u}) (Cardinal.aleph.{u} 1) :=
  ⟨isFinal_nerve_objT,
    isKappaFiltered_nerve_filteredFork Cardinal.isRegular_aleph0,
    isKappaFiltered_nerve_filteredFork Cardinal.isRegular_aleph_one⟩

/-! ### 2. Strict discrete representable `y(c)` fails right/left exactness at `K = Bool` -/

/-- The strict discrete representable `strictRepresentableOp` evaluates to `discreteKan (x ⟶ objC)`
at `objA`, `objC`, `objT`, fails `κ`-filteredness at the `twoPointSpaceOp` point-overcategory test,
and is neither right exact nor (as `strictRepresentable`) left exact. -/
example :
    valueKan strictRepresentableOp.{u} objA.{u} = discreteKan (objA.{u} ⟶ objC.{u}) ∧
    valueKan strictRepresentableOp.{u} objC.{u} = discreteKan (objC.{u} ⟶ objC.{u}) ∧
    valueKan strictRepresentableOp.{u} objT.{u} = discreteKan (objT.{u} ⟶ objC.{u}) ∧
    ¬ IsRightExact strictRepresentableOp.{u} ∧
    ¬ IsKappaRightExact strictRepresentableOp.{u} (Cardinal.aleph.{u} 1) ∧
    ¬ IsLeftExact strictRepresentable.{u} :=
  ⟨valueKan_strictRepresentableOp objA.{u},
    valueKan_strictRepresentableOp objC.{u},
    valueKan_strictRepresentableOp objT.{u},
    not_isKappaRightExact_strictRepresentableOp,
    not_isKappaRightExact_strictRepresentableOp,
    not_isKappaLeftExact_strictRepresentable⟩

/-! ### 3. Literal Book `Ind_κ`-object `yonedaObjCVertex` and `yonedaPresheafOp` -/

/-- `yonedaObjCVertex` belongs to `Ind_ω(N(FilteredFork))` and `Ind_{ℵ₁}(N(FilteredFork))`,
its classified right fibration is `κ`-filtered, yet `yonedaPresheafOp` fails right exactness at
`twoPointSpaceOp` (`K = Bool`) and `printedPresheafMap` fails left exactness. -/
example :
    yonedaObjCVertex.{u} ∈ (indObjects (nerve FilteredFork.{u}) Cardinal.aleph0.{u}).obj (op ⦋0⦌) ∧
    yonedaObjCVertex.{u} ∈ (indObjects (nerve FilteredFork.{u}) (Cardinal.aleph.{u} 1)).obj (op ⦋0⦌) ∧
    IsFiltered (pullback yonedaPresheafOp.{u} universalRightFibration.{u}.hom) ∧
    ¬ IsFiltered (pullback yonedaPresheafOp.{u}
      (simplicialOvercategoryProjection
        (SSet.const twoPointSpaceOp.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}.op))) ∧
    ¬ IsRightExact yonedaPresheafOp.{u} ∧
    ¬ IsKappaRightExact yonedaPresheafOp.{u} (Cardinal.aleph.{u} 1) ∧
    ¬ IsLeftExact (printedPresheafMap (nerve FilteredFork.{u}) yonedaObjCVertex.{u}) :=
  ⟨mem_indObjects_yonedaObjC Cardinal.isRegular_aleph0,
    mem_indObjects_yonedaObjC Cardinal.isRegular_aleph_one,
    isKappaFiltered_pullback_yonedaPresheafOp_universalRightFibration Cardinal.isRegular_aleph0,
    not_isKappaFiltered_pullback_yonedaPresheafOp_twoPointOvercategory,
    not_isKappaRightExact_yonedaPresheafOp,
    not_isKappaRightExact_yonedaPresheafOp,
    not_isKappaLeftExact_printedYonedaPresheaf_objC⟩

/-- Despite not being right exact, `yonedaPresheafOp` preserves every finite colimit cone that
exists in `N(FilteredFork)↑`. -/
example {K : SSet.{u + 1}} (hK : HasCardinalLT K.N Cardinal.aleph0.{u})
    {c : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u})}
    (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ yonedaPresheafOp.{u}) :=
  isColimitDiagram_comp_yonedaPresheafOp Cardinal.isRegular_aleph0 hK hc

/-! ### 4. Strengthened HTT Remark 5.3.2.11 witness (`classifiedObjC`) -/

/-- Both `N(FilteredFork)` and the total space classified by `classifiedObjC` are `ω`-filtered and
`ℵ₁`-filtered, yet `classifiedObjC` fails `IsRightExact` and `IsKappaRightExact _ ℵ₁`. -/
example :
    IsFiltered (nerve FilteredFork.{u}) ∧
    IsFiltered (pullback classifiedObjC.{u} universalRightFibration.{u}.hom) ∧
    IsKappaFiltered (pullback classifiedObjC.{u} universalRightFibration.{u}.hom) (Cardinal.aleph.{u} 1) ∧
    ¬ IsRightExact classifiedObjC.{u} ∧
    ¬ IsKappaRightExact classifiedObjC.{u} (Cardinal.aleph.{u} 1) :=
  ⟨isKappaFiltered_nerve_filteredFork Cardinal.isRegular_aleph0,
    isKappaFiltered_classifiedObjC_total Cardinal.isRegular_aleph0,
    isKappaFiltered_classifiedObjC_total Cardinal.isRegular_aleph_one,
    not_isKappaRightExact_classifiedObjC,
    not_isKappaRightExact_classifiedObjC⟩

/-! ### 5. Positive contrast: mounted HTT Proposition 5.3.5.14 on the same `FilteredFork` -/

/-- On the very same `κ`-filtered category `nerve FilteredFork` where `yonedaPresheafOp` fails
`IsRightExact`, the actual Yoneda factorization `J : N(FilteredFork)↑ ⟶ Ind_ω(N(FilteredFork))`
exists uniquely, **is** right exact, and carries every finite colimit cone to a colimit cone. -/
example :
    ∃ J : (SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u}) ⟶
        (indObjects (nerve FilteredFork.{u}) Cardinal.aleph0.{u + 1} : SSet.{u + 1}),
      J ≫ (indObjects (nerve FilteredFork.{u}) Cardinal.aleph0.{u + 1}).ι =
        printedYonedaEmbedding (nerve FilteredFork.{u}) ∧
      IsRightExact J ∧
      ¬ IsRightExact yonedaPresheafOp.{u} := by
  obtain ⟨J, hJ, -⟩ := existsUnique_yoneda_indObjects (nerve FilteredFork.{u})
    Cardinal.isRegular_aleph0.{u + 1}
  have hbridge := prop_5_3_5_14_printed_step_counterexample_with_final_base.{u}
    Cardinal.isRegular_aleph0.{u + 1}
  exact ⟨J, hJ, hbridge.2.2.2.2 J hJ, not_isKappaRightExact_yonedaPresheafOp⟩

end HigherToposTheory.Examples.FilteredBaseRightExactObstruction
