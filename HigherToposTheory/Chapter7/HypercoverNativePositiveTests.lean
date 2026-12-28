module

public import HigherToposTheory.Chapter7.HypercoverNativePositive
public import HigherToposTheory.Chapter7.BoundedHypercoverNativeReceiver
import HigherToposTheory.Chapter7.HypercoverSplitDisplayedComparison
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift

/-! Transport the split positive comparison to the actual varying Kan tests. -/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open DerivedHypercoverColimit HypercoverDisplayedColimit HoyoisLocalizedComparison HoyoisFullDHI
open LocalModelStructure StrictHypercoverMapping

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

attribute [local instance] kanQuillenModelCategory

/-- An original split positive comparison supplies the positive groups of
each exact full-DHI composite in the varying test criterion. -/
theorem nativePositiveKanTests_of_splitPositive {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {X : C}
    (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (dM : letI := M; FunctorialFactorizationData
      (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hPositive : ∀ K : KanCat.{u}, NativeSplitPositiveAt M dM hMcof hMw (X := X) K) :
    NativePositiveKanTests J (X := X) M dM hMcof hMw := by
  intro K q hq hc e he B b hb g hg
  let s := boundedCoefficientIdentification J X K
  obtain ⟨_, e₀, _, he₀, _, _, r, hr, hd, d, hD, _, hFactor⟩ :=
    exists_originalFullSplitComparison J X K (comparisonCylinder M dM hMcof hMw K) s hq hc
  have heClass : homMk e = (fullToSplitColimitIso J X K s hq hc hr hd).hom ≫ homMk d :=
    (he.trans he₀.symm).trans hFactor
  let U := homotopyCategoryULiftUp.{u + 2} spaces.{u} ⋙ mapHomotopyCategory spacesValueUniverseLift.{u}
  have hLift : U.map (homMk e) = homMk ((edgeULiftUp e).map spacesValueUniverseLift.{u}) := by
    rw [Functor.comp_map, homotopyCategoryULiftUp_map, mapHomotopyCategory_map_homMk]
  have hClass : homMk g = U.map ((fullToSplitColimitIso J X K s hq hc hr hd).hom ≫ homMk d) ≫
      homMk b := by
    rw [← heClass, hLift, homMk_comp_homMk hg]
  obtain ⟨j, hj⟩ := nativeGlobalSections_eq_fullSplitMate M dM hMcof hMw K hq hc hr hd d hD hClass
  exact nativeGlobalSections_positiveBasedBijective_of_splitPositive M dM hMcof hMw K j hb hj (hPositive K)

/-- The Book's varying shape comparison uses the original split positive
comparisons at the canonical model and reflector choices of the site. -/
theorem boundedActualProComparison_isIso_of_site_splitPositive {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X) :
    let D := fixedGlobalSectionsSiteData J
    (∀ K : KanCat.{u}, NativeSplitPositiveAt D.M D.dM D.hMcof D.hMw (X := X) K) →
      IsIso (homMk (boundedActualProComparison J hX D.a D.L D.ha D.hL D.haLex D.hLLex)) := by
  dsimp only
  intro hPositive
  let D := fixedGlobalSectionsSiteData J
  exact boundedActualProComparison_isIso_of_site_positiveKanTests J hX
    (nativePositiveKanTests_of_splitPositive J D.M D.dM D.hMcof D.hMw hPositive)

end HigherToposTheory.HoyoisTestSpaceNaturality
