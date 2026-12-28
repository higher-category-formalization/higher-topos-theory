module
import all HigherToposTheory.Chapter7.ClassicalEtaleRestrictedSourceAction

/-! Recover the original action from the projected interval alone. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality SliceClassification

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000


private theorem intervalApex_unique {T : SSet.{u + 1}} [T.Quasicategory]
    {q r : simplicialRightCone T ⟶ spaces.{u}} (hq : IsColimitDiagram q)
    (H G : SSet.Homotopy q r)
    (h : coefficientInterval H ≫ (MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app spaces.{u} =
      coefficientInterval G ≫ (MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app spaces.{u}) :
    spacesπ₀.map (coneCoefficientAtApex H) = spacesπ₀.map (coneCoefficientAtApex G) := by
  rw [coefficientInterval_pre, coefficientInterval_pre] at h
  let i := simplicialRightConeDiagram.app T
  have he : natTransEdge (homotopyPrecomp i H) = natTransEdge (homotopyPrecomp i G) := by
    apply Edge.ext
    exact SSet.yonedaEquiv.symm.injective h
  exact (apexComponentsMap_of_coneHomotopy (T := T) hq H).symm.trans
    ((congrArg (fun e ↦ apexComponentsMap (T := T) (r := r) hq (HomotopyCategory.homMk e)) he).trans
      (apexComponentsMap_of_coneHomotopy (T := T) hq G))

variable (X : Scheme.{u}) [IsLocallyNoetherian X] {Y Z : KanCat.{u}}
  {A : SSet.{u + 2}} [A.Quasicategory] (i : A ⟶ D X)

private abbrev restrictedCone (W : KanCat.{u}) :=
  simplicialRightConeFunctor.map i ≫ source X W

private abbrev eraseCone (T : SSet.{u + 2}) :=
  (MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app spaces.{u + 1}

private theorem jointInterval_action (hi : IsCofinal i) (f : Y ⟶ Z)
    (H : SSet.Homotopy (restrictedCone X i Y) (restrictedCone X i Z))
    (hb : coefficientInterval H ≫ eraseCone A =
      (liftedStrictCoefficient f ≫ literalBoundedMappingClassifier (topology X)
        (terminalIsTerminal (C := Site X))) ≫ (MonoidalClosed.pre i).app spaces.{u + 1})
    (hp : (MonoidalClosed.pre (simplicialRightConeFunctor.map i)).app spaces.{u + 1} ≫ eraseCone A =
      eraseCone (D X) ≫ (MonoidalClosed.pre i).app spaces.{u + 1}) :
    spacesπ₀.map (coneCoefficientAtApex H) ≫ (restrictedSourceIso X i Z).hom =
      (restrictedSourceIso X i Y).hom ≫ sourceApexMap X f := by
  let J := topology X
  let hx := terminalIsTerminal (C := Site X)
  let k := liftedStrictCoefficient f
  obtain ⟨R, hR, hv⟩ := exists_coefficientSourceFamily J hx
  obtain ⟨G, hG, hc⟩ := coefficientSourceInterval_readback J hx f (k ≫ R)
    (by rw [Category.assoc, hR]) (fun b W e ↦
      (congrArg (fun v ↦ R.app (op ⦋0⦌) v) e).trans (hv W))
  have hq : IsColimitDiagram (restrictedCone X i Y) :=
    (isColimitDiagram_restrict_iff hi (source X Y)).1 (boundedSourceCone_isColimit Y)
  have he := intervalApex_unique (T := A) hq H (homotopyPrecomp (simplicialRightConeFunctor.map i) G)
  refine (congrArg (· ≫ (restrictedSourceIso X i Z).hom) (he ?_)).trans
    (restrictedSource_action X i f G hc)
  rw [← coefficientInterval_pre, Category.assoc, hp, ← Category.assoc, hG]
  exact hb.trans (by rw [Category.assoc k R, hR])

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
