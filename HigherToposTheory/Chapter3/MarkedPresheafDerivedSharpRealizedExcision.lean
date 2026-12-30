module

public import HigherToposTheory.Chapter3.MarkedPresheafDerivedSharpExcision

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The actual coherent realization of a map over the original base,
as a map in the corresponding label slice. -/
def coherentRealizationLabelOverMap {X Y P : SSet.{u}} {a : X ⟶ P} {b : Y ⟶ P}
    (k : X ⟶ Y) (w : k ≫ b = a) :
    Over.mk (coherentRealization.map a) ⟶ Over.mk (coherentRealization.map b) :=
  Over.homMk (coherentRealization.map k)
    ((coherentRealization.map_comp k b).symm.trans (congrArg coherentRealization.map w))

variable {A B C P : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {l : B ⟶ P} {r : C ⟶ P}

/-- Coherent realization carries an attachment to the actual pushout
in the label slice over the realized base. -/
theorem isPushout_coherentRealizationLabelOverMap (sq : IsPushout f g l r) :
    IsPushout (coherentRealizationLabelOverMap (a := f ≫ l) f rfl)
      (coherentRealizationLabelOverMap (a := f ≫ l) g sq.w.symm)
      (coherentRealizationLabelOverMap (b := 𝟙 P) l (Category.comp_id l))
      (coherentRealizationLabelOverMap (b := 𝟙 P) r (Category.comp_id r)) := by
  let L := coherentRealization.{u}
  let : L.IsLeftAdjoint := coherentRealizationAdjunction.isLeftAdjoint
  let h := sq.map L
  exact IsPushout.of_map (Over.forget (L.obj P))
    (Over.OverMorphism.ext h.w) h

/-- For a simplicial set attachment along a monomorphism, the original
four relative marked fat resolutions over its coherent realization
give the homotopy Cartesian square of actual sharp mapping ends. -/
theorem isHomotopyCartesian_relativeExtendedFatSquare_of_realizedPushout [ModelCategory MarkedSSet.{u}]
    [ModelCategory (SmallSimplicialCategory.{u})]
    (hBC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} JoyalBergner.bergnerGenerators)
    [ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj P))]
    (F Z : MarkedSimplicialPresheafDiagram (coherentRealization.obj P)) [IsFibrant Z]
    (hC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u})
    (hPC : cofibrations (MarkedSimplicialPresheafDiagram (coherentRealization.obj P)) = projectiveCofibrations _)
    (hPW : weakEquivalences (MarkedSimplicialPresheafDiagram (coherentRealization.obj P)) = projectiveWeakEquivalences _)
    (hPF : fibrations (MarkedSimplicialPresheafDiagram (coherentRealization.obj P)) = projectiveFibrations _)
    (sq : IsPushout f g l r) [Mono g] :
    IsHomotopyCartesian
      (markedSharpEndPrecomp (relativeExtendedFatLabelMap F
        (coherentRealizationLabelOverMap (b := 𝟙 P) l (Category.comp_id l))) Z)
      (markedSharpEndPrecomp (relativeExtendedFatLabelMap F
        (coherentRealizationLabelOverMap (b := 𝟙 P) r (Category.comp_id r))) Z)
      (markedSharpEndPrecomp (relativeExtendedFatLabelMap F
        (coherentRealizationLabelOverMap (a := f ≫ l) f rfl)) Z)
      (markedSharpEndPrecomp (relativeExtendedFatLabelMap F
        (coherentRealizationLabelOverMap (a := f ≫ l) g sq.w.symm)) Z) := by
  have hg : weakSaturation.{u} JoyalBergner.bergnerGenerators (coherentRealization.map g) := by
    rw [← hBC, ← trivialFibrations_llp, JoyalBergner.trivialFibrations_eq_generating_rlp hBC]
    exact JoyalBergner.realization_llp_of_mono g
  exact isHomotopyCartesian_relativeExtendedFatSquare F Z hC hW hPC hPW hPF
    (isPushout_coherentRealizationLabelOverMap sq) hg

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
