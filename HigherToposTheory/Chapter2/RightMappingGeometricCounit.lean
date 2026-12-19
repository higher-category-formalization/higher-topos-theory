module

public import HigherToposTheory.Chapter1.RealizedKanComparison
public import HigherToposTheory.Chapter2.RightMappingComparison
public import LeanFormalizations.Quasicategories.KanProjectionCounit
import LeanFormalizations.Quasicategories.RightMappingTranspose

/-!
# The geometric projection and counit of Q-realization

For the Book's coherent realization, the actual forward Hom weight of the
collapsed cone is naturally the quotient of subdivision. Its projection is
induced by maximum of the vertices. These are the weights and maps of
[HTT Proposition 2.2.2.7, pp. 76–77](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=94)
and [Corollary 2.2.2.10, p. 77](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=95).
The pinned shared Kan homotopy results become assertions about the actual
geometric weak equivalences by the ordinary Kan comparison.
-/

public section

open CategoryTheory Limits Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory
noncomputable section

private abbrev qOrdinals :
    SSet.stdSimplex.{u} ⋙ coherentRealization.{u} ≅ CoherentWeight.ordinals.{u} :=
  coherentRealizationStdSimplexIso

/-- The actual Book realization preserves the defining collapsed-cone pushout
after evaluation at every simplicial degree. -/
theorem coherentRightMapping_preserves : CoherentWeight.Preserves coherentRealization.{u} := by
  intro n d
  have h : CoherentWeight.degree.{u} d =
      degreewiseCategories.{u} ⋙ (evaluation SimplexCategoryᵒᵖ Cat.{u, u}).obj (op ⦋d⦌) := rfl
  rw [h]
  infer_instance

/-- The actual Book coherent weight of Q-realization is the cosimplicial
subdivision quotient. -/
def coherentRightMappingWeightIso :
    rightMappingCoherentWeight coherentRealization.{u} coherentRealizationObjectsIso ≅
      subdivisionCollapseQuotient.{u} :=
  rightMappingCoherentWeightIso coherentRealizationObjectsIso qOrdinals coherentRightMapping_preserves

/-- The actual projection from Book Q-realization to its argument. -/
def coherentRightMappingProjection : rightMappingRealization.{u} ⟶ 𝟭 SSet.{u} :=
  LeanFormalizations.Quasicategories.rightMappingRealizationProjection
    coherentRealizationObjectsIso qOrdinals coherentRightMapping_preserves

theorem coherentRightMappingProjection_eq :
    coherentRightMappingProjection.{u} = rightMappingRealizationProjection
      coherentRealizationObjectsIso coherentRealizationStdSimplexIso coherentRightMapping_preserves := by
  rfl

/-- On each subdivided generator the actual projection takes maxima and applies
the indexing simplex. -/
theorem coherentRightMappingProjection_generator {d : SimplexCategory} {X : SSet.{u}}
    (a : SSet.stdSimplex.obj d ⟶ X) :
    subdivisionCollapseQuotientMap.app d ≫ coherentRightMappingWeightIso.inv.app d ≫
      (rightMappingRealizationStdSimplexIso coherentRealization coherentRealizationObjectsIso).inv.app d ≫
      rightMappingRealization.map a ≫ coherentRightMappingProjection.app X =
      subdivisionLastVertex.app d ≫ a := by
  let p := rightMappingCoherentWeightProjection coherentRealizationObjectsIso qOrdinals coherentRightMapping_preserves
  calc
    _ = subdivisionCollapseQuotientMap.app d ≫ coherentRightMappingWeightIso.inv.app d ≫ p.app d ≫ a :=
      congrArg (fun f => subdivisionCollapseQuotientMap.app d ≫ coherentRightMappingWeightIso.inv.app d ≫ f)
        (rightMappingRealizationProjection_generator coherentRealizationObjectsIso qOrdinals coherentRightMapping_preserves a)
    _ = _ := by
      have h := NatTrans.congr_app
        (rightMappingCoherentWeightProjection_subdivision coherentRealizationObjectsIso qOrdinals coherentRightMapping_preserves) d
      simpa only [coherentRightMappingWeightIso, p, NatTrans.comp_app, Category.assoc] using
        congrArg (· ≫ a) h

/-- The actual Q-realization projection is invertible in the Kan homotopy category. -/
theorem isIso_map_coherentRightMappingProjection (X : SSet.{u}) :
    IsIso (toKanHomotopyCategory.map (coherentRightMappingProjection.app X)) :=
  isIso_map_rightMappingRealizationProjection coherentRealizationObjectsIso qOrdinals
    coherentRightMapping_preserves X

/-- HTT Proposition 2.2.2.7. Projection from actual Q-realization is a geometric
weak equivalence on every simplicial set. -/
theorem coherentRightMappingProjection_geometricWeakEquivalence (X : SSet.{u}) :
    simplicialGeometricWeakEquivalences (coherentRightMappingProjection.app X) :=
  simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _
    (isIso_map_coherentRightMappingProjection X)

/-- The Q-realization and Q-singular adjunction of the actual Book coherent
right mapping weight. -/
abbrev coherentRightMappingAdjunction :
    rightMappingRealization.{u} ⊣ rightMappingSingular coherentRealizationObjectsIso :=
  rightMappingAdjunction coherentRealizationObjectsIso

/-- The actual Book Q-counit evaluates the singular simplex indexing a generator. -/
theorem coherentRightMappingCounit_generator {X : SSet.{u}} {d : SimplexCategory}
    (a : ((rightMappingSingular coherentRealizationObjectsIso).obj X).obj (op d)) :
    (rightMappingRealizationStdSimplexIso coherentRealization coherentRealizationObjectsIso).inv.app d ≫
      rightMappingRealization.map (SSet.yonedaEquiv.symm a) ≫ coherentRightMappingAdjunction.counit.app X =
      rightMappingSingularSimplexEquiv coherentRealizationObjectsIso X d a :=
  rightMappingAdjunction_counit_generator coherentRealizationObjectsIso a

/-- HTT Corollary 2.2.2.10. The actual Q-counit is a geometric weak equivalence
on every Kan target. -/
theorem coherentRightMappingCounit_geometricWeakEquivalence (X : SSet.{u}) [X.KanComplex] :
    simplicialGeometricWeakEquivalences (coherentRightMappingAdjunction.counit.app X) :=
  simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _
    (isIso_map_rightMappingRealizationCounit coherentRealizationObjectsIso qOrdinals coherentRightMapping_preserves X)

end
end HigherToposTheory
