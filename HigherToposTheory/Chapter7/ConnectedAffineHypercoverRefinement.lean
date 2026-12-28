module

public import HigherToposTheory.Chapter7.ConnectedAffineEtaleBasis
public import HigherToposTheory.Chapter7.ChartRestrictedSplitResolution
public import HigherToposTheory.Chapter7.EtaleSplitComponentComparison

/-!
# Connected affine refinements of the original split étale hypercovers

On the original small finite-limit site of a locally Noetherian scheme, resolve the original
split hypercover using the cover-dense connected affine charts in all degrees. The chart
presentation also suffices for invertibility of the existing scheme component comparison.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite

open HypercoverIndex HypercoverInitiality HypercoverFiniteRefinement
open EtaleSchemeComponents StrictLocalLifting SplitHypercoverResolution.ChartRestricted

universe u

variable (X : Scheme.{u})

/-- A split hypercover whose levels are coproducts of connected affine chart representables. -/
@[expose]
def IsConnectedAffineHypercover (a : SplitEtaleIndex X) : Prop :=
  ChartGenerated (connectedAffine X) a.obj.left

/-- Over a locally Noetherian base, the chosen original split étale hypercover receives a
strict local acyclic refinement by connected affine charts in every degree. -/
theorem exists_connectedAffine_refinement [IsLocallyNoetherian X] (a : SplitEtaleIndex X) :
    ∃ (b : SplitEtaleIndex X) (r : b ⟶ a),
      IsConnectedAffineHypercover X b ∧ StrictLocalAcyclic (topology X) r.hom.left :=
  exists_chartGenerated_refinement (connectedAffine X) (topology X) a

set_option backward.isDefEq.respectTransparency false in
/-- A connected affine chart presentation of a level suffices for the actual component
comparison, independently of the presentation chosen by the formal stage functor. -/
theorem isIso_splitComponentsToPresheaf_of_connectedAffine (a : SplitEtaleIndex X)
    (ha : IsConnectedAffineHypercover X a) : IsIso ((splitComponentsToPresheaf X).app a) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro n
  have h : IsIso (((splitComponentsToLabels X).app a).app n) := by
    let A := ((formalStages (topology X) (⊤_ (Site X))).obj a).obj n
    let eA := ((formalStagesYonedaIso (topology X) (⊤_ (Site X))).app a).app n
    have hB : ∃ (B : FormalCoproduct.{u} (Site X)),
        (∀ i, ConnectedSpace ((inclusion X).obj (B.obj i)).left) ∧
        Nonempty (((splitLevels (topology X) (⊤_ (Site X))).obj a).obj n ≅ FormalCoproduct.yoneda.obj B) := by
      obtain ⟨⟨m⟩⟩ := n
      obtain ⟨I, U, ⟨e⟩⟩ := (show ChartGenerated (connectedAffine X) a.obj.left from ha) m
      exact ⟨⟨I, fun i ↦ (U i).obj⟩, fun i ↦ (U i).property.2, ⟨e⟩⟩
    obtain ⟨B, hB, ⟨eB⟩⟩ := hB
    let e : A ≅ B := formalYonedaFullyFaithful.preimageIso (eA ≪≫ eB)
    have : IsIso ((componentToLabel X).app B) :=
      (isIso_iff_bijective _).2 (componentToLabel_bijective X B hB)
    have he : IsIso ((componentToLabel X).app A ≫ labels.map e.hom) :=
      (componentToLabel X).naturality e.hom ▸
        (inferInstance : IsIso (((realize X ⋙ components X).map e.hom) ≫ (componentToLabel X).app B))
    exact IsIso.of_isIso_comp_right ((componentToLabel X).app A) (labels.map e.hom)
  change IsIso (((splitComponentsToLabels X).app a).app n ≫
    ((splitLabelRealization X).diagramIso.inv.app a).app n)
  infer_instance

end HigherToposTheory.SmallEtaleLimitSite
