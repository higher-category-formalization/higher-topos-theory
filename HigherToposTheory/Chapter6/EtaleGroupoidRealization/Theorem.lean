module

public import HigherToposTheory.Chapter6.EtaleGroupoidRealization.SmallColimits
import HigherToposTheory.Chapter6.EtaleGroupoidResolution.Theorem

/-! # Small colimits of étale geometric morphisms

The sheaf data for HTT Lemma 6.3.5.15 supply the groupoid resolution used
in step (b″) of Theorem 6.3.5.13. The small-colimit assembly also identifies
every leg of the given ambient colimit as étale.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory.EtaleGroupoidResolution
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleColimitEdgeDetection

/-- **HTT Theorem 6.3.5.13**, pp. 623–626. The ∞-category of ∞-topoi and
étale geometric morphisms admits small colimits, and the inclusion into
`RTop` preserves small colimits. -/
public theorem etaleSmallColimits :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 2} (rTopEt.{u} : SSet.{u + 2}) ∧
    PresheafAmbient.PreservesSmallColimits.{u, u + 2} rTopEt.{u}.ι := by
  have h := etaleSmallColimits_of_sheafInputs etaleSheafInputs.{u}
  exact ⟨h.1, h.2.1⟩

/-- **HTT Remark 6.3.5.2(c)**, p. 617, for small diagrams. Every leg of
a colimit in `RTop` of a small diagram in `RTop^ét` is étale. -/
public theorem colimitLeg_mem_rTopEt
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (p : K ⟶ (rTopEt.{u} : SSet.{u + 2}))
    (q₀ : simplicialRightCone K ⟶ (rTop.{u} : SSet.{u + 2}))
    (hBase : simplicialRightConeDiagram.app K ≫ q₀ = p ≫ rTopEt.{u}.ι)
    (hCol : IsColimitDiagram q₀)
    (k : K _⦋0⦌) :
    (colimitConeLeg (q₀ : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ _) k).edge ∈
      rTopEt.{u}.obj (op ⦋1⦌) :=
  (etaleSmallColimits_of_sheafInputs etaleSheafInputs.{u}).2.2 p q₀ hBase hCol k

end HigherToposTheory.EtaleColimitEdgeDetection
