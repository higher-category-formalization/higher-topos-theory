module

public import HigherToposTheory.Chapter7.WielandStageDiagram

/-!
# A comparison map to the Wieland tower limit

The comparison maps have a common source. Their equations along the successive
stage links suffice to give a cone over the whole inverse sequence.
-/

public section

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.JointTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- Lift compatible pointed comparisons with the geometric stages to the limit. -/
theorem exists_cone_map {M : UnstableModule} {t : ℕ} {Z : SSet.{0}} (z : Z _⦋0⦌)
    (S : ∀ s, GeometricStage M t s) (L : ∀ s, StageLink (S s) (S (s + 1)))
    (g : ∀ s, PMap z (S s).x) (hg : ∀ s, (g (s + 1)).map ≫ (L s).p = (g s).map) :
    ∃ f : Z ⟶ limit (stageDiagram S L),
      ∀ s, f ≫ limit.π (stageDiagram S L) (Opposite.op s) = (g s).map := by
  let c : Cone (stageDiagram S L) :=
    { pt := Z
      π := NatTrans.ofOpSequence (fun s => (g s).map) (fun s => by
        rw [stageDiagram_map]
        exact (Category.id_comp (g s).map).trans (hg s).symm) }
  exact ⟨limit.lift _ c, fun s => limit.lift_π c (Opposite.op s)⟩

end HigherToposTheory.WielandTower.JointTower
