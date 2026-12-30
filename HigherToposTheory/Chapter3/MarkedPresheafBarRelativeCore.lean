module

public import HigherToposTheory.Chapter3.MarkedPresheafCoreDiagram
public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChainEquiv
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedDegree
public import HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientMarks
import all HigherToposTheory.Chapter3.MarkedPresheafCoreDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedDegree
import all HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientMarks
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedPresheafPointwiseLimits
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory Limits
  MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  (F : MarkedSimplicialPresheafDiagram D) (x : D) (n : ℕ)

/-- The original final coefficient of an extended horizontal summand.
In particular the first Hom is still taken freely in the whole label. -/
def markedExtendedBarFinalValue (b : Fin (n + 1) → B) :
    markedExtendedBarCoefficient i F x n b ⟶ F.value (i.obj (b (Fin.last n))) :=
  snd _ (markedBarChain ((restrict i).obj F) n b) ≫
    markedBarChainFinalValue ((restrict i).obj F) n b

/-- In the actual extended summand the coefficient carries all the
marking information, since all its connector and label factors are sharp. -/
theorem markedExtendedBarCoefficient_mem_iff (b : Fin (n + 1) → B)
    (e : (Δ[1] : SSet.{u}) ⟶ (markedExtendedBarCoefficient i F x n b).obj) :
    e ∈ (markedExtendedBarCoefficient i F x n b).marked ↔
      e ≫ (markedExtendedBarFinalValue i F x n b).hom ∈ (F.value (i.obj (b (Fin.last n)))).marked := by
  let H := sharp.obj (x ⟶[SSet.{u}] i.obj (b 0))
  let V := markedBarChain ((restrict i).obj F) n b
  change (e ≫ (fst H V).hom ∈ H.marked ∧ e ≫ (snd H V).hom ∈ V.marked) ↔
    e ≫ ((snd H V) ≫ markedBarChainFinalValue ((restrict i).obj F) n b).hom ∈ _
  rw [MarkedSSet.comp_hom, ← Category.assoc]
  exact (and_iff_right (show e ≫ (fst H V).hom ∈ H.marked from trivial)).trans
    (markedBarChain_mem_iff ((restrict i).obj F) n b (e ≫ (snd H V).hom))

/-- A simplex of an actual extended summand is in the marked core
exactly when its final coefficient is in the corresponding original core. -/
theorem markedExtendedBarCoefficient_mem_core_iff (b : Fin (n + 1) → B) (d : SimplexCategoryᵒᵖ)
    (a : (markedExtendedBarCoefficient i F x n b).obj.obj d) :
    a ∈ (markedCore (markedExtendedBarCoefficient i F x n b)).obj d ↔
      (markedExtendedBarFinalValue i F x n b).hom.app d a ∈
        (markedCore (F.value (i.obj (b (Fin.last n))))).obj d := by
  rw [mem_markedCore_iff, mem_markedCore_iff]
  refine forall_congr' fun k ↦ (markedExtendedBarCoefficient_mem_iff i F x n b _).trans ?_
  rw [SSet.yonedaEquiv_symm_comp, ← NatTrans.naturality_apply]

/-- A relative bar word with core coefficients is precisely the same
original word whose final original coefficient lies in its marked core. -/
def markedBarRelativeCoreChainEquiv (d : SimplexCategoryᵒᵖ) :
    MarkedBarRelativeChain i (markedCoreDiagram F) x d n ≃
      {c : MarkedBarRelativeChain i F x d n //
        c.2.2 ∈ (markedCore (F.value (i.obj (c.1.obj (Fin.last n))))).obj d} where
  toFun c := ⟨⟨c.1, c.2.1, c.2.2.val⟩, c.2.2.property⟩
  invFun c := ⟨c.val.1, c.val.2.1, ⟨c.val.2.2, c.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The relative core comparison does not change the original relabeling of the word. -/
theorem markedBarRelativeCoreChainEquiv_toFull_labels (d : SimplexCategoryᵒᵖ)
    (c : MarkedBarRelativeChain i (markedCoreDiagram F) x d n) :
    ((markedBarRelativeCoreChainEquiv i F x n d c).val).toFull.1 = c.toFull.1 := by
  rfl

/-- The relative core comparison retains the unrestricted initial Hom simplex. -/
theorem markedBarRelativeCoreChainEquiv_toFull_connector (d : SimplexCategoryᵒᵖ)
    (c : MarkedBarRelativeChain i (markedCoreDiagram F) x d n) :
    HEq ((markedBarRelativeCoreChainEquiv i F x n d c).val).toFull.2.1 c.toFull.2.1 := by
  rfl

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
