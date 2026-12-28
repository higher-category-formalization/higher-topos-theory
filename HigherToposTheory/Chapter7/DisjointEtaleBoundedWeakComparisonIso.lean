module

public import HigherToposTheory.Chapter4.CofinalHomotopyCategory
public import HigherToposTheory.Chapter7.DisjointEtaleBoundedWeakComparison
public import HigherToposTheory.Chapter7.DisjointEtaleOrdinaryTestColimit
import all HigherToposTheory.Chapter7.DisjointEtaleBoundedWeakComparison
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-! The original ordinary comparison, transported along the same lifted poset
and the same component cocone as the named bounded comparison. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.HoyoisDegreeZero HigherToposTheory.HoyoisLocalizedComparison
open HigherToposTheory.HypercoverDisplayedColimit HigherToposTheory.HoyoisEquivalenceRecognition
open HigherToposTheory.CoherentHypercoverIndex HigherToposTheory.HypercoverIndex
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

set_option backward.isDefEq.respectTransparency false

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)]
variable {P : Type u} [PartialOrder P]

/-- The ordinary image of the twice-lifted cofinal poset map is final in the
homotopy category of the actual completed opposite index. -/
theorem fullOrdinaryReindex_final (i : AffineBoundedReindex K P) (hi : IsCofinal i) :
    (mapHomotopyCategory (fullOrdinaryReindex i)).Final := by
  let : (largeComparisonIndex (smallAffineTopology K) (smallAffineTerminal K)).Quasicategory :=
    liftedComparisonIndex_quasicategory
  exact ((isCofinal_cofinalLift_iff _).2
    ((isCofinal_boundedOrdinaryReindex hi).comp (coherent_small_op_cofinal (.split _ _)))).final_mapHomotopyCategory

/-- Reading the completed vertices and arrows back in the original ordinary
component category preserves the finality of the prescribed poset map. -/
theorem liftedOrdinaryClassicalIndex_final (i : AffineBoundedReindex K P) (hi : IsCofinal i) :
    (liftedOrdinaryClassicalIndex K i).Final := by
  let : (mapHomotopyCategory (fullOrdinaryReindex i)).Final := fullOrdinaryReindex_final K i hi
  exact Functor.final_comp_equivalence _ _

variable [∀ i, IsSepClosed (K i)]

private abbrev U := CategoryTheory.uliftFunctor.{u + 1, u}

private abbrev reindexedTestMap (i : AffineBoundedReindex K P) (Y : KanCat.{u}) :=
  Functor.whiskerLeft (liftedOrdinaryClassicalIndex K i)
    (Functor.whiskerRight (originalClassicalTestComparison K Y) U)

private theorem reindexedTestColimMap_isIso (i : AffineBoundedReindex K P) (hi : IsCofinal i)
    (Y : KanCat.{u}) : IsIso (colimMap (reindexedTestMap K i Y)) := by
  let F := liftedOrdinaryClassicalIndex K i
  let : F.Final := liftedOrdinaryClassicalIndex_final K i hi
  let D := originalTests K Y
  let E := classicalRepresentedTests K Y
  let α := originalClassicalTestComparison K Y
  let β := reindexedTestMap K i Y
  let d := Functor.Final.colimitIso F (D ⋙ U) ≪≫ (preservesColimitIso U D).symm
  let e := Functor.Final.colimitIso F (E ⋙ U) ≪≫ (preservesColimitIso U E).symm
  have hd (j) : colimit.ι (F ⋙ D ⋙ U) j ≫ d.hom = U.map (colimit.ι D (F.obj j)) := by
    change colimit.ι _ j ≫ (Functor.Final.colimitIso F (D ⋙ U)).hom ≫
      (preservesColimitIso U D).inv = _
    rw [Functor.Final.ι_colimitIso_hom_assoc, ι_preservesColimitIso_inv]
  have he (j) : colimit.ι (F ⋙ E ⋙ U) j ≫ e.hom = U.map (colimit.ι E (F.obj j)) := by
    change colimit.ι _ j ≫ (Functor.Final.colimitIso F (E ⋙ U)).hom ≫
      (preservesColimitIso U E).inv = _
    rw [Functor.Final.ι_colimitIso_hom_assoc, ι_preservesColimitIso_inv]
  have h : colimMap β ≫ e.hom = d.hom ≫ U.map (colimMap α) := by
    apply colimit.hom_ext
    intro j
    rw [ι_colimMap_assoc, he, reassoc_of% hd]
    change U.map (α.app (F.obj j)) ≫ U.map (colimit.ι E (F.obj j)) =
      U.map (colimit.ι D (F.obj j)) ≫ U.map (colimMap α)
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ι_colimMap]
  have h' : colimMap β = d.hom ≫ U.map (colimMap α) ≫ e.inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have : IsIso (colimMap α) := originalClassicalTestColimMap_isIso K Y
  change IsIso (colimMap β)
  rw [h']
  infer_instance

/-- The map determined by the actual component cocone legs is the reindexed
isomorphism of ordinary represented test colimits. -/
theorem ordinaryClassicalTestColimitMap_isIso (i : AffineBoundedReindex K P) (hi : IsCofinal i)
    (Y : KanCat.{u}) : IsIso (ordinaryClassicalTestColimitMap K i hi Y) := by
  let hshape := ordinaryClassicalHasColimits (P := P)
  let D := mapHomotopyCategory (colimitConeDiagram (actualOrdinaryCone i Y)) ⋙ spacesπ₀.{u + 1}
  let : HasColimit D := hshape.has_colimit D
  let : HasColimit (liftedOrdinaryClassicalIndex K i ⋙ originalTests K Y ⋙ U) :=
    hshape.has_colimit _
  let : HasColimit (liftedOrdinaryClassicalIndex K i ⋙ classicalRepresentedTests K Y ⋙ U) :=
    hshape.has_colimit _
  let hc := isColimit_spaceComponentsCocone (K := ordinaryComparisonShape P)
    (isColimitDiagram_actualOrdinaryCone hi Y)
  let t := hc.coconePointUniqueUpToIso (colimit.isColimit D)
  let α := ordinaryOriginalTestIso K i Y
  let β := reindexedTestMap K i Y
  have h : ordinaryClassicalTestColimitMap K i hi Y =
      t.hom ≫ colimMap α.inv ≫ colimMap β := by
    apply hc.hom_ext
    intro j
    change ordinaryTestSourceLeg K i Y j ≫ ordinaryClassicalTestColimitMap K i hi Y =
      ordinaryTestSourceLeg K i Y j ≫ t.hom ≫ colimMap α.inv ≫ colimMap β
    have ht : ordinaryTestSourceLeg K i Y j ≫ t.hom = colimit.ι D j :=
      hc.comp_coconePointUniqueUpToIso_hom (colimit.isColimit D) j
    calc
      _ = (α.inv.app j ≫ β.app j) ≫ colimit.ι (boundedClassicalRepresentedTests K i Y) j :=
        ordinaryClassicalTestColimitMap_leg K i hi Y j
      _ = colimit.ι D j ≫ colimMap α.inv ≫ colimMap β := by
        rw [ι_colimMap_assoc, ι_colimMap, Category.assoc]
        rfl
      _ = _ := by rw [← ht, Category.assoc]
  let : IsIso t.hom := t.isIso_hom
  let : IsIso (colimMap α.inv) := (HasColimit.isoOfNatIso α.symm).isIso_hom
  let : IsIso (colimMap β) := reindexedTestColimMap_isIso K i hi Y
  rw [h]
  infer_instance

/-- The existing comparison on the named bounded pro-space test is an
isomorphism for the original cofinal poset and every Kan coefficient. -/
theorem namedBoundedClassicalTestComparison_isIso (i : AffineBoundedReindex K P) (hi : IsCofinal i)
    (Y : KanCat.{u}) : IsIso (namedBoundedClassicalTestComparison K i hi Y) := by
  let : IsIso (ordinaryClassicalTestColimitMap K i hi Y) :=
    ordinaryClassicalTestColimitMap_isIso K i hi Y
  change IsIso ((boundedTestApexTransport K i Y).hom ≫ ordinaryClassicalTestColimitMap K i hi Y)
  infer_instance

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
