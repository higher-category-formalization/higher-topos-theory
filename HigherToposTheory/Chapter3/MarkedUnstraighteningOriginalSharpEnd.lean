module

public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpScalarComparison
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {S : SSet.{u}}
local notation "D" => MarkedSimplicialPresheafDiagram (coherentRealization.obj S)

local instance : HasLimitsOfShape (Discrete WalkingPair) D := hasLimitsOfShape_of_markedValues

private theorem scalarMap_fst (A : MarkedSSet.{u}) {F G : D} (f : F ⟶ G) :
    markedScalarMap A f ≫ markedScalarDiagramFst G A = markedScalarDiagramFst F A := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change E.map (_ ≫ _) = E.map _
  rw [E.map_comp]
  change component (markedScalarMap A f) x ≫ component (markedScalarDiagramFst G A) x =
    component (markedScalarDiagramFst F A) x
  rw [markedScalarMap_component, markedScalarDiagramFst_component, markedScalarDiagramFst_component]
  exact whiskerLeft_fst _ _

private theorem scalarMap_snd (A : MarkedSSet.{u}) {F G : D} (f : F ⟶ G) :
    markedScalarMap A f ≫ markedScalarDiagramProjection A G = markedScalarDiagramProjection A F ≫ f := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change E.map (_ ≫ _) = E.map (_ ≫ _)
  rw [E.map_comp, E.map_comp]
  change component (markedScalarMap A f) x ≫ component (markedScalarDiagramProjection A G) x =
    component (markedScalarDiagramProjection A F) x ≫ component f x
  rw [markedScalarMap_component, markedScalarDiagramProjection_component, markedScalarDiagramProjection_component]
  exact whiskerLeft_snd _ _

private theorem scalarConstantProductIso_coeff (A : MarkedSSet.{u}) {F G : D} (f : F ⟶ G) :
    markedScalarMap A f ≫ (scalarConstantProductIso A G).hom =
      (scalarConstantProductIso A F).hom ≫ Limits.prod.map (𝟙 _) f := by
  apply Limits.prod.hom_ext
  · simp only [Category.assoc, scalarConstantProductIso_fst, Limits.prod.map_fst, Category.comp_id]
    exact scalarMap_fst A f
  · simp only [Category.assoc, scalarConstantProductIso_snd, Limits.prod.map_snd]
    rw [← Category.assoc (scalarConstantProductIso A F).hom, scalarConstantProductIso_snd]
    exact scalarMap_snd A f

private theorem markedOriginalSharpScalarIso_coeff (A : MarkedSSet.{u}) {F G : D} (f : F ⟶ G) :
    markedScalarMap A f ≫ (markedOriginalSharpScalarIso A G).hom =
      (markedOriginalSharpScalarIso A F).hom ≫ Limits.prod.map (𝟙 _) f := by
  let e (Y : D) := (scalarConstantProductIso A Y).hom
  let v := (constantParameterIso (S := S) A).hom
  change markedScalarMap A f ≫ e G ≫ Limits.prod.map v (𝟙 G) =
    (e F ≫ Limits.prod.map v (𝟙 F)) ≫ Limits.prod.map (𝟙 _) f
  rw [← Category.assoc, scalarConstantProductIso_coeff, Category.assoc,
    Limits.prod.map_swap f v, Category.assoc]

/-- The actual marked unstraightening map on strict sharp mapping ends
is the marked sharp adjunction map after the original counit. -/
def coherentMarkedUnstraighteningOriginalSharpEnd (F G : D) :
    markedSharpDiagramEnd F G ⟶
      (sharpMapOver ((coherentMarkedUnstraighteningFunctor (𝟙 _)).obj F)
        ((coherentMarkedUnstraighteningFunctor (𝟙 _)).obj G) : SSet.{u}) :=
  markedSharpEndPrecomp ((markedAdj (S := S)).counit.app F) G ≫
    markedOriginalSharpAdjunctionMap ((markedUn (S := S)).obj F) G

/-- For every actual simplicial parameter the strict sharp-end map
recovers the original marked unstraightened family. -/
theorem coherentMarkedUnstraighteningOriginalSharpEnd_parameter
    (F G : D) {K : SSet.{u}} (t : K ⟶ markedSharpDiagramEnd F G) :
    (sharpMapOverEquiv K ((coherentMarkedUnstraighteningFunctor (𝟙 _)).obj F)
      ((coherentMarkedUnstraighteningFunctor (𝟙 _)).obj G)
      (t ≫ coherentMarkedUnstraighteningOriginalSharpEnd F G)).val =
    (markedUnstraighteningSharpFamily
      ((markedOriginalSharpScalarIso (sharp.obj K) F).inv ≫ markedSharpEndFamilies F G K t)).left := by
  let X := (markedUn (S := S)).obj F
  let Y := (markedSt (S := S)).obj X
  let A := sharp.obj K
  let E := markedAdj (S := S)
  let f := E.counit.app F
  let α := markedOriginalSharpScalarIso A Y
  let β := markedOriginalSharpScalarIso A F
  let m := markedScalarMap A f
  let n := Limits.prod.map (𝟙 (markedConstantParameter S A)) f
  let z := markedSharpEndFamilies F G K t
  let c := markedStraighteningTensorComparison A X
  have hn : m ≫ β.hom = α.hom ≫ n := markedOriginalSharpScalarIso_coeff A f
  have h : α.inv ≫ m = n ≫ β.inv := by
    apply (cancel_mono β.hom).1
    rw [Category.assoc, hn, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let u := markedSharpEndPrecomp f G
  change (sharpMapOverEquiv K X _ (t ≫ (u ≫ markedOriginalSharpAdjunctionMap X G))).val = _
  rw [← Category.assoc, markedOriginalSharpAdjunctionMap_parameter, originalSharpAdjunctionParameter_underlying,
    markedSharpEndFamilies_precomp]
  change (E.homEquiv _ _ (c ≫ α.inv ≫ m ≫ z)).left =
    (E.homEquiv _ _ (c ≫ n ≫ β.inv ≫ z)).left
  rw [← Category.assoc α.inv, h, Category.assoc]

end
end HigherToposTheory
