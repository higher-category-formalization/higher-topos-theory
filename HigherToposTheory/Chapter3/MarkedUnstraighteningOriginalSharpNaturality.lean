module

public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalScalarNaturality
public import HigherToposTheory.Chapter3.MarkedMappingFunctoriality
public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpRestriction
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalScalarNaturality
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalScalarRestriction
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory SSet
open scoped MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {S : SSet.{u}}

/-- Postcomposition on the original marked slice sharp mapping space. -/
def sharpMapOverPostcomp (X : MarkedSSetOver S) {Y Z : MarkedSSetOver S} (g : Y ⟶ Z) :
    (sharpMapOver X Y : SSet.{u}) ⟶ (sharpMapOver X Z : SSet.{u}) :=
  markedCoreMap (markedMapOverPostcomp X g)

private theorem sharpMapOverEquiv_postcomp (X : MarkedSSetOver S) {Y Z : MarkedSSetOver S} (g : Y ⟶ Z)
    {K : SSet.{u}} (t : K ⟶ (sharpMapOver X Y : SSet.{u})) :
    (sharpMapOverEquiv K X Z (t ≫ sharpMapOverPostcomp X g)).val = (sharpMapOverEquiv K X Y t).val ≫ g.left := by
  rw [sharpMapOverPostcomp, sharpMapOverEquiv_apply_coe, sharpMapOverEquiv_apply_coe t,
    sharpHomEquivMarkedCore_symm_comp_map, markedMapOverEquiv_comp_postcomp, Category.assoc]

/-- The original unstraightening sharp map commutes with precomposition
in the original marked diagram and marked slice. -/
theorem originalSharpEnd_precomp
    {F F' G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)} (f : F' ⟶ F) :
    markedSharpEndPrecomp f G ≫ coherentMarkedUnstraighteningOriginalSharpEnd F' G =
    coherentMarkedUnstraighteningOriginalSharpEnd F G ≫
      sharpMapOverPrecomp ((coherentMarkedUnstraighteningFunctor (𝟙 _)).map f)
        ((coherentMarkedUnstraighteningFunctor (𝟙 _)).obj G) := by
  let K := markedSharpDiagramEnd F G
  let W := sharp.obj K
  let U := markedUn (S := S)
  let e := sharpMapOverEquiv K (U.obj F') (U.obj G)
  let g := markedSharpEndPrecomp f G
  let t := coherentMarkedUnstraighteningOriginalSharpEnd F G
  let a := markedSharpEndFamilies F G K (𝟙 K)
  apply e.injective
  apply Subtype.ext
  have h₁ : markedSharpEndFamilies F' G K g = markedScalarMap W f ≫ a := by
    simpa only [Category.id_comp] using markedSharpEndFamilies_precomp f G (𝟙 K)
  have h₂ : (sharpMapOverEquiv K (U.obj F) (U.obj G) t).val =
      (unstraighteningScalarFamily W a).left := by
    simpa only [Category.id_comp] using originalSharpEnd_scalarFamily F G (𝟙 K)
  have h₃ : (e (g ≫ coherentMarkedUnstraighteningOriginalSharpEnd F' G)).val =
      (unstraighteningScalarFamily W (markedScalarMap W f ≫ a)).left :=
    (originalSharpEnd_scalarFamily F' G g).trans
      (congrArg (fun a' ↦ (unstraighteningScalarFamily W a').left) h₁)
  have h₄ : (unstraighteningScalarFamily W (markedScalarMap W f ≫ a)).left =
      W ◁ (U.map f).left ≫ (unstraighteningScalarFamily W a).left :=
    congrArg Over.Hom.left (unstraighteningScalarFamily_precomp W f a)
  exact h₃.trans (h₄.trans ((sharpMapOverEquiv_precomp (U.map f) (U.obj G) t).trans
    (congrArg (W ◁ (U.map f).left ≫ ·) h₂)).symm)

/-- The original unstraightening sharp map commutes with postcomposition
in the original marked diagram and marked slice. -/
theorem originalSharpEnd_postcomp
    {F G G' : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)} (g : G ⟶ G') :
    markedSharpEndPostcomp F g ≫ coherentMarkedUnstraighteningOriginalSharpEnd F G' =
    coherentMarkedUnstraighteningOriginalSharpEnd F G ≫
      sharpMapOverPostcomp ((coherentMarkedUnstraighteningFunctor (𝟙 _)).obj F)
        ((coherentMarkedUnstraighteningFunctor (𝟙 _)).map g) := by
  let K := markedSharpDiagramEnd F G
  let W := sharp.obj K
  let U := markedUn (S := S)
  let e := sharpMapOverEquiv K (U.obj F) (U.obj G')
  let m := markedSharpEndPostcomp F g
  let t := coherentMarkedUnstraighteningOriginalSharpEnd F G
  let a := markedSharpEndFamilies F G K (𝟙 K)
  apply e.injective
  apply Subtype.ext
  have h₁ : markedSharpEndFamilies F G' K m = a ≫ g := by
    simpa only [Category.id_comp] using markedSharpEndFamilies_postcomp F g (𝟙 K)
  have h₂ : (sharpMapOverEquiv K (U.obj F) (U.obj G) t).val =
      (unstraighteningScalarFamily W a).left := by
    simpa only [Category.id_comp] using originalSharpEnd_scalarFamily F G (𝟙 K)
  have h₃ : (e (m ≫ coherentMarkedUnstraighteningOriginalSharpEnd F G')).val =
      (unstraighteningScalarFamily W (a ≫ g)).left :=
    (originalSharpEnd_scalarFamily F G' m).trans
      (congrArg (fun a' ↦ (unstraighteningScalarFamily W a').left) h₁)
  have h₄ : (unstraighteningScalarFamily W (a ≫ g)).left =
      (unstraighteningScalarFamily W a).left ≫ (U.map g).left :=
    congrArg Over.Hom.left (unstraighteningScalarFamily_postcomp W a g)
  exact h₃.trans (h₄.trans ((sharpMapOverEquiv_postcomp (U.obj F) (U.map g) t).trans
    (congrArg (· ≫ (U.map g).left) h₂)).symm)

end
end HigherToposTheory
