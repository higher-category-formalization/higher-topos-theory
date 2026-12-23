module

public import HigherToposTheory.Chapter3.MarkedPresheafScalarCotensor
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCotensor
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (W : MarkedSSet.{u})

local notation "D" => MarkedSimplicialPresheafDiagram B

local instance : HasLimitsOfShape WalkingParallelPair D := hasLimitsOfShape_of_markedValues

private theorem markedScalarCotensorHomEquiv_ι {F G : D} (g : (markedScalarFunctor W).obj F ⟶ G) :
    markedScalarCotensorHomEquiv W G F g ≫
        equalizer.ι (scalarCotensorSourceFace W G) (scalarCotensorTargetFace W G) =
      (scalarCotensorValueFamily W G F).symm (fun x ↦ component g x) :=
  equalizer.lift_ι _ _

private theorem markedScalarCotensorHomEquiv_naturality (F F' G : D)
    (f : F ⟶ F') (g : (markedScalarFunctor W).obj F' ⟶ G) :
    markedScalarCotensorHomEquiv W G F ((markedScalarFunctor W).map f ≫ g) =
      f ≫ markedScalarCotensorHomEquiv W G F' g := by
  apply equalizer.hom_ext
  let u := markedScalarCotensorHomEquiv W G F' g
  let ι := equalizer.ι (scalarCotensorSourceFace W G) (scalarCotensorTargetFace W G)
  have hu : u ≫ ι = (scalarCotensorValueFamily W G F').symm (fun x ↦ component g x) :=
    markedScalarCotensorHomEquiv_ι W g
  rw [markedScalarCotensorHomEquiv_ι, Category.assoc]
  let E := scalarCotensorValueFamily W G F
  let E' := scalarCotensorValueFamily W G F'
  apply E.injective
  rw [E.apply_symm_apply]
  funext x
  have hp := scalarCotensorValueFamily_precomp W G f (u ≫ ι) x
  have he : E' (u ≫ ι) x = component g x :=
    (congrArg (fun p ↦ E' p x) hu).trans (congrFun (E'.apply_symm_apply _) x)
  calc
    component ((markedScalarFunctor W).map f ≫ g) x =
        component ((markedScalarFunctor W).map f) x ≫ component g x :=
      (evaluate x).map_comp _ _
    _ = W ◁ component f x ≫ component g x :=
      congrArg (· ≫ component g x) (markedScalarMap_component W f x)
    _ = E (f ≫ (u ≫ ι)) x := (congrArg (W ◁ component f x ≫ ·) he).symm.trans hp.symm

/-- The pointwise marked cotensors are functorial in the original
marked diagram. -/
def markedScalarCotensorFunctor : D ⥤ D :=
  Adjunction.rightAdjointOfEquiv (F := markedScalarFunctor W) (G_obj := markedScalarCotensor W)
    (fun F G ↦ markedScalarCotensorHomEquiv W G F) (markedScalarCotensorHomEquiv_naturality W)

/-- The original scalar functor is left adjoint to the actual marked
cotensor on the original diagram category. -/
def markedScalarCotensorAdjunction : markedScalarFunctor W (C := B) ⊣ markedScalarCotensorFunctor W :=
  Adjunction.adjunctionOfEquivRight
    (fun F G ↦ markedScalarCotensorHomEquiv W G F) (markedScalarCotensorHomEquiv_naturality W)


end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
