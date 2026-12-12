import LeanFormalizations.Quasicategories.RightMappingComparison
import HigherToposTheory.Chapter1.CoherentRealization
import HigherToposTheory.Chapter2.RightMappingSpaces

/-!
Check that the shared comparison and both Book APIs elaborate together.
Run with `lake env lean -DwarningAsError=true tests/RightMappingComparisonImports.lean`
after building the Book and LeanFormalizations.Quasicategories.RightMappingComparison.
The realization and the vertex identification below remain arbitrary.
-/

open CategoryTheory Opposite
open scoped Simplicial
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison

universe u

#check HigherToposTheory.coherentRealizationObjectsIso.{u}
#check @HigherToposTheory.rightMappingSpaceStdSimplexEquiv.{u}

noncomputable section

attribute [local instance] enrichedFunctorCategory

variable (R : SSet.{u} ⥤ SCat.{u}) (v : R ⋙ objects ≅ vertices)
variable {X Y : SSet.{u}}

example : CosimplicialObject SSet.{u} :=
  LeanFormalizations.Quasicategories.rightMappingCoherentWeight R v

example {d : SimplexCategory} (x y : X _⦋0⦌) (a : (rightMappingSpace x y).obj (op d)) :
    (rightMappingRealizationStdSimplexIso R v).inv.app d ≫
      (rightMappingRealization R v).map (SSet.yonedaEquiv.symm a) ≫
        rightMappingComparison R v x y =
    realizedHomMap R v (rightMappingSpaceSimplexEquiv d x y a).val
      (rightMappingMarkedMap_source x y (SSet.yonedaEquiv.symm a))
      (rightMappingMarkedMap_target x y (SSet.yonedaEquiv.symm a)) :=
  rightMappingComparison_generator R v x y a

example (f : X ⟶ Y) (x y : X _⦋0⦌) :
    (rightMappingRealization R v).map (rightMappingSpaceMap f x y) ≫
      rightMappingComparison R v (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) =
    rightMappingComparison R v x y ≫ realizedHomMap R v f (x := x) (y := y) rfl rfl :=
  rightMappingComparison_naturality R v f x y

end
