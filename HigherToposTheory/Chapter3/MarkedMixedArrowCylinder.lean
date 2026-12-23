module

public import HigherToposTheory.Chapter3.MarkedMixedRealizationHomotopyPushout
import all HigherToposTheory.Chapter3.MarkedMixedRealizationHomotopyPushout
import all HigherToposTheory.Chapter3.MarkedMixedRealizationCylinder

public section

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open LeanFormalizations.CompleteSegalSpaces

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev RowSpaces := SimplicialObject SSet.{u}
private abbrev interval := (Functor.const SimplexCategoryᵒᵖ).obj (Δ[1] : SSet.{u})

private theorem rowEndpoint_naturality {A B : RowSpaces.{u}} (a : A ⟶ B) (e : Fin 2) :
    verticalIntervalEndpoint A e ≫ a ▷ interval =
      a ≫ verticalIntervalEndpoint B e := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
    change verticalIntervalEndpoint A e ≫ verticalIntervalProjection A ≫ a =
      a ≫ verticalIntervalEndpoint B e ≫ verticalIntervalProjection B
    rw [verticalIntervalEndpoint_projection_assoc, verticalIntervalEndpoint_projection, Category.comp_id]
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd, Category.assoc]
    change _ ≫ snd _ _ = a ≫ verticalIntervalEndpoint B e ≫ snd _ _
    unfold verticalIntervalEndpoint
    rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    apply NatTrans.ext
    funext d
    exact (SSet.comp_const _ _).symm

variable {A B C D : SimplicialObject SSet.{u}} {f : A ⟶ B} {g : C ⟶ D} {a : A ⟶ C} {b : B ⟶ D}

private def rowCylinderMap (h : a ≫ g = f ≫ b) : rowwiseMappingCylinder f ⟶ rowwiseMappingCylinder g :=
  pushout.desc ((a ▷ interval) ≫ pushout.inl _ _) (b ≫ pushout.inr _ _) (by
    rw [← Category.assoc, rowEndpoint_naturality, Category.assoc, pushout.condition, ← Category.assoc]
    exact (congrArg (· ≫ pushout.inr _ _) h).trans (Category.assoc _ _ _))

@[reassoc]
private theorem rowCylinderMap_in (h : a ≫ g = f ≫ b) :
    rowwiseMappingCylinderIn f ≫ rowCylinderMap h = a ≫ rowwiseMappingCylinderIn g := by
  change (verticalIntervalEndpoint A 0 ≫ pushout.inl _ _) ≫ pushout.desc _ _ _ =
    a ≫ verticalIntervalEndpoint C 0 ≫ pushout.inl _ _
  rw [Category.assoc, pushout.inl_desc, ← Category.assoc, rowEndpoint_naturality, Category.assoc]

@[reassoc]
private theorem rowCylinderMap_out (h : a ≫ g = f ≫ b) :
    rowCylinderMap h ≫ rowwiseMappingCylinderOut g = rowwiseMappingCylinderOut f ≫ b := by
  apply pushout.hom_ext
  · change pushout.inl _ _ ≫ pushout.desc _ _ _ ≫ pushout.desc _ _ _ =
      pushout.inl _ _ ≫ pushout.desc _ _ _ ≫ b
    rw [pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc,
      pushout.inl_desc_assoc, ← Category.assoc (a ▷ interval)]
    change (a ▷ interval ≫ fst C interval) ≫ g = (fst A interval ≫ f) ≫ b
    rw [CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, Category.assoc, h]
  · change pushout.inr _ _ ≫ pushout.desc _ _ _ ≫ pushout.desc _ _ _ =
      pushout.inr _ _ ≫ pushout.desc _ _ _ ≫ b
    rw [pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc, pushout.inr_desc_assoc,
      Category.comp_id, Category.id_comp]

variable {U V : Arrow (SimplicialObject SSet.{u})} (f₀ : U ⟶ V)

/-- Form the same actual rowwise mapping cylinder on both sides of a
map of diagrams of core inclusions. -/
def mixedArrowCylinder : Arrow (SimplicialObject SSet.{u}) :=
  Arrow.mk (rowCylinderMap (f := f₀.left) (g := f₀.right) f₀.w.symm)

/-- Source endpoint map of the compared cylinder. -/
def mixedArrowCylinderIn : U ⟶ mixedArrowCylinder f₀ := by
  exact Arrow.homMk (rowwiseMappingCylinderIn f₀.left) (rowwiseMappingCylinderIn f₀.right)
    (rowCylinderMap_in f₀.w.symm)

/-- Collapse both rowwise cylinders to the compared original targets. -/
def mixedArrowCylinderOut : mixedArrowCylinder f₀ ⟶ V := by
  exact Arrow.homMk (rowwiseMappingCylinderOut f₀.left) (rowwiseMappingCylinderOut f₀.right)
    (rowCylinderMap_out f₀.w.symm).symm

@[reassoc]
theorem mixedArrowCylinderIn_out : mixedArrowCylinderIn f₀ ≫ mixedArrowCylinderOut f₀ = f₀ := by
  apply Arrow.hom_ext
  · exact rowwiseMappingCylinderIn_out f₀.left
  · exact rowwiseMappingCylinderIn_out f₀.right

end

end HigherToposTheory
