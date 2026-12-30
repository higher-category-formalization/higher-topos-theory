module

public import HigherToposTheory.Chapter6.SingularCochainSheaf
public import Mathlib.Topology.Sheaves.Stalks

import all HigherToposTheory.Chapter6.SingularCochainSheaf
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Stalks of the sheafified singular cochains

Stalks commute with degreewise sheafification and with the homology of
presheaf complexes. The latter uses exact filtered colimits of abelian
groups over the category of open neighborhoods.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

universe u

namespace HigherToposTheory.SingularCochainSheaf

variable {X : TopCat.{u}}

abbrev abelianStalk (x : X) := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x

abbrev toIntegerSheaf (X : TopCat.{u}) :=
  presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

/-- The usual stalk functor on sheaves of abelian groups. -/
abbrev sheafStalk (x : X) := TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ abelianStalk x

private instance stalkPreservesHomology (x : X) : (abelianStalk x).PreservesHomology := by
  apply ((abelianStalk x).exact_tfae.out 4 3).mp
  let W := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (OpenNhds.inclusion x).op
  let F : ((OpenNhds x)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u} := colim
  change PreservesFiniteLimits (W ⋙ F) ∧ PreservesFiniteColimits (W ⋙ F)
  have : PreservesFiniteLimits W := by dsimp [W]; infer_instance
  have : PreservesFiniteColimits W := by dsimp [W]; infer_instance
  have : PreservesFiniteLimits F := by dsimp [F]; infer_instance
  have : PreservesFiniteColimits F := by dsimp [F]; infer_instance
  exact ⟨comp_preservesFiniteLimits W F, comp_preservesFiniteColimits W F⟩

/-- The homology of the presheaf stalk complex is the stalk of the homology
presheaf. -/
def stalkHomologyIso (x : X) (K : CochainComplex (X.Presheaf AddCommGrpCat.{u}) ℕ) (k : ℕ) :
    (((abelianStalk x).mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology k ≅
      (K.homology k).stalk x :=
  (K.sc k).mapHomologyIso (abelianStalk x)

theorem stalkHomologyIso_naturality (x : X)
    {K L : CochainComplex (X.Presheaf AddCommGrpCat.{u}) ℕ} (f : K ⟶ L) (k : ℕ) :
    homologyMap (((abelianStalk x).mapHomologicalComplex (ComplexShape.up ℕ)).map f) k ≫
      (stalkHomologyIso x L k).hom =
    (stalkHomologyIso x K k).hom ≫ (abelianStalk x).map (homologyMap f k) :=
  ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ k).map f) (abelianStalk x)

private def stalkToSheafIso (x : X) : abelianStalk x ≅ toIntegerSheaf X ⋙ sheafStalk x := by
  let a : abelianStalk x ⟶ toIntegerSheaf X ⋙ sheafStalk x :=
    (Functor.leftUnitor (abelianStalk x)).inv ≫
      Functor.whiskerRight (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).unit
        (abelianStalk x)
  have h (F : X.Presheaf AddCommGrpCat.{u}) : IsIso (a.app F) := by
    change IsIso (𝟙 _ ≫ (abelianStalk x).map (toSheafify (Opens.grothendieckTopology X) F))
    rw [Category.id_comp]
    exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ F
  have := (NatTrans.isIso_iff_isIso_app a).mpr h
  exact asIso a

/-- Taking stalks after degreewise sheafification recovers the presheaf stalk
complex via the sheafification unit. -/
def stalkOfSheafifiedComplexIso (x : X) :
    (abelianStalk x).mapHomologicalComplex (ComplexShape.up ℕ) ≅
      (toIntegerSheaf X).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        (sheafStalk x).mapHomologicalComplex (ComplexShape.up ℕ) := by
  have : (toIntegerSheaf X ⋙ sheafStalk x).PreservesZeroMorphisms := by
    exact { map_zero := fun A B ↦ by rw [Functor.comp_map, Functor.map_zero, Functor.map_zero] }
  exact NatIso.mapHomologicalComplex (stalkToSheafIso x) _

/-- The stalk cohomology of the sheafified singular cochains is the
neighborhood colimit of the homology presheaf of singular cochains. -/
def stalkSheafComplexHomologyIso (x : X) (k : ℕ) :
    (((sheafStalk x).mapHomologicalComplex (ComplexShape.up ℕ)).obj (sheafComplex X)).homology k ≅
      (colimit ((OpenNhds.inclusion x).op ⋙ (presheafComplex X).homology k) : AddCommGrpCat.{u}) := by
  have h : sheafComplex X =
      ((toIntegerSheaf X).mapHomologicalComplex (ComplexShape.up ℕ)).obj (presheafComplex X) := by
    rfl
  rw [h]
  exact (homologyFunctor _ _ k).mapIso
    ((stalkOfSheafifiedComplexIso x).symm.app (presheafComplex X)) ≪≫
      stalkHomologyIso x (presheafComplex X) k

end HigherToposTheory.SingularCochainSheaf
