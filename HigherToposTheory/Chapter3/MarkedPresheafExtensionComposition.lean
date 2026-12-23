module

public import HigherToposTheory.Chapter3.MarkedPresheafRestrictionComposition
public import Mathlib.CategoryTheory.Adjunction.Unique

public section

open CategoryTheory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)

private def markedExtensionCompositeAdjunction :
    extend j ⋙ extend i ⊣ restrict (j ≫ i) :=
  ((extendAdjunction j).comp (extendAdjunction i)).ofNatIsoRight
    (markedRestrictionCompositionIso i j).symm

/-- The original marked extension for a composite agrees with the
composite of the original marked extensions. -/
def markedExtensionCompositionIso : extend (j ≫ i) ≅ extend j ⋙ extend i :=
  (extendAdjunction (j ≫ i)).leftAdjointUniq (markedExtensionCompositeAdjunction i j)

/-- The comparison is the mate of the exact restriction composition. -/
theorem markedExtensionCompositionIso_homEquiv
    {G : MarkedSimplicialPresheafDiagram A} {H : MarkedSimplicialPresheafDiagram D}
    (f : (extend j ⋙ extend i).obj G ⟶ H) :
    (extendAdjunction (j ≫ i)).homEquiv _ _ ((markedExtensionCompositionIso i j).hom.app G ≫ f) =
      (extendAdjunction j).homEquiv _ _ ((extendAdjunction i).homEquiv _ _ f) ≫
        (markedRestrictionCompositionIso i j).inv.app H := by
  let a := extendAdjunction (j ≫ i)
  let b := markedExtensionCompositeAdjunction i j
  let d := (extendAdjunction j).comp (extendAdjunction i)
  let t := markedRestrictionCompositionIso i j
  change a.homEquiv _ _ ((a.leftAdjointUniq b).hom.app G ≫ f) = _
  rw [a.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app]
  rw [← Adjunction.homEquiv_unit b]
  change (d.ofNatIsoRight t.symm).homEquiv _ _ f = _
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
  rfl

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
