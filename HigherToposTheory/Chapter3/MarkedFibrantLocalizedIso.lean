module

public import HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap

section

open CategoryTheory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

variable {C D : Type*} [Category* C] [Category* D] [ModelCategory C] [ModelCategory D]
  {L : C ⥤ D} {R : D ⥤ C} {a : L ⊣ R} (q : IsQuillenAdjunction a)

private theorem fibrantLocalizedIso_comp {X Y Z : D} [IsFibrant X] [IsFibrant Y] [IsFibrant Z]
    (e : Q[D].obj X ≅ Q[D].obj Y) (f : Q[D].obj Y ≅ Q[D].obj Z) :
    fibrantLocalizedIso q (e ≪≫ f) = fibrantLocalizedIso q e ≪≫ fibrantLocalizedIso q f := by
  apply Iso.ext
  exact fibrantLocalizedMap_comp q e.hom f.hom

private theorem fibrantLocalizedIso_map {X Y : D} [IsFibrant X] [IsFibrant Y] (e : X ≅ Y) :
    fibrantLocalizedIso q (Q[D].mapIso e) = Q[C].mapIso (R.mapIso e) := by
  apply Iso.ext
  exact fibrantLocalizedMap_map q e.hom

private theorem fibrantLocalizedIso_symm {X Y : D} [IsFibrant X] [IsFibrant Y]
    (e : Q[D].obj X ≅ Q[D].obj Y) :
    fibrantLocalizedIso q e.symm = (fibrantLocalizedIso q e).symm := by
  apply Iso.ext
  simp only [fibrantLocalizedIso, Iso.trans_symm, ← Functor.mapIso_symm, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    Category.assoc]

end
end HigherToposTheory
