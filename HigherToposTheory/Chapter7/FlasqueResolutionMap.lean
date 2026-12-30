module

public import HigherToposTheory.Chapter7.FlasqueDerivedSections
import all HigherToposTheory.Chapter7.FlasqueDerivedSections

public noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace HigherToposTheory.FlasqueCohomology

universe u
variable {X : TopCat.{u}}

local notation "Γₒ" U => Functor.obj (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat) (op U)

local instance (U : Opens X) : Functor.Additive
    ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)) :=
  inferInstanceAs (Functor.Additive (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)))

variable [HasDerivedCategory (X.Sheaf AddCommGrpCat.{u})] [HasDerivedCategory AddCommGrpCat.{u}]
variable {K L K' L' : CochainComplex.Plus (X.Sheaf AddCommGrpCat.{u})}

/-- The section computation is natural for a commuting square of flasque resolutions. -/
theorem flasqueResolutionSectionsIso_natural_map (U : Opens X)
    {f : K ⟶ L} {f' : K' ⟶ L'} (g : K ⟶ K') (g' : L ⟶ L')
    (square : f ≫ g' = g ≫ f') (hf : QuasiIso f.hom) (hf' : QuasiIso f'.hom)
    (hL : ∀ i, TopCat.Sheaf.IsFlasque (L.obj.X i))
    (hL' : ∀ i, TopCat.Sheaf.IsFlasque (L'.obj.X i)) :
    DerivedCategory.Plus.Q.map ((Γₒ U).mapCochainComplexPlus.map g') ≫
        (flasqueResolutionSectionsIso U f' hf' hL').hom =
      (flasqueResolutionSectionsIso U f hf hL).hom ≫
        (Γₒ U).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map g) := by
  let Q := DerivedCategory.Plus.Q (C := X.Sheaf AddCommGrpCat.{u})
  let R := (Γₒ U).rightDerivedFunctorPlus
  let η := (Γₒ U).rightDerivedFunctorPlusUnit
  have : IsIso (Q.map f) := Localization.inverts _ (CochainComplex.Plus.quasiIso _) f hf
  have : IsIso (Q.map f') := Localization.inverts _ (CochainComplex.Plus.quasiIso _) f' hf'
  let e := R.mapIso (asIso (Q.map f))
  let e' := R.mapIso (asIso (Q.map f'))
  have h : e.hom ≫ R.map (Q.map g') = R.map (Q.map g) ≫ e'.hom := by
    change R.map (Q.map f) ≫ R.map (Q.map g') = R.map (Q.map g) ≫ R.map (Q.map f')
    rw [← R.map_comp, ← R.map_comp, ← Q.map_comp, ← Q.map_comp, square]
  apply (cancel_mono e'.hom).mp
  simp only [flasqueResolutionSectionsIso, Iso.trans_hom]
  change (DerivedCategory.Plus.Q.map ((Γₒ U).mapCochainComplexPlus.map g') ≫
      η.app L' ≫ e'.inv) ≫ e'.hom =
      ((η.app L ≫ e.inv) ≫ R.map (Q.map g)) ≫ e'.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← h, Iso.inv_hom_id_assoc]
  exact η.naturality g'

end HigherToposTheory.FlasqueCohomology
