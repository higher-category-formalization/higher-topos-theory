module

public import HigherToposTheory.Chapter3.MarkedMixedRealizationSharpDiagonal
import all HigherToposTheory.Chapter3.MarkedMixedDiagonalPushout
import all HigherToposTheory.Chapter3.MarkedMixedRealizationSharpDiagonal
import all HigherToposTheory.Chapter3.MarkedMixedRealizationFlatDiagonal
import all HigherToposTheory.Chapter3.MarkedMixedRealizationAdjunction
import all HigherToposTheory.Chapter3.MarkedHorizontalDiagonalCells
import all HigherToposTheory.Chapter3.MarkedPresheafBarDiagonal

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSSet

open MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X Y : SimplicialObject SSet.{u}} (u : X ⟶ Y)

/-- The exact flat outer marking is functorial in the original
simplicial-space maps. -/
def flatWeightedDiagonalFunctor : SimplicialObject SSet.{u} ⥤ MarkedSSet.{u} where
  obj := flatWeightedDiagonal
  map := flatWeightedDiagonalMap
  map_id X := MarkedSSet.hom_ext (markedBarDiagonalFunctor.map_id X)
  map_comp f g := MarkedSSet.hom_ext (markedBarDiagonalFunctor.map_comp f g)

private theorem flatRealization_ι_hom (X : SimplicialObject SSet.{u}) (q : SimplexCategory) :
    coend.ι (F X) q ≫ (mixedFlatRealizationDiagonalIso X).hom = flatDiagonalCell X q := by
  change coend.ι (F X) q ≫ flatDiagonalCocone X = _
  unfold flatDiagonalCocone
  exact coend.ι_desc (F := F X) (flatDiagonalCell X) (fun {_ _} f ↦ flatDiagonalCell_dinatural X f) q

/-- All maps of original simplicial spaces preserve the exact mixed
flat chart and its diagonal comparison. -/
theorem mixedFlatRealizationDiagonalIso_naturality :
    (mixedMarkedRealization (stdSimplex ⋙ flat)).map u ≫ (mixedFlatRealizationDiagonalIso Y).hom =
      (mixedFlatRealizationDiagonalIso X).hom ≫ flatWeightedDiagonalMap u := by
  apply coend.hom_ext (F := F X)
  intro q
  let T := mixedMarkedRealization (stdSimplex ⋙ flat)
  let j := coend.ι (F X) q
  let j' := coend.ι (F Y) q
  let h := ((weightedDiagrams (stdSimplex ⋙ flat)).map u).app (op q) |>.app q
  let e := (mixedFlatRealizationDiagonalIso X).hom
  let e' := (mixedFlatRealizationDiagonalIso Y).hom
  have hw : j ≫ T.map u = h ≫ j' := coend.ι_map ((weightedDiagrams (stdSimplex ⋙ flat)).map u) q
  have hx : j ≫ e = flatDiagonalCell X q := flatRealization_ι_hom X q
  have hy : j' ≫ e' = flatDiagonalCell Y q := flatRealization_ι_hom Y q
  change j ≫ T.map u ≫ e' = j ≫ e ≫ flatWeightedDiagonalMap u
  rw [← Category.assoc, hw, Category.assoc, hy, ← Category.assoc j e, hx]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨k, a⟩
  let θ := (SSet.stdSimplex.objEquiv k).op
  change (Y.map θ).app d ((u.app (op q)).app d a) =
    (u.app d).app d ((X.map θ).app d a)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality θ) d) a).symm

private abbrev SF (X : SimplicialObject SSet.{u}) := (weightedDiagrams (stdSimplex ⋙ sharp)).obj X

private theorem sharpRealization_ι_hom (X : SimplicialObject SSet.{u}) (q : SimplexCategory) :
    (coend.ι (SF X) q ≫ (mixedSharpRealizationDiagonalIso X).hom).hom = diagonalCellUnderlying (X ⋙ sharp) q := by
  unfold mixedSharpRealizationDiagonalIso
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_hom, ← Category.assoc]
  change (coend.ι (sharpHorizontalRealizationBifunctor (sharpRows X)) q ≫
    coend.desc (F := sharpHorizontalRealizationBifunctor (sharpRows X))
      (markedHorizontalDiagonalCell (sharpRows X)) (fun {_ _} f ↦ markedHorizontalDiagonalCell_dinatural (sharpRows X) f)
        ≫ (sharpCoreDiagonalIso X).hom).hom = _
  rw [← Category.assoc, coend.ι_desc]
  change diagonalCellUnderlying (X ⋙ sharp) q ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The sharp-weight comparison to the sharp diagonal commutes with
the original maps in both indices. -/
theorem mixedSharpRealizationDiagonalIso_naturality :
    (mixedMarkedRealization (stdSimplex ⋙ sharp)).map u ≫ (mixedSharpRealizationDiagonalIso Y).hom =
      (mixedSharpRealizationDiagonalIso X).hom ≫ sharp.map (markedBarDiagonalFunctor.map u) := by
  apply coend.hom_ext (F := SF X)
  intro q
  let T := mixedMarkedRealization (stdSimplex ⋙ sharp)
  let j := coend.ι (SF X) q
  let j' := coend.ι (SF Y) q
  let h := ((weightedDiagrams (stdSimplex ⋙ sharp)).map u).app (op q) |>.app q
  let e := (mixedSharpRealizationDiagonalIso X).hom
  let e' := (mixedSharpRealizationDiagonalIso Y).hom
  have hw : j ≫ T.map u = h ≫ j' := coend.ι_map ((weightedDiagrams (stdSimplex ⋙ sharp)).map u) q
  have hx : (j ≫ e).hom = diagonalCellUnderlying (X ⋙ sharp) q := sharpRealization_ι_hom X q
  have hy : (j' ≫ e').hom = diagonalCellUnderlying (Y ⋙ sharp) q := sharpRealization_ι_hom Y q
  change j ≫ T.map u ≫ e' = j ≫ e ≫ sharp.map (markedBarDiagonalFunctor.map u)
  rw [← Category.assoc, hw, Category.assoc, ← Category.assoc j e]
  apply MarkedSSet.hom_ext
  change h.hom ≫ (j' ≫ e').hom = (j ≫ e).hom ≫ markedBarDiagonalFunctor.map u
  rw [hx, hy]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨k, a⟩
  let θ := (SSet.stdSimplex.objEquiv k).op
  change (Y.map θ).app d ((u.app (op q)).app d a) =
    (u.app d).app d ((X.map θ).app d a)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality θ) d) a).symm

end

end HigherToposTheory.MarkedSSet
