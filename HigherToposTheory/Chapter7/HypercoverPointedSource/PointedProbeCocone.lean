module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedProbeHomAction
import all HigherToposTheory.Chapter7.SpaceColimitComponents

/-! Read the compact probe cocone before applying the Yoneda test, keeping
the original pointed edges for its leg maps. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

private def pointedProbeCocone {D : SSet.{u+3}} [D.Quasicategory] (c : simplicialJoin D (Δ[0] : SSet.{u+3}) ⟶ PSup.{u}) (n : ℕ) :
    Cocone (mapHomotopyCategory (colimitConeDiagram c) ⋙ originalProbeFunctor n) where
  pt := (originalProbeFunctor.{u} n).obj (HomotopyCategory.mk (colimitConeApex c))
  ι :=
    { app := fun j => (originalProbeFunctor.{u} n).map (homMk (colimitConeLeg c (HomotopyCategory.objEquiv j)))
      naturality := by
        intro x y f
        induction x using HomotopyCategory.rec with | mk x
        induction y using HomotopyCategory.rec with | mk y
        obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
        change (originalProbeFunctor n).map ((mapHomotopyCategory (colimitConeDiagram c)).map (homMk e)) ≫
          (originalProbeFunctor n).map (homMk (colimitConeLeg c y)) =
          (originalProbeFunctor n).map (homMk (colimitConeLeg c x)) ≫ 𝟙 _
        rw [Category.comp_id, ← Functor.map_comp, mapHomotopyCategory_map_homMk]
        exact congrArg (originalProbeFunctor n).map (homMk_map_comp_homMk_colimitConeLeg c (e : Edge x y)) }

private theorem pointedProbeCocone_diagram {D : SSet.{u+3}}
    (c : simplicialJoin D (Δ[0] : SSet.{u+3}) ⟶ PSup.{u}) (n : ℕ) :
    mapHomotopyCategory (colimitConeDiagram (c ≫ sphereYoneda n)) ⋙ spacesπ₀ =
      mapHomotopyCategory (colimitConeDiagram c) ⋙ originalProbeFunctor n := by
  let h := sphereYoneda.{u} n
  have hd : colimitConeDiagram (c ≫ h) = colimitConeDiagram c ≫ h := (Category.assoc _ _ _).symm
  rw [hd]
  exact congrArg (· ⋙ spacesπ₀) (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _))

/-- The original compact test colimit is the pointed cocone whose legs
are read by the same compact probe functor. -/
def isColimit_pointedProbeCocone {D : SSet.{u+3}} [D.Quasicategory]
    (c : simplicialJoin D (Δ[0] : SSet.{u+3}) ⟶ PSup.{u}) (n : ℕ)
    (hc : IsColimit (spaceComponentsCocone (K := D) (c ≫ sphereYoneda n))) :
    IsColimit (pointedProbeCocone c n) := by
  let h := sphereYoneda.{u} n
  let d := pointedProbeCocone_diagram c n
  let e := eqToIso d
  let q := spaceComponentsCocone (K := D) (c ≫ h)
  let r := pointedProbeCocone c n
  have ap : q.pt = r.pt :=
    congrArg (fun x => spacesπ₀.obj (HomotopyCategory.mk x)) (SSet.yonedaEquiv_comp _ _)
  have iso : (Cocone.precompose e.hom).obj r ≅ q := by
    refine Cocone.ext (eqToIso ap.symm) ?_
    intro j
    induction j using HomotopyCategory.rec with | mk j
    let g := colimitConeLeg c j
    let g' := colimitConeLeg (c ≫ h) j
    have a : colimitConeApex (c ≫ h) = h.app (op ⦋0⦌) (colimitConeApex c) :=
      SSet.yonedaEquiv_comp _ _
    have he : g' = (g.map h).ofEq rfl a.symm := by
      apply Edge.ext
      change (colimitConeLeg (c ≫ h) j).edge = ((colimitConeLeg c j).map h).edge
      rw [colimitConeLeg_edge, Edge.map_edge, colimitConeLeg_edge, ← SSet.yonedaEquiv_comp]
      exact congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm
    have hobj : congrArg (fun F => F.obj (HomotopyCategory.mk j)) d = rfl := Subsingleton.elim _ _
    have hd : e.hom.app (HomotopyCategory.mk j) = 𝟙 _ := by
      change (eqToHom d).app (HomotopyCategory.mk j) = _
      exact (eqToHom_app d _).trans (congrArg eqToHom hobj)
    change (e.hom.app (HomotopyCategory.mk j) ≫ (originalProbeFunctor n).map (homMk g)) ≫
      eqToHom ap.symm = spacesπ₀.map (homMk g')
    rw [hd, Category.id_comp]
    have ha : spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk a.symm)) = eqToHom ap.symm :=
      eqToHom_map _ _
    calc
      _ = spacesπ₀.map (homMk (g.map h)) ≫ spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk a.symm)) :=
        congrArg₂ CategoryStruct.comp
          (congrArg spacesπ₀.map (mapHomotopyCategory_map_homMk h g)) ha.symm
      _ = _ := by
        rw [← Functor.map_comp, he]
        have hs := homMk_ofEq (g.map h) (Eq.refl _) a.symm
        change 𝟙 _ ≫ homMk ((g.map h).ofEq rfl a.symm) =
          homMk (g.map h) ≫ eqToHom (congrArg HomotopyCategory.mk a.symm) at hs
        exact congrArg spacesπ₀.map (hs.symm.trans (Category.id_comp _))
  exact (IsColimit.precomposeHomEquiv e r) (hc.ofIsoColimit iso.symm)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
