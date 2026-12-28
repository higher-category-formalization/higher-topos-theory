module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedNativeFaces
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedStrictificationFiller
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedIntervalLift

/-! Use the exact pointing interval to compare a native pointed triangle
with the strictly based Kan map given by lifting that interval. -/

open CategoryTheory Opposite MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open CoherentNerveBoundaryFillers EnrichedFunctorCategory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

private abbrev originalOppositeKanObj (A : KanCat.{u}) : Ord KOp.{u} :=
  ForgetEnrichment.of SSet.{u+1} (show KOp.{u} from op A)

/-- With the full prescribed lift of the pointing track, the actual
pointed arrow and its strictification bound this native tetrahedron. -/
theorem exists_originalPointedNativeTetrahedron {A B : KanCat.{u}} (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌)
    (f g : A ⟶ B) (hstrict : pointHom (Y := A) a ≫ g = pointHom (Y := B) b)
    (T : spaces.{u} _⦋2⦌)
    (ht₀ : spaces.{u}.δ 0 T = (spacesEdgeOfHom f).edge)
    (ht₁ : spaces.{u}.δ 1 T = (spacesEdgeOfHom (pointHom (Y := B) b)).edge)
    (ht₂ : spaces.{u}.δ 2 T = (spacesEdgeOfHom (pointHom (Y := A) a)).edge)
    (ha : T.obj (node 0) = onePointSpace.{u}) (hb : T.obj (node 2) = B)
    (r : (Δ[1] : SSet.{u}) ⟶ (ihom A.obj).obj B.obj)
    (hr₁ : stdSimplex.δ (1 : Fin 2) ≫ r = functionSpaceDiagramPoint g.hom)
    (hr₀ : stdSimplex.δ (0 : Fin 2) ≫ r = functionSpaceDiagramPoint f.hom)
    (hr : r ≫ pointRestriction (B := B) a = originalNativeInterval T ha hb) :
    ∃ F : (Δ[3] : SSet.{u+1}) ⟶ simplicialNerveFunctor.obj KOp.{u},
      stdSimplex.δ (0 : Fin 4) ≫ F = raisedOppositeTriangle T ∧
      stdSimplex.δ (1 : Fin 4) ≫ F = strictTriangle (liftKanMap g) (liftKanMap (pointHom (Y := A) a)) ∧
      stdSimplex.δ (2 : Fin 4) ≫ F = strictTriangle (𝟙 (originalOppositeKanObj B))
        (liftKanMap (pointHom (Y := B) b)) := by
  let p := liftKanMap (pointHom (Y := B) b)
  let m := liftKanMap (pointHom (Y := A) a)
  let d := originalOppositeKanObj B
  let s := originalOppositeKanObj onePointSpace.{u}
  have hcomm : liftKanMap g ≫ m = 𝟙 d ≫ p :=
    (liftKanMap_comp (pointHom (Y := A) a) g).trans
      ((congrArg (fun k : onePointSpace.{u} ⟶ B => liftKanMap k) hstrict).trans
        (Category.id_comp p).symm)
  obtain ⟨E, E₂, E₀, E₁, kE, hE⟩ := exists_originalPointedIntervalTriangle f g r hr₁ hr₀
  obtain ⟨kT, hT⟩ := raisedOppositeTriangle_path T ha hb
  have htF := raisedOppositeTriangle_face T 2 f ht₀
  have htP := raisedOppositeTriangle_face T 1 (pointHom (Y := B) b) ht₁
  have htM := raisedOppositeTriangle_face T 0 (pointHom (Y := A) a) ht₂
  have hLift :
      pointedIntervalLift r ≫ eHomWhiskerLeft SSet.{u+1} d m =
        pointedIntervalLift (originalNativeInterval T ha hb) ≫ eHomWhiskerRight SSet.{u+1} (𝟙 d) s := by
    let q := pointedIntervalLift (originalNativeInterval T ha hb)
    have hi : eHomWhiskerRight SSet.{u+1} (𝟙 d) s = 𝟙 (d ⟶[SSet.{u+1}] s) :=
      eHomWhiskerRight_id SSet.{u+1} d s
    exact (pointedIntervalLift_whisker a r _ hr).trans
      ((Category.comp_id q).symm.trans (congrArg (q ≫ ·) hi.symm))
  obtain ⟨F, h₀, h₁, h₂, _⟩ := exists_markedStrictificationTetrahedron (D := KOp.{u})
    (𝟙 d) (liftKanMap f) m p (liftKanMap g)
    (kanOpp_hom_kan (show KOp.{u} from op B) (show KOp.{u} from op onePointSpace.{u})) hcomm
    (raisedOppositeTriangle T) E htF htP htM E₂ E₁ E₀
    (pointedIntervalLift (originalNativeInterval T ha hb)) (pointedIntervalLift r) kT kE hT hE hLift
  exact ⟨F, h₀, h₁, h₂⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
