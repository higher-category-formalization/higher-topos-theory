module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedStrictificationTetrahedron
import all HigherToposTheory.Chapter4.IdempotentCoherence

/-! Identify the nonconstant sides of the strictification tetrahedron
with enriched precomposition and postcomposition of the lifted interval. -/

open CategoryTheory EnrichedCategory Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 190000

private abbrev Underlying (D : SmallSimplicialCategory.{u}) := ForgetEnrichment SSet.{u} D

private theorem lift_precomp {D : SmallSimplicialCategory.{u}} {a b c : Underlying D} {T : SSet.{u}}
    (r : a ⟶ b) (p : T ⟶ (b ⟶[SSet.{u}] c)) :
    CartesianMonoidalCategory.lift (toUnit T ≫ eHomEquiv SSet.{u} r) p ≫ eComp SSet.{u} a b c =
      p ≫ eHomWhiskerRight SSet.{u} (C := ForgetEnrichment SSet.{u} D) r c := by
  rw [eHomWhiskerRight, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem lift_postcomp {D : SmallSimplicialCategory.{u}} {a b c : Underlying D} {T : SSet.{u}}
    (r : b ⟶ c) (p : T ⟶ (a ⟶[SSet.{u}] b)) :
    CartesianMonoidalCategory.lift p (toUnit T ≫ eHomEquiv SSet.{u} r) ≫ eComp SSet.{u} a b c =
      p ≫ eHomWhiskerLeft SSet.{u} (C := ForgetEnrichment SSet.{u} D) a r := by
  rw [eHomWhiskerLeft, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The two whiskered sides are the restrictions of the specified
interval along the outside strict edges of the boundary. -/
theorem marked_whiskered_sides {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    (r : @Quiver.Hom (Underlying D) inferInstance (tetraVertex B 0) (tetraVertex B 1))
    (m : @Quiver.Hom (Underlying D) inferInstance (tetraVertex B 2) (tetraVertex B 3))
    (hr : edgePath 0 1 (by decide) ≫ tetraFaceMap B 3 0 1 =
      toUnit Δ[1] ≫ eHomEquiv SSet.{u} r)
    (hm : edgePath 1 2 (by decide) ≫ tetraFaceMap B 0 1 2 =
      toUnit Δ[1] ≫ eHomEquiv SSet.{u} m) :
    coherentNerveTetrahedronSide B 0 1 =
        tetraTrianglePath B 0 ≫ eHomWhiskerRight SSet.{u} (C := ForgetEnrichment SSet.{u} D) r (tetraVertex B 3) ∧
      coherentNerveTetrahedronSide B 1 1 =
        tetraTrianglePath B 3 ≫ eHomWhiskerLeft SSet.{u} (C := ForgetEnrichment SSet.{u} D) (tetraVertex B 0) m := by
  constructor
  · change CartesianMonoidalCategory.lift (_ ≫ _) (tetraTrianglePath B 0) ≫
      eComp SSet.{u} (tetraVertex B 0) (tetraVertex B 1) (tetraVertex B 3) = _
    exact (congrArg (fun f => CartesianMonoidalCategory.lift f (tetraTrianglePath B 0) ≫
      eComp SSet.{u} (tetraVertex B 0) (tetraVertex B 1) (tetraVertex B 3)) hr).trans
      (lift_precomp r _)
  · change CartesianMonoidalCategory.lift (tetraTrianglePath B 3) (_ ≫ _) ≫
      eComp SSet.{u} (tetraVertex B 0) (tetraVertex B 2) (tetraVertex B 3) = _
    exact (congrArg (fun f => CartesianMonoidalCategory.lift (tetraTrianglePath B 3) f ≫
      eComp SSet.{u} (tetraVertex B 0) (tetraVertex B 2) (tetraVertex B 3)) hm).trans
      (lift_postcomp m _)

/-- The exact projection equation of the relative lift fills the
boundary with the two prescribed strict faces. -/
theorem exists_tetrahedron_of_completed_whiskers {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) [(endpointHom B).KanComplex]
    (r : @Quiver.Hom (Underlying D) inferInstance (tetraVertex B 0) (tetraVertex B 1))
    (m : @Quiver.Hom (Underlying D) inferInstance (tetraVertex B 2) (tetraVertex B 3))
    (hr : edgePath 0 1 (by decide) ≫ tetraFaceMap B 3 0 1 =
      toUnit Δ[1] ≫ eHomEquiv SSet.{u} r)
    (hm : edgePath 1 2 (by decide) ≫ tetraFaceMap B 0 1 2 =
      toUnit Δ[1] ≫ eHomEquiv SSet.{u} m)
    (c₁ c₂ : ComposableArrows (Underlying D) 2)
    (h₁ : boundary.ι (1 : Fin 4) ≫ B = SSet.yonedaEquiv.symm (ordinaryChainSimplex c₁))
    (h₂ : boundary.ι (2 : Fin 4) ≫ B = SSet.yonedaEquiv.symm (ordinaryChainSimplex c₂))
    (hw : tetraTrianglePath B 3 ≫ eHomWhiskerLeft SSet.{u} (C := Underlying D)
        (tetraVertex B 0) m =
      tetraTrianglePath B 0 ≫ eHomWhiskerRight SSet.{u} (C := Underlying D) r (tetraVertex B 3)) :
    Nonempty (NerveFillers B) := by
  obtain ⟨pre, post⟩ := marked_whiskered_sides B r m hr hm
  exact exists_tetrahedron_of_marked_whiskering B c₁ c₂ h₁ h₂ (pre.trans (hw.symm.trans post.symm))

end
end HigherToposTheory.HoyoisEquivalenceRecognition
