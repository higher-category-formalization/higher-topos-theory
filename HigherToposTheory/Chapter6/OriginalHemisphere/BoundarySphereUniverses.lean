module

import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter3.PointedSpacesComparisonIso
import all HigherToposTheory.Chapter6.RelativeHomotopyTruncation
import LeanFormalizations.Quasicategories.FilteredUniverseJoin

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

local notation "L" => SSet.uliftFunctor.{u+1,u}

/-- The large sphere used by the supplied limit cone is the lift of the
literal small sphere used by the Kan cotensor. -/
def equatorUniverseIso (i : ℕ) : (L).obj (Equator.{u} i) ≅ Equator.{u+1} i :=
  uliftBoundaryIso (i + 1)

/-- The large lower hemisphere uses the same join of the chosen point
with the small equator. -/
def lowerUniverseIso (i : ℕ) : (L).obj (Lower.{u} i) ≅ Lower.{u+1} i :=
  uliftJoinIso _ _ ≪≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
    ((uliftStdIso ⦋0⦌).prod (equatorUniverseIso i))

theorem equatorUniverseIso_lastVertex (i : ℕ) :
    (L).map (SSet.const (boundaryLastVertex i) : (Δ[0] : SSet.{u}) ⟶ Equator i) ≫
      (equatorUniverseIso i).hom =
    (uliftStdIso.{u,u+1} ⦋0⦌).hom ≫ SSet.const (boundaryLastVertex i) := by
  rfl

theorem equatorUniverseIso_lower (i : ℕ) :
    (L).map (equatorLower.{u} i) ≫ (lowerUniverseIso i).hom =
      (equatorUniverseIso i).hom ≫ equatorLower.{u+1} i := by
  rw [lowerUniverseIso, Iso.trans_hom, ← Category.assoc, equatorLower, uliftJoinIso_inr]
  exact simplicialJoinInr_naturality _ _

theorem equatorUniverseIso_upper (i : ℕ) :
    (L).map (equatorUpper.{u} i) ≫ (uliftStdIso.{u,u+1} ⦋i+1⦌).hom =
      (equatorUniverseIso i).hom ≫ equatorUpper.{u+1} i :=
  (uliftBoundaryIso_ι (i + 1)).symm

theorem upperSphereUniverseIso (i : ℕ) :
    (L).map (upperSphere.{u} i) ≫ (equatorUniverseIso (i + 1)).hom =
      (uliftStdIso.{u,u+1} ⦋i+1⦌).hom ≫ upperSphere.{u+1} i := by
  rfl

private theorem prefixUniverseIso (n : ℕ) :
    (uliftJoinIso (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u})).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((uliftStdIso.{u,u+1} ⦋0⦌).hom ×ₘ (uliftStdIso.{u,u+1} ⦋n⦌).hom) ≫
        (prefixPointJoinStdIso.{u+1} n).hom =
      (L).map (prefixPointJoinStdIso.{u} n).hom ≫ (uliftStdIso.{u,u+1} ⦋n+1⦌).hom := by
  let e := uliftJoinIso (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≪≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso ((uliftStdIso.{u,u+1} ⦋0⦌).prod (uliftStdIso.{u,u+1} ⦋n⦌)) ≪≫
      prefixPointJoinStdIso.{u+1} n
  let e' := (L).mapIso (prefixPointJoinStdIso.{u} n) ≪≫ uliftStdIso.{u,u+1} ⦋n+1⦌
  exact congrArg Iso.hom (HigherToposTheory.RelativeNerve.iso_to_stdSimplex_eq e e')

theorem lowerSphereUniverseIso (i : ℕ) :
    (L).map (lowerSphere.{u} i) ≫ (equatorUniverseIso (i + 1)).hom =
      (lowerUniverseIso i).hom ≫ lowerSphere.{u+1} i := by
  apply (cancel_mono (boundary.{u+1} (i+2)).ι).1
  rw [Category.assoc, ← equatorUniverseIso_upper (i+1), ← Category.assoc, ← Functor.map_comp,
    lowerSphere, prefixPointJoinBoundaryToBoundary_ι, Functor.map_comp, Category.assoc,
    ← prefixUniverseIso, ← Category.assoc, uliftJoinIso_naturality]
  simp only [Category.assoc, lowerUniverseIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [lowerSphere, prefixPointJoinBoundaryToBoundary_ι]
  have hh : ((L).map (𝟙 (Δ[0] : SSet.{u})) ×ₘ (L).map (equatorUpper i)) ≫
      ((uliftStdIso.{u,u+1} ⦋0⦌).hom ×ₘ (uliftStdIso.{u,u+1} ⦋i+1⦌).hom) =
      ((uliftStdIso.{u,u+1} ⦋0⦌).hom ×ₘ (equatorUniverseIso i).hom) ≫
        (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ equatorUpper i) := by
    rw [prod_comp, prod_comp]
    change (((L).map (𝟙 (Δ[0] : SSet.{u})) ≫ (uliftStdIso.{u,u+1} ⦋0⦌).hom) ×ₘ
      ((L).map (equatorUpper i) ≫ (uliftStdIso.{u,u+1} ⦋i+1⦌).hom)) =
      (((uliftStdIso.{u,u+1} ⦋0⦌).hom ≫ 𝟙 _) ×ₘ
        ((equatorUniverseIso i).hom ≫ equatorUpper i))
    have h₀ : (L).map (𝟙 (Δ[0] : SSet.{u})) ≫ (uliftStdIso.{u,u+1} ⦋0⦌).hom =
        (uliftStdIso.{u,u+1} ⦋0⦌).hom ≫ 𝟙 _ := by
      calc
        _ = 𝟙 ((L).obj (Δ[0] : SSet.{u})) ≫ (uliftStdIso.{u,u+1} ⦋0⦌).hom :=
          congrArg (· ≫ (uliftStdIso.{u,u+1} ⦋0⦌).hom) ((L).map_id (Δ[0] : SSet.{u}))
        _ = _ := (Category.id_comp _).trans (Category.comp_id _).symm
    exact congrArg₂ (fun f g ↦ f ×ₘ g) h₀ (equatorUniverseIso_upper i)
  change _ = (uliftJoinIso (Δ[0] : SSet.{u}) (Equator i)).hom ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      ((uliftStdIso.{u,u+1} ⦋0⦌).hom ×ₘ (equatorUniverseIso i).hom) ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ equatorUpper i) ≫
      (prefixPointJoinStdIso.{u+1} (i + 1)).hom
  simpa only [Category.assoc, Functor.map_comp] using
    congrArg (fun k ↦ (uliftJoinIso (Δ[0] : SSet.{u}) (Equator i)).hom ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map k ≫ (prefixPointJoinStdIso.{u+1} (i + 1)).hom) hh


/-- The cone leg specified by the Book is the same leg after lifting
the small sphere, with both copies of the apex point compared. -/
theorem sphereEvaluationEdgeUniverseIso (i : ℕ) :
    (L).map (sphereEvaluationEdge.{u} i) ≫ (lowerUniverseIso i).hom =
      (uliftStdIso.{u,u+1} ⦋1⦌).hom ≫ sphereEvaluationEdge.{u+1} i := by
  let b : (Δ[0] : SSet.{u}) ⟶ Equator i := SSet.const (boundaryLastVertex i)
  let b' : (Δ[0] : SSet.{u+1}) ⟶ Equator i := SSet.const (boundaryLastVertex i)
  let a := (uliftStdIso.{u,u+1} ⦋0⦌).hom
  let J := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u+1}
  let e := uliftJoinIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≪≫
    J.mapIso ((uliftStdIso.{u,u+1} ⦋0⦌).prod (uliftStdIso.{u,u+1} ⦋0⦌))
  have eStd : e ≪≫ LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u+1} 0 0 =
      (L).mapIso (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0) ≪≫
        uliftStdIso.{u,u+1} ⦋1⦌ :=
    HigherToposTheory.RelativeNerve.iso_to_stdSimplex_eq _ _
  have he : (L).map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫ e.hom =
      (uliftStdIso.{u,u+1} ⦋1⦌).hom ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u+1} 0 0).inv := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u+1} 0 0).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have he' := congrArg Iso.hom eStd
    change e.hom ≫ _ = _ at he'
    rw [he']
    exact (Iso.inv_hom_id_assoc ((L).mapIso
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0))) _
  have hb : ((L).map (𝟙 (Δ[0] : SSet.{u})) ×ₘ (L).map b) ≫
      (a ×ₘ (equatorUniverseIso i).hom) =
      (a ×ₘ a) ≫ (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ b') := by
    rw [prod_comp, prod_comp]
    change (((L).map (𝟙 (Δ[0] : SSet.{u})) ≫ a) ×ₘ
        ((L).map b ≫ (equatorUniverseIso i).hom)) =
      ((a ≫ 𝟙 _) ×ₘ (a ≫ b'))
    have ha : (L).map (𝟙 (Δ[0] : SSet.{u})) ≫ a = a ≫ 𝟙 _ := by
      calc
        _ = 𝟙 ((L).obj (Δ[0] : SSet.{u})) ≫ a :=
          congrArg (· ≫ a) ((L).map_id (Δ[0] : SSet.{u}))
        _ = _ := (Category.id_comp _).trans (Category.comp_id _).symm
    exact congrArg₂ (fun f g ↦ f ×ₘ g) ha (equatorUniverseIso_lastVertex i)
  change (L).map ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ b)) ≫
        (lowerUniverseIso i).hom =
    (uliftStdIso.{u,u+1} ⦋1⦌).hom ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u+1} 0 0).inv ≫ J.map (𝟙 _ ×ₘ b')
  rw [Functor.map_comp, Category.assoc, lowerUniverseIso, Iso.trans_hom, ← Category.assoc
    ((L).map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ b))),
    uliftJoinIso_naturality, Category.assoc]
  change (L).map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
      (uliftJoinIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
        J.map ((L).map (𝟙 (Δ[0] : SSet.{u})) ×ₘ (L).map b) ≫
          J.map (a ×ₘ (equatorUniverseIso i).hom) = _
  rw [← Functor.map_comp, hb, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  change ((L).map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
      e.hom) ≫ J.map (𝟙 _ ×ₘ b') = _
  rw [he, Category.assoc]

end
end HigherToposTheory.RelativeHomotopyBoundary
