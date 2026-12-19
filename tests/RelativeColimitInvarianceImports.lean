module

import HigherToposTheory.Chapter4.RelativeColimitInvariance

/-!
Narrow-import witnesses for HTT Propositions 4.3.1.6, 4.3.1.7, and 4.3.1.8. Run with
`lake env lean -DwarningAsError=true tests/RelativeColimitInvarianceImports.lean` after building the
Book.

This file is itself a module, so it sees only what `HigherToposTheory.Chapter4.RelativeColimitInvariance`
publicly exports.
-/

open CategoryTheory SSet HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace RelativeColimitInvarianceImportTests

example {K C D C' D' : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory] [D'.Quasicategory]
    {p : C ⟶ D} {p' : C' ⟶ D'} {f : C ⟶ C'} {g : D ⟶ D'} (w : p ≫ g = f ≫ p')
    [InnerFibration p] [InnerFibration p']
    (hf : SimplicialMap.IsCategoricalEquivalence f)
    (hg : SimplicialMap.IsCategoricalEquivalence g)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) q p) ↔
      trivialKanFibrations
        (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) (q ≫ f) p') :=
  trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCategoricalEquivalence
    w hf hg q

example {K C D C' D' : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory] [D'.Quasicategory]
    {p : C ⟶ D} {p' : C' ⟶ D'} {f : C ⟶ C'} {g : D ⟶ D'} (w : p ≫ g = f ≫ p')
    [InnerFibration p] [InnerFibration p']
    (hf : SSet.categoricalEquivalences f) (hg : SSet.categoricalEquivalences g)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) q p) ↔
      trivialKanFibrations
        (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) (q ≫ f) p') :=
  trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_categoricalEquivalences
    w hf hg q

example {A B C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (p : C ⟶ D) [InnerFibration p] {i : A ⟶ B} (hi : IsCofinal i)
    (q : simplicialJoin B (Δ[0] : SSet.{u}) ⟶ C) :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison (simplicialJoinInl B Δ[0]) q p) ↔
      trivialKanFibrations
        (simplicialUndercategoryRelativeComparison (simplicialJoinInl A Δ[0])
          (simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q) p) :=
  trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal p hi q

example {A B C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (p : C ⟶ D) (hp : IsCocartesianFibration p) {i : A ⟶ B} (hi : IsCofinal i)
    (q : B ⟶ C) (q' : simplicialJoin B (Δ[0] : SSet.{u}) ⟶ D)
    (hq' : simplicialJoinInl B (Δ[0] : SSet.{u}) ≫ q' = q ≫ p)
    (hExists : ∃ r : simplicialJoin A (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl A (Δ[0] : SSet.{u}) ≫ r = i ≫ q ∧
      r ≫ p = simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q' ∧
      trivialKanFibrations
        (simplicialUndercategoryRelativeComparison (simplicialJoinInl A Δ[0]) r p)) :
    ∃ qBar : simplicialJoin B (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl B (Δ[0] : SSet.{u}) ≫ qBar = q ∧
      qBar ≫ p = q' ∧
      trivialKanFibrations
        (simplicialUndercategoryRelativeComparison (simplicialJoinInl B Δ[0]) qBar p) :=
  exists_relativeColimit_of_isCofinal_of_isCocartesianFibration p hp hi q q' hq' hExists

noncomputable example {K C : SSet.{u}} (q : K ⟶ C) :
    (simplicialUndercategory q).op ≅ simplicialOvercategory (SSet.opFunctor.map q) :=
  simplicialUndercategoryOpIso q

example {K C D : SSet.{u}} {p : C ⟶ D} (hp : IsCocartesianFibration p) (q : K ⟶ C) :
    IsCocartesianFibration (simplicialUndercategoryPostcomp q p) :=
  hp.isCocartesianFibration_simplicialUndercategoryPostcomp q

example {X S : SSet.{u}} [S.Quasicategory] {p : X ⟶ S} (hp : IsCocartesianFibration p) :
    SSet.quasicategoryIsofibrations p :=
  hp.quasicategoryIsofibrations

example {A B : SSet.{u}} (i : A ⟶ B) :
    IsCofinal (simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u}))) :=
  isCofinal_simplicialJoin_map_id_point i

example {A U V : SSet.{u}} {k : U ⟶ V} (hk : IsRightAnodyne k) :
    IsRightAnodyne (simplicialJoinBifunctor.map (𝟙 A ×ₘ k)) :=
  isRightAnodyne_simplicialJoin_map_id hk

end RelativeColimitInvarianceImportTests

example : List Lean.Name := [
  ``HigherToposTheory.quasicategoryIsofibrations_of_isLeftFibration,
  ``HigherToposTheory.simplicialUndercategoryOpIso,
  ``HigherToposTheory.simplicialUndercategoryOpIso_postcomp,
  ``HigherToposTheory.IsCocartesianFibration.isCocartesianFibration_simplicialUndercategoryPostcomp,
  ``HigherToposTheory.IsCocartesianFibration.quasicategoryIsofibrations,
  ``HigherToposTheory.trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_categoricalEquivalences,
  ``HigherToposTheory.trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCategoricalEquivalence,
  ``HigherToposTheory.isCofinal_simplicialJoin_map_id_point,
  ``HigherToposTheory.trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal,
  ``HigherToposTheory.isRightAnodyne_simplicialJoin_map_id,
  ``HigherToposTheory.exists_relativeColimit_of_isCofinal_of_isCocartesianFibration
]
