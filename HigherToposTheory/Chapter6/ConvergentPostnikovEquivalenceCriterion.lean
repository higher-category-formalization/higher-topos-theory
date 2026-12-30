module

public import HigherToposTheory.Chapter5.PostnikovTowers
public import HigherToposTheory.Chapter6.GeometricMorphismTruncation
public import HigherToposTheory.Chapter6.LocalicEquivalenceCriterion
public import HigherToposTheory.Chapter7.LocallyHomotopyDimension

import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.LocalHomotopyDimensionPostnikov
import Mathlib.CategoryTheory.Adjunction.Unique
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter7.PostnikovTowerConvergence

/-!
# Geometric morphisms with fully faithful inverse image and convergent Postnikov towers

[HTT Remark 6.3.6.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=656) (April 9, 2017,
printed p. 638): in the situation of HTT Corollary 6.3.6.7, one can eliminate the hypothesis that
`X` is `n`-localic in the presence of suitable finite-dimensionality assumptions on `X` and `Y`
(see §7.2.1).

The exact property supplied by local finite homotopy dimension in §7.2.1
(`IsLocallyOfHomotopyDimensionLE`, HTT Definition 7.2.1.8) via the unconditional
**HTT Proposition 7.2.1.10** (`IsLocallyOfHomotopyDimensionLE.hasConvergentPostnikovTowers` and
`IsLocallyOfHomotopyDimensionLE.postnikovCriterion` in
`HigherToposTheory.Chapter7.LocalHomotopyDimensionPostnikov`) is that Postnikov towers in both `X`
and `Y` are convergent (`PostnikovTowers.HasConvergentPostnikovTowers`, HTT Definition 5.5.6.23)
and coincide with limit towers over Postnikov pretowers (`PostnikovCriterion`).

We prove:

1. **Convergent-Postnikov-tower criterion**
   (`GeometricMorphism.categoricalEquivalences_of_hasConvergentPostnikovTowers_of_essSurj`): if
   `f : X → Y` is a geometric morphism of ∞-topoi whose inverse image `f^*` is fully faithful and
   essentially surjective on `n`-truncated objects for every `n : ℕ`, and both `X` and `Y` have
   convergent Postnikov towers, then `f^*` and `f_*` are categorical equivalences.
2. **Unconditional §7.2.1 finite-homotopy-dimension criterion**
   (`GeometricMorphism.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE_of_essSurj`,
   `GeometricMorphism.isFullyFaithful_inverseImage_of_forall_truncatedObjectsMap`,
   `GeometricMorphism.categoricalEquivalences_iff_forall_truncatedObjectsMap_of_isLocallyOfHomotopyDimensionLE`,
   `GeometricMorphism.categoricalEquivalences_pushforward_iff_forall_truncatedObjectsMap_of_isLocallyOfHomotopyDimensionLE`):
   wiring HTT Proposition 7.2.1.10 discharges the convergent-Postnikov-tower hypotheses whenever
   `X` is locally of homotopy dimension `≤ m` and `Y` is locally of homotopy dimension `≤ n`.
   In this setting, `f_*` (equivalently `f^*`) is a categorical equivalence if and only if
   `f^*` induces categorical equivalences `τ≤k Y ⟶ τ≤k X` for all `k : ℕ` (without assuming full
   faithfulness of `f^*` separately).
3. **Conditional `1`-truncated forms** isolating the remaining HTT Proposition 6.3.6.6 boundary
   (`TruncatedEssentialSurjectivity`) and its gerbe-delooping reduction (`HasGerbeDelooping X`),
   both under convergent Postnikov towers and directly under `IsLocallyOfHomotopyDimensionLE`
   (`GeometricMorphism.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE`,
   `GeometricMorphism.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE_of_hasGerbeDelooping`).

## Proof outline

1. Any left adjoint `L ⊣ R` where both `L` and `R` preserve `n`-truncated objects preserves
   `τ≤n`-localization morphisms (`isLocalizationMorphism_leftAdjoint`), hence carries Postnikov
   towers in `Y` to Postnikov towers in `X` (`GeometricMorphism.isPostnikovTower_comp_inverseImage`).
2. When `L` is moreover fully faithful, `R` carries any `τ≤n`-localization morphism whose
   endpoints lie in the essential image of `L` to a `τ≤n`-localization morphism
   (`isLocalizationMorphism_rightAdjoint_of_isFullyFaithful`), hence for any Postnikov tower
   `F : N(ℤ_{≥ 0}^∞)^op ⟶ X`, the restricted pushforward `pretowerIndexIncl ≫ F ≫ f_*` is a
   Postnikov pretower in `Y`
   (`GeometricMorphism.isPostnikovPretower_restrict_comp_pushforward`).
3. Given `x : X`, HTT Lemma 7.2.1.11 (`exists_postnikovTower_of_vertex`) gives a Postnikov tower
   `F` in `X` with `F(∞) = x`. Convergence of Postnikov towers in `Y` lifts
   `pretowerIndexIncl ≫ F ≫ f_*` to a Postnikov tower `G` in `Y`. Then `G ≫ f^*` is a Postnikov
   tower in `X` whose underlying pretower is homotopic to `pretowerIndexIncl ≫ F` via the counit
   `f_* ≫ f^* ⟹ 𝟙 X` (which is a pointwise equivalence on the essential image of `f^*`).
   Convergence of Postnikov towers in `X` yields `G ≫ f^* ≃ F`, so `f^*(G(∞)) ≃ F(∞) = x`.
4. Conversely, if `X` and `Y` are locally of finite homotopy dimension and `τ≤k f^*` is a
   categorical equivalence for every `k : ℕ`, then for any `y : Y`, taking a Postnikov tower `G`
   in `Y` with `G(∞) = y`: `G ≫ f^*` is a Postnikov tower in `X`, hence a limit tower by
   `PostnikovCriterion X`; the right adjoint `f_*` preserves limits so `G ≫ f^* ≫ f_*` is a limit
   tower in `Y` whose underlying pretower is homotopic to `pretowerIndexIncl ≫ G` via the unit
   `η : 𝟙 Y ⟹ f^* ≫ f_*` (invertible on every `k`-truncated object by Yoneda in `ho(τ≤k Y)`).
   By `PostnikovCriterion Y`, `G ≫ f^* ≫ f_*` is a Postnikov tower in `Y`; since
   `postnikovTowerForget Y` is a categorical equivalence, the unit transformation
   `G ⟶ G ≫ f^* ≫ f_*` is an equivalence of towers, so its evaluation at `∞` (`η_y`) is an
   equivalence, making `f^*` fully faithful.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "preHom" => eHomWhiskerRight H
local notation "eEdge'" => fun e ↦ ForgetEnrichment.homOf H (homotopyEnrichmentEdge e)
local notation "eVertex'" => fun C x ↦ ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex C x)
local notation "hMap'" => fun (f : _ ⟶ _) x y ↦ homotopyHomMap f (x := x) (y := y) rfl rfl

/-! ### Preservation of localization morphisms by adjunctions -/

section AdjunctionLocalization

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

omit [D.Quasicategory] in
set_option backward.isDefEq.respectTransparency false in
private theorem eEdge_comm_of_homMk_comm {a b c d : D _⦋0⦌}
    {f : Edge a b} {g : Edge b d} {h : Edge a c} {k : Edge c d}
    (hcomm : homMk f ≫ homMk g = homMk h ≫ homMk k) :
    eEdge' f ≫ eEdge' g = eEdge' h ≫ eEdge' k := by
  have h1 : eEdge' f = eqToHom (hoToForgetEnrichment_obj a).symm ≫
      (hoToForgetEnrichment D).map (homMk f) ≫ eqToHom (hoToForgetEnrichment_obj b) := eEdge_eq f
  have h2 : eEdge' g = eqToHom (hoToForgetEnrichment_obj b).symm ≫
      (hoToForgetEnrichment D).map (homMk g) ≫ eqToHom (hoToForgetEnrichment_obj d) := eEdge_eq g
  have h3 : eEdge' h = eqToHom (hoToForgetEnrichment_obj a).symm ≫
      (hoToForgetEnrichment D).map (homMk h) ≫ eqToHom (hoToForgetEnrichment_obj c) := eEdge_eq h
  have h4 : eEdge' k = eqToHom (hoToForgetEnrichment_obj c).symm ≫
      (hoToForgetEnrichment D).map (homMk k) ≫ eqToHom (hoToForgetEnrichment_obj d) := eEdge_eq k
  rw [h1, h2, h3, h4]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← Functor.map_comp_assoc, hcomm]

omit [D.Quasicategory] in
private theorem preHom_comm_of_homMk_comm {a b c d : D _⦋0⦌}
    {f : Edge a b} {g : Edge b d} {h : Edge a c} {k : Edge c d}
    (hcomm : homMk f ≫ homMk g = homMk h ≫ homMk k) (z : D _⦋0⦌) :
    preHom (eEdge' g) (eVertex' D z) ≫ preHom (eEdge' f) (eVertex' D z) =
      preHom (eEdge' k) (eVertex' D z) ≫ preHom (eEdge' h) (eVertex' D z) := by
  have he : eEdge' f ≫ eEdge' g = eEdge' h ≫ eEdge' k := eEdge_comm_of_homMk_comm hcomm
  change ((eHomFunctor H (ForgetEnrichment H _)).map (eEdge' g).op).app (eVertex' D z) ≫
      ((eHomFunctor H (ForgetEnrichment H _)).map (eEdge' f).op).app (eVertex' D z) =
    ((eHomFunctor H (ForgetEnrichment H _)).map (eEdge' k).op).app (eVertex' D z) ≫
      ((eHomFunctor H (ForgetEnrichment H _)).map (eEdge' h).op).app (eVertex' D z)
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
    ← op_comp, ← op_comp, he]

omit [C.Quasicategory] [D.Quasicategory] in
set_option backward.isDefEq.respectTransparency false in
private theorem preHom_geometricHomMap {L : C ⟶ D} {R : D ⟶ C}
    (η : AdjunctionUnitTransformation L R) {a b : C _⦋0⦌} (e : Edge a b) (z : D _⦋0⦌) :
    preHom (eEdge' (e.map L)) (eVertex' D z) ≫ η.geometricHomMap a z =
      η.geometricHomMap b z ≫ preHom (eEdge' e) (eVertex' C (R.app (op ⦋0⦌) z)) := by
  dsimp only [AdjunctionUnitTransformation.geometricHomMap]
  rw [← Category.assoc]
  have hmapR : preHom (eEdge' (e.map L)) (eVertex' D z) ≫ hMap' R (L.app (op ⦋0⦌) a) z =
      hMap' R (L.app (op ⦋0⦌) b) z ≫
        preHom (eEdge' ((e.map L).map R)) (eVertex' C (R.app (op ⦋0⦌) z)) :=
    preHom_map R (e.map L) z
  rw [hmapR, Category.assoc, Category.assoc]
  have hnat := SliceClassification.homEdge_naturality η e
  have hEdgeId : e.map (𝟙 C) = e := Edge.ext (by simp [Edge.map_edge])
  have hEdgeLR : e.map (L ≫ R) = (e.map L).map R := Edge.ext (by simp [Edge.map_edge])
  have hηa : SliceClassification.homEdge η a = η.component a := Edge.ext rfl
  have hηb : SliceClassification.homEdge η b = η.component b := Edge.ext rfl
  rw [hEdgeId, hEdgeLR, hηa, hηb] at hnat
  exact congrArg (hMap' R (L.app (op ⦋0⦌) b) z ≫ ·)
    (preHom_comm_of_homMk_comm hnat (R.app (op ⦋0⦌) z)).symm

/-- If `L ⊣ R` is an adjunction of quasicategories such that `L` sends `PC` into `PD` and `R`
sends `PD` into `PC`, then `L` preserves localization morphisms (`PC`-localization morphisms map to
`PD`-localization morphisms). -/
theorem isLocalizationMorphism_leftAdjoint {L : C ⟶ D} {R : D ⟶ C}
    (hLR : IsQuasicategoryLeftAdjoint L R)
    {PC : ObjectProperty C.HomotopyCategory} {PD : ObjectProperty D.HomotopyCategory}
    (hL : ∀ x : C _⦋0⦌, PC (HomotopyCategory.mk x) → PD (HomotopyCategory.mk (L.app (op ⦋0⦌) x)))
    (hR : ∀ y : D _⦋0⦌, PD (HomotopyCategory.mk y) → PC (HomotopyCategory.mk (R.app (op ⦋0⦌) y)))
    {e : (Δ[1] : SSet.{u}) ⟶ C} (he : IsLocalizationMorphism PC e) :
    IsLocalizationMorphism PD (e ≫ L) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).1 hLR
  let a := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let b := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  let e' : Edge a b := edgeOfSimplicialMap e
  have he_eq : SSet.yonedaEquiv.symm e'.edge = e := Equiv.symm_apply_apply _ _
  have heL_eq : SSet.yonedaEquiv.symm (e'.map L).edge = e ≫ L := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, he_eq]
  rw [← he_eq] at he
  rw [← heL_eq, isLocalizationMorphism_iff_isIso_precompose_edge]
  obtain ⟨hb, hpre⟩ := (isLocalizationMorphism_iff_isIso_precompose_edge PC e').1 he
  refine ⟨hL _ hb, fun z hz ↦ ?_⟩
  have h1 : IsIso (η.geometricHomMap a z) := η.isIso_geometricHomMap hη a z
  have h2 : IsIso (η.geometricHomMap b z) := η.isIso_geometricHomMap hη b z
  have h3 : IsIso (preHom (eEdge' e') (eVertex' C (R.app (op ⦋0⦌) z))) := hpre _ (hR z hz)
  have hsq : preHom (eEdge' (e'.map L)) (eVertex' D z) ≫ η.geometricHomMap a z =
      η.geometricHomMap b z ≫ preHom (eEdge' e') (eVertex' C (R.app (op ⦋0⦌) z)) :=
    preHom_geometricHomMap η e' z
  have hcomp : IsIso (preHom (eEdge' (e'.map L)) (eVertex' D z) ≫ η.geometricHomMap a z) := by
    rw [hsq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h2 h3
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ (η.geometricHomMap a z) h1 hcomp

set_option backward.isDefEq.respectTransparency false in
/-- For a fully faithful left adjoint `L ⊣ R`, the counit `ε : R ≫ L ⟹ 𝟙 D` is an equivalence at
every object in the essential image of `L`. -/
private theorem isIso_counit_of_mem_essImage {L : C ⟶ D} {R : D ⟶ C}
    (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit)
    (hFF : SimplicialMap.IsFullyFaithful L)
    (ε : SSet.Homotopy (R ≫ L) (𝟙 D))
    (hTri : ∀ a : C _⦋0⦌,
      (homMk ((SliceClassification.homEdge η a).map L) ≫
        homMk (SliceClassification.homEdge ε (L.app (op ⦋0⦌) a)) :
          HomotopyCategory.mk (L.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk (L.app (op ⦋0⦌) a)) = 𝟙 _)
    {x : D _⦋0⦌} (hx : (mapHomotopyCategory L).essImage (HomotopyCategory.mk x)) :
    IsIso (homMk (SliceClassification.homEdge ε x)) := by
  obtain ⟨a, ⟨i⟩⟩ := hx
  induction a using HomotopyCategory.rec with
  | mk a =>
    change HomotopyCategory.mk (L.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk x at i
    have hηIso : IsIso (homMk (η.component a)) :=
      (η.isFullyFaithful_iff_isIso_component hη).1 hFF a
    have hηEdge : SliceClassification.homEdge η a = η.component a := Edge.ext rfl
    have hLηIso : IsIso (homMk ((SliceClassification.homEdge η a).map L)) := by
      rw [hηEdge]
      exact (mapHomotopyCategory L).map_isIso (homMk (η.component a))
    have hεLa : IsIso (homMk (SliceClassification.homEdge ε (L.app (op ⦋0⦌) a))) := by
      have hcomp : IsIso (homMk ((SliceClassification.homEdge η a).map L) ≫
          homMk (SliceClassification.homEdge ε (L.app (op ⦋0⦌) a))) := by
        rw [hTri a]
        exact inferInstanceAs (IsIso (𝟙 _))
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ (homMk ((SliceClassification.homEdge η a).map L))
        _ hLηIso hcomp
    obtain ⟨u, hu⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom i.hom
    let u' : Edge (L.app (op ⦋0⦌) a) x := u
    have hnat := SliceClassification.homEdge_naturality ε u'
    rw [← mapHomotopyCategory_map_homMk, ← mapHomotopyCategory_map_homMk] at hnat
    have hu' : homMk u' = i.hom := hu
    rw [hu'] at hnat
    have h1 : IsIso ((mapHomotopyCategory (R ≫ L)).map i.hom) := inferInstance
    have h2 : IsIso ((mapHomotopyCategory (𝟙 D)).map i.hom) := inferInstance
    have hcomp : IsIso ((mapHomotopyCategory (R ≫ L)).map i.hom ≫
        homMk (SliceClassification.homEdge ε x)) := by
      rw [hnat]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hεLa h2
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ ((mapHomotopyCategory (R ≫ L)).map i.hom) _ h1 hcomp

/-- If `L ⊣ R` is an adjunction with `L` fully faithful, `L` sends `PC` into `PD`, and `R` sends
`PD` into `PC`, then `R` preserves localization morphisms whose endpoints lie in the essential image
of `L`. -/
theorem isLocalizationMorphism_rightAdjoint_of_isFullyFaithful {L : C ⟶ D} {R : D ⟶ C}
    (hLR : IsQuasicategoryLeftAdjoint L R) (hFF : SimplicialMap.IsFullyFaithful L)
    {PC : ObjectProperty C.HomotopyCategory} {PD : ObjectProperty D.HomotopyCategory}
    (hL : ∀ x : C _⦋0⦌, PC (HomotopyCategory.mk x) → PD (HomotopyCategory.mk (L.app (op ⦋0⦌) x)))
    (hR : ∀ y : D _⦋0⦌, PD (HomotopyCategory.mk y) → PC (HomotopyCategory.mk (R.app (op ⦋0⦌) y)))
    {e : (Δ[1] : SSet.{u}) ⟶ D} (he : IsLocalizationMorphism PD e)
    (hSrc : (mapHomotopyCategory L).essImage
      (HomotopyCategory.mk (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
    (hTgt : (mapHomotopyCategory L).essImage
      (HomotopyCategory.mk (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))) :
    IsLocalizationMorphism PC (e ≫ R) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).1 hLR
  obtain ⟨ε, hTri, -⟩ := SliceClassification.exists_counit η hη
  let a := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let b := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  let e' : Edge a b := edgeOfSimplicialMap e
  have he_eq : SSet.yonedaEquiv.symm e'.edge = e := Equiv.symm_apply_apply _ _
  have heR_eq : SSet.yonedaEquiv.symm (e'.map R).edge = e ≫ R := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, he_eq]
  rw [← he_eq] at he
  rw [← heR_eq, isLocalizationMorphism_iff_isIso_precompose_edge]
  obtain ⟨hb, hpre⟩ := (isLocalizationMorphism_iff_isIso_precompose_edge PD e').1 he
  refine ⟨hR _ hb, fun z hz ↦ ?_⟩
  have h1 : IsIso (hMap' L (R.app (op ⦋0⦌) a) z) := isIso_hMap_of_fullyFaithful L hFF _ z
  have h2 : IsIso (hMap' L (R.app (op ⦋0⦌) b) z) := isIso_hMap_of_fullyFaithful L hFF _ z
  have hε0 : IsIso (eEdge' (SliceClassification.homEdge ε a)) :=
    (isIso_eEdge_iff _).2 (isIso_counit_of_mem_essImage η hη hFF ε hTri hSrc)
  have hε1 : IsIso (eEdge' (SliceClassification.homEdge ε b)) :=
    (isIso_eEdge_iff _).2 (isIso_counit_of_mem_essImage η hη hFF ε hTri hTgt)
  have hpreε0 : IsIso (preHom (eEdge' (SliceClassification.homEdge ε a))
      (eVertex' D (L.app (op ⦋0⦌) z))) := @isIso_preHom _ _ _ _ _ hε0 _
  have hpreε1 : IsIso (preHom (eEdge' (SliceClassification.homEdge ε b))
      (eVertex' D (L.app (op ⦋0⦌) z))) := @isIso_preHom _ _ _ _ _ hε1 _
  have hpreE : IsIso (preHom (eEdge' e') (eVertex' D (L.app (op ⦋0⦌) z))) := hpre _ (hL z hz)
  have hnat := SliceClassification.homEdge_naturality ε e'
  have hEdgeRL : e'.map (R ≫ L) = (e'.map R).map L := Edge.ext (by simp [Edge.map_edge])
  have hEdgeId : e'.map (𝟙 D) = e' := Edge.ext (by simp [Edge.map_edge])
  rw [hEdgeRL, hEdgeId] at hnat
  have hpreNat := preHom_comm_of_homMk_comm hnat (L.app (op ⦋0⦌) z)
  have hpreRL : IsIso (preHom (eEdge' ((e'.map R).map L)) (eVertex' D (L.app (op ⦋0⦌) z))) := by
    have hcomp : IsIso (preHom (eEdge' (SliceClassification.homEdge ε b))
        (eVertex' D (L.app (op ⦋0⦌) z)) ≫
        preHom (eEdge' ((e'.map R).map L)) (eVertex' D (L.app (op ⦋0⦌) z))) := by
      rw [hpreNat]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hpreE hpreε0
    exact @IsIso.of_isIso_comp_left _ _ _ _ _
      (preHom (eEdge' (SliceClassification.homEdge ε b)) (eVertex' D (L.app (op ⦋0⦌) z)))
      _ hpreε1 hcomp
  have hmap : preHom (eEdge' (e'.map R)) (eVertex' C z) ≫ hMap' L (R.app (op ⦋0⦌) a) z =
      hMap' L (R.app (op ⦋0⦌) b) z ≫
        preHom (eEdge' ((e'.map R).map L)) (eVertex' D (L.app (op ⦋0⦌) z)) :=
    preHom_map L (e'.map R) z
  have hcomp2 : IsIso (preHom (eEdge' (e'.map R)) (eVertex' C z) ≫ hMap' L (R.app (op ⦋0⦌) a) z) := by
    rw [hmap]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h2 hpreRL
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ (hMap' L (R.app (op ⦋0⦌) a) z) h1 hcomp2

end AdjunctionLocalization

/-! ### Action of geometric morphisms on Postnikov towers and pretowers -/

section GeometricPostnikov

/-- The inverse image of any geometric morphism carries Postnikov towers to Postnikov towers. -/
theorem GeometricMorphism.isPostnikovTower_comp_inverseImage {X Y : SSet.{max (u + 1) v}}
    [X.Quasicategory] [Y.Quasicategory] (f : GeometricMorphism.{u, v} X Y)
    {G : PostnikovTowers.Tower Y} (hG : IsPostnikovTower G) :
    IsPostnikovTower (G ≫ f.inverseImage) := by
  intro n
  rw [← Category.assoc]
  exact isLocalizationMorphism_leftAdjoint f.adjunction
    (fun y hy ↦ f.isTruncatedObject_inverseImage (n : ℤ) y hy)
    (fun x hx ↦ f.isTruncatedObject_pushforward (n : ℤ) x hx)
    (hG n)

/-- If `f^*` is fully faithful and essentially surjective on `n`-truncated objects for every
`n : ℕ`, then for every Postnikov tower `F` in `X`, the restricted pushforward
`pretowerIndexIncl ≫ F ≫ f_*` is a Postnikov pretower in `Y`. -/
theorem GeometricMorphism.isPostnikovPretower_restrict_comp_pushforward {X Y : SSet.{max (u + 1) v}}
    [X.Quasicategory] [Y.Quasicategory] (f : GeometricMorphism.{u, v} X Y)
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ (n : ℕ) (x : X _⦋0⦌), IsTruncatedObject (n : ℤ) x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x))
    {F : PostnikovTowers.Tower X} (hF : IsPostnikovTower F) :
    PostnikovTowers.IsPostnikovPretower
      (PostnikovTowers.pretowerIndexIncl ≫ F ≫ f.pushforward) := by
  have hPre : PostnikovTowers.IsPostnikovPretower (PostnikovTowers.pretowerIndexIncl ≫ F) :=
    PostnikovTowers.IsPostnikovTower.isPostnikovPretower_restrict hF
  intro n
  rw [← Category.assoc, ← Category.assoc]
  refine isLocalizationMorphism_rightAdjoint_of_isFullyFaithful f.adjunction hFF
    (fun y hy ↦ f.isTruncatedObject_inverseImage (n : ℤ) y hy)
    (fun x hx ↦ f.isTruncatedObject_pushforward (n : ℤ) x hx)
    (hPre n) ?_ ?_
  · have hTruncSrc : IsTruncatedObject ((n + 1 : ℕ) : ℤ)
        ((PostnikovTowers.pretowerSuccEdge n ≫
          PostnikovTowers.pretowerIndexIncl ≫ F).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
        PostnikovTowers.pretowerSuccEdge, PostnikovTowers.pretowerIndexEdge_zero]
      exact hPre.isTruncatedObject (n + 1)
    exact hEss (n + 1) _ hTruncSrc
  · have hTruncTgt : IsTruncatedObject (n : ℤ)
        ((PostnikovTowers.pretowerSuccEdge n ≫
          PostnikovTowers.pretowerIndexIncl ≫ F).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
        PostnikovTowers.pretowerSuccEdge, PostnikovTowers.pretowerIndexEdge_one]
      exact hPre.isTruncatedObject n
    exact hEss n _ hTruncTgt

end GeometricPostnikov

/-! ### Main theorems (HTT Remark 6.3.6.8) -/

section Main

private theorem exists_homotopyCategory_mk_eq' {A : SSet.{u}} (x : A.HomotopyCategory) :
    ∃ a : A _⦋0⦌, HomotopyCategory.mk a = x :=
  ⟨_, HomotopyCategory.objEquiv.symm_apply_apply x⟩

private theorem exists_pretowerIndexVertex_eq (k : PostnikovTowers.pretowerIndex.{u} _⦋0⦌) :
    ∃ n : ℕ, k = PostnikovTowers.pretowerIndexVertex.{u} n :=
  ⟨PostnikovTowers.pretowerIndexVertexVal k,
    PostnikovTowers.pretowerIndexVertexVal_eq_iff.1 rfl⟩

/-- **The convergent-Postnikov-tower step of HTT Remark 6.3.6.8.**
Let `f : X → Y` be a geometric morphism of ∞-topoi in `SSet.{u + 1}` such that `f^*` is fully
faithful and essentially surjective on `n`-truncated objects for every `n : ℕ`. If Postnikov
towers are convergent in both `X` and `Y` (as holds under finite homotopy dimension via HTT
Proposition 7.2.1.10), then `f^*` and `f_*` are categorical equivalences. -/
theorem GeometricMorphism.categoricalEquivalences_of_hasConvergentPostnikovTowers_of_essSurj
    {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} X Y)
    (hConvX : PostnikovTowers.HasConvergentPostnikovTowers X)
    (hConvY : PostnikovTowers.HasConvergentPostnikovTowers Y)
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ (n : ℕ) (x : X _⦋0⦌), IsTruncatedObject (n : ℤ) x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x)) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    f.inverseImage f.pushforward).1 f.adjunction
  obtain ⟨ε, hTri, -⟩ := SliceClassification.exists_counit η hη
  have hES : (mapHomotopyCategory f.inverseImage).EssSurj := by
    refine ⟨fun x₀ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := exists_homotopyCategory_mk_eq' x₀
    -- Step 1: Take a Postnikov tower `F` in `X` with `F(∞) = x` (HTT Lemma 7.2.1.11).
    obtain ⟨F, hF, hFtop⟩ := exists_postnikovTower_of_vertex
      (fun n ↦ f.sourceTopos.isReflectiveSubcategory_truncated (by omega)) x
    -- Step 2: `G₀ = pretowerIndexIncl ≫ F ≫ f_*` is a Postnikov pretower in `Y`.
    let G₀ : PostnikovTowers.Pretower Y := PostnikovTowers.pretowerIndexIncl ≫ F ≫ f.pushforward
    have hG₀ : PostnikovTowers.IsPostnikovPretower G₀ :=
      f.isPostnikovPretower_restrict_comp_pushforward hFF hEss hF
    -- Step 3: Lift `G₀` to a Postnikov tower `G` in `Y` via `HasConvergentPostnikovTowers Y`.
    have hForgetY := (SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hConvY)
    let vG₀ : (PostnikovTowers.postnikovPretowers Y : SSet.{u + 1}) _⦋0⦌ :=
      ⟨PostnikovTowers.pretowerDiagramVertex G₀,
        (mem_fullSubcategory_obj_zero _ _).2 (by
          change PostnikovTowers.IsPostnikovPretower
            (PostnikovTowers.pretowerVertexDiagram (PostnikovTowers.pretowerDiagramVertex G₀))
          rwa [PostnikovTowers.pretowerVertexDiagram_pretowerDiagramVertex])⟩
    obtain ⟨w, ⟨α⟩⟩ := hForgetY.2.mem_essImage (HomotopyCategory.mk vG₀)
    obtain ⟨w, rfl⟩ := exists_homotopyCategory_mk_eq' w
    let G : PostnikovTowers.Tower Y := towerVertexDiagram w.val
    have hG : IsPostnikovTower G := (mem_fullSubcategory_obj_zero _ _).1 w.property
    have hResG_hom : AreHomotopic (PostnikovTowers.pretowerIndexIncl ≫ G) G₀ := by
      have hαCat : HomotopyCategory.mk
          ((PostnikovTowers.towerRestriction Y).app (op ⦋0⦌) w.val) ≅
          HomotopyCategory.mk (PostnikovTowers.pretowerDiagramVertex G₀) :=
        (mapHomotopyCategory (PostnikovTowers.postnikovPretowers Y).ι).mapIso α
      rw [AreHomotopic]
      have h1 : (functorSimplicialSetVertexEquiv PostnikovTowers.pretowerIndex Y).symm
          (PostnikovTowers.pretowerIndexIncl ≫ G) =
          (PostnikovTowers.towerRestriction Y).app (op ⦋0⦌) w.val := by
        apply (functorSimplicialSetVertexEquiv PostnikovTowers.pretowerIndex Y).injective
        rw [Equiv.apply_symm_apply]
        exact (PostnikovTowers.pretowerVertexDiagram_towerRestriction w.val).symm
      have h2 : (functorSimplicialSetVertexEquiv PostnikovTowers.pretowerIndex Y).symm G₀ =
          PostnikovTowers.pretowerDiagramVertex G₀ := rfl
      rw [h1, h2]
      exact ⟨hαCat⟩
    -- Step 4: `G ≫ f^*` is a Postnikov tower in `X`.
    have hGf : IsPostnikovTower (G ≫ f.inverseImage) :=
      f.isPostnikovTower_comp_inverseImage hG
    -- Step 5: `pretowerIndexIncl ≫ G ≫ f^*` is homotopic to `pretowerIndexIncl ≫ F`.
    have hCounitHom : AreHomotopic
        ((PostnikovTowers.pretowerIndexIncl ≫ F) ≫ f.pushforward ≫ f.inverseImage)
        ((PostnikovTowers.pretowerIndexIncl ≫ F) ≫ 𝟙 X) := by
      let Hpre := SliceClassification.homotopyPrecomp (PostnikovTowers.pretowerIndexIncl ≫ F) ε
      refine SliceClassification.areHomotopic_of_homotopy Hpre fun k ↦ ?_
      have hPreF : PostnikovTowers.IsPostnikovPretower (PostnikovTowers.pretowerIndexIncl ≫ F) :=
        PostnikovTowers.IsPostnikovTower.isPostnikovPretower_restrict hF
      obtain ⟨n, rfl⟩ := exists_pretowerIndexVertex_eq k
      rw [SliceClassification.homEdge_homotopyPrecomp]
      exact isIso_counit_of_mem_essImage η hη hFF ε hTri (hEss n _ (hPreF.isTruncatedObject n))
    have hResGf : AreHomotopic
        (PostnikovTowers.pretowerIndexIncl ≫ (G ≫ f.inverseImage))
        (PostnikovTowers.pretowerIndexIncl ≫ F) := by
      have hstep1 : AreHomotopic
          ((PostnikovTowers.pretowerIndexIncl ≫ G) ≫ f.inverseImage)
          (G₀ ≫ f.inverseImage) := hResG_hom.comp_right f.inverseImage
      simpa only [G₀, Category.assoc, Category.comp_id] using hstep1.trans hCounitHom
    -- Step 6: Since `HasConvergentPostnikovTowers X`, `G ≫ f^*` is homotopic to `F`.
    let : (towerCategory X).Quasicategory := quasicategory_ihom _ _
    let : (PostnikovTowers.pretowerCategory X).Quasicategory := quasicategory_ihom _ _
    let : (postnikovTowers X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    let : (PostnikovTowers.postnikovPretowers X : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have hForgetXFF : SimplicialMap.IsFullyFaithful (PostnikovTowers.postnikovTowerForget X) :=
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hConvX)).1
    obtain ⟨ffX⟩ := hForgetXFF.ordinary
    obtain ⟨ffPre⟩ := (isFullyFaithful_fullSubcategory_ι
      (PostnikovTowers.postnikovPretowerProperty X)).ordinary
    let vGf : (postnikovTowers X : SSet.{u + 1}) _⦋0⦌ :=
      ⟨towerDiagramVertex (G ≫ f.inverseImage),
        (mem_fullSubcategory_obj_zero _ _).2 (by
          change IsPostnikovTower (towerVertexDiagram (towerDiagramVertex (G ≫ f.inverseImage)))
          rwa [towerVertexDiagram_towerDiagramVertex])⟩
    let vF : (postnikovTowers X : SSet.{u + 1}) _⦋0⦌ :=
      ⟨towerDiagramVertex F,
        (mem_fullSubcategory_obj_zero _ _).2 (by
          change IsPostnikovTower (towerVertexDiagram (towerDiagramVertex F))
          rwa [towerVertexDiagram_towerDiagramVertex])⟩
    obtain ⟨β⟩ := hResGf
    have hβ_pre :
        HomotopyCategory.mk ((PostnikovTowers.postnikovTowerForget X).app (op ⦋0⦌) vGf) ≅
        HomotopyCategory.mk ((PostnikovTowers.postnikovTowerForget X).app (op ⦋0⦌) vF) := by
      refine ffPre.preimageIso ?_
      change HomotopyCategory.mk
          ((PostnikovTowers.towerRestriction X).app (op ⦋0⦌)
            (towerDiagramVertex (G ≫ f.inverseImage))) ≅
          HomotopyCategory.mk
          ((PostnikovTowers.towerRestriction X).app (op ⦋0⦌)
            (towerDiagramVertex F))
      have heq1 : (PostnikovTowers.towerRestriction X).app (op ⦋0⦌)
          (towerDiagramVertex (G ≫ f.inverseImage)) =
          (functorSimplicialSetVertexEquiv PostnikovTowers.pretowerIndex X).symm
            (PostnikovTowers.pretowerIndexIncl ≫ G ≫ f.inverseImage) := by
        apply (functorSimplicialSetVertexEquiv PostnikovTowers.pretowerIndex X).injective
        rw [Equiv.apply_symm_apply]
        change PostnikovTowers.pretowerVertexDiagram
            ((PostnikovTowers.towerRestriction X).app (op ⦋0⦌)
              (towerDiagramVertex (G ≫ f.inverseImage))) = _
        rw [PostnikovTowers.pretowerVertexDiagram_towerRestriction,
          towerVertexDiagram_towerDiagramVertex]
      have heq2 : (PostnikovTowers.towerRestriction X).app (op ⦋0⦌)
          (towerDiagramVertex F) =
          (functorSimplicialSetVertexEquiv PostnikovTowers.pretowerIndex X).symm
            (PostnikovTowers.pretowerIndexIncl ≫ F) := by
        apply (functorSimplicialSetVertexEquiv PostnikovTowers.pretowerIndex X).injective
        rw [Equiv.apply_symm_apply]
        change PostnikovTowers.pretowerVertexDiagram
            ((PostnikovTowers.towerRestriction X).app (op ⦋0⦌)
              (towerDiagramVertex F)) = _
        rw [PostnikovTowers.pretowerVertexDiagram_towerRestriction,
          towerVertexDiagram_towerDiagramVertex]
      rw [heq1, heq2]
      exact β
    have hβ_pre' :
        (mapHomotopyCategory (PostnikovTowers.postnikovTowerForget X)).obj
          (HomotopyCategory.mk vGf) ≅
        (mapHomotopyCategory (PostnikovTowers.postnikovTowerForget X)).obj
          (HomotopyCategory.mk vF) := by
      rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk]
      exact hβ_pre
    let hTowerIso := (mapHomotopyCategory (postnikovTowers X).ι).mapIso (ffX.preimageIso hβ_pre')
    rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk] at hTowerIso
    change HomotopyCategory.mk (towerDiagramVertex (G ≫ f.inverseImage)) ≅
      HomotopyCategory.mk (towerDiagramVertex F) at hTowerIso
    -- Step 7: Evaluate at `∞` to get `f^*(G(∞)) ≅ F(∞) = x`.
    let hEval := (mapHomotopyCategory (towerEvalTop X)).mapIso hTowerIso
    rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk] at hEval
    have hsrc_eq : (towerEvalTop X).app (op ⦋0⦌) (towerDiagramVertex (G ≫ f.inverseImage)) =
        f.inverseImage.app (op ⦋0⦌) (G.app (op ⦋0⦌) postnikovTopVertex.{u + 1}) := by
      rw [towerEvalTop_app_zero, towerVertexDiagram_towerDiagramVertex]
      rfl
    have htgt_eq : (towerEvalTop X).app (op ⦋0⦌) (towerDiagramVertex F) = x := by
      rw [towerEvalTop_app_zero, towerVertexDiagram_towerDiagramVertex]
      exact hFtop
    rw [hsrc_eq, htgt_eq] at hEval
    exact ⟨HomotopyCategory.mk (G.app (op ⦋0⦌) postnikovTopVertex.{u + 1}), ⟨hEval⟩⟩
  have hInvEq : categoricalEquivalences f.inverseImage :=
    categoricalEquivalences_of_isFullyFaithful hFF hES
  obtain ⟨s, hs₁, hs₂⟩ := (categoricalEquivalences_iff_exists_inverse f.inverseImage).1 hInvEq
  have hunit : AreHomotopic (f.inverseImage ≫ f.pushforward) (𝟙 Y) :=
    f.adjunction.areHomotopic_id_of_isFullyFaithful hFF
  have hs₂' : AreHomotopic (s ≫ f.inverseImage) (𝟙 X) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs₂
  have hps : AreHomotopic f.pushforward s := by
    have a₁ := hs₂'.comp_right f.pushforward
    have a₂ := hunit.comp_left s
    rw [Category.id_comp] at a₁
    rw [Category.comp_id, ← Category.assoc] at a₂
    exact a₁.symm.trans a₂
  have hPushInv : AreHomotopic (f.pushforward ≫ f.inverseImage) (𝟙 X) :=
    (hps.comp_right f.inverseImage).trans hs₂'
  exact ⟨hInvEq, (categoricalEquivalences_iff_exists_inverse f.pushforward).2
    ⟨f.inverseImage, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hPushInv,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hunit⟩⟩

/-- **HTT Remark 6.3.6.8, conditional form**: relative to HTT Proposition 6.3.6.6
(`TruncatedEssentialSurjectivity`).
Let `f : X → Y` be a geometric morphism of ∞-topoi in `SSet.{u + 1}` such that `f^*` is fully
faithful and essentially surjective on `1`-truncated objects, and suppose Postnikov towers are
convergent in both `X` and `Y`. Then `f^*` and `f_*` are categorical equivalences. -/
theorem GeometricMorphism.categoricalEquivalences_of_hasConvergentPostnikovTowers
    {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (h6366 : TruncatedEssentialSurjectivity.{u, u + 1})
    (f : GeometricMorphism.{u, u + 1} X Y)
    (hConvX : PostnikovTowers.HasConvergentPostnikovTowers X)
    (hConvY : PostnikovTowers.HasConvergentPostnikovTowers Y)
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ x : X _⦋0⦌, IsTruncatedObject 1 x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x)) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward :=
  f.categoricalEquivalences_of_hasConvergentPostnikovTowers_of_essSurj hConvX hConvY hFF
    fun n x hx ↦ h6366 f hFF hEss (n : ℤ) x hx

/-- **HTT Remark 6.3.6.8, conditional form**: relative to the gerbe-delooping boundary
`HasGerbeDelooping X` of the Book's proof of Proposition 6.3.6.6.
Let `f : X → Y` be a geometric morphism of ∞-topoi in `SSet.{u + 1}` such that `f^*` is fully
faithful and essentially surjective on `1`-truncated objects, and suppose `X` satisfies
`HasGerbeDelooping` and Postnikov towers are convergent in both `X` and `Y`. Then `f^*` and `f_*`
are categorical equivalences. -/
theorem GeometricMorphism.categoricalEquivalences_of_hasConvergentPostnikovTowers_of_hasGerbeDelooping
    {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} X Y)
    (hConvX : PostnikovTowers.HasConvergentPostnikovTowers X)
    (hConvY : PostnikovTowers.HasConvergentPostnikovTowers Y)
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ x : X _⦋0⦌, IsTruncatedObject 1 x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x))
    (hDeloop : HasGerbeDelooping X) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward :=
  f.categoricalEquivalences_of_hasConvergentPostnikovTowers_of_essSurj hConvX hConvY hFF
    fun n x hx ↦ f.essSurj_truncated_of_hasGerbeDelooping hFF hEss hDeloop (n : ℤ) x hx

end Main

/-! ### Finite homotopy dimension via HTT Proposition 7.2.1.10 (HTT Remark 6.3.6.8) -/

section HomotopyDimension

/-- **HTT Remark 6.3.6.8, unconditional §7.2.1 finite-homotopy-dimension step.**
Let `f : X → Y` be a geometric morphism of ∞-topoi in `SSet.{u + 1}` such that `X` is locally of
homotopy dimension `≤ m` and `Y` is locally of homotopy dimension `≤ n` (HTT Definition 7.2.1.8).
If `f^*` is fully faithful and essentially surjective on `k`-truncated objects for every `k : ℕ`,
then `f^*` and `f_*` are categorical equivalences. The convergent-Postnikov-tower hypotheses are
discharged unconditionally by HTT Proposition 7.2.1.10
(`IsLocallyOfHomotopyDimensionLE.hasConvergentPostnikovTowers`). -/
theorem GeometricMorphism.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE_of_essSurj
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} X Y)
    {m n : WithBot ℕ}
    (hDimX : IsLocallyOfHomotopyDimensionLE.{u} X m)
    (hDimY : IsLocallyOfHomotopyDimensionLE.{u} Y n)
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ (k : ℕ) (x : X _⦋0⦌), IsTruncatedObject (k : ℤ) x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x)) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward := by
  let : X.Quasicategory := f.sourceTopos.connectivityAmbient.quasicategory
  let : Y.Quasicategory := f.targetTopos.connectivityAmbient.quasicategory
  exact f.categoricalEquivalences_of_hasConvergentPostnikovTowers_of_essSurj
    (hDimX.hasConvergentPostnikovTowers f.sourceTopos)
    (hDimY.hasConvergentPostnikovTowers f.targetTopos) hFF hEss

/-- **HTT Remark 6.3.6.8 under local finite homotopy dimension, conditional on HTT Proposition
6.3.6.6 (`TruncatedEssentialSurjectivity`).**
If `X` is locally of homotopy dimension `≤ m` and `Y` is locally of homotopy dimension `≤ n`, and
`f^*` is fully faithful and essentially surjective on `1`-truncated objects, then `f^*` and `f_*`
are categorical equivalences relative only to Proposition 6.3.6.6. -/
theorem GeometricMorphism.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE
    {X Y : SSet.{u + 1}}
    (h6366 : TruncatedEssentialSurjectivity.{u, u + 1})
    (f : GeometricMorphism.{u, u + 1} X Y)
    {m n : WithBot ℕ}
    (hDimX : IsLocallyOfHomotopyDimensionLE.{u} X m)
    (hDimY : IsLocallyOfHomotopyDimensionLE.{u} Y n)
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ x : X _⦋0⦌, IsTruncatedObject 1 x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x)) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward :=
  f.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE_of_essSurj hDimX hDimY hFF
    fun k x hx ↦ h6366 f hFF hEss (k : ℤ) x hx

/-- **HTT Remark 6.3.6.8 under local finite homotopy dimension, conditional on `HasGerbeDelooping`.**
If `X` is locally of homotopy dimension `≤ m` and `Y` is locally of homotopy dimension `≤ n`, `X`
satisfies `HasGerbeDelooping`, and `f^*` is fully faithful and essentially surjective on
`1`-truncated objects, then `f^*` and `f_*` are categorical equivalences. -/
theorem GeometricMorphism.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE_of_hasGerbeDelooping
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} X Y)
    {m n : WithBot ℕ}
    (hDimX : IsLocallyOfHomotopyDimensionLE.{u} X m)
    (hDimY : IsLocallyOfHomotopyDimensionLE.{u} Y n)
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ x : X _⦋0⦌, IsTruncatedObject 1 x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x))
    (hDeloop : HasGerbeDelooping X) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward :=
  f.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE_of_essSurj hDimX hDimY hFF
    fun k x hx ↦ f.essSurj_truncated_of_hasGerbeDelooping hFF hEss hDeloop (k : ℤ) x hx

/-- For any geometric morphism `f : X → Y`, `f^*` is a categorical equivalence if and only if
`f_*` is a categorical equivalence. -/
theorem GeometricMorphism.categoricalEquivalences_inverseImage_iff_pushforward
    {X Y : SSet.{max (u + 1) v}} (f : GeometricMorphism.{u, v} X Y) :
    categoricalEquivalences f.inverseImage ↔ categoricalEquivalences f.pushforward := by
  have : X.Quasicategory := f.leftExact.2.1
  have : Y.Quasicategory := f.leftExact.1
  constructor
  · intro hInv
    have hFF : SimplicialMap.IsFullyFaithful f.inverseImage :=
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hInv)).1
    obtain ⟨s, -, hs₂⟩ := (categoricalEquivalences_iff_exists_inverse f.inverseImage).1 hInv
    have hunit : AreHomotopic (f.inverseImage ≫ f.pushforward) (𝟙 Y) :=
      f.adjunction.areHomotopic_id_of_isFullyFaithful hFF
    have hs₂' : AreHomotopic (s ≫ f.inverseImage) (𝟙 X) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs₂
    have hps : AreHomotopic f.pushforward s := by
      have a₁ := hs₂'.comp_right f.pushforward
      have a₂ := hunit.comp_left s
      rw [Category.id_comp] at a₁
      rw [Category.comp_id, ← Category.assoc] at a₂
      exact a₁.symm.trans a₂
    have hPushInv : AreHomotopic (f.pushforward ≫ f.inverseImage) (𝟙 X) :=
      (hps.comp_right f.inverseImage).trans hs₂'
    exact (categoricalEquivalences_iff_exists_inverse f.pushforward).2
      ⟨f.inverseImage, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hPushInv,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hunit⟩
  · intro hPush
    have : (mapHomotopyCategory f.pushforward).IsEquivalence :=
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        hPush).isEquivalence_mapHomotopyCategory
    obtain ⟨adj⟩ := f.adjunction.nonempty_adjunction
    have : (mapHomotopyCategory f.inverseImage).IsEquivalence := by
      let e := (mapHomotopyCategory f.pushforward).asEquivalence
      exact Functor.isEquivalence_of_iso (Adjunction.leftAdjointUniq adj e.symm.toAdjunction).symm
    exact f.adjunction.categoricalEquivalences_left

/-- If `f^*` is a categorical equivalence, then its restriction `τ≤k f^* : τ≤k Y ⟶ τ≤k X` is a
categorical equivalence for every `k : ℤ`. -/
theorem GeometricMorphism.categoricalEquivalences_truncatedObjectsMap_inverseImage
    {X Y : SSet.{max (u + 1) v}} (f : GeometricMorphism.{u, v} X Y)
    (hInv : categoricalEquivalences f.inverseImage) (k : ℤ) :
    categoricalEquivalences
      (truncatedObjectsMap f.inverseImage k (f.isTruncatedObject_inverseImage k)) := by
  have : X.Quasicategory := f.leftExact.2.1
  have : Y.Quasicategory := f.leftExact.1
  let : (truncatedObjects k X : SSet).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k Y : SSet).Quasicategory := fullSubcategory_quasicategory _
  have hGeom := (SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hInv)
  have hunit : AreHomotopic (f.inverseImage ≫ f.pushforward) (𝟙 Y) :=
    f.adjunction.areHomotopic_id_of_isFullyFaithful hGeom.1
  let Fk := truncatedObjectsMap f.inverseImage k (f.isTruncatedObject_inverseImage k)
  have hFkι : Fk ≫ (truncatedObjects k X).ι = (truncatedObjects k Y).ι ≫ f.inverseImage :=
    truncatedObjectsMap_ι _ _ _
  have hFkFF : SimplicialMap.IsFullyFaithful Fk :=
    isFullyFaithful_restrict_fullSubcategories hGeom.1 hFkι
  have hFkES : (mapHomotopyCategory Fk).EssSurj := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨x, rfl⟩ := exists_homotopyCategory_mk_eq' x
    obtain ⟨y, ⟨a⟩⟩ := hGeom.2.mem_essImage (HomotopyCategory.mk x.val)
    obtain ⟨y, rfl⟩ := exists_homotopyCategory_mk_eq' y
    obtain ⟨e⟩ := AreHomotopic.nonempty_mapHomotopyCategory_iso hunit
    obtain ⟨ffX⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty k X)).ordinary
    let y' : (truncatedObjects k Y : SSet) _⦋0⦌ :=
      ⟨f.pushforward.app (op ⦋0⦌) x.val,
        (mem_fullSubcategory_obj_zero _ _).2 (f.isTruncatedObject_pushforward k _
          (isTruncatedObject_val x))⟩
    have hv : (Fk ≫ (truncatedObjects k X).ι).app (op ⦋0⦌) y' =
        f.inverseImage.app (op ⦋0⦌) (f.pushforward.app (op ⦋0⦌) x.val) := by
      rw [hFkι]; rfl
    refine ⟨HomotopyCategory.mk y',
      ⟨ffX.preimageIso (eqToIso (congrArg HomotopyCategory.mk hv) ≪≫ ?_)⟩⟩
    exact (mapHomotopyCategory f.inverseImage).mapIso
        ((mapHomotopyCategory f.pushforward).mapIso a.symm) ≪≫
      (mapHomotopyCategory f.inverseImage).mapIso (e.app (HomotopyCategory.mk y)) ≪≫ a
  exact categoricalEquivalences_of_isFullyFaithful hFkFF hFkES

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_unit_component_of_truncatedEquivalence
    {X Y : SSet.{max (u + 1) v}} [X.Quasicategory] [Y.Quasicategory]
    (f : GeometricMorphism.{u, v} X Y)
    (η : AdjunctionUnitTransformation f.inverseImage f.pushforward) (hη : η.IsUnit)
    {k : ℤ}
    (hTrunc : categoricalEquivalences
      (truncatedObjectsMap f.inverseImage k (f.isTruncatedObject_inverseImage k)))
    {y : Y _⦋0⦌} (hy : IsTruncatedObject k y) :
    IsIso (homMk (η.component y)) := by
  let : (truncatedObjects k X : SSet).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k Y : SSet).Quasicategory := fullSubcategory_quasicategory _
  let Fk := truncatedObjectsMap f.inverseImage k (f.isTruncatedObject_inverseImage k)
  have hFkι : Fk ≫ (truncatedObjects k X).ι = (truncatedObjects k Y).ι ≫ f.inverseImage :=
    truncatedObjectsMap_ι _ _ _
  have hFkFF : SimplicialMap.IsFullyFaithful Fk :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hTrunc)).1
  obtain ⟨ffFk⟩ := hFkFF.ordinary
  obtain ⟨ffY⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty k Y)).ordinary
  obtain ⟨ffX⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty k X)).ordinary
  have hMapBij (z : Y _⦋0⦌) (hz : IsTruncatedObject k z) :
      Function.Bijective
        (fun ψ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk y ↦
          (mapHomotopyCategory f.inverseImage).map ψ) := by
    let z' : (truncatedObjects k Y : SSet) _⦋0⦌ := ⟨z, (mem_fullSubcategory_obj_zero _ _).2 hz⟩
    let y' : (truncatedObjects k Y : SSet) _⦋0⦌ := ⟨y, (mem_fullSubcategory_obj_zero _ _).2 hy⟩
    have hvz : (Fk ≫ (truncatedObjects k X).ι).app (op ⦋0⦌) z' = f.inverseImage.app (op ⦋0⦌) z := by
      rw [hFkι]; rfl
    have hvy : (Fk ≫ (truncatedObjects k X).ι).app (op ⦋0⦌) y' = f.inverseImage.app (op ⦋0⦌) y := by
      rw [hFkι]; rfl
    let ez : (mapHomotopyCategory (truncatedObjects k X).ι).obj
        ((mapHomotopyCategory Fk).obj (HomotopyCategory.mk z')) ≅
        (mapHomotopyCategory f.inverseImage).obj (HomotopyCategory.mk z) :=
      eqToIso (congrArg HomotopyCategory.mk hvz)
    let ey : (mapHomotopyCategory (truncatedObjects k X).ι).obj
        ((mapHomotopyCategory Fk).obj (HomotopyCategory.mk y')) ≅
        (mapHomotopyCategory f.inverseImage).obj (HomotopyCategory.mk y) :=
      eqToIso (congrArg HomotopyCategory.mk hvy)
    let conjIso :
        ((mapHomotopyCategory (truncatedObjects k X).ι).obj
            ((mapHomotopyCategory Fk).obj (HomotopyCategory.mk z')) ⟶
          (mapHomotopyCategory (truncatedObjects k X).ι).obj
            ((mapHomotopyCategory Fk).obj (HomotopyCategory.mk y'))) ≃
        ((mapHomotopyCategory f.inverseImage).obj (HomotopyCategory.mk z) ⟶
          (mapHomotopyCategory f.inverseImage).obj (HomotopyCategory.mk y)) :=
      { toFun := fun g ↦ ez.inv ≫ g ≫ ey.hom
        invFun := fun g ↦ ez.hom ≫ g ≫ ey.inv
        left_inv := fun g ↦ by
          simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id]
        right_inv := fun g ↦ by
          simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id] }
    have hcomp :
        (fun ψ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk y ↦
          (mapHomotopyCategory f.inverseImage).map ψ) =
        conjIso ∘
        (fun α : (mapHomotopyCategory Fk).obj (HomotopyCategory.mk z') ⟶
            (mapHomotopyCategory Fk).obj (HomotopyCategory.mk y') ↦
          (mapHomotopyCategory (truncatedObjects k X).ι).map α) ∘
        (fun β : HomotopyCategory.mk z' ⟶ HomotopyCategory.mk y' ↦
          (mapHomotopyCategory Fk).map β) ∘
        (fun ψ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk y ↦
          ffY.preimage (X := HomotopyCategory.mk z') (Y := HomotopyCategory.mk y') ψ) := by
      funext ψ
      have h1 : (mapHomotopyCategory (truncatedObjects k Y).ι).map
            (ffY.preimage (X := HomotopyCategory.mk z') (Y := HomotopyCategory.mk y') ψ) = ψ :=
        ffY.map_preimage (X := HomotopyCategory.mk z') (Y := HomotopyCategory.mk y') ψ
      obtain ⟨eβ, heβ⟩ :=
        LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
          (ffY.preimage (X := HomotopyCategory.mk z') (Y := HomotopyCategory.mk y') ψ)
      let eβ' : Edge z' y' := eβ
      have heβ' : homMk eβ' =
          ffY.preimage (X := HomotopyCategory.mk z') (Y := HomotopyCategory.mk y') ψ := heβ
      have hEdgeEq : ((eβ'.map Fk).map (truncatedObjects k X).ι).edge =
          ((eβ'.map (truncatedObjects k Y).ι).map f.inverseImage).edge := by
        have hL : ((eβ'.map Fk).map (truncatedObjects k X).ι).edge =
            (eβ'.map (Fk ≫ (truncatedObjects k X).ι)).edge := by simp [Edge.map_edge]
        have hR : ((eβ'.map (truncatedObjects k Y).ι).map f.inverseImage).edge =
            (eβ'.map ((truncatedObjects k Y).ι ≫ f.inverseImage)).edge := by simp [Edge.map_edge]
        rw [hL, hR, hFkι]
      have hψ_eq : ψ = homMk (eβ'.map (truncatedObjects k Y).ι) := by
        rw [← h1, ← heβ', mapHomotopyCategory_map_homMk]
      simp only [Function.comp_apply, conjIso, Equiv.coe_fn_mk, ez, ey, eqToIso.inv, eqToIso.hom]
      rw [← heβ', mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk, hψ_eq,
        mapHomotopyCategory_map_homMk]
      have key {a b a' b' : X _⦋0⦌} (e₁ : Edge a b) (e₂ : Edge a' b')
          (ha : a = a') (hb : b = b') (he : e₁.edge = e₂.edge) :
          eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e₁ ≫
            eqToHom (congrArg HomotopyCategory.mk hb) = homMk e₂ := by
        subst ha hb
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact congrArg homMk (Edge.ext he)
      exact (key ((eβ'.map Fk).map (truncatedObjects k X).ι)
        ((eβ'.map (truncatedObjects k Y).ι).map f.inverseImage) hvz hvy hEdgeEq).symm
    rw [hcomp]
    exact conjIso.bijective.comp
      ((ffX.homEquiv (X := (mapHomotopyCategory Fk).obj (HomotopyCategory.mk z'))
        (Y := (mapHomotopyCategory Fk).obj (HomotopyCategory.mk y'))).bijective.comp
        ((ffFk.homEquiv (X := HomotopyCategory.mk z') (Y := HomotopyCategory.mk y')).bijective.comp
          (ffY.homEquiv (X := HomotopyCategory.mk z')
            (Y := HomotopyCategory.mk y')).symm.bijective))
  have hPostBij (z : Y _⦋0⦌) (hz : IsTruncatedObject k z) :
      Function.Bijective
        (fun ψ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk y ↦
          ψ ≫ homMk (η.component y)) := by
    have hEq :
        (fun ψ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk y ↦
          ψ ≫ homMk (η.component y)) =
        (fun φ : HomotopyCategory.mk (f.inverseImage.app (op ⦋0⦌) z) ⟶
            HomotopyCategory.mk (f.inverseImage.app (op ⦋0⦌) y) ↦
          homMk (η.component z) ≫ (mapHomotopyCategory f.pushforward).map φ) ∘
        (fun ψ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk y ↦
          (mapHomotopyCategory f.inverseImage).map ψ) := by
      funext ψ
      obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom ψ
      let e' : Edge z y := e
      have hnat := SliceClassification.homEdge_naturality η e'
      have hEdgeId : e'.map (𝟙 Y) = e' := Edge.ext (by simp [Edge.map_edge])
      have hηz : SliceClassification.homEdge η z = η.component z := Edge.ext rfl
      have hηy : SliceClassification.homEdge η y = η.component y := Edge.ext rfl
      rw [hEdgeId, hηz, hηy] at hnat
      change homMk e' ≫ homMk (η.component y) =
        homMk (η.component z) ≫
          (mapHomotopyCategory f.pushforward).map ((mapHomotopyCategory f.inverseImage).map (homMk e'))
      rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
      have hLR : (e'.map f.inverseImage).map f.pushforward =
          e'.map (f.inverseImage ≫ f.pushforward) := Edge.ext (by simp [Edge.map_edge])
      rw [hLR]
      exact hnat
    rw [hEq]
    exact (η.bijective_component_comp hη z (f.inverseImage.app (op ⦋0⦌) y)).comp (hMapBij z hz)
  have hRLy : IsTruncatedObject k (f.pushforward.app (op ⦋0⦌) (f.inverseImage.app (op ⦋0⦌) y)) :=
    f.isTruncatedObject_pushforward k _ (f.isTruncatedObject_inverseImage k _ hy)
  obtain ⟨s, hs⟩ := (hPostBij _ hRLy).2 (𝟙 _)
  dsimp only at hs
  refine ⟨⟨s, ?_, hs⟩⟩
  apply (hPostBij y hy).1
  dsimp only
  rw [Category.assoc, hs]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem isIso_homMk_of_homEdge' {K Y : SSet.{u}} [Y.Quasicategory]
    {a b : K ⟶ Y} (htpy : SSet.Homotopy a b)
    (h : ∀ x : K _⦋0⦌, IsIso (homMk (SliceClassification.homEdge htpy x))) :
    IsIso (homMk ((functorSimplicialSetEdgeEquiv a b).symm htpy)) := by
  refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff
    (P := K) (Q := Y) _).2 fun x ↦ ?_
  let e := (functorSimplicialSetEdgeEquiv a b).symm htpy
  have he : (e.map (evalAtVertex x Y)).edge = (SliceClassification.homEdge htpy x).edge := by
    apply SSet.yonedaEquiv.symm.injective
    refine Eq.trans ?_ (SliceClassification.homEdge_yoneda htpy x).symm
    refine (SSet.yonedaEquiv_symm_comp (X := (ihom K).obj Y) e.edge (evalAtVertex x Y)).symm.trans
      ((comp_evalAtVertex x _).trans (congrArg
        (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) ≫ ·) ?_))
    exact Equiv.apply_symm_apply (functorSimplicialSetSimplexEquiv K Y ⦋1⦌) htpy.h
  have key {p q p' q' : Y _⦋0⦌} (e₁ : Edge p q) (e₂ : Edge p' q') (heq : e₁.edge = e₂.edge)
      (hi : IsIso (homMk e₂)) : IsIso (homMk e₁) := by
    obtain rfl : p = p' := e₁.src_eq.symm.trans ((congrArg (Y.δ 1) heq).trans e₂.src_eq)
    obtain rfl : q = q' := e₁.tgt_eq.symm.trans ((congrArg (Y.δ 0) heq).trans e₂.tgt_eq)
    rwa [Edge.ext heq]
  exact key _ _ he (h x)

set_option backward.isDefEq.respectTransparency false in
/-- If `X` and `Y` are locally of finite homotopy dimension and `f^*` induces a categorical
equivalence `τ≤k Y ⟶ τ≤k X` for every `k : ℕ`, then `f^*` is fully faithful. -/
theorem GeometricMorphism.isFullyFaithful_inverseImage_of_forall_truncatedObjectsMap
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} X Y)
    {m n : WithBot ℕ}
    (hDimX : IsLocallyOfHomotopyDimensionLE.{u} X m)
    (hDimY : IsLocallyOfHomotopyDimensionLE.{u} Y n)
    (hTrunc : ∀ k : ℕ, categoricalEquivalences
      (truncatedObjectsMap f.inverseImage (k : ℤ) (f.isTruncatedObject_inverseImage k))) :
    SimplicialMap.IsFullyFaithful f.inverseImage := by
  let : X.Quasicategory := f.sourceTopos.connectivityAmbient.quasicategory
  let : Y.Quasicategory := f.targetTopos.connectivityAmbient.quasicategory
  let : (towerCategory Y).Quasicategory := quasicategory_ihom _ _
  let : (PostnikovTowers.pretowerCategory Y).Quasicategory := quasicategory_ihom _ _
  let : (postnikovTowers Y : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (PostnikovTowers.postnikovPretowers Y : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    f.inverseImage f.pushforward).1 f.adjunction
  refine (η.isFullyFaithful_iff_isIso_component hη).2 fun y ↦ ?_
  -- Step 1: Take a Postnikov tower `G` in `Y` with `G(∞) = y`.
  obtain ⟨G, hG, hGtop⟩ := exists_postnikovTower_of_vertex
    (fun k ↦ f.targetTopos.isReflectiveSubcategory_truncated (by omega)) y
  -- Step 2: `G ≫ f^*` is a Postnikov tower in `X`, hence a limit tower by `PostnikovCriterion X`.
  have hGf : IsPostnikovTower (G ≫ f.inverseImage) :=
    f.isPostnikovTower_comp_inverseImage hG
  have hGfLim : IsLimitTower (G ≫ f.inverseImage) :=
    ((hDimX.postnikovCriterion f.sourceTopos) (G ≫ f.inverseImage)).1 hGf |>.1
  -- Step 3: Right adjoint `f_*` preserves limits, so `G ≫ f^* ≫ f_*` is a limit tower in `Y`.
  have hGLRLim : IsLimitTower (G ≫ f.inverseImage ≫ f.pushforward) := by
    unfold IsLimitTower towerCone at hGfLim ⊢
    have hcomp : (towerLeftConeIso.{u + 1}.hom ≫ G ≫ f.inverseImage) ≫ f.pushforward =
        towerLeftConeIso.{u + 1}.hom ≫ G ≫ f.inverseImage ≫ f.pushforward := by
      simp only [Category.assoc]
    rw [← hcomp]
    exact f.adjunction.isLimitDiagram_comp _ hGfLim
  -- Step 4: On the underlying pretower, `η` is a pointwise equivalence, so `pretowerIndexIncl ≫
  -- G ≫ f^* ≫ f_*` is a Postnikov pretower in `Y`.
  have hPreG : PostnikovTowers.IsPostnikovPretower (PostnikovTowers.pretowerIndexIncl ≫ G) :=
    PostnikovTowers.IsPostnikovTower.isPostnikovPretower_restrict hG
  have hηPreIso : ∀ k : PostnikovTowers.pretowerIndex.{u + 1} _⦋0⦌,
      IsIso (homMk (SliceClassification.homEdge
        (SliceClassification.homotopyPrecomp (PostnikovTowers.pretowerIndexIncl ≫ G) η) k)) := by
    intro k
    obtain ⟨j, rfl⟩ := exists_pretowerIndexVertex_eq k
    rw [SliceClassification.homEdge_homotopyPrecomp]
    have hηcomp : SliceClassification.homEdge η
        ((PostnikovTowers.pretowerIndexIncl ≫ G).app (op ⦋0⦌)
          (PostnikovTowers.pretowerIndexVertex j)) =
        η.component ((PostnikovTowers.pretowerIndexIncl ≫ G).app (op ⦋0⦌)
          (PostnikovTowers.pretowerIndexVertex j)) := Edge.ext rfl
    rw [hηcomp]
    exact isIso_unit_component_of_truncatedEquivalence f η hη (hTrunc j)
      (hPreG.isTruncatedObject j)
  let htpyPre := SliceClassification.homotopyPrecomp (PostnikovTowers.pretowerIndexIncl ≫ G) η
  have hPreIso : IsIso (homMk ((functorSimplicialSetEdgeEquiv _ _).symm htpyPre)) :=
    isIso_homMk_of_homEdge' htpyPre hηPreIso
  have hPreGLR : PostnikovTowers.IsPostnikovPretower
      (PostnikovTowers.pretowerIndexIncl ≫ G ≫ f.inverseImage ≫ f.pushforward) := by
    have hα : HomotopyCategory.mk
        (PostnikovTowers.pretowerDiagramVertex (PostnikovTowers.pretowerIndexIncl ≫ G)) ≅
      HomotopyCategory.mk
        (PostnikovTowers.pretowerDiagramVertex
          (PostnikovTowers.pretowerIndexIncl ≫ G ≫ f.inverseImage ≫ f.pushforward)) := by
      refine eqToIso (congrArg HomotopyCategory.mk ?_) ≪≫
        @asIso _ _ _ _ _ hPreIso ≪≫
        eqToIso (congrArg HomotopyCategory.mk ?_)
      · change PostnikovTowers.pretowerDiagramVertex (PostnikovTowers.pretowerIndexIncl ≫ G) =
          PostnikovTowers.pretowerDiagramVertex ((PostnikovTowers.pretowerIndexIncl ≫ G) ≫ 𝟙 Y)
        rw [Category.comp_id]
      · change PostnikovTowers.pretowerDiagramVertex
            ((PostnikovTowers.pretowerIndexIncl ≫ G) ≫ f.inverseImage ≫ f.pushforward) =
          PostnikovTowers.pretowerDiagramVertex
            (PostnikovTowers.pretowerIndexIncl ≫ G ≫ f.inverseImage ≫ f.pushforward)
        rw [Category.assoc]
    have hiff := PostnikovTowers.isPostnikovPretower_iff_of_iso hα
    rw [PostnikovTowers.pretowerVertexDiagram_pretowerDiagramVertex,
      PostnikovTowers.pretowerVertexDiagram_pretowerDiagramVertex] at hiff
    exact hiff.1 hPreG
  -- Step 5: By `PostnikovCriterion Y`, `G ≫ f^* ≫ f_*` is a Postnikov tower in `Y`.
  have hGLR : IsPostnikovTower (G ≫ f.inverseImage ≫ f.pushforward) :=
    ((hDimY.postnikovCriterion f.targetTopos) (G ≫ f.inverseImage ≫ f.pushforward)).2
      ⟨hGLRLim, hPreGLR⟩
  -- Step 6: The unit transformation `htpyG : G ≫ 𝟙 Y ⟶ G ≫ f^* ≫ f_*` restricts to an
  -- equivalence in `Post(Y)`, hence is an equivalence in `Post+(Y)` by
  -- `HasConvergentPostnikovTowers Y`.
  let htpyG := SliceClassification.homotopyPrecomp G η
  let eH : Edge (towerDiagramVertex (G ≫ 𝟙 Y))
      (towerDiagramVertex (G ≫ f.inverseImage ≫ f.pushforward)) :=
    (functorSimplicialSetEdgeEquiv (G ≫ 𝟙 Y) (G ≫ f.inverseImage ≫ f.pushforward)).symm htpyG
  let vG : (postnikovTowers Y : SSet.{u + 1}) _⦋0⦌ :=
    ⟨towerDiagramVertex (G ≫ 𝟙 Y), (mem_fullSubcategory_obj_zero _ _).2 (by
      change IsPostnikovTower (towerVertexDiagram (towerDiagramVertex (G ≫ 𝟙 Y)))
      rw [towerVertexDiagram_towerDiagramVertex, Category.comp_id]
      exact hG)⟩
  let vGLR : (postnikovTowers Y : SSet.{u + 1}) _⦋0⦌ :=
    ⟨towerDiagramVertex (G ≫ f.inverseImage ≫ f.pushforward),
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change IsPostnikovTower
          (towerVertexDiagram (towerDiagramVertex (G ≫ f.inverseImage ≫ f.pushforward)))
        rwa [towerVertexDiagram_towerDiagramVertex])⟩
  obtain ⟨ffTow⟩ := (isFullyFaithful_fullSubcategory_ι (postnikovTowerProperty Y)).ordinary
  obtain ⟨ffPre⟩ := (isFullyFaithful_fullSubcategory_ι
    (PostnikovTowers.postnikovPretowerProperty Y)).ordinary
  let u : HomotopyCategory.mk vG ⟶ HomotopyCategory.mk vGLR :=
    ffTow.preimage (X := HomotopyCategory.mk vG) (Y := HomotopyCategory.mk vGLR) (homMk eH)
  have hu_ι : (mapHomotopyCategory (postnikovTowers Y).ι).map u = homMk eH :=
    ffTow.map_preimage (X := HomotopyCategory.mk vG) (Y := HomotopyCategory.mk vGLR) (homMk eH)
  -- The image of `eH` under `towerRestriction Y` equals the edge for `htpyPre`, which is an iso.
  have hResEdge : (eH.map (PostnikovTowers.towerRestriction Y)).edge =
      ((functorSimplicialSetEdgeEquiv _ _).symm htpyPre).edge := by
    apply (functorSimplicialSetSimplexEquiv PostnikovTowers.pretowerIndex Y ⦋1⦌).injective
    change uncurry (SSet.yonedaEquiv.symm (eH.map (PostnikovTowers.towerRestriction Y)).edge) =
      uncurry (SSet.yonedaEquiv.symm ((functorSimplicialSetEdgeEquiv _ _).symm htpyPre).edge)
    have h1 : SSet.yonedaEquiv.symm (eH.map (PostnikovTowers.towerRestriction Y)).edge =
        SSet.yonedaEquiv.symm eH.edge ≫ PostnikovTowers.towerRestriction Y :=
      (SSet.yonedaEquiv_symm_comp eH.edge (PostnikovTowers.towerRestriction Y)).symm
    rw [h1]
    have huncurry_pre : uncurry (SSet.yonedaEquiv.symm eH.edge ≫
        (MonoidalClosed.pre PostnikovTowers.pretowerIndexIncl.{u + 1}).app Y) =
        (PostnikovTowers.pretowerIndexIncl.{u + 1} ▷ Δ[1]) ≫
          uncurry (SSet.yonedaEquiv.symm eH.edge) := by
      rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc]
      rfl
    change uncurry (SSet.yonedaEquiv.symm eH.edge ≫
      (MonoidalClosed.pre PostnikovTowers.pretowerIndexIncl.{u + 1}).app Y) =
        uncurry (SSet.yonedaEquiv.symm ((functorSimplicialSetEdgeEquiv _ _).symm htpyPre).edge)
    rw [huncurry_pre]
    have hleft : uncurry (SSet.yonedaEquiv.symm eH.edge) = htpyG.h :=
      Equiv.apply_symm_apply (functorSimplicialSetSimplexEquiv _ Y ⦋1⦌) htpyG.h
    have hright : uncurry (SSet.yonedaEquiv.symm
        ((functorSimplicialSetEdgeEquiv _ _).symm htpyPre).edge) = htpyPre.h :=
      Equiv.apply_symm_apply (functorSimplicialSetSimplexEquiv _ Y ⦋1⦌) htpyPre.h
    rw [hleft, hright]
    dsimp only [htpyG, htpyPre, SliceClassification.homotopyPrecomp]
    rw [← Category.assoc, MonoidalCategory.comp_whiskerRight]
  have hResIso : IsIso ((mapHomotopyCategory (PostnikovTowers.towerRestriction Y)).map (homMk eH)) := by
    rw [mapHomotopyCategory_map_homMk]
    have key {p q p' q' : (PostnikovTowers.pretowerCategory Y) _⦋0⦌}
        (e₁ : Edge p q) (e₂ : Edge p' q') (heq : e₁.edge = e₂.edge)
        (hi : IsIso (homMk e₂)) : IsIso (homMk e₁) := by
      obtain rfl : p = p' := e₁.src_eq.symm.trans
        ((congrArg ((PostnikovTowers.pretowerCategory Y).δ 1) heq).trans e₂.src_eq)
      obtain rfl : q = q' := e₁.tgt_eq.symm.trans
        ((congrArg ((PostnikovTowers.pretowerCategory Y).δ 0) heq).trans e₂.tgt_eq)
      rwa [Edge.ext heq]
    exact key _ _ hResEdge hPreIso
  have hForgetIso : IsIso ((mapHomotopyCategory (PostnikovTowers.postnikovTowerForget Y)).map u) := by
    obtain ⟨eu, heu⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom u
    let eu' : Edge vG vGLR := eu
    have heu' : homMk eu' = u := heu
    have hι : (mapHomotopyCategory (PostnikovTowers.postnikovPretowers Y).ι).map
          ((mapHomotopyCategory (PostnikovTowers.postnikovTowerForget Y)).map u) =
        (mapHomotopyCategory (PostnikovTowers.towerRestriction Y)).map (homMk eH) := by
      rw [← hu_ι, ← heu', mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
        mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
      have hEdge : (eu'.map (PostnikovTowers.postnikovTowerForget Y)).map
            (PostnikovTowers.postnikovPretowers Y).ι =
          (eu'.map (postnikovTowers Y).ι).map (PostnikovTowers.towerRestriction Y) := by
        apply Edge.ext
        exact congrArg (fun φ : (postnikovTowers Y : SSet.{u + 1}) ⟶
            PostnikovTowers.pretowerCategory Y ↦ φ.app (op ⦋1⦌) eu'.edge)
          (PostnikovTowers.postnikovTowerForget_ι Y)
      rw [hEdge]
    have hIsoMap : IsIso ((mapHomotopyCategory (PostnikovTowers.postnikovPretowers Y).ι).map
        ((mapHomotopyCategory (PostnikovTowers.postnikovTowerForget Y)).map u)) := by
      rw [hι]; exact hResIso
    exact ffPre.isIso_of_isIso_map _
  have : (mapHomotopyCategory (PostnikovTowers.postnikovTowerForget Y)).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (hDimY.hasConvergentPostnikovTowers f.targetTopos)).isEquivalence_mapHomotopyCategory
  have huIso : IsIso u :=
    isIso_of_reflects_iso u (mapHomotopyCategory (PostnikovTowers.postnikovTowerForget Y))
  -- Step 7: Evaluate `u` at `∞` (`towerEvalTop Y`) to obtain `IsIso (homMk (η.component y))`.
  have heH_iso : IsIso (homMk eH) := by
    rw [← hu_ι]
    exact (mapHomotopyCategory (postnikovTowers Y).ι).map_isIso u
  have hEvalIso : IsIso (homMk (eH.map (towerEvalTop Y))) := by
    rw [← mapHomotopyCategory_map_homMk]
    exact (mapHomotopyCategory (towerEvalTop Y)).map_isIso (homMk eH)
  have hEvalEdge : (eH.map (towerEvalTop Y)).edge = (η.component y).edge := by
    apply SSet.yonedaEquiv.symm.injective
    have h1 : SSet.yonedaEquiv.symm (eH.map (towerEvalTop Y)).edge =
        SSet.yonedaEquiv.symm eH.edge ≫ towerEvalTop Y :=
      (SSet.yonedaEquiv_symm_comp eH.edge (towerEvalTop Y)).symm
    rw [h1, comp_towerEvalTop]
    have hleft : uncurry (SSet.yonedaEquiv.symm eH.edge) = htpyG.h :=
      Equiv.apply_symm_apply (functorSimplicialSetSimplexEquiv _ Y ⦋1⦌) htpyG.h
    rw [hleft]
    have hη_top : (SliceClassification.homEdge htpyG postnikovTopVertex.{u + 1}).edge =
        (η.component y).edge := by
      rw [SliceClassification.homEdge_homotopyPrecomp]
      change (η.component (G.app (op ⦋0⦌) postnikovTopVertex.{u + 1})).edge = (η.component y).edge
      exact congrArg (fun z ↦ (η.component z).edge) hGtop
    rw [← hη_top]
    exact (SliceClassification.homEdge_yoneda htpyG postnikovTopVertex.{u + 1}).symm
  have key {p q p' q' : Y _⦋0⦌} (e₁ : Edge p q) (e₂ : Edge p' q') (heq : e₁.edge = e₂.edge)
      (hi : IsIso (homMk e₁)) : IsIso (homMk e₂) := by
    obtain rfl : p = p' := e₁.src_eq.symm.trans ((congrArg (Y.δ 1) heq).trans e₂.src_eq)
    obtain rfl : q = q' := e₁.tgt_eq.symm.trans ((congrArg (Y.δ 0) heq).trans e₂.tgt_eq)
    rwa [← Edge.ext heq]
  exact key _ _ hEvalEdge hEvalIso

/-- **HTT Remark 6.3.6.8, full `τ≤k`-equivalence characterization under local finite homotopy
dimension.** Let `f : X → Y` be a geometric morphism between ∞-topoi in `SSet.{u + 1}` which are
locally of finite homotopy dimension (`IsLocallyOfHomotopyDimensionLE`). Then `f^*` and `f_*` are
categorical equivalences if and only if `f^*` induces a categorical equivalence `τ≤k Y ⟶ τ≤k X`
for every `k : ℕ`. -/
theorem GeometricMorphism.categoricalEquivalences_iff_forall_truncatedObjectsMap_of_isLocallyOfHomotopyDimensionLE
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} X Y)
    {m n : WithBot ℕ}
    (hDimX : IsLocallyOfHomotopyDimensionLE.{u} X m)
    (hDimY : IsLocallyOfHomotopyDimensionLE.{u} Y n) :
    (categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward) ↔
      ∀ k : ℕ, categoricalEquivalences
        (truncatedObjectsMap f.inverseImage (k : ℤ) (f.isTruncatedObject_inverseImage k)) := by
  let : X.Quasicategory := f.sourceTopos.connectivityAmbient.quasicategory
  let : Y.Quasicategory := f.targetTopos.connectivityAmbient.quasicategory
  refine ⟨fun ⟨hInv, _⟩ k ↦ f.categoricalEquivalences_truncatedObjectsMap_inverseImage hInv k,
    fun hTrunc ↦ ?_⟩
  have hFF : SimplicialMap.IsFullyFaithful f.inverseImage :=
    f.isFullyFaithful_inverseImage_of_forall_truncatedObjectsMap hDimX hDimY hTrunc
  refine f.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE_of_essSurj hDimX hDimY hFF
    fun k x hx ↦ ?_
  let : (truncatedObjects (k : ℤ) X : SSet).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects (k : ℤ) Y : SSet).Quasicategory := fullSubcategory_quasicategory _
  have hES := ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ (hTrunc k))).2
  let x' : (truncatedObjects (k : ℤ) X : SSet) _⦋0⦌ :=
    ⟨x, (mem_fullSubcategory_obj_zero _ _).2 hx⟩
  obtain ⟨y, ⟨i⟩⟩ := hES.mem_essImage (HomotopyCategory.mk x')
  obtain ⟨y, rfl⟩ := exists_homotopyCategory_mk_eq' y
  have hι := (mapHomotopyCategory (truncatedObjects (k : ℤ) X).ι).mapIso i
  have hcomm :
      (mapHomotopyCategory (truncatedObjects (k : ℤ) X).ι).obj
        ((mapHomotopyCategory (truncatedObjectsMap f.inverseImage (k : ℤ)
          (f.isTruncatedObject_inverseImage k))).obj (HomotopyCategory.mk y)) =
      (mapHomotopyCategory f.inverseImage).obj (HomotopyCategory.mk y.val) := by
    rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk]
    have hv : (truncatedObjectsMap f.inverseImage (k : ℤ) (f.isTruncatedObject_inverseImage k) ≫
        (truncatedObjects (k : ℤ) X).ι).app (op ⦋0⦌) y = f.inverseImage.app (op ⦋0⦌) y.val := by
      rw [truncatedObjectsMap_ι]; rfl
    exact congrArg HomotopyCategory.mk hv
  exact ⟨HomotopyCategory.mk y.val, ⟨eqToIso hcomm.symm ≪≫ hι⟩⟩

/-- **HTT Remark 6.3.6.8, pushforward `iff` form under local finite homotopy dimension.**
For a geometric morphism `f : X → Y` between ∞-topoi in `SSet.{u + 1}` locally of finite homotopy
dimension, `f_*` is a categorical equivalence if and only if `f^*` induces a categorical
equivalence `τ≤k Y ⟶ τ≤k X` for every `k : ℕ`. -/
theorem GeometricMorphism.categoricalEquivalences_pushforward_iff_forall_truncatedObjectsMap_of_isLocallyOfHomotopyDimensionLE
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} X Y)
    {m n : WithBot ℕ}
    (hDimX : IsLocallyOfHomotopyDimensionLE.{u} X m)
    (hDimY : IsLocallyOfHomotopyDimensionLE.{u} Y n) :
    categoricalEquivalences f.pushforward ↔
      ∀ k : ℕ, categoricalEquivalences
        (truncatedObjectsMap f.inverseImage (k : ℤ) (f.isTruncatedObject_inverseImage k)) := by
  rw [← f.categoricalEquivalences_iff_forall_truncatedObjectsMap_of_isLocallyOfHomotopyDimensionLE
    hDimX hDimY]
  exact ⟨fun h ↦ ⟨f.categoricalEquivalences_inverseImage_iff_pushforward.2 h, h⟩, fun h ↦ h.2⟩

end HomotopyDimension

end

end HigherToposTheory
