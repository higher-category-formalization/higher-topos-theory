module

public import HigherToposTheory.Chapter5.RealizedCoherentBoundary
public import LeanFormalizations.Quasicategories.CoherentInnerHornAttachment

import all HigherToposTheory.Chapter5.CoherentNerveBoundaryFillers
import all LeanFormalizations.Quasicategories.CoherentInnerHornAttachment

/-!
# The enriched attachment of a coherent simplex

The generating-cofibration step in the proof of
[HTT Theorem 2.2.5.1, April 2017, printed p. 90](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=108)
presents the coherent realization of each positive-dimensional boundary
inclusion as a walking-arrow pushout. The maps below are the literal
first-to-last Hom map and its two endpoint functors.
-/

public section

open CategoryTheory EnrichedCategory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.CoherentBoundaryAttachment

open LeanFormalizations.Quasicategories
open SimplicialWalkingArrow CoherentWeight RealizedCoherentBoundary CoherentNerveBoundaryFillers
open RightMappingComparison
attribute [local instance] enrichedFunctorCategory

noncomputable section

/-- The first object in the realized boundary. -/
abbrev boundaryFirst (m : ℕ) := boundaryVertex.{u} m 0

/-- The last object in the realized boundary. -/
abbrev boundaryLast (m : ℕ) := boundaryVertex.{u} m (Fin.last (m + 1))

/-- The first-to-last Hom of the actual coherent realization of the boundary. -/
abbrev boundaryHom (m : ℕ) : SSet.{u} :=
  boundaryFirst.{u} m ⟶[SSet.{u}] boundaryLast.{u} m

/-- The first-to-last Hom in the coherent realization of the simplex. -/
abbrev simplexHom (m : ℕ) : SSet.{u} :=
  (inclusion m).obj (boundaryFirst.{u} m) ⟶[SSet.{u}] (inclusion m).obj (boundaryLast.{u} m)

/-- The actual map on the endpoint Hom induced by inclusion. -/
abbrev endpointInclusion (m : ℕ) : boundaryHom.{u} m ⟶ simplexHom.{u} m :=
  (inclusion m).map (boundaryFirst m) (boundaryLast m)

/-- The identity on the marked endpoint Hom, viewed as an enriched functor into the boundary. -/
abbrev boundaryAttachment (m : ℕ) :
    asSCat (boundaryHom.{u} m) ⟶ coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) :=
  (simplicialHomAttachment (boundaryFirst m) (boundaryLast m)).val

/-- The identity on the marked endpoint Hom, viewed as an enriched functor into the simplex. -/
abbrev simplexAttachment (m : ℕ) :
    asSCat (simplexHom.{u} m) ⟶ coherentRealization.obj (Δ[m + 1] : SSet.{u}) :=
  (simplicialHomAttachment ((inclusion m).obj (boundaryFirst m))
    ((inclusion m).obj (boundaryLast m))).val

private theorem attachment_comm (m : ℕ) :
    walkingSimplicialArrow.map (endpointInclusion.{u} m) ≫ simplexAttachment m =
      boundaryAttachment m ≫ inclusion m := by
  have h := simplicialHomAttachment_naturality
    (x := boundaryFirst.{u} m) (y := boundaryLast.{u} m) (inclusion m) rfl rfl
  have hMap : homMap (inclusion m) (a := boundaryFirst m) (b := boundaryLast m) rfl rfl =
      endpointInclusion m := Category.comp_id _
  rw [hMap] at h
  exact h

private abbrev EndpointExtension {m : ℕ} {D : SmallSimplicialCategory.{u}}
    (F : coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) ⟶ D) :=
  { H : coherentRealization.obj (Δ[m + 1] : SSet.{u}) ⟶ D // inclusion m ≫ H = F }

private theorem existsUnique_attachment_desc {m : ℕ} {D : SmallSimplicialCategory.{u}}
    (P : asSCat (simplexHom.{u} m) ⟶ D)
    (F : coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) ⟶ D)
    (w : walkingSimplicialArrow.map (endpointInclusion m) ≫ P = boundaryAttachment m ≫ F) :
    ∃! H : coherentRealization.obj (Δ[m + 1] : SSet.{u}) ⟶ D,
      simplexAttachment m ≫ H = P ∧ inclusion m ≫ H = F := by
  obtain ⟨f₀, rfl⟩ := (coherentRealizationAdjunction.homEquiv _ _).symm.surjective F
  let F := boundaryAdjunct f₀
  let a := boundaryFirst.{u} m
  let b := boundaryLast.{u} m
  have hx : P.obj .source = F.obj a :=
    (congrArg (fun G : asSCat (boundaryHom.{u} m) ⟶ D ↦ G.obj .source) w).trans
      (congrArg F.obj (simplicialHomAttachment a b).property.1)
  have hy : P.obj .target = F.obj b :=
    (congrArg (fun G : asSCat (boundaryHom.{u} m) ⟶ D ↦ G.obj .target) w).trans
      (congrArg F.obj (simplicialHomAttachment a b).property.2)
  let markedP : MarkedEnrichedFunctor (A := asSCat (simplexHom m)) .source .target
      (F.obj a) (F.obj b) := ⟨P, hx, hy⟩
  let k := markedFunctorEquiv (simplexHom m) (F.obj a) (F.obj b) markedP
  have hk : endpointInclusion m ≫ k = F.map a b := by
    let pre : MarkedEnrichedFunctor (A := asSCat (boundaryHom m)) .source .target
        (F.obj a) (F.obj b) := ⟨walkingSimplicialArrow.map (endpointInclusion m) ≫ P, hx, hy⟩
    let classify := markedFunctorEquiv (boundaryHom m) (F.obj a) (F.obj b)
    have hw : pre = markedCellComp (x := a) (y := b) F rfl rfl := Subtype.ext w
    exact (markedFunctorEquiv_precomp _ _ _ markedP).symm.trans
      ((congrArg classify hw).trans ((classify_markedCell_comp F rfl rfl).trans (Category.comp_id _)))
  have hc : (simplicialCubeBoundary m).ι ≫ (simplexHomIso m).inv ≫ k = endpointBoundaryMap f₀ := by
    apply (cancel_epi (boundaryHomIso m).hom).mp
    rw [← Category.assoc, boundaryHomIso_ι, Category.assoc, Iso.hom_inv_id_assoc, hk]
    exact ((boundaryHomIso m).hom_inv_id_assoc _).symm
  let k' : CubeFillers f₀ := ⟨(simplexHomIso m).inv ≫ k, hc⟩
  obtain ⟨H, hH⟩ := (realizationEndpointMap_bijective f₀).2 k'
  have cmp (G : EndpointExtension F) :
      (realizationEndpointMap f₀ G).val =
        (simplexHomIso m).inv ≫ homMap G.val
          (congrArg (fun T : _ ⟶ D ↦ T.obj a) G.prop)
          (congrArg (fun T : _ ⟶ D ↦ T.obj b) G.prop) := by
    exact Category.assoc _ _ _
  have forth (G : EndpointExtension F) : simplexAttachment m ≫ G.val = P ↔
      realizationEndpointMap f₀ G = k' := by
    let G' := markedCellComp G.val (congrArg (fun T : _ ⟶ D ↦ T.obj a) G.prop)
      (congrArg (fun T : _ ⟶ D ↦ T.obj b) G.prop)
    let classify := markedFunctorEquiv (simplexHom m) (F.obj a) (F.obj b)
    have hh : classify G' = homMap G.val
        (congrArg (fun T : _ ⟶ D ↦ T.obj a) G.prop)
        (congrArg (fun T : _ ⟶ D ↦ T.obj b) G.prop) := classify_markedCell_comp _ _ _
    constructor
    · intro e
      apply Subtype.ext
      rw [cmp, ← hh, show G' = markedP from Subtype.ext e]
    · intro e
      change G'.val = markedP.val
      apply congrArg Subtype.val
      apply classify.injective
      rw [hh]
      apply (cancel_epi (simplexHomIso m).inv).mp
      exact (cmp G).symm.trans (congrArg Subtype.val e)
  refine ⟨H.val, ⟨(forth H).2 hH, H.prop⟩, fun G hG ↦ ?_⟩
  exact congrArg Subtype.val
    ((realizationEndpointMap_bijective f₀).1 (((forth ⟨G, hG.2⟩).1 hG.1).trans hH.symm))

/-- The actual coherent boundary inclusion is the enriched pushout of the
walking-arrow map on its literal first-to-last Hom. -/
theorem isPushout_realizedBoundaryHomAttachment (m : ℕ) :
    IsPushout (walkingSimplicialArrow.map (endpointInclusion.{u} m))
      (boundaryAttachment m) (simplexAttachment m) (inclusion m) := by
  classical
  let unique (s : PushoutCocone (walkingSimplicialArrow.map (endpointInclusion.{u} m))
      (boundaryAttachment m)) := existsUnique_attachment_desc s.inl s.inr s.condition
  exact IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (attachment_comm m)
    (fun s ↦ (unique s).exists.choose)
    (fun s ↦ (unique s).exists.choose_spec.1)
    (fun s ↦ (unique s).exists.choose_spec.2)
    (fun s G h₁ h₂ ↦ (unique s).unique ⟨h₁, h₂⟩ (unique s).exists.choose_spec))

/-- The coordinate isomorphisms identify the attaching Hom map with the actual
cubical boundary inclusion, with the inverse isomorphisms as the vertical legs. -/
theorem endpointInclusion_cube (m : ℕ) :
    (boundaryHomIso.{u} m).inv ≫ endpointInclusion m =
      (simplicialCubeBoundary m).ι ≫ (simplexHomIso m).inv := by
  apply (cancel_epi (boundaryHomIso m).hom).mp
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, boundaryHomIso_ι, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- In cube coordinates the same realization map attaches the full cube along its
actual cubical boundary, with the same first and last vertex images. -/
theorem isPushout_realizedBoundaryCubeAttachment (m : ℕ) :
    IsPushout (walkingSimplicialArrow.map (simplicialCubeBoundary.{u} m).ι)
      (walkingSimplicialArrow.map (boundaryHomIso m).inv ≫ boundaryAttachment m)
      (walkingSimplicialArrow.map (simplexHomIso m).inv ≫ simplexAttachment m)
      (inclusion m) := by
  refine (isPushout_realizedBoundaryHomAttachment m).of_iso'
    (walkingSimplicialArrow.mapIso (boundaryHomIso m).symm)
    (walkingSimplicialArrow.mapIso (simplexHomIso m).symm)
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change walkingSimplicialArrow.map (boundaryHomIso m).inv ≫
      walkingSimplicialArrow.map (endpointInclusion m) =
        walkingSimplicialArrow.map (simplicialCubeBoundary m).ι ≫
          walkingSimplicialArrow.map (simplexHomIso m).inv
    rw [← walkingSimplicialArrow.map_comp, ← walkingSimplicialArrow.map_comp,
      endpointInclusion_cube]
  · simp
  · simp
  · simp

end

end HigherToposTheory.CoherentBoundaryAttachment
