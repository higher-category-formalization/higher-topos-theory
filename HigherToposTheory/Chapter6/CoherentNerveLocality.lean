module

public import HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
public import HigherToposTheory.Chapter6.HypercompleteModelPresentation
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.AdjointMappingSpaceComponents
import all HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter6.HypercompleteModelPresentation

/-!
# Locality in a coherent nerve by precomposition

Let `B` be a simplicial category whose Homs are Kan complexes. An edge `e` of the coherent nerve
`N(B)` from `x` to `y` is given by a vertex `v` of `B(x, y)` (`coherentNerveEdgeEquiv`). This file
shows that a vertex `z` of `N(B)` is local for `e` in the sense of HTT §5.5.4
(`representedEdge z e` is an equivalence) exactly when precomposition with `v` is a weak homotopy
equivalence `B(y, z) ⟶ B(x, z)`
(`isEquivalenceEdge_representedEdge_iff_precomposeVertex`).

The proof transports the precomposition by the realized point of `e` in `C[N(B)]` along the counit
`C[N(B)] ⟶ B`, which is a weak homotopy equivalence on Homs (HTT Theorem 2.2.0.1, from
Proposition 2.2.4.1), and identifies the image of that point with `v`
(`realizedEdgePoint_counit`). This is the input used for HTT Proposition 6.5.2.14, where the
locality in `N(A'°)` of the source is compared with restriction maps of simplicial mapping spaces.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap vertex realizedHomMap)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "N" => simplicialNerveFunctor
local notation "R" => coherentRealization
local notation "rv" => coherentRealizationObjectsIso

variable {B : SmallSimplicialCategory.{u}}

/-- The counit `C[N(B)] ⟶ B` sends the realized point of an edge of `N(B)` to its Hom vertex. -/
theorem realizedEdgePoint_counit {x y : ((N).obj B) _⦋0⦌} (e : Edge x y)
    (ce : CoherentNerveEdge (coherentNerveVertexEquiv B x) (coherentNerveVertexEquiv B y))
    (hce : ce.val = SSet.yonedaEquiv.symm e.edge)
    (v : 𝟙_ SSet.{u} ⟶ (coherentNerveVertexEquiv B x ⟶[SSet.{u}] coherentNerveVertexEquiv B y))
    (hv : coherentNerveEdgeEquiv _ _ ce = SSet.unitHomEquiv _ v)
    (hx : (coherentRealizationAdjunction.counit.app B).obj (vertex R rv x) =
      coherentNerveVertexEquiv B x)
    (hy : (coherentRealizationAdjunction.counit.app B).obj (vertex R rv y) =
      coherentNerveVertexEquiv B y) :
    realizedEdgePoint e ≫ homMap (coherentRealizationAdjunction.counit.app B) hx hy = v := by
  let t : (Δ[1] : SSet.{u}) ⟶ (N).obj B := SSet.yonedaEquiv.symm e.edge
  let F : (R).obj (Δ[1] : SSet.{u}) ⟶ B := (R).map t ≫ coherentRealizationAdjunction.counit.app B
  have hval : (realizedIntervalNerveEdge.map F).val = ce.val := by
    rw [hce]
    change coherentRealizationAdjunction.unit.app _ ≫ (N).map F = t
    have := coherentRealizationAdjunction.homEquiv_unit (X := (Δ[1] : SSet.{u})) (Y := B) (f := F)
    rw [← this]
    change coherentRealizationAdjunction.homEquiv _ _
      ((coherentRealizationAdjunction.homEquiv _ _).symm t) = t
    exact Equiv.apply_symm_apply _ _
  have hmap := coherentNerveEdgeEquiv_naturality F realizedIntervalNerveEdge
  rw [coherentNerveEdgeEquiv_realizedIntervalNerveEdge] at hmap
  have h₀ : F.obj (vertex R rv (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)) =
      coherentNerveVertexEquiv B x := by
    change (coherentRealizationAdjunction.counit.app B).obj (((R).map t).obj _) = _
    rw [RightMappingComparison.vertex_map R rv t, edgeMap_source e]
    exact hx
  have h₁ : F.obj (vertex R rv (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)) =
      coherentNerveVertexEquiv B y := by
    change (coherentRealizationAdjunction.counit.app B).obj (((R).map t).obj _) = _
    rw [RightMappingComparison.vertex_map R rv t, edgeMap_target e]
    exact hy
  have hc := coherentNerveEdgeEquiv_cast h₀ h₁ (realizedIntervalNerveEdge.map F) ce hval
    (realizedIntervalPoint ≫ F.map _ _) hmap
  rw [hv] at hc
  have hv' := (SSet.unitHomEquiv _).injective hc
  rw [hv']
  have hF := RightMappingComparison.homMap_comp (F := (R).map t)
    (G := coherentRealizationAdjunction.counit.app B) (H := F) rfl
    ((RightMappingComparison.vertex_map R rv t _).trans (congrArg _ (edgeMap_source e)))
    ((RightMappingComparison.vertex_map R rv t _).trans (congrArg _ (edgeMap_target e)))
    hx hy h₀ h₁
  unfold realizedEdgePoint
  rw [Category.assoc]
  unfold realizedHomMap at hF ⊢
  rw [hF]
  simp [homMap]


private theorem isIso_Q_iff {X Y : SSet.{u}} (g : X ⟶ Y) :
    IsIso ((Q).map g) ↔ simplicialGeometricWeakEquivalences g :=
  isIso_geometricMap_iff.trans
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map g).symm

/-- Precomposition with a vertex is invariant along the counit `C[N(B)] ⟶ B`. -/
private theorem precomposeVertex_weq_iff_of_counit
    [hB : ∀ a b : B, (a ⟶[SSet.{u}] b).KanComplex]
    {x y z : ((N).obj B) _⦋0⦌}
    (w : 𝟙_ SSet.{u} ⟶ (vertex R rv x ⟶[SSet.{u}] vertex R rv y)) :
    simplicialGeometricWeakEquivalences (precomposeVertex w (vertex R rv z)) ↔
      simplicialGeometricWeakEquivalences
        (precomposeVertex (w ≫ (coherentRealizationAdjunction.counit.app B).map _ _)
          ((coherentRealizationAdjunction.counit.app B).obj (vertex R rv z))) := by
  let F := coherentRealizationAdjunction.counit.app B
  have hn := congrArg (Q).map (map_precomposeVertex F w (vertex R rv z))
  rw [(Q).map_comp, (Q).map_comp] at hn
  have : IsIso ((Q).map (F.map (vertex R rv y) (vertex R rv z))) := Localization.inverts _ _ _
    (coherentNerveCounit_geometricWeakEquivalence_vertex B y z)
  have : IsIso ((Q).map (F.map (vertex R rv x) (vertex R rv z))) := Localization.inverts _ _ _
    (coherentNerveCounit_geometricWeakEquivalence_vertex B x z)
  rw [← isIso_Q_iff, ← isIso_Q_iff, ← isIso_comp_right_iff _ ((Q).map (F.map _ _)), hn,
    isIso_comp_left_iff]

private theorem precomposeVertex_cast {a b c a' b' c' : B} (ha : a = a') (hb : b = b') (hc : c = c')
    (w : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b)) (v : 𝟙_ SSet.{u} ⟶ (a' ⟶[SSet.{u}] b'))
    (hw : w ≫ eqToHom (by rw [ha, hb]) = v) :
    simplicialGeometricWeakEquivalences (precomposeVertex w c) ↔
      simplicialGeometricWeakEquivalences (precomposeVertex v c') := by
  subst ha hb hc
  simp only [eqToHom_refl, Category.comp_id] at hw
  rw [hw]

/-- **Locality in a coherent nerve, by precomposition.** Let `B` be a simplicial category with
Kan Homs, and `e` an edge of `N(B)` whose Hom vertex is `v`. A vertex `z` is local for `e` exactly
when precomposition with `v` is a weak homotopy equivalence `B(y, z) ⟶ B(x, z)`. -/
theorem isEquivalenceEdge_representedEdge_iff_precomposeVertex
    [hB : ∀ a b : B, (a ⟶[SSet.{u}] b).KanComplex] [((N).obj B).Quasicategory]
    {x y : ((N).obj B) _⦋0⦌} (e : Edge x y) (z : ((N).obj B) _⦋0⦌)
    (ce : CoherentNerveEdge (coherentNerveVertexEquiv B x) (coherentNerveVertexEquiv B y))
    (hce : ce.val = SSet.yonedaEquiv.symm e.edge)
    (v : 𝟙_ SSet.{u} ⟶ (coherentNerveVertexEquiv B x ⟶[SSet.{u}] coherentNerveVertexEquiv B y))
    (hv : coherentNerveEdgeEquiv _ _ ce = SSet.unitHomEquiv _ v) :
    IsEquivalenceEdge
        (LocalEquivalences.representedEdge z (SSet.yonedaEquiv.symm e.edge)) ↔
      simplicialGeometricWeakEquivalences (precomposeVertex v (coherentNerveVertexEquiv B z)) := by
  rw [HypercompletePresentation.isEquivalenceEdge_representedEdge_iff e z]
  have h2 : eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge e) (eVertex _ z) =
      (Q).map (precomposeVertex (realizedEdgePoint e) (vertex R rv z)) := by
    change homotopyHomPrecompose (homotopyEnrichmentEdge e) _ = _
    rw [homotopyEnrichmentEdge_eq_realizedEdgePoint, map_precomposeVertex_eq]
    rfl
  rw [h2]
  refine (isIso_Q_iff _).trans ((precomposeVertex_weq_iff_of_counit _).trans ?_)
  have hx := (coherentNerveVertexEquiv_apply x).symm
  have hy := (coherentNerveVertexEquiv_apply y).symm
  have hz := (coherentNerveVertexEquiv_apply z).symm
  refine precomposeVertex_cast hx hy hz _ _ ?_
  rw [Category.assoc]
  exact realizedEdgePoint_counit e ce hce v hv hx hy

end

end HigherToposTheory
