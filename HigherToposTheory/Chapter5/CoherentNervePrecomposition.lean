module

public import HigherToposTheory.Chapter1.NerveEdgeLocalization
public import HigherToposTheory.Chapter4.MixedCoherentNerveCounit
public import HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams

import all HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import all HigherToposTheory.Chapter4.MixedCoherentNerveCounit
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion

/-!
# Precomposition on the mapping spaces of a simplicial nerve

Let `D` be a simplicial category whose simplicial Homs are Kan complexes, and let `e` be an edge of
its simplicial nerve `N(D)`, given by a morphism `f` of `D`. Precomposition with `e` is an
isomorphism on the mapping spaces of `N(D)` into a vertex `z` if and only if precomposition with
`f` is a weak equivalence on the simplicial Homs of `D` into `z`. The objects and the simplicial
Homs of `D` may lie in different universes.

This is the comparison of mapping spaces behind the use of simplicial model categories in
[HTT, Section A.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923), April 2017. It rests
on the comparison of `D` with the rigidification of its nerve (HTT 2.2.0.1), here
`mixedCoherentNerveCounit_map_weakEquivalence`.

The proof adapts the one of pull request #1520 of this repository by Ocha, which treats simplicial
categories whose objects lie exactly one universe above the simplicial Homs.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap vertex realizedHomMap)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "N" => simplicialNerveFunctor
local notation "R" => coherentRealization
local notation "rv" => coherentRealizationObjectsIso

namespace NervePrecomposition

section Common

variable {B : SmallSimplicialCategory.{u}}

/-- The functor `C[Δ¹] ⟶ B` adjoint to an edge `s` of `N(B)` sends the forward point of `C[Δ¹]` to
the value of `s` on the path from `0` to `1`. -/
private theorem realizedIntervalPoint_adjoint (s : (Δ[1] : SSet.{u}) ⟶ (N).obj B)
    (F : (R).obj (Δ[1] : SSet.{u}) ⟶ B) (hF : coherentRealizationAdjunction.homEquiv _ _ F = s)
    {a b : B} (h₀ : F.obj (vertex R rv (stdSimplex.obj₀Equiv.symm 0)) = a)
    (h₁ : F.obj (vertex R rv (stdSimplex.obj₀Equiv.symm 1)) = b)
    (h₀' : (SSet.yonedaEquiv s).obj coherentIntervalSource = a)
    (h₁' : (SSet.yonedaEquiv s).obj coherentIntervalTarget = b) :
    realizedIntervalPoint ≫ homMap F h₀ h₁ =
      coherentIntervalPathIso.hom ≫ homMap (SSet.yonedaEquiv s) h₀' h₁' := by
  let ce : CoherentNerveEdge a b := ⟨s, (coherentNerveEdge_source s).trans h₀',
    (coherentNerveEdge_target s).trans h₁'⟩
  have hval : (realizedIntervalNerveEdge.map F).val = ce.val :=
    (coherentRealizationAdjunction.homEquiv_unit (f := F)).symm.trans hF
  have hmap := coherentNerveEdgeEquiv_naturality F realizedIntervalNerveEdge
  rw [coherentNerveEdgeEquiv_realizedIntervalNerveEdge] at hmap
  have hc := coherentNerveEdgeEquiv_cast h₀ h₁ (realizedIntervalNerveEdge.map F) ce hval
    (realizedIntervalPoint ≫ F.map _ _) hmap
  rw [coherentNerveEdgeEquiv_apply] at hc
  exact ((SSet.unitHomEquiv _).injective hc |>.trans (Category.assoc _ _ _)).symm

private theorem isIso_Q_iff {X Y : SSet.{u}} (g : X ⟶ Y) :
    IsIso ((Q).map g) ↔ simplicialGeometricWeakEquivalences g :=
  isIso_geometricMap_iff.trans
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map g).symm

/-- Precomposition is compatible with equalities of objects. -/
private theorem precomposeVertex_cast {a b c a' b' c' : B} (ha : a = a') (hb : b = b') (hc : c = c')
    (w : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b)) (v : 𝟙_ SSet.{u} ⟶ (a' ⟶[SSet.{u}] b'))
    (hw : w ≫ eqToHom (by rw [ha, hb]) = v) :
    simplicialGeometricWeakEquivalences (precomposeVertex w c) ↔
      simplicialGeometricWeakEquivalences (precomposeVertex v c') := by
  subst ha hb hc
  simp only [eqToHom_refl, Category.comp_id] at hw
  rw [hw]

/-- A functor which is a weak homotopy equivalence on the simplicial Homs detects whether
precomposition is a weak homotopy equivalence. -/
private theorem precomposeVertex_iff_map {A : SmallSimplicialCategory.{u}} (F : A ⟶ B)
    (hF : ∀ a b, simplicialGeometricWeakEquivalences (F.map a b)) {a b : A}
    (w : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b)) (c : A) :
    simplicialGeometricWeakEquivalences (precomposeVertex w c) ↔
      simplicialGeometricWeakEquivalences (precomposeVertex (w ≫ F.map a b) (F.obj c)) := by
  have hn := congrArg (Q).map (map_precomposeVertex F w c)
  rw [(Q).map_comp, (Q).map_comp] at hn
  have : IsIso ((Q).map (F.map b c)) := (isIso_Q_iff _).2 (hF b c)
  have : IsIso ((Q).map (F.map a c)) := (isIso_Q_iff _).2 (hF a c)
  rw [← isIso_Q_iff, ← isIso_Q_iff, ← isIso_comp_right_iff _ ((Q).map (F.map a c)), hn,
    isIso_comp_left_iff]

end Common

section Lift

variable {D : Type v} [Category.{u} D] [SimplicialCategory D]

/-- The edge of `D` at `σ`, read in the enrichment lifted to the universe of the nerve. -/
private theorem inv_edgePoint (σ : (SimplicialNerve D) _⦋1⦌) :
    coherentIntervalPathIso.hom ≫
        ((mixedCoherentNerveIso.{u, v} D).inv.app (op ⦋1⦌) σ).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ =
      (Functor.LaxMonoidal.ε SSet.uliftFunctor.{v, u} ≫
        SSet.uliftFunctor.{v, u}.map (eHomEquiv SSet.{u} (simplicialNerveEdgeHom σ)) :
        𝟙_ SSet.{max u v} ⟶
          SSet.uliftFunctor.{v, u}.obj (σ.obj ⟨⟨0⟩⟩ ⟶[SSet.{u}] σ.obj ⟨⟨1⟩⟩)) := by
  let G := (mixedCoherentNerveIso.{u, v} D).inv.app (op ⦋1⦌) σ
  let τ := (mixedCoherentObjectNerveIso.{u, v} D).inv.app (op ⦋1⦌) σ
  have hG : G = (nerveSimplexEquiv (mixedCoherentObjectLift.{u, v} D) (op ⦋1⦌)).symm τ := rfl
  have ht := nerveSimplexEquiv_transport (mixedCoherentObjectLift.{u, v} D) (op ⦋1⦌) G
  rw [hG, Equiv.apply_symm_apply] at ht
  rw [← hG] at ht
  let a : TransportEnrichment SSet.uliftFunctor.{v, u}
      (SimplicialThickening (ULift.{u} (Fin 2))) :=
    (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2)))
  let b : TransportEnrichment SSet.uliftFunctor.{v, u}
      (SimplicialThickening (ULift.{u} (Fin 2))) :=
    (⟨⟨1⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2)))
  change enrichedFunctorTransport SSet.uliftFunctor.{v, u} τ =
    (uliftOrdinalEnrichedFunctor.{u, v} 1).comp _ G at ht
  have hm : SSet.uliftFunctor.{v, u}.map (τ.map _ _) =
      (uliftOrdinalEnrichedFunctor.{u, v} 1).map a b ≫ G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ := by
    have hm0 : HEq ((enrichedFunctorTransport SSet.uliftFunctor.{v, u} τ).map a b)
        (((uliftOrdinalEnrichedFunctor.{u, v} 1).comp _ G).map a b) := by
      rw [ht]
      exact HEq.rfl
    exact eq_of_heq hm0
  rw [mixedCoherentObjectNerveIso_inv_map] at hm
  unfold simplicialNerveEdgeHom
  rw [eHomEquiv_thickeningFunctorHom σ thickenedIntervalPath, Functor.map_comp]
  have hpt : (coherentIntervalPathIso.{max u v}.hom :
      𝟙_ SSet.{max u v} ⟶ (coherentIntervalSource ⟶[SSet.{max u v}] coherentIntervalTarget)) =
      (Functor.LaxMonoidal.ε SSet.uliftFunctor.{v, u} ≫
        SSet.uliftFunctor.{v, u}.map (eHomEquiv SSet.{u} thickenedIntervalPath)) ≫
        (uliftOrdinalEnrichedFunctor.{u, v} 1).map a b := by
    apply (cancel_mono coherentIntervalPathIso.{max u v}.inv).1
    exact CartesianMonoidalCategory.toUnit_unique _ _
  refine (congrArg (· ≫ G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) hpt).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (Functor.LaxMonoidal.ε SSet.uliftFunctor.{v, u} ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg
      (SSet.uliftFunctor.{v, u}.map (eHomEquiv SSet.{u} thickenedIntervalPath) ≫ ·) hm.symm))

/-- Precomposition in the lifted enrichment is the lift of precomposition. -/
private theorem precomposeVertex_lift {a b c : mixedCoherentNerveAmbient.{u, v} D}
    (w : 𝟙_ SSet.{u} ⟶ (a.down ⟶[SSet.{u}] b.down)) :
    precomposeVertex (B := mixedCoherentNerveAmbient.{u, v} D)
        (Functor.LaxMonoidal.ε SSet.uliftFunctor.{v, u} ≫ SSet.uliftFunctor.{v, u}.map w) c =
      SSet.uliftFunctor.{v, u}.map
        ((λ_ _).inv ≫ w ▷ _ ≫ eComp SSet.{u} a.down b.down c.down) := by
  unfold precomposeVertex
  change (λ_ _).inv ≫ (Functor.LaxMonoidal.ε SSet.uliftFunctor.{v, u} ≫
      SSet.uliftFunctor.{v, u}.map w) ▷ _ ≫ Functor.LaxMonoidal.μ SSet.uliftFunctor.{v, u} _ _ ≫
      SSet.uliftFunctor.{v, u}.map (eComp SSet.{u} a.down b.down c.down) = _
  rw [Functor.map_comp, Functor.map_comp, comp_whiskerRight, Category.assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.left_unitality_inv_assoc]

end Lift

end NervePrecomposition

open NervePrecomposition

/-- Let `D` be a simplicial category with Kan simplicial Homs, `e : x ⟶ y` an edge of its simplicial
nerve and `f` the morphism of `D` given by `e`. Precomposition with `e` is an isomorphism
`Map(y, z) ⟶ Map(x, z)` in the homotopy category of spaces if and only if precomposition with `f`
is a weak equivalence `D(y, z) ⟶ D(x, z)` of simplicial sets. -/
theorem isIso_homotopyHomPrecompose_iff_eHomWhiskerRight
    {D : Type v} [Category.{u} D] [SimplicialCategory D]
    (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex) {x y : (SimplicialNerve D) _⦋0⦌} (e : Edge x y)
    (z : (SimplicialNerve D) _⦋0⦌) :
    IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
        (SimplicialMap.homotopyEnrichmentVertex (SimplicialNerve D) z)) ↔
      simplicialGeometricWeakEquivalences
        (eHomWhiskerRight SSet.{u} (homOfNerveEdge e) (simplicialNerveVertexEquiv D z)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : (SimplicialNerve D) _⦋1⦌, σ = e.edge := ⟨_, rfl⟩
  obtain rfl : (SimplicialNerve D).δ 1 σ = x := hσ ▸ e.src_eq
  obtain rfl : (SimplicialNerve D).δ 0 σ = y := hσ ▸ e.tgt_eq
  obtain rfl : e = Edge.mk' σ := Edge.ext hσ.symm
  have := hD
  let K := mixedCoherentNerveCounit.{u, v} D
  let ι := (mixedCoherentNerveIso.{u, v} D).inv
  let f : σ.obj ⟨⟨0⟩⟩ ⟶ σ.obj ⟨⟨1⟩⟩ := simplicialNerveEdgeHom σ
  let t : (Δ[1] : SSet.{max u v}) ⟶ SimplicialNerve D := SSet.yonedaEquiv.symm σ
  let G := ι.app (op ⦋1⦌) σ
  have hs : SSet.yonedaEquiv (t ≫ ι) = G := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have h₁ : homotopyHomPrecompose (homotopyEnrichmentEdge (Edge.mk' σ))
      (SimplicialMap.homotopyEnrichmentVertex (SimplicialNerve D) z) =
      (Q).map (precomposeVertex (realizedEdgePoint (Edge.mk' σ)) (vertex R rv z)) := by
    rw [homotopyEnrichmentEdge_eq_realizedEdgePoint, map_precomposeVertex_eq]
    rfl
  have h₂ : homOfNerveEdge (Edge.mk' σ) = f :=
    (Category.id_comp _).trans (Category.comp_id _)
  rw [h₁, h₂, isIso_Q_iff,
    precomposeVertex_iff_map K (mixedCoherentNerveCounit_map_weakEquivalence D)]
  let a : mixedCoherentNerveAmbient D := ULift.up (σ.obj ⟨⟨0⟩⟩)
  let b : mixedCoherentNerveAmbient D := ULift.up (σ.obj ⟨⟨1⟩⟩)
  let w : 𝟙_ SSet.{u} ⟶ (a.down ⟶[SSet.{u}] b.down) := eHomEquiv SSet.{u} f
  refine (precomposeVertex_cast (a' := a) (b' := b) (mixedCoherentNerveCounit_obj D _)
    (mixedCoherentNerveCounit_obj D _) (mixedCoherentNerveCounit_obj D z) _
    (Functor.LaxMonoidal.ε SSet.uliftFunctor.{v, u} ≫ SSet.uliftFunctor.{v, u}.map w) ?_).trans ?_
  · have hK : (R).map t ≫ K = (coherentRealizationAdjunction.homEquiv _ _).symm (t ≫ ι) := by
      rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
      rfl
    have hx := mixedCoherentNerveCounit_obj D ((SimplicialNerve D).δ 1 σ)
    have hy := mixedCoherentNerveCounit_obj D ((SimplicialNerve D).δ 0 σ)
    have ht₀ := (RightMappingComparison.vertex_map R rv t _).trans
      (congrArg (vertex R rv) (edgeMap_source (Edge.mk' σ)))
    have ht₁ := (RightMappingComparison.vertex_map R rv t _).trans
      (congrArg (vertex R rv) (edgeMap_target (Edge.mk' σ)))
    have hc := RightMappingComparison.homMap_comp (F := (R).map t) (G := K) (H := (R).map t ≫ K) rfl
      ht₀ ht₁ hx hy ((congrArg K.obj ht₀).trans hx) ((congrArg K.obj ht₁).trans hy)
    have hG₀ : (SSet.yonedaEquiv (t ≫ ι)).obj coherentIntervalSource =
      a := by rw [hs]; rfl
    have hG₁ : (SSet.yonedaEquiv (t ≫ ι)).obj coherentIntervalTarget =
      b := by rw [hs]; rfl
    have hp := realizedIntervalPoint_adjoint (t ≫ ι) ((R).map t ≫ K)
      (by rw [hK, Equiv.apply_symm_apply]) ((congrArg K.obj ht₀).trans hx)
      ((congrArg K.obj ht₁).trans hy) hG₀ hG₁
    refine (Category.assoc _ _ _).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (realizedIntervalPoint ≫ ·) hc).trans (hp.trans ?_)
    refine Eq.trans ?_ (inv_edgePoint σ)
    have key (G' : cosimplicialThickening.obj ⦋1⦌ ⟶ mixedCoherentNerveAmbient D) (h : G' = G)
        (h₀ : G'.obj coherentIntervalSource = G.obj coherentIntervalSource)
        (h₁ : G'.obj coherentIntervalTarget = G.obj coherentIntervalTarget) :
        homMap G' h₀ h₁ = G.map coherentIntervalSource coherentIntervalTarget := by
      subst h
      exact Category.comp_id _
    exact congrArg (coherentIntervalPathIso.hom ≫ ·) (key _ hs hG₀ hG₁)
  · refine (iff_of_eq (congrArg (fun g ↦ simplicialGeometricWeakEquivalences g)
      (precomposeVertex_lift (D := D) (a := a) (b := b) w))).trans ?_
    exact simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _

end

end HigherToposTheory
