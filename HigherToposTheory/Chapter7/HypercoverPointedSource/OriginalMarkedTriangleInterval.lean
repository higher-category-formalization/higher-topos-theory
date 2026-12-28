module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.CompletedMarkedStrictificationInterval
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedNativeVertex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedNativeSimplex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.CompletedMarkedFiberLifting
import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import all HigherToposTheory.Chapter4.IdempotentCoherence
import all HigherToposTheory.Chapter1.SpacesComponents

/-! Read the two ends of the actual coherent triangle interval as the
direct mark and the literal composite of the other two arrows. -/

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 190000

private abbrev vtx (i : Fin 3) : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨ULift.up.{u} i⟩

private def unitPoint : (Δ[0] : SSet.{u}) ⟶ 𝟙_ SSet.{u} :=
  (stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).hom

private theorem trianglePath_direct :
    stdSimplex.δ (1 : Fin 2) ≫ trianglePath.{u} =
      unitPoint ≫ eHomEquiv SSet.{u} (C := SimplicialThickening (ULift.{u} (Fin 3))) (thickeningEndpointPath (ULift.up.{u} (0 : Fin 3))
        (ULift.up.{u} 2) (by decide)) := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, trianglePath, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  apply ComposableArrows.ext₀
  rfl

private theorem trianglePath_composite :
    stdSimplex.δ (0 : Fin 2) ≫ trianglePath.{u} =
      unitPoint ≫ eHomEquiv SSet.{u} (C := SimplicialThickening (ULift.{u} (Fin 3)))
        (thickeningEndpointPath (ULift.up.{u} (0 : Fin 3)) (ULift.up.{u} 1) (by decide) ≫
          thickeningEndpointPath (ULift.up.{u} (1 : Fin 3)) (ULift.up.{u} 2) (by decide)) := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, trianglePath, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  apply ComposableArrows.ext₀
  rfl

variable {B : Type (u + 1)} [Category.{u} B] [SimplicialCategory B]

private def nativeTriangleInterval (T : (SimplicialNerve B) _⦋2⦌) :
    (Δ[1] : SSet.{u}) ⟶ (T.obj (vtx 0) ⟶[SSet.{u}] T.obj (vtx 2)) :=
  trianglePath ≫ T.map _ _

/-- The prescribed long-Hom interval has the edge maps at its actual
endpoints, including enriched composition at the second endpoint. -/
theorem nativeTriangleInterval_endpoints (T : (SimplicialNerve B) _⦋2⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ nativeTriangleInterval T =
      unitPoint ≫ eHomEquiv SSet.{u} (simplicialNerveEdgeHom ((SimplicialNerve B).δ 1 T)) ∧
    stdSimplex.δ (0 : Fin 2) ≫ nativeTriangleInterval T =
      unitPoint ≫ eHomEquiv SSet.{u} (simplicialNerveEdgeHom ((SimplicialNerve B).δ 2 T) ≫
        simplicialNerveEdgeHom ((SimplicialNerve B).δ 0 T)) := by
  have e (j : Fin 3) :
      simplicialNerveEdgeHom ((SimplicialNerve B).δ j T) =
        thickeningFunctorHom T (thickeningEndpointPath (ULift.up.{u} (j.succAbove 0))
          (ULift.up.{u} (j.succAbove 1)) (j.succAboveOrderEmb.monotone (by decide))) := by
    change thickeningFunctorHom
      ((SimplicialThickening.functor (SimplexCategory.δ j).toOrderHom.uliftMap).comp SSet.{u} T)
       thickenedIntervalPath = _
    rw [thickeningFunctorHom_functor_comp]
    congr 1
    exact endpoint_map (SimplexCategory.δ j).toOrderHom 0 1 (by decide)
  constructor
  · unfold nativeTriangleInterval
    rw [← Category.assoc, trianglePath_direct, e 1, Category.assoc]
    exact congrArg (unitPoint ≫ ·) (eHomEquiv_thickeningFunctorHom T
      (thickeningEndpointPath (ULift.up.{u} (0 : Fin 3)) (ULift.up.{u} 2) (by decide))).symm
  · unfold nativeTriangleInterval
    rw [← Category.assoc, trianglePath_composite, e 2, e 0, ← thickeningFunctorHom_comp, Category.assoc]
    exact congrArg (unitPoint ≫ ·) (eHomEquiv_thickeningFunctorHom T
      (thickeningEndpointPath (ULift.up.{u} (0 : Fin 3)) (ULift.up.{u} 1) (by decide) ≫
        thickeningEndpointPath (ULift.up.{u} (1 : Fin 3)) (ULift.up.{u} 2) (by decide))).symm

private theorem unitPoint_transport {x y x' y' : B} (hx : x = x') (hy : y = y') (g : x ⟶ y) :
    (unitPoint ≫ eHomEquiv SSet.{u} g) ≫ eqToHom (congrArg₂ (fun b c : B => b ⟶[SSet.{u}] c) hx hy) =
      unitPoint ≫ eHomEquiv SSet.{u} (eqToHom hx.symm ≫ g ≫ eqToHom hy) := by
  subst x' y'
  simp

private theorem nativeEdgeHom_transport {x y : B} {e : (SimplicialNerve B) _⦋1⦌} (g : x ⟶ y)
    (hx : e.obj ⟨⟨0⟩⟩ = x) (hy : e.obj ⟨⟨1⟩⟩ = y)
    (hg : e = (simplicialNerveEdge g).edge) :
    eqToHom hx.symm ≫ simplicialNerveEdgeHom e ≫ eqToHom hy = g := by
  subst e
  change eqToHom (rfl : x = x) ≫
    simplicialNerveEdgeHom ((ordinaryToSimplicialNerve B).app (op ⦋1⦌)
      (ComposableArrows.mk₁ g)) ≫ eqToHom (rfl : y = y) = g
  rw [simplicialNerveEdgeHom_ordinaryToSimplicialNerve]
  simp

open HypercoverIndex CoherentHypercoverIndex
attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C} {a : Index (ObjectClass.split J X)}

/-- The interval of the specified actual marked morphism, with the two
original marks as its endpoint data, ready for the relative lift. -/
theorem exists_originalMarkedTriangle_interval {j k : MarkedSource a}
    (f : Edge (strictMarkVertex a j) (strictMarkVertex a k)) :
    ∃ (g : k.obj.left ⟶ j.obj.left)
      (h₀ : (nativeMarkedSimplex a 1 f.edge).obj (vtx 0) = complete k.obj.left)
      (h₂ : (nativeMarkedSimplex a 1 f.edge).obj (vtx 2) = complete a),
      let γ : (Δ[1] : SSet.{u}) ⟶ fiber k.obj.left a :=
        nativeTriangleInterval (nativeMarkedSimplex a 1 f.edge) ≫
          eqToHom (congrArg₂ (fun b c : KanIndex (ObjectClass.split J X) => b ⟶[SSet.{u}] c) h₀ h₂)
      (N (J := J) (X := X)).δ 2 (nativeMarkedSimplex a 1 f.edge) =
        (simplicialNerveEdge (C := KanIndex (ObjectClass.split J X)) (X := complete k.obj.left)
          (Y := complete j.obj.left) g).edge ∧
      stdSimplex.δ (1 : Fin 2) ≫ γ = fiberPoint k.obj.left a k.obj.hom ∧
      stdSimplex.δ (0 : Fin 2) ≫ γ = fiberPoint k.obj.left a (g ≫ j.obj.hom) := by
  let T := nativeMarkedSimplex a 1 f.edge
  let v₀ := fun e : (N (J := J) (X := X)) _⦋1⦌ => e.obj ⟨⟨0⟩⟩
  let v₁ := fun e : (N (J := J) (X := X)) _⦋1⦌ => e.obj ⟨⟨1⟩⟩
  obtain ⟨hj, hk, _⟩ := nativeMarkedTriangle_faces a f
  obtain ⟨g, hg⟩ := exists_nativeMarkedTriangle_strictHom a f
  have h₀ : T.obj (vtx 0) = complete k.obj.left := congrArg v₀ hk
  have h₁ : T.obj (vtx 1) = complete j.obj.left := congrArg v₀ hj
  have h₂ : T.obj (vtx 2) = complete a := congrArg v₁ hj
  have hd := nativeEdgeHom_transport (B := KanIndex (ObjectClass.split J X)) (e := (N (J := J) (X := X)).δ 1 T)
    (x := complete k.obj.left) (y := complete a) k.obj.hom h₀ h₂ hk
  have hp := nativeEdgeHom_transport (B := KanIndex (ObjectClass.split J X)) (e := (N (J := J) (X := X)).δ 2 T)
    (x := complete k.obj.left) (y := complete j.obj.left) g h₀ h₁ hg
  have hq := nativeEdgeHom_transport (B := KanIndex (ObjectClass.split J X)) (e := (N (J := J) (X := X)).δ 0 T)
    (x := complete j.obj.left) (y := complete a) j.obj.hom h₁ h₂ hj
  have hc : eqToHom h₀.symm ≫ (simplicialNerveEdgeHom ((N (J := J) (X := X)).δ 2 T) ≫
        simplicialNerveEdgeHom ((N (J := J) (X := X)).δ 0 T)) ≫ eqToHom h₂ =
      g ≫ j.obj.hom := by
    rw [← hp, ← hq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  obtain ⟨source, target⟩ := nativeTriangleInterval_endpoints (B := KanIndex (ObjectClass.split J X)) T
  let e := eqToHom (congrArg₂ (fun b c : KanIndex (ObjectClass.split J X) => b ⟶[SSet.{u}] c) h₀ h₂)
  refine ⟨g, h₀, h₂, hg, ?_, ?_⟩
  · change stdSimplex.δ (1 : Fin 2) ≫ nativeTriangleInterval T ≫ e = _
    rw [← Category.assoc, source]
    exact (unitPoint_transport h₀ h₂ _).trans (congrArg (fun q => unitPoint ≫ eHomEquiv SSet.{u} (C := KanIndex (ObjectClass.split J X)) q) hd)
  · change stdSimplex.δ (0 : Fin 2) ≫ nativeTriangleInterval T ≫ e = _
    rw [← Category.assoc, target]
    exact (unitPoint_transport h₀ h₂ _).trans (congrArg (fun q => unitPoint ≫ eHomEquiv SSet.{u} (C := KanIndex (ObjectClass.split J X)) q) hc)

/-- Lift the exact prescribed path of the actual slice edge. The equality
of enriched whiskers is the full equation for the two tetrahedral sides. -/
theorem exists_originalMarkedTriangle_lift {j k : MarkedSource a}
    (f : Edge (strictMarkVertex a j) (strictMarkVertex a k)) :
    ∃ (g : k.obj.left ⟶ j.obj.left)
      (h₀ : (nativeMarkedSimplex a 1 f.edge).obj (vtx 0) = complete k.obj.left)
      (h₂ : (nativeMarkedSimplex a 1 f.edge).obj (vtx 2) = complete a),
      let γ : (Δ[1] : SSet.{u}) ⟶ fiber k.obj.left a :=
        nativeTriangleInterval (nativeMarkedSimplex a 1 f.edge) ≫
          eqToHom (congrArg₂ (fun b c : KanIndex (ObjectClass.split J X) => b ⟶[SSet.{u}] c) h₀ h₂)
      (N (J := J) (X := X)).δ 2 (nativeMarkedSimplex a 1 f.edge) =
        (simplicialNerveEdge (C := KanIndex (ObjectClass.split J X)) (X := complete k.obj.left)
          (Y := complete j.obj.left) g).edge ∧
      ∃ (w : Index (ObjectClass.split J X)) (r : w ⟶ k.obj.left) (q : w ⟶ j.obj.left)
        (ell : (Δ[1] : SSet.{u}) ⟶ fiber w j.obj.left),
        StrictLocalLifting.StrictLocalAcyclic J r.hom.left ∧
        q ≫ j.obj.hom = r ≫ k.obj.hom ∧
        stdSimplex.δ (1 : Fin 2) ≫ ell = fiberPoint w j.obj.left q ∧
        stdSimplex.δ (0 : Fin 2) ≫ ell = fiberPoint w j.obj.left (r ≫ g) ∧
        ell ≫ markFiber w j.obj.hom = γ ≫ restrictFiber r a := by
  obtain ⟨g, h₀, h₂, hg, hp, hgm⟩ := exists_originalMarkedTriangle_interval f
  exact ⟨g, h₀, h₂, hg,
    exists_completedMarkedFiber_interval k.obj.hom j.obj.hom j.property g _ hp hgm⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
