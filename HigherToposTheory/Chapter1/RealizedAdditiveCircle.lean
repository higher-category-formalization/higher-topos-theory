module

public import HigherToposTheory.Chapter1.RealizedWhitehead
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# The realized simplicial circle and the additive circle

The ordinary simplicial circle is the coequalizer of the two endpoints of
`Δ[1]`. Its geometric realization is the additive circle of period one, by
the native identification of the interval with its endpoints identified.
The realized-space Whitehead theorem then establishes that the actual
singular evaluation counit of every positive-period additive circle is a
continuous homotopy equivalence.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite SSet Topology AddCircle
open scoped Simplicial

namespace HigherToposTheory

/-- The ordinary one-edge simplicial circle with its endpoints identified. -/
def simplicialCircle : SSet.{0} :=
  coequalizer (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2))

/-- Its edge quotient map. -/
def simplicialCircle_edge : (Δ[1] : SSet.{0}) ⟶ simplicialCircle :=
  coequalizer.π (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2))

/-- The actual realization of the first endpoint map is the constant map at 1
in the native interval chart. -/
theorem realizedCircle_endpoint_zero :
    toTop.map (stdSimplex.δ (0 : Fin 2)) ≫ stdSimplex.toTopObjIsoI.hom =
      TopCat.const (1 : TopCat.I.{0}) := by
  apply (sSetTopAdj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left]
  change stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.toSSetObjI = _
  rw [sSetTopAdj_homEquiv_stdSimplex_zero]
  simp

/-- The actual realization of the second endpoint map is constant at 0. -/
theorem realizedCircle_endpoint_one :
    toTop.map (stdSimplex.δ (1 : Fin 2)) ≫ stdSimplex.toTopObjIsoI.hom =
      TopCat.const (0 : TopCat.I.{0}) := by
  apply (sSetTopAdj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left]
  change stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.toSSetObjI = _
  rw [sSetTopAdj_homEquiv_stdSimplex_zero]
  simp

/-- The native real closed interval chart on the actual realized 1-simplex. -/
def realizedCircleIntervalChart : (toTop.obj (Δ[1] : SSet.{0})) ≃ₜ Set.Icc (0 : ℝ) (0 + 1) :=
  (TopCat.homeoOfIso stdSimplex.toTopObjIsoI).trans
    (Homeomorph.ulift.trans (Homeomorph.setCongr (by simp)))

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- The additive circle map on the actual realized 1-simplex, sending a real
interval representative to its class modulo 1. -/
def realizedCircleEdgeMap : toTop.obj (Δ[1] : SSet.{0}) ⟶ TopCat.of (AddCircle (1 : ℝ)) :=
  TopCat.ofHom ⟨fun x => ((realizedCircleIntervalChart x).val : AddCircle (1 : ℝ)),
    (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp realizedCircleIntervalChart.continuous)⟩

/-- The endpoint relations for the native coequalizer. -/
theorem realizedCircleEdgeMap_condition :
    toTop.map (stdSimplex.δ (0 : Fin 2)) ≫ realizedCircleEdgeMap =
      toTop.map (stdSimplex.δ (1 : Fin 2)) ≫ realizedCircleEdgeMap := by
  apply ConcreteCategory.hom_ext
  intro x
  have h₀ := congrArg (fun f : toTop.obj (Δ[0] : SSet.{0}) ⟶ TopCat.I.{0} => f x)
    realizedCircle_endpoint_zero
  have h₁ := congrArg (fun f : toTop.obj (Δ[0] : SSet.{0}) ⟶ TopCat.I.{0} => f x)
    realizedCircle_endpoint_one
  change (stdSimplex.toTopObjIsoI.hom (toTop.map (stdSimplex.δ (0 : Fin 2)) x)) = 1 at h₀
  change (stdSimplex.toTopObjIsoI.hom (toTop.map (stdSimplex.δ (1 : Fin 2)) x)) = 0 at h₁
  change (((stdSimplex.toTopObjIsoI.hom (toTop.map (stdSimplex.δ (0 : Fin 2)) x)).down : ℝ) : AddCircle (1 : ℝ)) =
    (((stdSimplex.toTopObjIsoI.hom (toTop.map (stdSimplex.δ (1 : Fin 2)) x)).down : ℝ) : AddCircle (1 : ℝ))
  rw [h₀, h₁]
  exact AddCircle.coe_period (1 : ℝ)

/-- The actual period-one circle is the cofork identifying the two realized endpoints. -/
def realizedCircleCofork : Cofork (toTop.map (stdSimplex.δ (0 : Fin 2)))
    (toTop.map (stdSimplex.δ (1 : Fin 2))) :=
  Cofork.ofπ realizedCircleEdgeMap realizedCircleEdgeMap_condition

/-- The chart sends the realized first endpoint to the interval's right end. -/
theorem realizedCircleIntervalChart_endpoint_zero (x : toTop.obj (Δ[0] : SSet.{0})) :
    realizedCircleIntervalChart (toTop.map (stdSimplex.δ (0 : Fin 2)) x) =
      ⟨0 + 1, by norm_num⟩ := by
  apply Subtype.ext
  have h := congrArg (fun f : toTop.obj (Δ[0] : SSet.{0}) ⟶ TopCat.I.{0} => f x)
    realizedCircle_endpoint_zero
  have hh := congrArg (fun y : TopCat.I.{0} => (y.down : ℝ)) h
  change ((stdSimplex.toTopObjIsoI.hom (toTop.map (stdSimplex.δ (0 : Fin 2)) x)).down : ℝ) = 0 + 1
  exact hh.trans (zero_add (1 : ℝ)).symm

/-- The chart sends the realized second endpoint to the interval's left end. -/
theorem realizedCircleIntervalChart_endpoint_one (x : toTop.obj (Δ[0] : SSet.{0})) :
    realizedCircleIntervalChart (toTop.map (stdSimplex.δ (1 : Fin 2)) x) =
      ⟨0, by norm_num⟩ := by
  apply Subtype.ext
  have h := congrArg (fun f : toTop.obj (Δ[0] : SSet.{0}) ⟶ TopCat.I.{0} => f x)
    realizedCircle_endpoint_one
  exact congrArg (fun y : TopCat.I.{0} => (y.down : ℝ)) h

/-- The realization edge map is the native quotient map of the closed interval. -/
theorem realizedCircleEdgeMap_quot (x : toTop.obj (Δ[1] : SSet.{0})) :
    realizedCircleEdgeMap x =
      (AddCircle.homeoIccQuot (1 : ℝ) 0).symm (Quot.mk _ (realizedCircleIntervalChart x)) := rfl

/-- The interval quotient defining the actual additive circle has exactly the
coequalizer universal property for the two original realized endpoint maps. -/
def realizedCircleCoforkIsColimit : IsColimit realizedCircleCofork := by
  let e := AddCircle.homeoIccQuot (1 : ℝ) 0
  let f (c : Cofork (toTop.map (stdSimplex.δ (0 : Fin 2)))
      (toTop.map (stdSimplex.δ (1 : Fin 2)))) : C(Set.Icc (0 : ℝ) (0 + 1), c.pt) :=
    c.π.hom.comp (realizedCircleIntervalChart.symm : C(_, _))
  have heq (c : Cofork (toTop.map (stdSimplex.δ (0 : Fin 2)))
      (toTop.map (stdSimplex.δ (1 : Fin 2)))) (a b : Set.Icc (0 : ℝ) (0 + 1))
      (r : AddCircle.EndpointIdent (1 : ℝ) 0 a b) : f c a = f c b := by
    cases r
    have h := congrArg (fun g : toTop.obj (Δ[0] : SSet.{0}) ⟶ c.pt => g default) c.condition
    change c.π (toTop.map (stdSimplex.δ (0 : Fin 2)) default) =
      c.π (toTop.map (stdSimplex.δ (1 : Fin 2)) default) at h
    change c.π (realizedCircleIntervalChart.symm ⟨0, _⟩) =
      c.π (realizedCircleIntervalChart.symm ⟨0 + 1, _⟩)
    rw [← realizedCircleIntervalChart_endpoint_zero default,
      ← realizedCircleIntervalChart_endpoint_one default, Homeomorph.symm_apply_apply,
      Homeomorph.symm_apply_apply]
    exact h.symm
  let d (c : Cofork (toTop.map (stdSimplex.δ (0 : Fin 2)))
      (toTop.map (stdSimplex.δ (1 : Fin 2)))) : realizedCircleCofork.pt ⟶ c.pt :=
    TopCat.ofHom ⟨Quot.lift (f c) (heq c) ∘ e,
      (continuous_quot_lift (heq c) (f c).continuous).comp e.continuous⟩
  refine Cofork.IsColimit.mk _ d (fun c => ?_) (fun c g hg => ?_)
  · apply ConcreteCategory.hom_ext
    intro x
    change d c (realizedCircleEdgeMap x) = c.π x
    rw [realizedCircleEdgeMap_quot]
    change Quot.lift (f c) (heq c) (e (e.symm (Quot.mk _ (realizedCircleIntervalChart x)))) = _
    rw [e.apply_symm_apply]
    change c.π (realizedCircleIntervalChart.symm (realizedCircleIntervalChart x)) = c.π x
    rw [Homeomorph.symm_apply_apply]
  · apply ConcreteCategory.hom_ext
    intro y
    obtain ⟨a, ha⟩ := Quot.exists_rep (e y)
    let x := realizedCircleIntervalChart.symm a
    have hx : realizedCircleEdgeMap x = y := by
      rw [realizedCircleEdgeMap_quot]
      change e.symm (Quot.mk _ (realizedCircleIntervalChart (realizedCircleIntervalChart.symm a))) = _
      rw [Homeomorph.apply_symm_apply, ha]
      exact e.symm_apply_apply y
    have h := congrArg (fun z : toTop.obj (Δ[1] : SSet.{0}) ⟶ c.pt => z x) hg
    change g (realizedCircleEdgeMap x) = c.π x at h
    rw [hx] at h
    refine h.trans ?_
    change c.π x = Quot.lift (f c) (heq c) (e y)
    rw [← ha]
    rfl

/-- The geometric realization of the standard simplicial circle is isomorphic
in `TopCat` to the literal period-one additive circle. -/
def realizedCircleIso : toTop.obj simplicialCircle ≅ TopCat.of (AddCircle (1 : ℝ)) :=
  (isColimitOfHasCoequalizerOfPreservesColimit toTop
    (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2))).coconePointUniqueUpToIso
      realizedCircleCoforkIsColimit

/-- The comparison identifies the actual realized edge with the real interval
quotient map, as a continuous map into the native additive circle. -/
theorem realizedCircleIso_hom_edge :
    toTop.map simplicialCircle_edge ≫ realizedCircleIso.hom = realizedCircleEdgeMap := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitOfHasCoequalizerOfPreservesColimit toTop
      (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2)))
      realizedCircleCoforkIsColimit WalkingParallelPair.one

/-- Every positive-period additive circle is homeomorphic to this geometric realization. -/
def realizedAdditiveCircleIso (r : ℝ) (hr : 0 < r) :
    toTop.obj simplicialCircle ≅ TopCat.of (AddCircle r) :=
  realizedCircleIso ≪≫ TopCat.isoOfHomeo (AddCircle.homeomorphAddCircle 1 r one_ne_zero hr.ne')

/-- On an actual real interval representative, the positive-period comparison
scales by the period and then takes its class in the additive circle. -/
theorem realizedAdditiveCircleIso_hom_edge_apply (r : ℝ) (hr : 0 < r)
    (t : Set.Icc (0 : ℝ) (0 + 1)) :
    (realizedAdditiveCircleIso r hr).hom
      (toTop.map simplicialCircle_edge (realizedCircleIntervalChart.symm t)) =
        ((t.val * r : ℝ) : AddCircle r) := by
  have he := congrArg (fun f : toTop.obj (Δ[1] : SSet.{0}) ⟶ TopCat.of (AddCircle (1 : ℝ)) =>
    f (realizedCircleIntervalChart.symm t)) realizedCircleIso_hom_edge
  change realizedCircleIso.hom (toTop.map simplicialCircle_edge (realizedCircleIntervalChart.symm t)) =
    ((realizedCircleIntervalChart (realizedCircleIntervalChart.symm t)).val : AddCircle (1 : ℝ)) at he
  rw [Homeomorph.apply_symm_apply] at he
  change AddCircle.homeomorphAddCircle 1 r one_ne_zero hr.ne'
    (realizedCircleIso.hom (toTop.map simplicialCircle_edge (realizedCircleIntervalChart.symm t))) = _
  rw [he, AddCircle.homeomorphAddCircle_apply_mk]
  simp

/-- Transport the realized-space Whitehead result along an actual topological
isomorphism from a realization. Its forward map is the actual singular counit. -/
def singularCounitHomotopyEquivOfRealization {A : SSet.{0}} {X : TopCat.{0}}
    (e : toTop.obj A ≅ X) : ContinuousMap.HomotopyEquiv (toTop.obj (TopCat.toSSet.obj X)) X :=
  ((TopCat.homeoOfIso (toTop.mapIso (TopCat.toSSet.mapIso e.symm))).toHomotopyEquiv.trans
    (realizedSingularCounitHomotopyEquiv A)).trans (TopCat.homeoOfIso e).toHomotopyEquiv

/-- The transported equivalence has the actual counit as its forward map. -/
theorem singularCounitHomotopyEquivOfRealization_toFun {A : SSet.{0}} {X : TopCat.{0}}
    (e : toTop.obj A ≅ X) :
    (singularCounitHomotopyEquivOfRealization e).toFun = (sSetTopAdj.counit.app X).hom := by
  have hn : toTop.map (TopCat.toSSet.map e.inv) ≫ sSetTopAdj.counit.app (toTop.obj A) =
      sSetTopAdj.counit.app X ≫ e.inv := sSetTopAdj.counit.naturality e.inv
  have hh : toTop.map (TopCat.toSSet.map e.inv) ≫ sSetTopAdj.counit.app (toTop.obj A) ≫ e.hom =
      sSetTopAdj.counit.app X := by
    rw [← Category.assoc, hn, Category.assoc, e.inv_hom_id]
    exact Category.comp_id _
  apply ContinuousMap.ext
  intro x
  change e.hom ((realizedSingularCounitHomotopyEquiv A).toFun
    (toTop.map (TopCat.toSSet.map e.inv) x)) = _
  rw [realizedSingularCounitHomotopyEquiv_toFun]
  exact congrArg (fun f : toTop.obj (TopCat.toSSet.obj X) ⟶ X => f x) hh

/-- The actual singular counit of every positive-period additive circle is a
continuous homotopy equivalence, via the realized-space comparison. -/
def additiveCircleSingularCounitHomotopyEquiv (r : ℝ) (hr : 0 < r) :
    ContinuousMap.HomotopyEquiv (toTop.obj (TopCat.toSSet.obj (TopCat.of (AddCircle r)))) (AddCircle r) :=
  singularCounitHomotopyEquivOfRealization (realizedAdditiveCircleIso r hr)

/-- Its forward continuous map is precisely the actual evaluation counit. -/
theorem additiveCircleSingularCounitHomotopyEquiv_toFun (r : ℝ) (hr : 0 < r) :
    (additiveCircleSingularCounitHomotopyEquiv r hr).toFun =
      (sSetTopAdj.counit.app (TopCat.of (AddCircle r))).hom :=
  singularCounitHomotopyEquivOfRealization_toFun (realizedAdditiveCircleIso r hr)

end HigherToposTheory
