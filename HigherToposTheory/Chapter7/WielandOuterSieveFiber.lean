module

public import HigherToposTheory.Chapter7.WielandSieveFactorizationLimits
public import Mathlib.CategoryTheory.Adjunction.Comma

/-! # Pointwise fibers over outer sieve arrows

In the finite-site comparison for [HTT Warning 7.2.2.31, p. 736](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
the outer projection remembers the sieve arrow of a probe factorization. At a fixed
outer arrow, the opposite comma index reduces to the probes of its domain.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.SieveFactorization

universe u

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (i : C ⥤ D)
    {X : D} (R : Sieve X) (s : R.arrows.category)

/-- Forget the inner probe of a factorization. -/
abbrev outerProjection := Grothendieck.forget (R.arrows.diagram ⋙ CostructuredArrow.functor i)

/-- Change from the total category to its comma presentation, keeping the triangle to s. -/
abbrev outerCommaComparison :
    CostructuredArrow (outerProjection i R) s ⥤ CostructuredArrow (Comma.snd i R.arrows.diagram) s :=
  CostructuredArrow.pre (CostructuredArrow.grothendieckPrecompFunctorEquivalence i R.arrows.diagram).functor (Comma.snd i R.arrows.diagram) s

/-- Push the inner probe along the triangle to the chosen outer arrow. -/
def pushProbe := outerCommaComparison i R s ⋙ Comma.costructuredArrowSndProj i R.arrows.diagram s

/-- Insert a probe of the domain of s with identity outer triangle. -/
def includeProbe : CostructuredArrow i s.obj.left ⥤ CostructuredArrow (outerProjection i R) s :=
  Comma.costructuredArrowSndInclusion i R.arrows.diagram s ⋙
    CostructuredArrow.pre (CostructuredArrow.grothendieckPrecompFunctorEquivalence i R.arrows.diagram).inverse (outerProjection i R) s

def outerCommaEquiv :
    CostructuredArrow (outerProjection i R) s ≌ CostructuredArrow (Comma.snd i R.arrows.diagram) s where
  functor := outerCommaComparison i R s
  inverse := CostructuredArrow.pre (CostructuredArrow.grothendieckPrecompFunctorEquivalence i R.arrows.diagram).inverse (outerProjection i R) s
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intro a b f; simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, Functor.id_map]; rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intro a b f; simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, Functor.id_map]; rfl)

/-- Pushing forward is left adjoint to insertion at the fixed outer arrow. -/
def pushProbeAdj : pushProbe i R s ⊣ includeProbe i R s :=
  (outerCommaEquiv i R s).toAdjunction.comp (Comma.costructuredArrowSndAdjunction i R.arrows.diagram s)

private theorem pushProbeAdj_unit (a : CostructuredArrow (outerProjection i R) s) :
    (pushProbeAdj i R s).unit.app a = (outerCommaEquiv i R s).inverse.map
      ((Comma.costructuredArrowSndAdjunction i R.arrows.diagram s).unit.app
        ((outerCommaComparison i R s).obj a)) := by
  rw [pushProbeAdj, Adjunction.comp_unit_app]
  exact Category.id_comp _

@[simp] theorem unit_outer (a : CostructuredArrow (outerProjection i R) s) :
    ((pushProbeAdj i R s).unit.app a).left.base = a.hom := by
  rw [pushProbeAdj_unit]
  rfl

@[simp] theorem unit_probe (a : CostructuredArrow (outerProjection i R) s) :
    ((pushProbeAdj i R s).unit.app a).left.fiber.left = 𝟙 a.left.fiber.left := by
  rw [pushProbeAdj_unit]
  rfl

@[simp] theorem pushProbe_hom (a : CostructuredArrow (outerProjection i R) s) :
    ((pushProbe i R s).obj a).hom = a.left.fiber.hom ≫ a.hom.hom.left := rfl

@[simp] theorem includeProbe_triangle (a : CostructuredArrow i s.obj.left) :
    ((includeProbe i R s).obj a).hom = 𝟙 s := rfl

theorem includeProbe_proj :
    includeProbe i R s ⋙ CostructuredArrow.proj _ _ ⋙ totalProj i R = CostructuredArrow.proj i s.obj.left := rfl

theorem includeProbe_cofinal : IsCofinal (nerveMap (includeProbe i R s)) := by
  apply (isCofinal_nerveMap_iff _).2
  intro a
  exact isWeaklyContractible_nerve_of_isInitial (mkInitialOfLeftAdjoint _ (pushProbeAdj i R s) a)

/-- Test a pointwise cone over the outer comma index on the actual fiber probes. -/
theorem outerFiber_limit_iff {K : SSet.{u+1}} [K.Quasicategory]
    (c : simplicialLeftCone ((SSet.uliftFunctor.{u+1,u}).obj
      (nerve (CostructuredArrow (outerProjection i R) s)).op) ⟶ K) :
    IsLimitDiagram c ↔ IsLimitDiagram (liftedConeMap (includeProbe i R s) ≫ c) :=
  liftedConeMap_limit_iff _ (includeProbe_cofinal i R s) c

end HigherToposTheory.SieveFactorization

namespace HigherToposTheory.WielandProfiniteSite

open SieveFactorization

variable {p : ℕ} [Fact p.Prime] {X : FiniteSite p} (R : Sieve X) (s : R.arrows.category)

local notation "I" => orbitInclusion p

set_option backward.isDefEq.respectTransparency false in
/-- For a cone of spaces on the original orbit probes, testing the pointwise
outer-comma restriction at s amounts to testing the probes of its domain. -/
theorem orbitOuterFiber_limit_iff
    (c : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve (WielandObj p)).op) ⟶ spaces.{0}) :
    IsLimitDiagram (liftedConeMap (CostructuredArrow.proj (outerProjection I R) s ⋙ totalProj I R) ≫ c) ↔
      IsLimitDiagram (liftedConeMap (CostructuredArrow.proj I s.obj.left) ≫ c) := by
  rw [outerFiber_limit_iff I R s, ← liftedConeMap_comp_assoc, includeProbe_proj]

end HigherToposTheory.WielandProfiniteSite
