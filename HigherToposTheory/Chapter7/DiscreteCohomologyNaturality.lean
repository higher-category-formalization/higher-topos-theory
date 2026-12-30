module

public import HigherToposTheory.Chapter7.DiscreteGroupContinuousCohomology
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Naturality of the discrete-group continuous cohomology comparison

The comparison between actual Mathlib continuous and ordinary group cohomology
for a discrete group is compatible with the actual maps induced by a group
homomorphism and an intertwining coefficient map. This permits the finite cyclic
transition maps needed for HTT Warning 7.2.2.31 (April 2017, printed p. 736 /
PDF p. 754) to be compared using the ordinary group cohomology API.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopRep ContRepresentation

universe u

namespace HigherToposTheory.DiscreteGroupContinuousCohomology

variable {R G H : Type u} [CommRing R] [TopologicalSpace R]
  [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [Group H] [TopologicalSpace H] [DiscreteTopology H]
  {A : TopRep.{u} R G} {B : TopRep.{u} R H}

/-- An actual continuous intertwining map gives the actual ordinary representation morphism
between the restricted and target representations. -/
abbrev ordinaryIntertwiner (φ : H →ₜ* G) (f : TopRep.res φ A ⟶ B) :
    Rep.res (φ : H →* G) (ordinaryRep A) ⟶ ordinaryRep B :=
  Rep.ofHom f.hom.toIntertwiningMap

/-- Evaluation of the actual resolution map applies the given group homomorphism in
every coordinate and the given coefficient map to the evaluated value. -/
theorem resolutionEval_map (φ : H →ₜ* G) (f : TopRep.res φ A ⟶ B) (n : ℕ)
    (σ : A.resolutionX n) (x : Fin n → H) :
    resolutionEval B n ((ContinuousCohomology.resolutionMap φ f n).hom σ) x =
      f.hom (resolutionEval A n σ (fun i ↦ φ (x i))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change resolutionEval B n ((ContinuousCohomology.resolutionMap φ f n).hom (σ (φ (x 0))))
      (Fin.tail x) = _
    rw [ih]
    rfl

omit [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace H] [DiscreteTopology H] in
/-- Mathlib's actual tuple of partial products commutes with a group homomorphism. -/
theorem partialProd_map (φ : H →* G) {n : ℕ} (x : Fin n → H) :
    Fin.partialProd (φ ∘ x) = fun i ↦ φ (Fin.partialProd x i) := by
  funext i
  induction i using Fin.inductionOn with
  | zero => simp
  | succ j ih => simp only [Fin.partialProd_succ, ih, Function.comp_apply, map_mul]

/-- The degreewise comparison intertwines the actual continuous and ordinary cochain maps. -/
theorem inhomogeneousCochainEquiv_map (φ : H →ₜ* G) (f : TopRep.res φ A ⟶ B)
    (n : ℕ) (σ : A.homogeneousCochains.X n) :
    inhomogeneousCochainEquiv B n ((ContinuousCohomology.cochainsMap φ f).f n σ) =
      (groupCohomology.cochainsMap (φ : H →* G) (ordinaryIntertwiner φ f)).f n
        (inhomogeneousCochainEquiv A n σ) := by
  funext x
  change resolutionEval B (n + 1) ((ContinuousCohomology.resolutionMap φ f (n + 1)).hom σ.val)
      (Fin.partialProd x) =
    f.hom (resolutionEval A (n + 1) σ.val (Fin.partialProd ((φ : H →* G) ∘ x)))
  rw [resolutionEval_map, partialProd_map]
  rfl

/-- The actual complex isomorphism is natural for both the group and coefficient maps,
after forgetting the coefficient topology. -/
@[reassoc]
theorem continuousOrdinaryCochainsIso_natural (φ : H →ₜ* G) (f : TopRep.res φ A ⟶ B) :
    ((forget₂ (TopModuleCat.{u} R) (ModuleCat.{u} R)).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (ContinuousCohomology.cochainsMap φ f) ≫ (continuousOrdinaryCochainsIso B).hom =
      (continuousOrdinaryCochainsIso A).hom ≫
        groupCohomology.cochainsMap (φ : H →* G) (ordinaryIntertwiner φ f) := by
  ext n σ x
  exact congrFun (inhomogeneousCochainEquiv_map φ f n σ) x

/-- The induced underlying cohomology module isomorphism commutes with the actual
continuous and ordinary cohomology maps. -/
@[reassoc]
theorem continuousOrdinaryCohomologyIso_natural (φ : H →ₜ* G) (f : TopRep.res φ A ⟶ B) (n : ℕ) :
    (forget₂ (TopModuleCat.{u} R) (ModuleCat.{u} R)).map (ContinuousCohomology.map φ f n) ≫
        (continuousOrdinaryCohomologyIso B n).hom =
      (continuousOrdinaryCohomologyIso A n).hom ≫
        groupCohomology.map (φ : H →* G) (ordinaryIntertwiner φ f) n := by
  let F := forget₂ (TopModuleCat.{u} R) (ModuleCat.{u} R)
  let M := F.mapHomologicalComplex (ComplexShape.up ℕ)
  let homF := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) n
  let c := ContinuousCohomology.cochainsMap φ f
  have h : F.map (HomologicalComplex.homologyMap c n) ≫ ((B.homogeneousCochains.sc n).mapHomologyIso F).inv =
      ((A.homogeneousCochains.sc n).mapHomologyIso F).inv ≫ HomologicalComplex.homologyMap (M.map c) n := by
    exact ShortComplex.mapHomologyIso_inv_naturality _ _
  change F.map (HomologicalComplex.homologyMap c n) ≫
      (((B.homogeneousCochains.sc n).mapHomologyIso F).inv ≫ homF.map (continuousOrdinaryCochainsIso B).hom) =
    (((A.homogeneousCochains.sc n).mapHomologyIso F).inv ≫ homF.map (continuousOrdinaryCochainsIso A).hom) ≫
      homF.map (groupCohomology.cochainsMap (φ : H →* G) (ordinaryIntertwiner φ f))
  rw [← Category.assoc, h, Category.assoc, Category.assoc]
  change ((A.homogeneousCochains.sc n).mapHomologyIso F).inv ≫
      homF.map (M.map c) ≫ homF.map (continuousOrdinaryCochainsIso B).hom =
    ((A.homogeneousCochains.sc n).mapHomologyIso F).inv ≫
      homF.map (continuousOrdinaryCochainsIso A).hom ≫
      homF.map (groupCohomology.cochainsMap (φ : H →* G) (ordinaryIntertwiner φ f))
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun g ↦ ((A.homogeneousCochains.sc n).mapHomologyIso F).inv ≫ homF.map g)
    (continuousOrdinaryCochainsIso_natural φ f)

end HigherToposTheory.DiscreteGroupContinuousCohomology
