module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Ordinary group cohomology maps via the actual bar resolution

Construct the actual bar-resolution map of a group homomorphism, and compare
its precomposition on the linear Yoneda cochain complexes with Mathlib's
ordinary group cohomology map. This is the bar-resolution input for comparing
inflation with the periodic cyclic resolution in the cohomological dimension
calculation cited in HTT Warning 7.2.2.31 (April 2017, printed p. 736 / PDF p. 754).
-/

@[expose] public section

noncomputable section

open CategoryTheory Finsupp Rep MonoidalCategory TensorProduct

universe u

namespace HigherToposTheory.BarCohomologyInflation

variable {R G H : Type u} [CommRing R] [Group G] [Group H]

/-- The actual equivariant degreewise bar map on the native free representations. -/
def barMapComponent (q : G →* H) (n : ℕ) :
    (Rep.barComplex R G).X n ⟶ (Rep.resFunctor q).obj ((Rep.barComplex R H).X n) :=
  Rep.freeLift R G _ fun x ↦ Finsupp.single (q ∘ x) (MonoidAlgebra.single 1 1)

/-- The genuine image of each group-ring basis element of the bar resolution. -/
@[simp]
theorem barMapComponent_single (q : G →* H) (n : ℕ) (x : Fin n → G) (g : G) (r : R) :
    (barMapComponent q n).hom (Finsupp.single x (MonoidAlgebra.single g r)) =
      Finsupp.single (q ∘ x) (MonoidAlgebra.single (q g) r) := by
  change (((Rep.resFunctor q).obj (Rep.free R H (Fin n → H))).ρ.freeLift
    (fun x : Fin n → G ↦ Finsupp.single (q ∘ x) (MonoidAlgebra.single 1 1)))
    (Finsupp.single x (MonoidAlgebra.single g r)) = _
  rw [Representation.freeLift_single_single]
  simp [Rep.free, Representation.free, Representation.finsupp, Representation.leftRegular]

/-- The actual bar resolution chain map induced by a group homomorphism. -/
def barQuotientMap (q : G →* H) : Rep.barComplex R G ⟶
    ((Rep.resFunctor q).mapHomologicalComplex (ComplexShape.down ℕ)).obj (Rep.barComplex R H) where
  f n := barMapComponent q n
  comm' := by
    rintro i j ⟨rfl⟩
    apply Rep.free_ext R G _ _ _
    intro x
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      Functor.mapHomologicalComplex_obj_d, ChainComplex.of_d]
    change ((Rep.resFunctor q).map (Rep.barComplex.d R H j)).hom
      ((barMapComponent q (j + 1)).hom (Finsupp.single x (MonoidAlgebra.single 1 1))) =
        (barMapComponent q j).hom ((Rep.barComplex.d R G j).hom
          (Finsupp.single x (MonoidAlgebra.single 1 1)))
    rw [barMapComponent_single, map_one, Rep.resMap_hom_apply, Rep.barComplex.d_single,
      Rep.barComplex.d_single, map_add, map_sum, barMapComponent_single]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [barMapComponent_single, map_one, Fin.comp_contractNth _ _ (map_mul q)]

@[simp]
theorem barQuotientMap_f (q : G →* H) (n : ℕ) :
    (barQuotientMap (R := R) q).f n = barMapComponent q n := rfl

/- The following basis computation adapts the local proof in Mathlib's
`Rep.barComplex.d_comp_diagonalSuccIsoFree_inv_eq`, at the pinned revision
https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Homological/Resolution.lean.
Copyright (c) 2022 Amelia Livingston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Amelia Livingston.
-/
set_option backward.isDefEq.respectTransparency false in
/-- The native bar-to-standard comparison on a basis element. This extracts the
basis computation used in Mathlib's `Rep.barComplex.d_comp_diagonalSuccIsoFree_inv_eq`. -/
theorem barIsoStandard_single (n : ℕ) (x : Fin n → G) (g : G) (r : R) :
    (Rep.diagonalSuccIsoFree R G n).inv.hom (Finsupp.single x (MonoidAlgebra.single g r)) =
      MonoidAlgebra.single (g • Fin.partialProd x) r := by
  simp only [Rep.diagonalSuccIsoFree, Rep.diagonalSuccIsoTensorTrivial, Iso.trans_inv,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  have h₀ : (Rep.leftRegularTensorTrivialIsoFree R G (Fin n → G)).inv.hom
      (Finsupp.single x (MonoidAlgebra.single g r)) =
        MonoidAlgebra.single g 1 ⊗ₜ[R] MonoidAlgebra.single x r :=
    Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single x g r
  rw [h₀]
  simp only [Rep.mkIso_inv, Representation.linearizeOfMulActionIso, Representation.Equiv.mk_symm,
    LinearEquiv.refl_symm, ConcreteCategory.hom_ofHom, Action.tensorObj_V,
    Functor.mapIso_inv, Rep.tensor_V, Rep.tensor_ρ, Iso.symm_inv, Functor.Monoidal.μIso_hom, μ_hom,
    MonoidalCategory.tensorIso_inv, Representation.linearizeTrivialIso, Rep.hom_tensorHom,
    Representation.IntertwiningMap.tensor_apply, Representation.Equiv.coe_toIntertwiningMap,
    Representation.Equiv.mk_apply, LinearEquiv.refl_apply]
  have h₁ := Representation.linearizeMap_single (k := R)
    (Action.diagonalSuccIsoTensorTrivial G n).inv (g, x) ((1 : R) * r)
  have h₂ := Representation.LinearizeMonoidal.μ_apply_single_single (k := R)
    (X := Action.leftRegular G) (Y := Action.trivial G (Fin n → G)) g x 1 r
  exact ((congrArg (fun z => (Representation.linearizeMap
    (Action.diagonalSuccIsoTensorTrivial G n).inv) z) h₂).trans h₁).trans (by
      simp only [one_mul]
      congr 1
      exact Action.diagonalSuccIsoTensorTrivial_inv_hom_apply g x)

/-- The actual native bar augmentation sends a degree-zero basis element to its coefficient. -/
@[simp]
theorem barAugmentation_single (x : Fin 0 → G) (g : G) (r : R) :
    ((Rep.barResolution R G).π.f 0).hom (Finsupp.single x (MonoidAlgebra.single g r)) = r := by
  change ((Rep.diagonalSuccIsoFree R G 0).inv ≫ Rep.standardComplex.ε R G).hom
    (Finsupp.single x (MonoidAlgebra.single g r)) = r
  change (Rep.standardComplex.ε R G).hom
    ((Rep.diagonalSuccIsoFree R G 0).inv.hom (Finsupp.single x (MonoidAlgebra.single g r))) = r
  rw [barIsoStandard_single]
  simp [Rep.standardComplex.ε]

/-- The actual bar map preserves the native augmentation in degree zero. -/
theorem barQuotientMap_augmentation (q : G →* H) :
    (barQuotientMap (R := R) q).f 0 ≫ (Rep.resFunctor q).map ((Rep.barResolution R H).π.f 0) =
      (Rep.barResolution R G).π.f 0 := by
  apply Rep.free_ext R G _ _ _
  intro x
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, barQuotientMap_f]
  rw [barMapComponent_single, map_one]
  change ((Rep.barResolution R H).π.f 0).hom (Finsupp.single (q ∘ x) (MonoidAlgebra.single 1 1)) = _
  rw [barAugmentation_single]
  exact (barAugmentation_single x 1 1).symm

/-- A chain map to a restricted complex and a coefficient intertwiner induce the
actual linear-Yoneda cochain map by precomposition, restriction and composition. -/
def pullbackHomCochains (q : G →* H) {P : ChainComplex (Rep R G) ℕ}
    {Q : ChainComplex (Rep R H) ℕ}
    (s : P ⟶ ((Rep.resFunctor q).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q)
    {A : Rep R H} {B : Rep R G} (f : Rep.res q A ⟶ B) :
    Q.linearYonedaObj R A ⟶ P.linearYonedaObj R B where
  f i := ModuleCat.ofHom {
    toFun σ := s.f i ≫ (Rep.resFunctor q).map σ ≫ f
    map_add' σ τ := by
      change s.f i ≫ (Rep.resFunctor q).map (σ + τ) ≫ f = _
      rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
    map_smul' r σ := by
      change s.f i ≫ (Rep.resFunctor q).map (r • σ) ≫ f = _
      rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
      rfl }
  comm' i j hij := by
    rw [ChainComplex.linearYonedaObj_d, ChainComplex.linearYonedaObj_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro σ
    change Q.X i ⟶ A at σ
    change P.d j i ≫ (s.f i ≫ (Rep.resFunctor q).map σ ≫ f) =
      s.f j ≫ (Rep.resFunctor q).map (Q.d j i ≫ σ) ≫ f
    rw [Functor.map_comp, ← Category.assoc, ← s.comm j i]
    simp [Category.assoc]

/-- The actual degreewise cochain map acts by precomposition and coefficient composition. -/
@[simp]
theorem pullbackHomCochains_f_apply (q : G →* H) {P : ChainComplex (Rep R G) ℕ}
    {Q : ChainComplex (Rep R H) ℕ}
    (s : P ⟶ ((Rep.resFunctor q).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q)
    {A : Rep R H} {B : Rep R G} (f : Rep.res q A ⟶ B) (i : ℕ) (σ : Q.X i ⟶ A) :
    (pullbackHomCochains q s f).f i σ = s.f i ≫ (Rep.resFunctor q).map σ ≫ f := rfl

/-- The actual ordinary inhomogeneous cochain map agrees, under Mathlib's actual
bar-complex isomorphisms, with precomposition by the bar map and the genuine
coefficient intertwiner. -/
@[reassoc]
theorem inhomogeneousCochainsIso_natural (q : G →* H) {A : Rep R H} {B : Rep R G}
    (f : Rep.res q A ⟶ B) :
    groupCohomology.cochainsMap q f ≫ (groupCohomology.inhomogeneousCochainsIso B).hom =
      (groupCohomology.inhomogeneousCochainsIso A).hom ≫ pullbackHomCochains q (barQuotientMap q) f := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro σ
  apply Rep.free_ext R G _ _ _
  intro x
  change (Rep.freeLift R G B (fun x ↦ f.hom (σ (q ∘ x)))).hom
      (Finsupp.single x (MonoidAlgebra.single 1 1)) =
    (barMapComponent q n ≫ (Rep.resFunctor q).map (Rep.freeLift R H A σ) ≫ f).hom
      (Finsupp.single x (MonoidAlgebra.single 1 1))
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [Rep.resMap_hom_apply]
  simp [Rep.freeLift, Representation.freeLift_single_single]
  rw [barMapComponent_single, map_one, Representation.freeLift_single_single, map_one]
  simp

/-- Under the actual bar-complex homology isomorphisms, the ordinary group cohomology
map is induced by the actual bar-resolution chain map and coefficient morphism. -/
@[reassoc]
theorem barHomologyIso_natural (q : G →* H) {A : Rep R H} {B : Rep R G}
    (f : Rep.res q A ⟶ B) (n : ℕ) :
    groupCohomology.map q f n ≫
        (HomologicalComplex.homologyMapIso (groupCohomology.inhomogeneousCochainsIso B) n).hom =
      (HomologicalComplex.homologyMapIso (groupCohomology.inhomogeneousCochainsIso A) n).hom ≫
        HomologicalComplex.homologyMap (pullbackHomCochains q (barQuotientMap q) f) n := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) n
  change F.map (groupCohomology.cochainsMap q f) ≫ F.map (groupCohomology.inhomogeneousCochainsIso B).hom =
    F.map (groupCohomology.inhomogeneousCochainsIso A).hom ≫ F.map (pullbackHomCochains q (barQuotientMap q) f)
  rw [← Functor.map_comp, ← Functor.map_comp, inhomogeneousCochainsIso_natural]

end HigherToposTheory.BarCohomologyInflation
