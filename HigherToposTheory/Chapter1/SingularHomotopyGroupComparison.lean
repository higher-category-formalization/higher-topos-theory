module

public import HigherToposTheory.Chapter1.EuclideanSpherePower
public import HigherToposTheory.Chapter1.SingularPointedHomotopyComparison

/-!
# Pointed-set homotopy group comparison for singular complexes

Combining `HigherToposTheory.Chapter1.SingularPointedHomotopyComparison` with
`HigherToposTheory.Chapter1.EuclideanSpherePower`, this module constructs a natural
pointed-set equivalence
`singularHomotopyGroupEquiv n Y y : SimplicialHomotopyGroup (cgSingular.obj Y) (n + 1) y ≃ π_ (n + 1) Y.obj (TopologicalCategory.singularVertexEquiv Y y)`
preserving the neutral element `1`, compatible with `SpherePower.classAt` at arbitrary poles
via `SpherePower.poleTransferHomeo`, and compatible with `SpherePower.powerMap` pullback.

This comparison is a pointed-set bijection (`Equiv`) preserving `1` and natural in `Y`;
it does not establish a group isomorphism (`MulEquiv`).
-/

public section

open CategoryTheory Simplicial SSet Opposite
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open scoped Topology Topology.Homotopy unitInterval

universe u

namespace HigherToposTheory

noncomputable section

/-- `TopologicalCategory.singularVertexEquiv` is natural with respect to morphisms in
`CompactlyGeneratedWeakHausdorff`. -/
theorem singularVertexEquiv_map {Y Z : CompactlyGeneratedWeakHausdorff.{u}}
    (k : Y ⟶ Z) (y : (cgSingular.obj Y) _⦋0⦌) :
    TopologicalCategory.singularVertexEquiv Z ((cgSingular.map k).app (op ⦋0⦌) y) =
      (cgForgetToTop.map k).hom (TopologicalCategory.singularVertexEquiv Y y) := by
  let f : (∂Δ[2] : SSet.{u}) ⟶ cgSingular.obj Y := SSet.const y
  have hf : f.app (op ⦋0⦌) (boundaryLastVertex 1) = y := by simp [f]
  have h1 := singularAdjoint_realizedVertex (f ≫ cgSingular.map k) (boundaryLastVertex 1)
  have h2 := singularAdjoint_postcomp f k
  have h3 := singularAdjoint_realizedVertex f (boundaryLastVertex 1)
  have hcomp : ((f ≫ cgSingular.map k).app (op ⦋0⦌)) (boundaryLastVertex 1) =
      (cgSingular.map k).app (op ⦋0⦌) y := by
    change (cgSingular.map k).app (op ⦋0⦌) (f.app (op ⦋0⦌) (boundaryLastVertex 1)) = _
    rw [hf]
  rw [hcomp, h2] at h1
  change (cgForgetToTop.map k).hom (singularAdjoint f (realizedVertex (boundaryLastVertex 1))) = _
    at h1
  rw [h3, hf] at h1
  exact h1.symm

private def singularHomotopyGroupToTop (n : ℕ) (Y : CompactlyGeneratedWeakHausdorff.{u})
    [(cgSingular.obj Y).KanComplex] (y : (cgSingular.obj Y) _⦋0⦌) :
    SimplicialHomotopyGroup (cgSingular.obj Y) (n + 1) y →
      π_ (n + 1) Y.obj (TopologicalCategory.singularVertexEquiv Y y) :=
  SimplicialHomotopyGroup.sphereClassLift
    (fun f hf =>
      SpherePower.classAt (boundaryLastVertexSpherePoint.{u} (n + 1))
        (SingularSphereComparison.singularSphereMapEquiv (n + 1) Y f)
        ((singularSphereMapEquiv_boundaryLastVertex (n + 1) f).trans
          (congrArg (TopologicalCategory.singularVertexEquiv Y) hf)))
    (fun g g' hg hg' H h₀ h₁ htrack => by
      let H' : SSet.Homotopy g g' :=
        { h := H
          h₀ := h₀
          h₁ := h₁
          rel := by
            apply NatTrans.ext
            funext d
            apply ConcreteCategory.hom_ext
            rintro ⟨x, _⟩
            exact x.property.elim }
      have heq : SimplicialHomotopyGroup.sphereClass g hg =
          SimplicialHomotopyGroup.sphereClass g' hg' :=
        sphereClass_eq_of_pointedHomotopy hg hg' H' htrack
      have hrel := (sphereClass_eq_iff_homotopicRel_euclideanSphere hg hg').mp heq
      exact (SpherePower.classAt_eq_iff_homotopicRel _ _ _ _ _).mpr hrel)

private theorem singularHomotopyGroupToTop_sphereClass (n : ℕ)
    (Y : CompactlyGeneratedWeakHausdorff.{u}) [(cgSingular.obj Y).KanComplex]
    (y : (cgSingular.obj Y) _⦋0⦌)
    (f : (∂Δ[n + 2] : SSet.{u}) ⟶ cgSingular.obj Y)
    (hf : f.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = y) :
    singularHomotopyGroupToTop n Y y (SimplicialHomotopyGroup.sphereClass f hf) =
      SpherePower.classAt (boundaryLastVertexSpherePoint.{u} (n + 1))
        (SingularSphereComparison.singularSphereMapEquiv (n + 1) Y f)
        ((singularSphereMapEquiv_boundaryLastVertex (n + 1) f).trans
          (congrArg (TopologicalCategory.singularVertexEquiv Y) hf)) :=
  SimplicialHomotopyGroup.sphereClassLift_sphereClass _ _ f hf

private theorem singularHomotopyGroupToTop_bijective (n : ℕ)
    (Y : CompactlyGeneratedWeakHausdorff.{u}) [(cgSingular.obj Y).KanComplex]
    (y : (cgSingular.obj Y) _⦋0⦌) :
    Function.Bijective (singularHomotopyGroupToTop n Y y) := by
  constructor
  · intro a b hab
    obtain ⟨f, hf, rfl⟩ := SimplicialHomotopyGroup.exists_sphereClass_eq a
    obtain ⟨g, hg, rfl⟩ := SimplicialHomotopyGroup.exists_sphereClass_eq b
    rw [singularHomotopyGroupToTop_sphereClass, singularHomotopyGroupToTop_sphereClass] at hab
    have hrel := (SpherePower.classAt_eq_iff_homotopicRel _ _ _ _ _).mp hab
    exact (sphereClass_eq_iff_homotopicRel_euclideanSphere hf hg).mpr hrel
  · intro c
    obtain ⟨φ, hφ, rfl⟩ :=
      SpherePower.exists_classAt (boundaryLastVertexSpherePoint.{u} (n + 1)) c
    let f := (SingularSphereComparison.singularSphereMapEquiv (n + 1) Y).symm φ
    have hfeq : SingularSphereComparison.singularSphereMapEquiv (n + 1) Y f = φ :=
      Equiv.apply_symm_apply _ _
    have hf : f.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = y := by
      apply (TopologicalCategory.singularVertexEquiv Y).injective
      rw [← singularSphereMapEquiv_boundaryLastVertex (n + 1) f, hfeq]
      exact hφ
    refine ⟨SimplicialHomotopyGroup.sphereClass f hf, ?_⟩
    rw [singularHomotopyGroupToTop_sphereClass]
    congr 1

/-- Pointed-set equivalence between the simplicial homotopy group of `cgSingular.obj Y`
and Mathlib's topological homotopy group of `Y.obj` at `TopologicalCategory.singularVertexEquiv Y y`.
This is a pointed-set bijection preserving `1` and natural in `Y`, not a `MulEquiv`. -/
def singularHomotopyGroupEquiv (n : ℕ) (Y : CompactlyGeneratedWeakHausdorff.{u})
    [(cgSingular.obj Y).KanComplex] (y : (cgSingular.obj Y) _⦋0⦌) :
    SimplicialHomotopyGroup (cgSingular.obj Y) (n + 1) y ≃
      π_ (n + 1) Y.obj (TopologicalCategory.singularVertexEquiv Y y) :=
  Equiv.ofBijective (singularHomotopyGroupToTop n Y y)
    (singularHomotopyGroupToTop_bijective n Y y)

theorem singularHomotopyGroupEquiv_sphereClass (n : ℕ)
    (Y : CompactlyGeneratedWeakHausdorff.{u}) [(cgSingular.obj Y).KanComplex]
    (y : (cgSingular.obj Y) _⦋0⦌)
    (f : (∂Δ[n + 2] : SSet.{u}) ⟶ cgSingular.obj Y)
    (hf : f.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = y) :
    singularHomotopyGroupEquiv n Y y (SimplicialHomotopyGroup.sphereClass f hf) =
      SpherePower.classAt (boundaryLastVertexSpherePoint.{u} (n + 1))
        (SingularSphereComparison.singularSphereMapEquiv (n + 1) Y f)
        ((singularSphereMapEquiv_boundaryLastVertex (n + 1) f).trans
          (congrArg (TopologicalCategory.singularVertexEquiv Y) hf)) :=
  singularHomotopyGroupToTop_sphereClass n Y y f hf

private theorem classAt_eq_ndrec {n : ℕ} {X : Type*} [TopologicalSpace X] {p₁ p₂ : X}
    (o : EuclideanSphere (n + 1)) (f g : C(EuclideanSphere (n + 1), X))
    (hf : f o = p₁) (hg : g o = p₂) (hfg : f = g) (hp : p₁ = p₂) :
    SpherePower.classAt o g hg =
      Eq.ndrec (motive := fun p => π_ (n + 1) X p) (SpherePower.classAt o f hf) hp := by
  subst hfg
  subst hp
  rfl

/-- `singularHomotopyGroupEquiv` preserves the neutral element `1`. -/
theorem singularHomotopyGroupEquiv_one (n : ℕ) (Y : CompactlyGeneratedWeakHausdorff.{u})
    [(cgSingular.obj Y).KanComplex] (y : (cgSingular.obj Y) _⦋0⦌) :
    singularHomotopyGroupEquiv n Y y 1 = 1 := by
  rw [← SimplicialHomotopyGroup.sphereClass_const (X := cgSingular.obj Y) (n := n + 1) (x := y),
    singularHomotopyGroupEquiv_sphereClass]
  have hconst : (SingularSphereComparison.singularSphereMapEquiv (n + 1) Y
      (SSet.const y : (∂Δ[n + 2] : SSet.{u}) ⟶ cgSingular.obj Y) :
      C(EuclideanSphere (n + 1), Y.obj)) =
      ContinuousMap.const (EuclideanSphere (n + 1)) (TopologicalCategory.singularVertexEquiv Y y) := by
    rw [singularSphereMapEquiv_eq_singularAdjoint, singularAdjoint_const]
    rfl
  refine Eq.trans ?_ (SpherePower.classAt_const (X := Y.obj)
    (boundaryLastVertexSpherePoint.{u} (n + 1)) (TopologicalCategory.singularVertexEquiv Y y))
  exact classAt_eq_ndrec (X := Y.obj) (boundaryLastVertexSpherePoint.{u} (n + 1)) _ _ _ _
    hconst.symm rfl

/-- `singularHomotopyGroupEquiv` is natural with respect to morphisms in
`CompactlyGeneratedWeakHausdorff`. -/
theorem singularHomotopyGroupEquiv_natural (n : ℕ)
    {Y Z : CompactlyGeneratedWeakHausdorff.{u}}
    [(cgSingular.obj Y).KanComplex] [(cgSingular.obj Z).KanComplex]
    (k : Y ⟶ Z) (y : (cgSingular.obj Y) _⦋0⦌)
    (z : (cgSingular.obj Z) _⦋0⦌) (hyz : (cgSingular.map k).app (op ⦋0⦌) y = z)
    (a : SimplicialHomotopyGroup (cgSingular.obj Y) (n + 1) y) :
    singularHomotopyGroupEquiv n Z z (SimplicialHomotopyGroup.map (cgSingular.map k) z hyz a) =
      Eq.ndrec (motive := fun p : Z.obj => π_ (n + 1) Z.obj p)
        (homotopyGroupMap (cgForgetToTop.map k).hom (TopologicalCategory.singularVertexEquiv Y y) n
          (singularHomotopyGroupEquiv n Y y a))
        ((singularVertexEquiv_map k y).symm.trans
          (congrArg (TopologicalCategory.singularVertexEquiv Z) hyz)) := by
  subst hyz
  obtain ⟨f, hf, rfl⟩ := SimplicialHomotopyGroup.exists_sphereClass_eq a
  rw [SimplicialHomotopyGroup.map_sphereClass, singularHomotopyGroupEquiv_sphereClass,
    singularHomotopyGroupEquiv_sphereClass]
  have hmap := SpherePower.homotopyGroupMap_classAt (boundaryLastVertexSpherePoint.{u} (n + 1))
    (cgForgetToTop.map k).hom (SingularSphereComparison.singularSphereMapEquiv (n + 1) Y f)
    ((singularSphereMapEquiv_boundaryLastVertex (n + 1) f).trans
      (congrArg (TopologicalCategory.singularVertexEquiv Y) hf))
  rw [hmap]
  exact classAt_eq_ndrec (boundaryLastVertexSpherePoint.{u} (n + 1)) _ _ _ _
    (SingularSphereComparison.singularSphereMapEquiv_postcompose (n + 1) f k).symm
    (singularVertexEquiv_map k y).symm

/-- Compatibility of `singularHomotopyGroupEquiv` with `SpherePower.classAt` at any chosen
pole `o`, mediated by `SpherePower.poleTransferHomeo`. -/
theorem singularHomotopyGroupEquiv_classAt_of_pole (n : ℕ)
    (Y : CompactlyGeneratedWeakHausdorff.{u}) [(cgSingular.obj Y).KanComplex]
    (y : (cgSingular.obj Y) _⦋0⦌) (o : EuclideanSphere (n + 1))
    (f : C(EuclideanSphere (n + 1), Y.obj))
    (hf : f o = TopologicalCategory.singularVertexEquiv Y y) :
    let g : (∂Δ[n + 2] : SSet.{u}) ⟶ cgSingular.obj Y :=
      (SingularSphereComparison.singularSphereMapEquiv (n + 1) Y).symm
        (f.comp (SpherePower.poleTransferHomeo (boundaryLastVertexSpherePoint.{u} (n + 1)) o :
          C(EuclideanSphere (n + 1), EuclideanSphere (n + 1))))
    ∃ hg : g.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = y,
      singularHomotopyGroupEquiv n Y y (SimplicialHomotopyGroup.sphereClass g hg) =
        SpherePower.classAt o f hf := by
  intro g
  have hgeq : SingularSphereComparison.singularSphereMapEquiv (n + 1) Y g =
      f.comp (SpherePower.poleTransferHomeo (boundaryLastVertexSpherePoint.{u} (n + 1)) o :
        C(EuclideanSphere (n + 1), EuclideanSphere (n + 1))) :=
    Equiv.apply_symm_apply _ _
  have hg : g.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = y := by
    apply (TopologicalCategory.singularVertexEquiv Y).injective
    rw [← singularSphereMapEquiv_boundaryLastVertex (n + 1) g, hgeq]
    exact (congrArg f (SpherePower.poleTransferHomeo_apply _ o)).trans hf
  refine ⟨hg, ?_⟩
  rw [singularHomotopyGroupEquiv_sphereClass]
  refine Eq.trans ?_ (SpherePower.classAt_comp_poleTransferHomeo
    (boundaryLastVertexSpherePoint.{u} (n + 1)) o f hf)
  exact classAt_eq_ndrec (boundaryLastVertexSpherePoint.{u} (n + 1)) _ _ _ _ hgeq.symm rfl

/-- Transporting a simplicial sphere `f` across `singularSphereMapEquiv`, precomposing with
`SpherePower.powerMap` at `boundaryLastVertexSpherePoint`, and transposing back raises its
image under `singularHomotopyGroupEquiv` to the `k`-th power. -/
theorem singularHomotopyGroupEquiv_powerPullback (n : ℕ) (k : ℕ)
    (Y : CompactlyGeneratedWeakHausdorff.{u}) [(cgSingular.obj Y).KanComplex]
    (y : (cgSingular.obj Y) _⦋0⦌) (f : (∂Δ[n + 2] : SSet.{u}) ⟶ cgSingular.obj Y)
    (hf : f.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = y) :
    let o₀ := boundaryLastVertexSpherePoint.{u} (n + 1)
    let fk : (∂Δ[n + 2] : SSet.{u}) ⟶ cgSingular.obj Y :=
      (SingularSphereComparison.singularSphereMapEquiv (n + 1) Y).symm
        ((SingularSphereComparison.singularSphereMapEquiv (n + 1) Y f).comp
          (SpherePower.powerMap o₀ k))
    ∃ hfk : fk.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = y,
      singularHomotopyGroupEquiv n Y y (SimplicialHomotopyGroup.sphereClass fk hfk) =
        (singularHomotopyGroupEquiv n Y y (SimplicialHomotopyGroup.sphereClass f hf)) ^ k := by
  intro o₀ fk
  have hfkeq : SingularSphereComparison.singularSphereMapEquiv (n + 1) Y fk =
      (SingularSphereComparison.singularSphereMapEquiv (n + 1) Y f).comp
        (SpherePower.powerMap o₀ k) :=
    Equiv.apply_symm_apply _ _
  have hfk : fk.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = y := by
    apply (TopologicalCategory.singularVertexEquiv Y).injective
    rw [← singularSphereMapEquiv_boundaryLastVertex (n + 1) fk, hfkeq]
    change SingularSphereComparison.singularSphereMapEquiv (n + 1) Y f
      (SpherePower.powerMap o₀ k o₀) = _
    rw [SpherePower.powerMap_pole o₀ k, singularSphereMapEquiv_boundaryLastVertex (n + 1) f, hf]
  refine ⟨hfk, ?_⟩
  rw [singularHomotopyGroupEquiv_sphereClass, singularHomotopyGroupEquiv_sphereClass]
  refine Eq.trans ?_ (SpherePower.classAt_comp_powerMap (X := Y.obj) o₀ k
    (SingularSphereComparison.singularSphereMapEquiv (n + 1) Y f)
    ((singularSphereMapEquiv_boundaryLastVertex (n + 1) f).trans
      (congrArg (TopologicalCategory.singularVertexEquiv Y) hf)))
  exact classAt_eq_ndrec (X := Y.obj) o₀ _ _ _ _ hfkeq.symm rfl

end

end HigherToposTheory
