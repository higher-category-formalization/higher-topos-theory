module

public import HigherToposTheory.Chapter1.SingularHomotopyComparison
public import HigherToposTheory.Chapter1.SingularSphereComparison
public import HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
import all HigherToposTheory.Chapter1.RealizedSimplicialCylinder
import all HigherToposTheory.Chapter1.SingularHomotopyComparison
import all HigherToposTheory.Chapter1.SingularSphereComparison
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion

/-!
# Pointed homotopies under the realization–singular adjunction

We restrict `singularHomotopyEquiv` to homotopies whose restriction along a chosen
simplicial vertex track `v × Δ[1]` is the constant simplicial map at a singular vertex `y`.
These correspond bijectively to continuous homotopies stationary at `realizedVertex v`
for all `t ∈ I`, preserving the existing endpoint maps in both directions.

As a concrete consumer for `X = ∂Δ[n + 1]` (in particular `∂Δ[3]` and Euclidean `S²`),
we combine the reverse direction of this comparison with `SingularSphereComparison`
and `SimplicialHomotopyGroup.pointedSpheres` to identify equality of
`SimplicialHomotopyGroup.sphereClass` in `πₙ(cgSingular.obj Y, y)` with the existence
of a continuous homotopy of Euclidean `Sⁿ` maps stationary at the literal realized
`boundaryLastVertex n`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet
open Opposite
open LeanFormalizations.Quasicategories (boundaryLastVertex simplicialHomotopyOfCylinder
  kanComplex_iff_quasicategory_and_isGroupoid exists_edge_of_homotopyCategory_hom)
open scoped unitInterval

universe u

namespace HigherToposTheory
noncomputable section

/-! ### Vertex evaluation and cylinder naturality -/

/-- Evaluating the continuous adjoint at a realized simplicial vertex gives the point
represented by the image singular vertex. -/
theorem singularAdjoint_realizedVertex {X : SSet.{u}} {Y : CompactlyGeneratedWeakHausdorff.{u}}
    (f : X ⟶ cgSingular.obj Y) (v : X _⦋0⦌) :
    singularAdjoint f (realizedVertex v) =
      TopologicalCategory.singularVertexEquiv Y (f.app (op ⦋0⦌) v) := by
  let p₀ : |(Δ[0] : SSet.{u})| := realizedVertex (stdSimplex.obj₀Equiv.symm 0)
  have hv : toTop.map (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X) p₀ = realizedVertex v :=
    toTop_const_apply v p₀
  rw [← hv]
  change ((singularAdjoint f).comp (toTop.map (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X)).hom) p₀ = _
  rw [← singularAdjoint_precomp, SSet.const_comp, singularAdjoint_const]
  rfl

/-- A simplicial map into `cgSingular.obj Y` sends `v` to `y` if and only if its
continuous adjoint sends `realizedVertex v` to the point represented by `y`. -/
theorem singularAdjoint_realizedVertex_eq_iff {X : SSet.{u}}
    {Y : CompactlyGeneratedWeakHausdorff.{u}} (f : X ⟶ cgSingular.obj Y)
    (v : X _⦋0⦌) (y : (cgSingular.obj Y) _⦋0⦌) :
    f.app (op ⦋0⦌) v = y ↔
      singularAdjoint f (realizedVertex v) = TopologicalCategory.singularVertexEquiv Y y := by
  rw [singularAdjoint_realizedVertex]
  exact (TopologicalCategory.singularVertexEquiv Y).apply_eq_iff_eq.symm

private theorem cylinderHomeo_whiskerRight {X : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ X)
    (z : |(Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})|) :
    RealizedPrism.cylinderHomeo X (toTop.map (v ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) z) =
      ((RealizedPrism.cylinderHomeo (Δ[0] : SSet.{u}) z).1,
        toTop.map v (RealizedPrism.cylinderHomeo (Δ[0] : SSet.{u}) z).2) := by
  have h : (v ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ (β_ X (Δ[1] : SSet.{u})).hom =
      (β_ (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫ (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ v) := by
    simp
  change RealizedPrism.homeo X (toTop.map (β_ X (Δ[1] : SSet.{u})).hom
    (toTop.map (v ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) z)) = _
  rw [← toTop.map_comp_apply, h, toTop.map_comp_apply, RealizedPrism.homeo_naturality v]
  rfl

/-- Restricting a cylinder map along `lift (SSet.const v) (𝟙 Δ[1]) : Δ[1] ⟶ X ⊗ Δ[1]`
is constant at `y` if and only if its restriction along `(SSet.const v) ⊗ₘ 𝟙 Δ[1]` on
`Δ[0] ⊗ Δ[1]` is constant at `y`. -/
theorem cylinder_vertexTrack_const_iff_whiskerRight {X Z : SSet.{u}}
    (K : X ⊗ Δ[1] ⟶ Z) (v : X _⦋0⦌) (y : Z _⦋0⦌) :
    lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ K = SSet.const y ↔
      ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ X) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ K = SSet.const y := by
  have h₁ : snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
      lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) =
      (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X) ⊗ₘ 𝟙 (Δ[1] : SSet.{u}) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, tensorHom_fst, SSet.comp_const, SSet.comp_const]
    · rw [Category.assoc, lift_snd, tensorHom_snd, Category.comp_id]
  have h₂ : lift (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
      ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ X) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) =
      lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, SSet.comp_const, lift_fst]
    · rw [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd, lift_snd]
  constructor
  · intro h
    rw [← h₁, Category.assoc, h, SSet.comp_const]
  · intro h
    rw [← h₂, Category.assoc, h, SSet.comp_const]

/-! ### Stationary basepoint tracks and restricted homotopy comparison -/

/-- A simplicial cylinder map into `cgSingular.obj Y` is constant at `y` along the
vertex track `v × Δ[1]` (written via `lift (SSet.const v) (𝟙 Δ[1])`) if and only if
the corresponding continuous cylinder map is stationary at `realizedVertex v` with value
`singularVertexEquiv Y y` for all `t ∈ I`. -/
theorem singularCylinderEquiv_stationary_iff {X : SSet.{u}}
    {Y : CompactlyGeneratedWeakHausdorff.{u}} (K : X ⊗ Δ[1] ⟶ cgSingular.obj Y)
    (v : X _⦋0⦌) (y : (cgSingular.obj Y) _⦋0⦌) :
    lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ K = SSet.const y ↔
      ∀ t : I, singularCylinderEquiv X Y K (t, realizedVertex v) =
        TopologicalCategory.singularVertexEquiv Y y := by
  rw [cylinder_vertexTrack_const_iff_whiskerRight]
  let v₀ : (Δ[0] : SSet.{u}) ⟶ X := SSet.const v
  have track_eq (z : |(Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})|) :
      singularAdjoint ((v₀ ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ K) z =
        singularCylinderEquiv X Y K
          ((RealizedPrism.cylinderHomeo (Δ[0] : SSet.{u}) z).1, realizedVertex v) := by
    rw [singularAdjoint_precomp]
    change singularAdjoint K (toTop.map (v₀ ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) z) =
      singularAdjoint K ((RealizedPrism.cylinderHomeo X).symm
        ((RealizedPrism.cylinderHomeo (Δ[0] : SSet.{u}) z).1, realizedVertex v))
    congr 1
    apply (RealizedPrism.cylinderHomeo X).injective
    rw [Homeomorph.apply_symm_apply, cylinderHomeo_whiskerRight v₀ z]
    exact Prod.ext rfl (toTop_const_apply v _)
  constructor
  · intro h t
    let p₀ : |(Δ[0] : SSet.{u})| := realizedVertex (stdSimplex.obj₀Equiv.symm 0)
    let z : |(Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})| :=
      (RealizedPrism.cylinderHomeo (Δ[0] : SSet.{u})).symm (t, p₀)
    have ht : (RealizedPrism.cylinderHomeo (Δ[0] : SSet.{u}) z).1 = t := by
      dsimp only [z]
      rw [Homeomorph.apply_symm_apply]
    rw [← ht, ← track_eq z, h, singularAdjoint_const]
    rfl
  · intro h
    apply singularAdjoint_injective
    ext z
    rw [track_eq z, singularAdjoint_const]
    exact h _

/-- The same stationarity characterization written with `(SSet.const v) ⊗ₘ 𝟙 Δ[1]`. -/
theorem singularCylinderEquiv_stationary_whiskerRight_iff {X : SSet.{u}}
    {Y : CompactlyGeneratedWeakHausdorff.{u}} (K : X ⊗ Δ[1] ⟶ cgSingular.obj Y)
    (v : X _⦋0⦌) (y : (cgSingular.obj Y) _⦋0⦌) :
    ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ X) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ K = SSet.const y ↔
      ∀ t : I, singularCylinderEquiv X Y K (t, realizedVertex v) =
        TopologicalCategory.singularVertexEquiv Y y := by
  rw [← cylinder_vertexTrack_const_iff_whiskerRight, singularCylinderEquiv_stationary_iff]

/-- A simplicial homotopy between maps into `cgSingular.obj Y` is constant at `y` along
the vertex track of `v` if and only if its transposed continuous homotopy is stationary
at `realizedVertex v` with value `singularVertexEquiv Y y`. -/
theorem singularHomotopyEquiv_stationary_iff {X : SSet.{u}}
    {Y : CompactlyGeneratedWeakHausdorff.{u}} {f g : X ⟶ cgSingular.obj Y}
    (v : X _⦋0⦌) (y : (cgSingular.obj Y) _⦋0⦌) (H : SSet.Homotopy f g) :
    lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h = SSet.const y ↔
      ∀ t : I, singularHomotopyEquiv f g H (t, realizedVertex v) =
        TopologicalCategory.singularVertexEquiv Y y :=
  singularCylinderEquiv_stationary_iff H.h v y

/-- The same stationarity iff written with `(SSet.const v) ⊗ₘ 𝟙 Δ[1]`. -/
theorem singularHomotopyEquiv_stationary_whiskerRight_iff {X : SSet.{u}}
    {Y : CompactlyGeneratedWeakHausdorff.{u}} {f g : X ⟶ cgSingular.obj Y}
    (v : X _⦋0⦌) (y : (cgSingular.obj Y) _⦋0⦌) (H : SSet.Homotopy f g) :
    ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ X) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ H.h = SSet.const y ↔
      ∀ t : I, singularHomotopyEquiv f g H (t, realizedVertex v) =
        TopologicalCategory.singularVertexEquiv Y y :=
  singularCylinderEquiv_stationary_whiskerRight_iff H.h v y

/-- Reverse-direction stationarity iff for `(singularHomotopyEquiv f g).symm`. -/
theorem singularHomotopyEquiv_symm_stationary_iff {X : SSet.{u}}
    {Y : CompactlyGeneratedWeakHausdorff.{u}} {f g : X ⟶ cgSingular.obj Y}
    (v : X _⦋0⦌) (y : (cgSingular.obj Y) _⦋0⦌)
    (F : (singularAdjoint f).Homotopy (singularAdjoint g)) :
    lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ ((singularHomotopyEquiv f g).symm F).h =
        SSet.const y ↔
      ∀ t : I, F (t, realizedVertex v) = TopologicalCategory.singularVertexEquiv Y y := by
  rw [singularHomotopyEquiv_stationary_iff, Equiv.apply_symm_apply]

/-- Restricting `singularHomotopyEquiv f g` to homotopies stationary at `(v, y)` gives
an equivalence with continuous homotopies stationary at `(realizedVertex v, singularVertexEquiv Y y)`,
preserving the literal endpoints and underlying homotopy maps in both directions. -/
@[expose] def singularPointedHomotopyEquiv {X : SSet.{u}}
    {Y : CompactlyGeneratedWeakHausdorff.{u}} {f g : X ⟶ cgSingular.obj Y}
    (v : X _⦋0⦌) (y : (cgSingular.obj Y) _⦋0⦌) :
    { H : SSet.Homotopy f g // lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h = SSet.const y } ≃
      { F : (singularAdjoint f).Homotopy (singularAdjoint g) //
        ∀ t : I, F (t, realizedVertex v) = TopologicalCategory.singularVertexEquiv Y y } :=
  (singularHomotopyEquiv f g).subtypeEquiv (singularHomotopyEquiv_stationary_iff v y)

/-- The forward direction of `singularPointedHomotopyEquiv` has the same underlying
continuous homotopy as `singularHomotopyEquiv`. -/
theorem singularPointedHomotopyEquiv_val {X : SSet.{u}}
    {Y : CompactlyGeneratedWeakHausdorff.{u}} {f g : X ⟶ cgSingular.obj Y}
    (v : X _⦋0⦌) (y : (cgSingular.obj Y) _⦋0⦌)
    (H : { H : SSet.Homotopy f g //
      lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h = SSet.const y }) :
    (singularPointedHomotopyEquiv v y H).val = singularHomotopyEquiv f g H.val := rfl

/-- The reverse direction of `singularPointedHomotopyEquiv` has the same underlying
simplicial homotopy as `(singularHomotopyEquiv f g).symm`. -/
theorem singularPointedHomotopyEquiv_symm_val {X : SSet.{u}}
    {Y : CompactlyGeneratedWeakHausdorff.{u}} {f g : X ⟶ cgSingular.obj Y}
    (v : X _⦋0⦌) (y : (cgSingular.obj Y) _⦋0⦌)
    (F : { F : (singularAdjoint f).Homotopy (singularAdjoint g) //
      ∀ t : I, F (t, realizedVertex v) = TopologicalCategory.singularVertexEquiv Y y }) :
    ((singularPointedHomotopyEquiv v y).symm F).val = (singularHomotopyEquiv f g).symm F.val := rfl

/-- When `f` sends `v` to `y`, pointed simplicial homotopies from `f` to `g` correspond
bijectively to Mathlib's `ContinuousMap.HomotopyRel` relative to `{realizedVertex v}`. -/
@[expose] def singularHomotopyRelEquiv {X : SSet.{u}}
    {Y : CompactlyGeneratedWeakHausdorff.{u}} {f g : X ⟶ cgSingular.obj Y}
    {v : X _⦋0⦌} {y : (cgSingular.obj Y) _⦋0⦌} (hf : f.app (op ⦋0⦌) v = y) :
    { H : SSet.Homotopy f g // lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h = SSet.const y } ≃
      (singularAdjoint f).HomotopyRel (singularAdjoint g) {realizedVertex v} :=
  (singularPointedHomotopyEquiv v y).trans
    { toFun := fun F =>
        { toHomotopy := F.val
          prop' := fun t x hx => by
            rw [Set.mem_singleton_iff.mp hx, singularAdjoint_realizedVertex, hf]
            exact F.prop t }
      invFun := fun F =>
        ⟨F.toHomotopy, fun t => by
          have h := F.eq_fst t (Set.mem_singleton (realizedVertex v))
          rwa [singularAdjoint_realizedVertex, hf] at h⟩
      left_inv := fun F => Subtype.ext rfl
      right_inv := fun F => rfl }

/-! ### Pointed spheres and `sphereClass` in a Kan complex -/

private theorem path_of_piZero_eq {K : SSet.{u}} [K.KanComplex] {a b : K _⦋0⦌}
    (h : π₀.mk a = π₀.mk b) : Nonempty (Edge a b) := by
  let : IsGroupoid K.HomotopyCategory :=
    ((kanComplex_iff_quasicategory_and_isGroupoid K).1 inferInstance).2
  have path : Nonempty (SSet.HomotopyCategory.mk a ⟶ SSet.HomotopyCategory.mk b) := by
    have chain := (π₀.mk_eq_mk_iff a b).1 h
    clear h
    induction chain with
    | rel _ _ e => exact ⟨HomotopyCategory.homMk e.some⟩
    | refl => exact ⟨𝟙 _⟩
    | symm _ _ _ ih => exact ⟨inv ih.some⟩
    | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.some ≫ ih₂.some⟩
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom path.some
  exact ⟨e⟩

/-- Two pointed sphere maps `∂Δ[n + 1] ⟶ X` into a Kan complex represent the same class
in `SimplicialHomotopyGroup X n x` when joined by a simplicial homotopy stationary at
`boundaryLastVertex n`. -/
theorem sphereClass_eq_of_pointedHomotopy {X : SSet.{u}} [X.KanComplex] {n : ℕ}
    {x : X _⦋0⦌} {f g : (∂Δ[n + 1] : SSet.{u}) ⟶ X}
    (hf : f.app (op ⦋0⦌) (boundaryLastVertex n) = x)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = x)
    (H : SSet.Homotopy f g)
    (hH : lift (SSet.const (boundaryLastVertex n)) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h = SSet.const x) :
    SimplicialHomotopyGroup.sphereClass f hf = SimplicialHomotopyGroup.sphereClass g hg := by
  have heval : curry H.h ≫ evalAtVertex (boundaryLastVertex n) X = SSet.const x := by
    rw [comp_evalAtVertex, uncurry_curry, hH]
  let φ : (Δ[1] : SSet.{u}) ⟶ (SimplicialHomotopyGroup.pointedSpheres X n x : SSet.{u}) :=
    Subcomplex.lift (curry H.h) (SimplicialHomotopyGroup.range_le_fiber _ heval)
  have hφ (i : Fin 2) (r : (∂Δ[n + 1] : SSet.{u}) ⟶ X)
      (hr : r.app (op ⦋0⦌) (boundaryLastVertex n) = x)
      (hri : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H.h = r) :
      φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
        SimplicialHomotopyGroup.sphereVertex r hr := by
    apply Subtype.ext
    apply (functionSpaceVertexEquiv _ X).symm.injective
    exact (SimplicialHomotopyGroup.symm_curry_app H.h _).trans
      (hri.trans (Equiv.symm_apply_apply _ _).symm)
  have hcomp : π₀.mk (SimplicialHomotopyGroup.sphereVertex f hf) =
      π₀.mk (SimplicialHomotopyGroup.sphereVertex g hg) := by
    rw [← hφ 0 f hf H.h₀, ← hφ 1 g hg H.h₁]
    refine π₀.sound (Edge.mk (SSet.yonedaEquiv φ) ?_ ?_)
    · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]
  exact congrArg (SimplicialHomotopyGroup.equivPointedSpheres X n x).symm hcomp

/-- Two pointed sphere maps `∂Δ[n + 1] ⟶ X` into a Kan complex represent the same class
in `SimplicialHomotopyGroup X n x` if and only if they are joined by a simplicial
homotopy stationary at `boundaryLastVertex n`. -/
theorem sphereClass_eq_iff_exists_pointedHomotopy {X : SSet.{u}} [X.KanComplex] {n : ℕ}
    {x : X _⦋0⦌} {f g : (∂Δ[n + 1] : SSet.{u}) ⟶ X}
    (hf : f.app (op ⦋0⦌) (boundaryLastVertex n) = x)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = x) :
    SimplicialHomotopyGroup.sphereClass f hf = SimplicialHomotopyGroup.sphereClass g hg ↔
      ∃ H : SSet.Homotopy f g,
        lift (SSet.const (boundaryLastVertex n)) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h = SSet.const x := by
  constructor
  · intro h
    have hcomp : π₀.mk (SimplicialHomotopyGroup.sphereVertex f hf) =
        π₀.mk (SimplicialHomotopyGroup.sphereVertex g hg) :=
      (SimplicialHomotopyGroup.equivPointedSpheres X n x).symm.injective h
    obtain ⟨e⟩ := path_of_piZero_eq hcomp
    let φ := SSet.yonedaEquiv.symm e.edge ≫ (SimplicialHomotopyGroup.pointedSpheres X n x).ι
    have hφ (i : Fin 2) {w : (SimplicialHomotopyGroup.pointedSpheres X n x : SSet.{u}) _⦋0⦌}
        (hw : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm w) :
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry φ =
          SimplicialHomotopyGroup.pointedSphereMap w := by
      rw [← SimplicialHomotopyGroup.symm_curry_app, curry_uncurry]
      have h' := congrArg SSet.yonedaEquiv hw
      rw [SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
      exact congrArg (fun z : (SimplicialHomotopyGroup.pointedSpheres X n x : SSet.{u}) _⦋0⦌ ↦
        (functionSpaceVertexEquiv _ X).symm z.1) h'
    have h₀ : SSet.ι₀ ≫ uncurry φ = f :=
      (hφ 0 (by rw [← stdSimplex.δ_one_eq_const, e.δ_one_yonedaEquiv_symm])).trans
        (SimplicialHomotopyGroup.pointedSphereMap_sphereVertex f hf)
    have h₁ : SSet.ι₁ ≫ uncurry φ = g :=
      (hφ 1 (by rw [← stdSimplex.δ_zero_eq_const, e.δ_zero_yonedaEquiv_symm])).trans
        (SimplicialHomotopyGroup.pointedSphereMap_sphereVertex g hg)
    refine ⟨simplicialHomotopyOfCylinder (uncurry φ) h₀ h₁, ?_⟩
    change lift (SSet.const (boundaryLastVertex n)) (𝟙 (Δ[1] : SSet.{u})) ≫ uncurry φ = SSet.const x
    rw [← comp_evalAtVertex, Category.assoc, SimplicialHomotopyGroup.fiber_ι_comp,
      SSet.comp_const]
  · rintro ⟨H, hH⟩
    exact sphereClass_eq_of_pointedHomotopy hf hg H hH

/-! ### Euclidean sphere consumer (general `n` and concrete `∂Δ[3]` / `S²`) -/

/-- The literal point on the Euclidean unit `n`-sphere corresponding to the realized last
vertex `boundaryLastVertex n` of `∂Δ[n + 1]`. -/
@[expose] def boundaryLastVertexSpherePoint (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  SingularSphereComparison.realizedBoundarySphereHomeo.{u} n
    (realizedVertex (boundaryLastVertex.{u} n))

/-- The Euclidean sphere map of `f : ∂Δ[n + 1] ⟶ cgSingular.obj Y` is the continuous
adjoint of `f` transported across `realizedBoundarySphereHomeo n`. -/
theorem singularSphereMapEquiv_eq_singularAdjoint (n : ℕ)
    {Y : CompactlyGeneratedWeakHausdorff.{u}}
    (f : (∂Δ[n + 1] : SSet.{u}) ⟶ cgSingular.obj Y) :
    SingularSphereComparison.singularSphereMapEquiv n Y f =
      (singularAdjoint f).comp
        (SingularSphereComparison.realizedBoundarySphereHomeo.{u} n).symm := by
  rfl

/-- Evaluating the Euclidean sphere map at the literal realized `boundaryLastVertex n`
gives the point of `Y` represented by the singular vertex `f (boundaryLastVertex n)`. -/
theorem singularSphereMapEquiv_boundaryLastVertex (n : ℕ)
    {Y : CompactlyGeneratedWeakHausdorff.{u}}
    (f : (∂Δ[n + 1] : SSet.{u}) ⟶ cgSingular.obj Y) :
    SingularSphereComparison.singularSphereMapEquiv n Y f
        (boundaryLastVertexSpherePoint.{u} n) =
      TopologicalCategory.singularVertexEquiv Y (f.app (op ⦋0⦌) (boundaryLastVertex n)) := by
  have hv : toTop.map (SSet.const (boundaryLastVertex.{u} n) :
      (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u})) default =
      realizedVertex (boundaryLastVertex.{u} n) :=
    toTop_const_apply (boundaryLastVertex.{u} n) default
  rw [boundaryLastVertexSpherePoint, ← hv,
    SingularSphereComparison.singularSphereMapEquiv_vertex n f
      (SSet.const (boundaryLastVertex.{u} n))]
  rw [← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
  rfl

/-- Pointed simplicial homotopies between maps `∂Δ[n + 1] ⟶ cgSingular.obj Y` stationary
at `(boundaryLastVertex n, y)` correspond bijectively to continuous homotopies between
their Euclidean `Sⁿ` maps stationary at `boundaryLastVertexSpherePoint n`. -/
@[expose] def singularSpherePointedHomotopyEquiv (n : ℕ)
    {Y : CompactlyGeneratedWeakHausdorff.{u}}
    {f g : (∂Δ[n + 1] : SSet.{u}) ⟶ cgSingular.obj Y}
    (y : (cgSingular.obj Y) _⦋0⦌) :
    { H : SSet.Homotopy f g //
        lift (SSet.const (boundaryLastVertex n)) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h = SSet.const y } ≃
      { F : (SingularSphereComparison.singularSphereMapEquiv n Y f).Homotopy
              (SingularSphereComparison.singularSphereMapEquiv n Y g) //
        ∀ t : I, F (t, boundaryLastVertexSpherePoint.{u} n) =
          TopologicalCategory.singularVertexEquiv Y y } :=
  (singularPointedHomotopyEquiv (boundaryLastVertex n) y).trans
    { toFun := fun F =>
        ⟨{ toFun := fun z =>
              F.val (z.1, (SingularSphereComparison.realizedBoundarySphereHomeo.{u} n).symm z.2)
           continuous_toFun := F.val.continuous.comp
             (continuous_fst.prodMk
               ((SingularSphereComparison.realizedBoundarySphereHomeo.{u} n).symm.continuous.comp
                 continuous_snd))
           map_zero_left := fun x =>
             (F.val.map_zero_left _).trans
               (congrArg (fun k => k x) (singularSphereMapEquiv_eq_singularAdjoint n f).symm)
           map_one_left := fun x =>
             (F.val.map_one_left _).trans
               (congrArg (fun k => k x) (singularSphereMapEquiv_eq_singularAdjoint n g).symm) },
         fun t => by
           change F.val (t, (SingularSphereComparison.realizedBoundarySphereHomeo.{u} n).symm
             (SingularSphereComparison.realizedBoundarySphereHomeo.{u} n
               (realizedVertex (boundaryLastVertex.{u} n)))) = _
           rw [Homeomorph.symm_apply_apply]
           exact F.prop t⟩
      invFun := fun F =>
        ⟨{ toFun := fun z =>
              F.val (z.1, SingularSphereComparison.realizedBoundarySphereHomeo.{u} n z.2)
           continuous_toFun := F.val.continuous.comp
             (continuous_fst.prodMk
               ((SingularSphereComparison.realizedBoundarySphereHomeo.{u} n).continuous.comp
                 continuous_snd))
           map_zero_left := fun x => by
             refine (F.val.map_zero_left
               (SingularSphereComparison.realizedBoundarySphereHomeo.{u} n x)).trans ?_
             rw [singularSphereMapEquiv_eq_singularAdjoint n f]
             exact congrArg (singularAdjoint f)
               ((SingularSphereComparison.realizedBoundarySphereHomeo.{u} n).symm_apply_apply x)
           map_one_left := fun x => by
             refine (F.val.map_one_left
               (SingularSphereComparison.realizedBoundarySphereHomeo.{u} n x)).trans ?_
             rw [singularSphereMapEquiv_eq_singularAdjoint n g]
             exact congrArg (singularAdjoint g)
               ((SingularSphereComparison.realizedBoundarySphereHomeo.{u} n).symm_apply_apply x) },
         fun t => F.prop t⟩
      left_inv := fun F => by
        apply Subtype.ext
        apply ContinuousMap.Homotopy.ext
        intro z
        exact congrArg (fun w => F.val (z.1, w))
          ((SingularSphereComparison.realizedBoundarySphereHomeo.{u} n).symm_apply_apply z.2)
      right_inv := fun F => by
        apply Subtype.ext
        apply ContinuousMap.Homotopy.ext
        intro z
        exact congrArg (fun w => F.val (z.1, w))
          ((SingularSphereComparison.realizedBoundarySphereHomeo.{u} n).apply_symm_apply z.2) }

/-- Two pointed boundary maps `∂Δ[n + 1] ⟶ cgSingular.obj Y` represent the same class
in `πₙ(cgSingular.obj Y, y)` when their Euclidean `Sⁿ` maps are joined by a continuous
homotopy stationary at `boundaryLastVertexSpherePoint n`. -/
theorem sphereClass_eq_of_euclideanSphereHomotopy {n : ℕ}
    {Y : CompactlyGeneratedWeakHausdorff.{u}} [(cgSingular.obj Y).KanComplex]
    {y : (cgSingular.obj Y) _⦋0⦌}
    {f g : (∂Δ[n + 1] : SSet.{u}) ⟶ cgSingular.obj Y}
    (hf : f.app (op ⦋0⦌) (boundaryLastVertex n) = y)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = y)
    (F : (SingularSphereComparison.singularSphereMapEquiv n Y f).Homotopy
           (SingularSphereComparison.singularSphereMapEquiv n Y g))
    (hF : ∀ t : I, F (t, boundaryLastVertexSpherePoint.{u} n) =
      TopologicalCategory.singularVertexEquiv Y y) :
    SimplicialHomotopyGroup.sphereClass f hf = SimplicialHomotopyGroup.sphereClass g hg := by
  let H := (singularSpherePointedHomotopyEquiv n y).symm ⟨F, hF⟩
  exact sphereClass_eq_of_pointedHomotopy hf hg H.val H.prop

/-- Two pointed boundary maps `∂Δ[n + 1] ⟶ cgSingular.obj Y` represent the same class
in `πₙ(cgSingular.obj Y, y)` if and only if their Euclidean `Sⁿ` maps are joined by a
continuous homotopy stationary at `boundaryLastVertexSpherePoint n`. -/
theorem sphereClass_eq_iff_exists_euclideanSphereHomotopy {n : ℕ}
    {Y : CompactlyGeneratedWeakHausdorff.{u}} [(cgSingular.obj Y).KanComplex]
    {y : (cgSingular.obj Y) _⦋0⦌}
    {f g : (∂Δ[n + 1] : SSet.{u}) ⟶ cgSingular.obj Y}
    (hf : f.app (op ⦋0⦌) (boundaryLastVertex n) = y)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = y) :
    SimplicialHomotopyGroup.sphereClass f hf = SimplicialHomotopyGroup.sphereClass g hg ↔
      ∃ F : (SingularSphereComparison.singularSphereMapEquiv n Y f).Homotopy
              (SingularSphereComparison.singularSphereMapEquiv n Y g),
        ∀ t : I, F (t, boundaryLastVertexSpherePoint.{u} n) =
          TopologicalCategory.singularVertexEquiv Y y := by
  rw [sphereClass_eq_iff_exists_pointedHomotopy]
  constructor
  · rintro ⟨H, hH⟩
    let F := singularSpherePointedHomotopyEquiv n y ⟨H, hH⟩
    exact ⟨F.val, F.prop⟩
  · rintro ⟨F, hF⟩
    let H := (singularSpherePointedHomotopyEquiv n y).symm ⟨F, hF⟩
    exact ⟨H.val, H.prop⟩

/-- `HomotopyRel` form of `sphereClass_eq_of_euclideanSphereHomotopy`, using vertex
evaluation at `boundaryLastVertexSpherePoint n`. -/
theorem sphereClass_eq_of_euclideanSphereHomotopyRel {n : ℕ}
    {Y : CompactlyGeneratedWeakHausdorff.{u}} [(cgSingular.obj Y).KanComplex]
    {y : (cgSingular.obj Y) _⦋0⦌}
    {f g : (∂Δ[n + 1] : SSet.{u}) ⟶ cgSingular.obj Y}
    (hf : f.app (op ⦋0⦌) (boundaryLastVertex n) = y)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = y)
    (F : (SingularSphereComparison.singularSphereMapEquiv n Y f).HomotopyRel
           (SingularSphereComparison.singularSphereMapEquiv n Y g)
           {boundaryLastVertexSpherePoint.{u} n}) :
    SimplicialHomotopyGroup.sphereClass f hf = SimplicialHomotopyGroup.sphereClass g hg := by
  refine sphereClass_eq_of_euclideanSphereHomotopy hf hg F.toHomotopy (fun t => ?_)
  have h := F.eq_fst t (Set.mem_singleton (boundaryLastVertexSpherePoint.{u} n))
  rwa [singularSphereMapEquiv_boundaryLastVertex n f, hf] at h

/-- `HomotopyRel` iff form of `sphereClass_eq_iff_exists_euclideanSphereHomotopy`. -/
theorem sphereClass_eq_iff_homotopicRel_euclideanSphere {n : ℕ}
    {Y : CompactlyGeneratedWeakHausdorff.{u}} [(cgSingular.obj Y).KanComplex]
    {y : (cgSingular.obj Y) _⦋0⦌}
    {f g : (∂Δ[n + 1] : SSet.{u}) ⟶ cgSingular.obj Y}
    (hf : f.app (op ⦋0⦌) (boundaryLastVertex n) = y)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = y) :
    SimplicialHomotopyGroup.sphereClass f hf = SimplicialHomotopyGroup.sphereClass g hg ↔
      (SingularSphereComparison.singularSphereMapEquiv n Y f).HomotopicRel
        (SingularSphereComparison.singularSphereMapEquiv n Y g)
        {boundaryLastVertexSpherePoint.{u} n} := by
  rw [sphereClass_eq_iff_exists_euclideanSphereHomotopy hf hg]
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨{ toHomotopy := F, prop' := fun t x hx => ?_ }⟩
    rw [Set.mem_singleton_iff.mp hx, singularSphereMapEquiv_boundaryLastVertex n f, hf]
    exact hF t
  · rintro ⟨F⟩
    refine ⟨F.toHomotopy, fun t => ?_⟩
    have h := F.eq_fst t (Set.mem_singleton (boundaryLastVertexSpherePoint.{u} n))
    rwa [singularSphereMapEquiv_boundaryLastVertex n f, hf] at h

/-- Concrete `∂Δ[3]` / Euclidean `S²` consumer: two pointed maps
`∂Δ[3] ⟶ cgSingular.obj Y` represent the same class in `π₂(cgSingular.obj Y, y)` when
their Euclidean `S²` maps are joined by a continuous homotopy stationary at the literal
realized `boundaryLastVertex 2`. -/
theorem sphereClass_eq_of_euclideanS2Homotopy
    {Y : CompactlyGeneratedWeakHausdorff.{u}} [(cgSingular.obj Y).KanComplex]
    {y : (cgSingular.obj Y) _⦋0⦌}
    {f g : (∂Δ[3] : SSet.{u}) ⟶ cgSingular.obj Y}
    (hf : f.app (op ⦋0⦌) (boundaryLastVertex 2) = y)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex 2) = y)
    (F : (SingularSphereComparison.singularSphereMapEquiv 2 Y f).Homotopy
           (SingularSphereComparison.singularSphereMapEquiv 2 Y g))
    (hF : ∀ t : I, F (t, boundaryLastVertexSpherePoint.{u} 2) =
      TopologicalCategory.singularVertexEquiv Y y) :
    SimplicialHomotopyGroup.sphereClass f hf = SimplicialHomotopyGroup.sphereClass g hg :=
  sphereClass_eq_of_euclideanSphereHomotopy hf hg F hF

/-- Concrete `∂Δ[3]` / Euclidean `S²` iff consumer. -/
theorem sphereClass_eq_iff_exists_euclideanS2Homotopy
    {Y : CompactlyGeneratedWeakHausdorff.{u}} [(cgSingular.obj Y).KanComplex]
    {y : (cgSingular.obj Y) _⦋0⦌}
    {f g : (∂Δ[3] : SSet.{u}) ⟶ cgSingular.obj Y}
    (hf : f.app (op ⦋0⦌) (boundaryLastVertex 2) = y)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex 2) = y) :
    SimplicialHomotopyGroup.sphereClass f hf = SimplicialHomotopyGroup.sphereClass g hg ↔
      ∃ F : (SingularSphereComparison.singularSphereMapEquiv 2 Y f).Homotopy
              (SingularSphereComparison.singularSphereMapEquiv 2 Y g),
        ∀ t : I, F (t, boundaryLastVertexSpherePoint.{u} 2) =
          TopologicalCategory.singularVertexEquiv Y y :=
  sphereClass_eq_iff_exists_euclideanSphereHomotopy hf hg

/-- Concrete `∂Δ[3]` / Euclidean `S²` `HomotopyRel` consumer. -/
theorem sphereClass_eq_of_euclideanS2HomotopyRel
    {Y : CompactlyGeneratedWeakHausdorff.{u}} [(cgSingular.obj Y).KanComplex]
    {y : (cgSingular.obj Y) _⦋0⦌}
    {f g : (∂Δ[3] : SSet.{u}) ⟶ cgSingular.obj Y}
    (hf : f.app (op ⦋0⦌) (boundaryLastVertex 2) = y)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex 2) = y)
    (F : (SingularSphereComparison.singularSphereMapEquiv 2 Y f).HomotopyRel
           (SingularSphereComparison.singularSphereMapEquiv 2 Y g)
           {boundaryLastVertexSpherePoint.{u} 2}) :
    SimplicialHomotopyGroup.sphereClass f hf = SimplicialHomotopyGroup.sphereClass g hg :=
  sphereClass_eq_of_euclideanSphereHomotopyRel hf hg F

/-- Concrete `∂Δ[3]` / Euclidean `S²` `HomotopicRel` iff consumer. -/
theorem sphereClass_eq_iff_homotopicRel_euclideanS2
    {Y : CompactlyGeneratedWeakHausdorff.{u}} [(cgSingular.obj Y).KanComplex]
    {y : (cgSingular.obj Y) _⦋0⦌}
    {f g : (∂Δ[3] : SSet.{u}) ⟶ cgSingular.obj Y}
    (hf : f.app (op ⦋0⦌) (boundaryLastVertex 2) = y)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex 2) = y) :
    SimplicialHomotopyGroup.sphereClass f hf = SimplicialHomotopyGroup.sphereClass g hg ↔
      (SingularSphereComparison.singularSphereMapEquiv 2 Y f).HomotopicRel
        (SingularSphereComparison.singularSphereMapEquiv 2 Y g)
        {boundaryLastVertexSpherePoint.{u} 2} :=
  sphereClass_eq_iff_homotopicRel_euclideanSphere hf hg

end
end HigherToposTheory
