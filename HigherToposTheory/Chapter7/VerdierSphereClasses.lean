module

public import HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
public import HigherToposTheory.Chapter7.RelativeNerveMappingSections
public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# The literal source classes in DHI 8.6(c)

The sphere is the simplex with its boundary collapsed to the specified
point. The relation fixes that point throughout the original prism.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory.VerdierClasses

open LocalModelStructure

universe u

noncomputable section

/-- The quotient simplicial sphere in DHI 8.6(c). -/
abbrev QuotientSphere (n : ℕ) : SSet.{u} :=
  pushout (boundary.{u} n).ι (stdSimplex.isTerminalObj₀.from (∂Δ[n] : SSet.{u}))

/-- The literal vertex of the collapsed boundary. -/
abbrev quotientSpherePoint (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ QuotientSphere.{u} n :=
  pushout.inr _ _

instance quotientSpherePoint_mono (n : ℕ) : Mono (quotientSpherePoint.{u} n) :=
  (MorphismProperty.monomorphisms SSet.{u}).of_isPushout
    (IsPushout.of_hasPushout (boundary.{u} n).ι (stdSimplex.isTerminalObj₀.from _)).flip
    (inferInstance : Mono (boundary.{u} n).ι)

instance quotientSphere_finite (n : ℕ) : (QuotientSphere.{u} n).Finite := by
  apply SSet.finite_of_isColimit (pushoutIsPushout (boundary.{u} n).ι
    (stdSimplex.isTerminalObj₀.from _))
  intro j
  cases j with
  | none => exact inferInstanceAs ((∂Δ[n] : SSet.{u}).Finite)
  | some j =>
    cases j with
    | left => exact inferInstanceAs ((Δ[n] : SSet.{u}).Finite)
    | right => exact inferInstanceAs ((Δ[0] : SSet.{u}).Finite)

variable {C : Type u} [Category.{u} C] {A B V F G : Cᵒᵖ ⥤ SSet.{u}}

/-- The point pulled back by the original map to the chosen stage. -/
abbrev pulledPoint (q : A ⟶ V) (v : V ⟶ F) : presheafTensor A Δ[0] ⟶ F :=
  presheafTensorFst A Δ[0] ≫ q ≫ v

/-- Original maps of the sphere tensor with the chosen strict pullback point. -/
abbrev SphereMaps (n : ℕ) (q : A ⟶ V) (v : V ⟶ F) :=
  {f : presheafTensor A (QuotientSphere.{u} n) ⟶ F //
    presheafTensorMapRight A (quotientSpherePoint n) ≫ f = pulledPoint q v}

/-- A homotopy in the source quotient must preserve the same original point
on the entire endpoint-fixed cylinder. -/
def SphereRel {n : ℕ} {q : A ⟶ V} {v : V ⟶ F}
    (f g : SphereMaps n q v) : Prop :=
  ∃ H : presheafTensor A (QuotientSphere.{u} n ⊗ Δ[1]) ⟶ F,
    presheafTensorMapRight A (SSet.ι₀ : QuotientSphere.{u} n ⟶ _) ≫ H = f.val ∧
    presheafTensorMapRight A (SSet.ι₁ : QuotientSphere.{u} n ⟶ _) ≫ H = g.val ∧
    presheafTensorMapRight A (quotientSpherePoint n ▷ Δ[1]) ≫ H =
      presheafTensorMapRight A (fst Δ[0] Δ[1]) ≫ pulledPoint q v

/-- The original homotopy-class quotient with a literal strict representative over V. -/
abbrev SphereClasses (n : ℕ) (q : A ⟶ V) (v : V ⟶ F) :=
  Quot (SphereRel (n := n) (q := q) (v := v))

/-- The class of the constant sphere at the prescribed original point. -/
def constantSphere (n : ℕ) (q : A ⟶ V) (v : V ⟶ F) : SphereMaps n q v :=
  ⟨presheafTensorFst A (QuotientSphere n) ≫ q ≫ v, by
    apply NatTrans.ext
    funext c
    ext m z
    rfl⟩

/-- Literal strict pullback acts on based representatives over the composite
strict refinement. -/
def precompSphere {n : ℕ} (r : B ⟶ A) {q : A ⟶ V} {v : V ⟶ F}
    (f : SphereMaps n q v) : SphereMaps n (r ≫ q) v :=
  ⟨presheafTensorMapLeft r (QuotientSphere n) ≫ f.val, by
    have h := ((diagramTensorBifunctor Cᵒᵖ).map r).naturality (quotientSpherePoint.{u} n)
    change presheafTensorMapRight B (quotientSpherePoint n) ≫
        presheafTensorMapLeft r (QuotientSphere n) =
      presheafTensorMapLeft r Δ[0] ≫ presheafTensorMapRight A (quotientSpherePoint n) at h
    rw [← Category.assoc, h, Category.assoc, f.property]
    apply NatTrans.ext
    funext c
    ext m z
    rfl⟩

/-- A relative cylinder pulls back with its two endpoints and its fixed point. -/
theorem precompSphere_rel {n : ℕ} (r : B ⟶ A) {q : A ⟶ V} {v : V ⟶ F}
    {f g : SphereMaps n q v} (h : SphereRel f g) :
    SphereRel (precompSphere r f) (precompSphere r g) := by
  obtain ⟨H, h₀, h₁, hpoint⟩ := h
  have restrict {K : SSet.{u}} (i : K ⟶ QuotientSphere.{u} n ⊗ Δ[1]) :
      presheafTensorMapRight B i ≫
        presheafTensorMapLeft r (QuotientSphere n ⊗ Δ[1]) ≫ H =
      presheafTensorMapLeft r K ≫ presheafTensorMapRight A i ≫ H := by
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ H) (((LocalModelStructure.diagramTensorBifunctor Cᵒᵖ).map
      r).naturality i)
  refine ⟨presheafTensorMapLeft r (QuotientSphere n ⊗ Δ[1]) ≫ H, ?_, ?_, ?_⟩
  · rw [restrict, h₀]
    rfl
  · rw [restrict, h₁]
    rfl
  · rw [restrict, hpoint]
    apply NatTrans.ext
    funext c
    ext m z
    rfl

/-- Postcomposition with the original coefficient map preserves the strict
point equation at the image of the prescribed point. -/
def postSphere {n : ℕ} {q : A ⟶ V} {v : V ⟶ F} (f : SphereMaps n q v) (η : F ⟶ G) :
    SphereMaps n q (v ≫ η) :=
  ⟨f.val ≫ η, by rw [← Category.assoc, f.property]; rfl⟩

/-- The entire relative cylinder postcomposes with the original coefficient map. -/
theorem postSphere_rel {n : ℕ} {q : A ⟶ V} {v : V ⟶ F} {f g : SphereMaps n q v}
    (η : F ⟶ G) (h : SphereRel f g) : SphereRel (postSphere f η) (postSphere g η) := by
  obtain ⟨H, h₀, h₁, hk⟩ := h
  refine ⟨H ≫ η, ?_, ?_, ?_⟩
  · rw [← Category.assoc, h₀]
    rfl
  · rw [← Category.assoc, h₁]
    rfl
  · rw [← Category.assoc, hk, Category.assoc]
    rfl

end

end HigherToposTheory.VerdierClasses
