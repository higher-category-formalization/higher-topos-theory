module

public import HigherToposTheory.Chapter6.PointedCotensorMaps
public import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses

/-!
# The multiplication on homotopy groups and the comultiplication of the sphere

Let `x` be an object of an ∞-topos and `n ≥ 1`.
[HTT](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=677) (April 9, 2017, printed p. 659, text
after Lemma 6.5.1.2) defines the multiplication on the homotopy group `πₙ(x)` by the
comultiplication `Sⁿ ⟶ Sⁿ ∨ Sⁿ`, a map in the homotopy category of spaces. In
`HigherToposTheory.Chapter7.SphereHomotopyGroupObjects` the multiplication comes from the simplicial
homotopy groups of the spaces of morphisms. We prove that the two agree.

- `IsSphereComultiplication i₁ i₂ j r c`: the map `c : Sⁿ ⟶ R` represents the comultiplication. Here
  `j : W ⟶ R` is an anodyne map from the wedge `W` of two spheres to a Kan complex, and the class of
  `c` in `πₙ(R)` is the product of the classes of the two inclusions `i₁` and `i₂`.
- `exists_isSphereComultiplication`: it exists. The product is given by one simplex of dimension
  `n + 1`, all of whose faces but three are constant. One of these three faces represents `c`, and
  the two others represent the inclusions of the spheres.
- `IsSphereComultiplication.exists_sphereClass_mul_eq`: the product of two pointed spheres in a Kan
  complex is their extension to `R`, composed with `c`.
- `IsSphereComultiplication.isCotensorMap_iff`: the multiplication of the group object
  `x ^ Sⁿ ⟶ x` is the map `x ^ Sⁿ ⊗ x ^ Sⁿ ≅ x ^ W ⟶ x ^ Sⁿ` induced by the comultiplication. This
  holds in every quasicategory with these limits.
- `IsInfinityTopos.sphereHomotopyGroup_mul_iff`: let `τ` be a `0`-truncation from `x ^ Sⁿ ⟶ x` to
  `t = πₙ(x)`. The multiplication of `t` is the only map `t ⊗ t ⟶ t` which is compatible with the
  map `x ^ W ⟶ x ^ Sⁿ` induced by the comultiplication.
- `IsSphereHomotopyGroup.exists_grpObj_comultiplication`: the same for every homotopy group `(t, b)`
  in the sense of HTT Definition 6.5.1.1, including the existence of `τ` and of the cotensor `x ^
  W`.

These statements are in the homotopy category of the slice over `x`. The multiplication in the
category of discrete objects of the slice is determined by this one, see
`existsUnique_grpObj_discreteObjectsCategory`.

HTT does not say how the "usual comultiplication" is defined. Our definition is the sum of the two
inclusions in the simplicial homotopy group. We do not compare it with a map of topological spheres
which collapses the equator.

## Method

A pointed map from `W` to a space of morphisms extends to `R`, because `j` is anodyne. The class of
the restriction along `c` is the product of the restrictions to the two spheres, because pointed
maps induce homomorphisms of homotopy groups. The Yoneda lemma gives the statement for `x ^ Sⁿ ⟶ x`.
The statement for `t` follows, since `τ ⊗ τ` induces a bijection on maps to discrete objects. HTT
uses Lemma 6.5.1.2 for the last step; we use only the case of `t ⊗ t`.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

open SimplicialHomotopyGroup (sphereClass)

/-! ### The comultiplication of the sphere -/

section Comultiplication

variable {W R : SSet.{u}} {n : ℕ} {r : R _⦋0⦌}

/-- **The comultiplication of the sphere `Sⁿ⁺¹ = ∂Δ[n + 2]`.** Let `W` be the wedge of two copies of
the sphere with inclusions `i₁` and `i₂`, the pushout along the last vertices. Let `j : W ⟶ R` be an
anodyne map to a Kan complex. A map `c : Sⁿ⁺¹ ⟶ R` represents the comultiplication if its class in
`πₙ₊₁(R, r)` is the product of the classes of the two inclusions. -/
structure IsSphereComultiplication [R.KanComplex] (i₁ i₂ : (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ W)
    (j : W ⟶ R) (r : R _⦋0⦌) (c : (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ R) : Prop where
  /-- `W` is the wedge of two spheres. -/
  isPushout : IsPushout
    (SSet.const (boundaryLastVertex (n + 1)) : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1 + 1] : SSet.{u}))
    (SSet.const (boundaryLastVertex (n + 1))) i₁ i₂
  /-- The map from the wedge to the Kan complex is anodyne. -/
  anodyne : anodyneExtensions j
  /-- The first inclusion is pointed. -/
  inl_app : (i₁ ≫ j).app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = r
  /-- The second inclusion is pointed. -/
  inr_app : (i₂ ≫ j).app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = r
  /-- The comultiplication is pointed. -/
  comul_app : c.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = r
  /-- The class of `c` is the product of the classes of the inclusions. -/
  sphereClass_eq : sphereClass c comul_app =
    sphereClass (i₁ ≫ j) inl_app * sphereClass (i₂ ≫ j) inr_app

private theorem inr_vertex_of_isPushout {i₁ i₂ : (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ W}
    (hW : IsPushout
      (SSet.const (boundaryLastVertex (n + 1)) : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1 + 1] : SSet.{u}))
      (SSet.const (boundaryLastVertex (n + 1))) i₁ i₂) :
    i₂.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) =
      i₁.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) := by
  have h := congrArg SSet.yonedaEquiv hW.w
  rw [SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  exact h.symm

namespace IsSphereComultiplication

variable [R.KanComplex] {i₁ i₂ : (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ W} {j : W ⟶ R}
  {c : (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ R}

/-- The two inclusions have the same value at the base point of the sphere, the base point of the
wedge. -/
theorem inr_vertex (h : IsSphereComultiplication i₁ i₂ j r c) :
    i₂.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) =
      i₁.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) :=
  inr_vertex_of_isPushout h.isPushout

/-- The wedge of two spheres is a finite simplicial set. -/
theorem finite (h : IsSphereComultiplication i₁ i₂ j r c) : W.Finite := by
  have : Epi (coprod.desc i₁ i₂) := ⟨fun a b hab ↦ h.isPushout.hom_ext
    (by simpa using coprod.inl ≫= hab) (by simpa using coprod.inr ≫= hab)⟩
  exact SSet.finite_of_epi (coprod.desc i₁ i₂)

/-- A pointed map `G` from `R` to a Kan complex sends `c` to the product of the restrictions of `G`
to the two spheres. -/
theorem sphereClass_comp (h : IsSphereComultiplication i₁ i₂ j r c) {K : SSet.{u}} [K.KanComplex]
    {y : K _⦋0⦌} (G : R ⟶ K) (hG : G.app (op ⦋0⦌) r = y) :
    sphereClass (c ≫ G) ((congrArg (G.app (op ⦋0⦌)) h.comul_app).trans hG) =
      sphereClass (i₁ ≫ j ≫ G) ((congrArg (G.app (op ⦋0⦌)) h.inl_app).trans hG) *
        sphereClass (i₂ ≫ j ≫ G) ((congrArg (G.app (op ⦋0⦌)) h.inr_app).trans hG) := by
  rw [← SimplicialHomotopyGroup.map_sphereClass G y hG c h.comul_app, h.sphereClass_eq,
    SimplicialHomotopyGroup.map_mul, SimplicialHomotopyGroup.map_sphereClass,
    SimplicialHomotopyGroup.map_sphereClass]
  rfl

/-- **The product in homotopy groups is precomposition with the comultiplication.** Two pointed
spheres `g₁` and `g₂` in a Kan complex `K` extend to a map `G : R ⟶ K`, and the product of their
classes is the class of `c ≫ G`. -/
theorem exists_sphereClass_mul_eq (h : IsSphereComultiplication i₁ i₂ j r c) {K : SSet.{u}}
    [K.KanComplex] {y : K _⦋0⦌} (g₁ g₂ : (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ K)
    (hg₁ : g₁.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = y)
    (hg₂ : g₂.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = y) :
    ∃ (G : R ⟶ K) (hG : (c ≫ G).app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = y),
      i₁ ≫ j ≫ G = g₁ ∧ i₂ ≫ j ≫ G = g₂ ∧
        sphereClass g₁ hg₁ * sphereClass g₂ hg₂ = sphereClass (c ≫ G) hG := by
  let g := h.isPushout.desc g₁ g₂ (by rw [SSet.const_comp, SSet.const_comp, hg₁, hg₂])
  have := h.anodyne (terminal.from K) (HomotopicalAlgebra.mem_fibrations _)
  have sq : CommSq g j (terminal.from K) (terminal.from R) := ⟨terminal.hom_ext _ _⟩
  have h₁ : i₁ ≫ j ≫ sq.lift = g₁ := by rw [sq.fac_left, h.isPushout.inl_desc]
  have h₂ : i₂ ≫ j ≫ sq.lift = g₂ := by rw [sq.fac_left, h.isPushout.inr_desc]
  have hG : sq.lift.app (op ⦋0⦌) r = y := by
    rw [← hg₁, ← h.inl_app, ← h₁]
    rfl
  refine ⟨sq.lift, (congrArg (sq.lift.app (op ⦋0⦌)) h.comul_app).trans hG, h₁, h₂, ?_⟩
  rw [h.sphereClass_comp sq.lift hG]
  simp only [h₁, h₂]

/-- **Counit.** If a pointed map `G` from `R` to a Kan complex is constant on one of the two
spheres, then `c ≫ G` has the same class as the restriction of `G` to the other sphere. -/
theorem sphereClass_comp_eq (h : IsSphereComultiplication i₁ i₂ j r c) {K : SSet.{u}}
    [K.KanComplex] {y : K _⦋0⦌} (G : R ⟶ K) (hG : G.app (op ⦋0⦌) r = y) :
    (i₂ ≫ j ≫ G = SSet.const y →
      sphereClass (c ≫ G) ((congrArg (G.app (op ⦋0⦌)) h.comul_app).trans hG) =
        sphereClass (i₁ ≫ j ≫ G) ((congrArg (G.app (op ⦋0⦌)) h.inl_app).trans hG)) ∧
    (i₁ ≫ j ≫ G = SSet.const y →
      sphereClass (c ≫ G) ((congrArg (G.app (op ⦋0⦌)) h.comul_app).trans hG) =
        sphereClass (i₂ ≫ j ≫ G) ((congrArg (G.app (op ⦋0⦌)) h.inr_app).trans hG)) := by
  rw [h.sphereClass_comp G hG]
  constructor <;> intro h'
  · simp only [h', SimplicialHomotopyGroup.sphereClass_const, mul_one]
  · simp only [h', SimplicialHomotopyGroup.sphereClass_const, one_mul]

end IsSphereComultiplication

open SimplicialHomotopyGroup in
/-- **The comultiplication of the sphere exists.** The map `c` can be chosen in the following form.
There is a simplex `Δ[n + 2] ⟶ R` with last faces `p₂`, `p`, `p₁`, which are constant on their
boundaries, and with all other faces constant, such that `p₁` and `p₂` represent the inclusions of
the two spheres. The map `c` is `p` on the last face of the sphere, and it is constant on the other
faces. -/
theorem exists_isSphereComultiplication {i₁ i₂ : (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ W}
    (hW : IsPushout
      (SSet.const (boundaryLastVertex (n + 1)) : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1 + 1] : SSet.{u}))
      (SSet.const (boundaryLastVertex (n + 1))) i₁ i₂) :
    ∃ (R : SSet.{u}) (_ : R.KanComplex) (j : W ⟶ R) (r : R _⦋0⦌)
      (c : (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ R) (h : IsSphereComultiplication i₁ i₂ j r c)
      (p₁ p₂ p : R.PtSimplex (n + 1) r),
      mk p₁ = sphereClass (i₁ ≫ j) h.inl_app ∧ mk p₂ = sphereClass (i₂ ≫ j) h.inr_app ∧
        Nonempty (PtSimplex.MulStruct p₁ p₂ p (Fin.last n)) ∧
          boundary.ι (Fin.last (n + 1 + 1)) ≫ c = p.map ∧
            ∀ i : Fin (n + 1 + 1), boundary.ι i.castSucc ≫ c = SSet.const r := by
  let R := LeanFormalizations.Quasicategories.kanReplacement.obj W
  let j : W ⟶ R := LeanFormalizations.Quasicategories.kanReplacementUnit.app W
  have : R.KanComplex := LeanFormalizations.Quasicategories.kanComplex_kanReplacement W
  let r := (i₁ ≫ j).app (op ⦋0⦌) (boundaryLastVertex (n + 1))
  have h₂ : (i₂ ≫ j).app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = r :=
    congrArg (j.app (op ⦋0⦌)) (inr_vertex_of_isPushout hW)
  obtain ⟨p₁, h₁'⟩ := mk_surjective (sphereClass (x := r) (i₁ ≫ j) rfl)
  obtain ⟨p₂, h₂'⟩ := mk_surjective (sphereClass (i₂ ≫ j) h₂)
  obtain ⟨p, hp⟩ := mk_surjective (mk p₁ * mk p₂)
  obtain ⟨v, hv, hv'⟩ := exists_pointedSphereMap p
  have hc := pointedSphereMap_app v
  exact ⟨R, this, j, r, pointedSphereMap v, ⟨hW,
    LeanFormalizations.Quasicategories.anodyneExtensions_kanReplacementUnit W, rfl, h₂, hc, by
      rw [sphereClass_eq_mk hc hv hv', hp, h₁', h₂']⟩, p₁, p₂, p, h₁', h₂',
    mk_mul_mk_eq_iff.1 hp.symm, hv, hv'⟩

end Comultiplication

/-! ### The multiplication on the cotensor with a sphere -/

section Cotensor

variable {C W R : SSet.{u}} [C.Quasicategory] [R.KanComplex] {x : C _⦋0⦌} {n : ℕ} {r : R _⦋0⦌}
  {i₁ i₂ : (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ W} {j : W ⟶ R} {c : (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ R}
  {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
  {p : simplicialJoin (Δ[0] : SSet.{u}) W ⟶ C}
  [CartesianMonoidalCategory
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]

/-- **The multiplication on `x ^ Sⁿ⁺¹` is induced by the comultiplication of the sphere.** Let `W`
be the wedge of two spheres. The composite of the isomorphism `x ^ W ≅ x ^ Sⁿ⁺¹ ⊗ x ^ Sⁿ⁺¹` of
`isIso_lift_cotensorMap` with the multiplication of `sphereEvaluationGrpObj` is the only map `x ^ W
⟶ x ^ Sⁿ⁺¹` over `x` which is induced by the comultiplication `c`. -/
theorem IsSphereComultiplication.isCotensorMap_iff (h : IsSphereComultiplication i₁ i₂ j r c)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    (hp : simplicialJoinInr _ _ ≫ p = SSet.const x) (hplim : IsLimitDiagram p)
    (m : HomotopyCategory.mk (cotensorEvaluation p hp
        (i₁.app (op ⦋0⦌) (boundaryLastVertex (n + 1)))) ⟶
      HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))) :
    letI := sphereEvaluationGrpObj hq hlim
    IsCotensorMap hp hplim hq hlim j h.inl_app c h.comul_app m ↔
      m = lift (cotensorMap hp hq hlim i₁ rfl) (cotensorMap hp hq hlim i₂ h.inr_vertex) ≫
        μ[HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))] := by
  let := sphereEvaluationGrpObj hq hlim
  have key : IsCotensorMap hp hplim hq hlim j h.inl_app c h.comul_app
      (lift (cotensorMap hp hq hlim i₁ rfl) (cotensorMap hp hq hlim i₂ h.inr_vertex) ≫
        μ[HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))]) := by
    intro d G hG
    rw [← Category.assoc, comp_lift, cotensorClass_comp_cotensorMap hp hplim,
      cotensorClass_comp_cotensorMap hp hplim, ← Hom.mul_def,
      ← sphereEvaluationHom_sphereClass_eq_cotensorClass,
      ← sphereEvaluationHom_sphereClass_eq_cotensorClass,
      ← sphereEvaluationHom_sphereClass_eq_cotensorClass, ← sphereEvaluationHom_mul,
      h.sphereClass_comp G hG]
  refine ⟨fun hm ↦ hm.eq h.anodyne key, ?_⟩
  rintro rfl
  exact key

end Cotensor

/-! ### The multiplication on the homotopy group -/

section HomotopyGroup

variable {X W R : SSet.{u + 1}} [X.Quasicategory] [R.KanComplex] {x : X _⦋0⦌} {n : ℕ} {r : R _⦋0⦌}
  {i₁ i₂ : (∂Δ[n + 1 + 1] : SSet.{u + 1}) ⟶ W} {j : W ⟶ R}
  {c : (∂Δ[n + 1 + 1] : SSet.{u + 1}) ⟶ R}
  {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1 + 1] : SSet.{u + 1}) ⟶ X}
  {p : simplicialJoin (Δ[0] : SSet.{u + 1}) W ⟶ X}
  [CartesianMonoidalCategory
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
  {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}

/-- **HTT, text after Lemma 6.5.1.2: the multiplication on `πₙ₊₁(x)` is the one induced by the
comultiplication `Sⁿ⁺¹ ⟶ Sⁿ⁺¹ ∨ Sⁿ⁺¹`.** Let `x` be an object of an ∞-topos, let `τ` be a
`0`-truncation from `x ^ Sⁿ⁺¹ ⟶ x` to `t`, and let `t` have the structure of a group object for
which `τ` is a homomorphism. Let `W` be the wedge of two spheres and `m : x ^ W ⟶ x ^ Sⁿ⁺¹` the map
induced by the comultiplication. Then the multiplication of `t` is the only map `ν : t ⊗ t ⟶ t` such
that the composite of `x ^ W ≅ x ^ Sⁿ⁺¹ ⊗ x ^ Sⁿ⁺¹ ⟶ t ⊗ t` with `ν` is `m ≫ τ`. -/
theorem IsInfinityTopos.sphereHomotopyGroup_mul_iff (hX : IsInfinityTopos.{u, u + 1} X)
    (h : IsSphereComultiplication i₁ i₂ j r c)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    (hp : simplicialJoinInr _ _ ≫ p = SSet.const x) (hplim : IsLimitDiagram p)
    {m : HomotopyCategory.mk (cotensorEvaluation p hp
        (i₁.app (op ⦋0⦌) (boundaryLastVertex (n + 1)))) ⟶
      HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))}
    (hm : IsCotensorMap hp hplim hq hlim j h.inl_app c h.comul_app m)
    {τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (n + 1))) t}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge))
    [GrpObj (HomotopyCategory.mk t)]
    (hG : letI := sphereEvaluationGrpObj hq hlim; IsMonHom (homMk τ))
    (ν : HomotopyCategory.mk t ⊗ HomotopyCategory.mk t ⟶ HomotopyCategory.mk t) :
    lift (cotensorMap hp hq hlim i₁ rfl) (cotensorMap hp hq hlim i₂ h.inr_vertex) ≫
        (homMk τ ⊗ₘ homMk τ) ≫ ν = m ≫ homMk τ ↔ ν = μ[HomotopyCategory.mk t] := by
  let := sphereEvaluationGrpObj hq hlim
  have := isIso_lift_cotensorMap h.isPushout rfl h.inr_vertex hq hlim hq hlim hp hplim
  have hD := isInfinityTopos_simplicialOvercategory hX x
  have : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have ht := ((isLocalizationMorphism_zero_iff_bijective τ).1 hτ).1
  rw [(h.isCotensorMap_iff hq hlim hp hplim m).1 hm, Category.assoc, hG.mul_hom,
    cancel_epi]
  exact (hD.bijective_tensorHom_zeroTruncation_comp hτ ht).1.eq_iff

/-- **The multiplication on the homotopy groups of an object of an ∞-topos**, with all choices. Let
`(t, b)` be the homotopy group `πₙ₊₁(x)` in the sense of HTT Definition 6.5.1.1, let `q` be a limit
cone which gives `x ^ Sⁿ⁺¹`, and let `c` represent the comultiplication of the sphere, with values
in the wedge `W`. There are a structure of a group object on `t` with unit `b`, a `0`-truncation `τ`
from `x ^ Sⁿ⁺¹` to `t` which is a homomorphism, a cotensor `x ^ W`, and a map `m : x ^ W ⟶ x ^ Sⁿ⁺¹`
which is induced by the comultiplication, such that the multiplication of `t` is the only map `ν : t
⊗ t ⟶ t` for which `x ^ W ≅ x ^ Sⁿ⁺¹ ⊗ x ^ Sⁿ⁺¹ ⟶ t ⊗ t` followed by `ν` is `m ≫ τ`. -/
theorem IsSphereHomotopyGroup.exists_grpObj_comultiplication (hX : IsInfinityTopos.{u, u + 1} X)
    {k : (∂Δ[n + 1 + 1] : SSet.{u + 1}) _⦋0⦌} {b : Edge (overcategoryVertex (Edge.id x)) t}
    (hb : IsSphereHomotopyGroup (n + 1) k b) (h : IsSphereComultiplication i₁ i₂ j r c)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q) :
    letI := sphereEvaluationGrpObj hq hlim
    ∃ (_ : GrpObj (HomotopyCategory.mk t))
      (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (n + 1))) t)
      (p : simplicialJoin (Δ[0] : SSet.{u + 1}) W ⟶ X)
      (hp : simplicialJoinInr _ _ ≫ p = SSet.const x) (hplim : IsLimitDiagram p)
      (m : HomotopyCategory.mk (cotensorEvaluation p hp
        (i₁.app (op ⦋0⦌) (boundaryLastVertex (n + 1)))) ⟶
          HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))),
      IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge) ∧
      IsMonHom (homMk τ) ∧ homMk b = toUnit _ ≫ η[HomotopyCategory.mk t] ∧
      IsCotensorMap hp hplim hq hlim j h.inl_app c h.comul_app m ∧
      IsIso (lift (cotensorMap hp hq hlim i₁ rfl) (cotensorMap hp hq hlim i₂ h.inr_vertex)) ∧
      ∀ ν : HomotopyCategory.mk t ⊗ HomotopyCategory.mk t ⟶ HomotopyCategory.mk t,
        lift (cotensorMap hp hq hlim i₁ rfl) (cotensorMap hp hq hlim i₂ h.inr_vertex) ≫
          (homMk τ ⊗ₘ homMk τ) ≫ ν = m ≫ homMk τ ↔ ν = μ[HomotopyCategory.mk t] := by
  let := sphereEvaluationGrpObj hq hlim
  have := h.finite
  obtain ⟨G, τ, hτ, hG, hη⟩ := hb.exists_grpObj hX hq hlim
  obtain ⟨p, hp, hplim⟩ := hX.connectivityAmbient.exists_isLimitDiagram W (SSet.const x)
  have hm := (h.isCotensorMap_iff hq hlim hp hplim _).2 rfl
  exact ⟨G, τ, p, hp, hplim, _, hτ, hG, hη, hm,
    isIso_lift_cotensorMap h.isPushout rfl h.inr_vertex hq hlim hq hlim hp hplim,
    hX.sphereHomotopyGroup_mul_iff h hq hlim hp hplim hm hτ hG⟩

end HomotopyGroup

end

end HigherToposTheory
