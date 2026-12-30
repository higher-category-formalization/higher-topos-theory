module

public import HigherToposTheory.Chapter6.CartesianSectionRelativeColimits
public import HigherToposTheory.Chapter6.CartesianConeTransport
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiberNaturality
import HigherToposTheory.Chapter1.MappingSpaces
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# The comparison step of HTT Lemma 6.3.3.6

HTT Lemma 6.3.3.6 (April 2017, printed pp. 607–608): let `p : X ⟶ K ⋆ Δ⁰` be a Cartesian
fibration classified by a colimit diagram `K ⋆ Δ⁰ ⟶ Cat∞ᵒᵖ`, and let `s` be a Cartesian section
of `p`. Then `s` is a `p`-colimit diagram.

`HigherToposTheory.Chapter6.CartesianSectionRelativeColimits` proves this for a quasicategory `K`
modulo the comparison step `CartesianSectionMappingComparisonAt`. This module proves that step,
for every Cartesian section `g` with the given value at the cone point
(`cartesianSectionMappingComparison`, hence `cartesianSectionMappingComparisonAt`), and so proves
6.3.3.6 for a quasicategory `K` whose restriction of Cartesian sections is a categorical
equivalence (`isPRelativeColimitDiagram_of_isCartesianSection_of_restriction`).

Let `x` be a vertex over the cone point and `g` a Cartesian section with `g(∞) = x`. In the
printed proof, the comparison `θ : Map_X(s(∞), x) ⟶ Map_{Fun(K, X)}(s|_K, δ x)` and the
restriction `θ₀ : Map_{C̄}(s, g) ⟶ Map_C(s|_K, g|_K)` of mapping spaces of Cartesian sections are
related by composition with the `p`-Cartesian transformation `g ⟶ δ x`. Here that square is
realised with the transport triangles of `HigherToposTheory.Chapter6.CartesianConeTransport`,
over the base `τc : Δ² × (K ⋆ Δ⁰) ⟶ K ⋆ Δ⁰` that is constant at the identity on the edge `0 → 1`
and is the cylinder from the identity to the cone point on the edges into `2`.

* **The edge `0 → 1`** (`gammaIso`, `resΓ_gammaIso`). The fiber of maps out of the edge `0 → 1`
  is the cylinder mapping space `Hom_{C̄}(s, g)`, and restriction to `K` is the induced map of
  cylinder mapping spaces. Composed with the comparison from right mapping spaces
  (HTT Corollary 4.2.1.8), this turns `θ₀` into the restriction of the transport framework.
* **The edge `0 → 2`** (`fIso`, `resF_fIso`). The fiber of maps out of the edge `0 → 2` is the
  fiber `X^{s/} ×_X {x}` of the fat undercategory, and restriction to `K` is the restriction of
  fat undercategory fibers. The over-condition and the marking are automatic: a map into
  `K ⋆ Δ⁰` is determined by where it is `0` and where it sends the rest to the cone point
  (`rightCone_hom_ext`).
* **Assembly** (`theta_of_theta0`). The transfer `hasSimplicialHomotopyInverse_resF` along the
  marked edge `1 → 2` passes from the first restriction to the second, HTT Corollary 4.2.1.7
  passes from fat to strict undercategory fibers (`fatRestrict_iff`), and
  `hasSimplicialHomotopyInverse_coneFiberRestriction_iff_colimitMappingSpaceComposition`
  identifies the strict restriction with `θ`.

The printed statement allows `K` to be an arbitrary simplicial set and reduces to a
quasicategory by HTT Corollary 3.3.1.2. That reduction is carried out in
`HigherToposTheory.Chapter6.CartesianSectionColimitBaseChange`
(`isPRelativeColimitDiagram_of_isCartesianSection`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open LeanFormalizations.Quasicategories
  (stdSimplex_hom_ext_on_vertices HasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace CartesianSectionComparison

local notation "P" => (Δ[0] : SSet)

section Uniqueness

open LeanFormalizations.Quasicategories (color endpoint color_ext pure_left pure_right inr_color
  pre_endpoint endpoints_ne)

private theorem vertex_cases {W : SSet.{u}} (c : W ⟶ Δ[1]) (v : P ⟶ W) :
    v ≫ c = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ∨
      v ≫ c = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  have h : v ≫ c = SSet.const (SSet.yonedaEquiv (v ≫ c)) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [h, ← Equiv.symm_apply_apply SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv (v ≫ c))]
  generalize SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv (v ≫ c)) = i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem const_ne (n : ℕ) :
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[n] : SSet.{u}) ⟶ Δ[1]) ≠
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) :=
  endpoints_ne n

local notation "sJoin" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "sInr" => LeanFormalizations.Quasicategories.simplicialJoinInr

private theorem rightCone_hom_ext_aux {W K : SSet.{u}} (c : W ⟶ Δ[1]) {f g : W ⟶ sJoin K P}
    (h0 : ∀ (k : ℕ) (a : (Δ[k] : SSet.{u}) ⟶ W),
      a ≫ c = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) → a ≫ f = a ≫ g)
    (hf : ∀ v : P ⟶ W, v ≫ c = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) →
      v ≫ f = sInr K P)
    (hg : ∀ v : P ⟶ W, v ≫ c = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) →
      v ≫ g = sInr K P) : f = g := by
  have hinr : sInr K P ≫ color K P = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) :=
    inr_color K P
  have hv : ∀ v : P ⟶ W, v ≫ f = v ≫ g := fun v ↦ by
    rcases vertex_cases c v with h | h
    · exact h0 0 v h
    · rw [hf v h, hg v h]
  have hc : f ≫ color K P = g ≫ color K P := by
    apply stdSimplex_hom_ext_on_vertices
    intro z
    have := congrArg SSet.yonedaEquiv (hv (SSet.yonedaEquiv.symm z))
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
    change (color K P).app _ (f.app _ z) = (color K P).app _ (g.app _ z)
    rw [this]
  refine color_ext f g hc ?_
  intro k a i hi
  fin_cases i
  · apply h0 k a
    apply stdSimplex_hom_ext_on_vertices
    intro w
    let v : P ⟶ W := SSet.yonedaEquiv.symm w ≫ a
    rcases vertex_cases c v with h | h
    · have := congrArg SSet.yonedaEquiv h
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        SSet.yonedaEquiv_const] at this
      change c.app _ (a.app _ w) = _ at this
      change c.app _ (a.app _ w) = _
      rw [this]
      rfl
    · exfalso
      have e1 : v ≫ g ≫ color K P = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
        rw [← Category.assoc v g, hg v h, hinr]
      have e0 : v ≫ g ≫ color K P = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
        change SSet.yonedaEquiv.symm w ≫ (a ≫ g ≫ color K P) = _
        rw [hi]
        exact SSet.comp_const _ _
      exact const_ne 0 (e0.symm.trans e1)
  · have hi' : a ≫ f ≫ color K P = endpoint Δ[k] 1 := by rw [hc]; exact hi
    obtain ⟨y, hy⟩ := pure_right (a ≫ f) (by rw [Category.assoc]; exact hi')
    obtain ⟨y', hy'⟩ := pure_right (a ≫ g) (by rw [Category.assoc]; exact hi)
    rw [hy, hy', SSet.stdSimplex.isTerminalObj₀.hom_ext y y']

/-- Two maps `W ⟶ K ⋆ Δ⁰` agree if they agree on every simplex where a coordinate
`c : W ⟶ Δ¹` is `0`, and both send every vertex where `c` is `1` to the cone point. -/
theorem rightCone_hom_ext {W K : SSet.{u}} (c : W ⟶ Δ[1]) {f g : W ⟶ simplicialJoin K P}
    (h0 : ∀ (k : ℕ) (a : (Δ[k] : SSet.{u}) ⟶ W),
      a ≫ c = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) → a ≫ f = a ≫ g)
    (hf : ∀ v : P ⟶ W, v ≫ c = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) →
      v ≫ f = simplicialJoinInr K P)
    (hg : ∀ v : P ⟶ W, v ≫ c = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) →
      v ≫ g = simplicialJoinInr K P) : f = g :=
  rightCone_hom_ext_aux c h0 hf hg

end Uniqueness

section Points

local notation "tP" => SSet.stdSimplex.isTerminalObj₀.from

/-- Maps into a fiber `A ×_{B₁ × B₂} {(b₁, b₂)}` over a point. -/
@[expose] def pbPoints {A B₁ B₂ : SSet.{u}} (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (b₁ : P ⟶ B₁) (b₂ : P ⟶ B₂)
    (T : SSet.{u}) :
    (T ⟶ pullback (lift f₁ f₂) (lift b₁ b₂)) ≃
      {m : T ⟶ A // m ≫ f₁ = tP T ≫ b₁ ∧ m ≫ f₂ = tP T ≫ b₂} where
  toFun g := ⟨g ≫ pullback.fst _ _, by
      have h := congrArg (g ≫ ·) (pullback.condition (f := lift f₁ f₂) (g := lift b₁ b₂))
      have e : g ≫ pullback.snd (lift f₁ f₂) (lift b₁ b₂) = tP T :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      constructor
      · have h1 := congrArg (· ≫ fst B₁ B₂) h
        simp only [Category.assoc, lift_fst] at h1
        rw [Category.assoc, h1, ← Category.assoc, e]
      · have h2 := congrArg (· ≫ snd B₁ B₂) h
        simp only [Category.assoc, lift_snd] at h2
        rw [Category.assoc, h2, ← Category.assoc, e]⟩
  invFun m := pullback.lift m.1 (tP T) (by
    apply CartesianMonoidalCategory.hom_ext
    · simp [m.2.1]
    · simp [m.2.2])
  left_inv g := pullback.hom_ext (by simp) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  right_inv m := Subtype.ext (by simp)

theorem pbPoints_apply {A B₁ B₂ : SSet.{u}} (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (b₁ : P ⟶ B₁)
    (b₂ : P ⟶ B₂) {T : SSet.{u}} (g : T ⟶ pullback (lift f₁ f₂) (lift b₁ b₂)) :
    (pbPoints f₁ f₂ b₁ b₂ T g).1 = g ≫ pullback.fst _ _ := rfl

theorem pbPoints_comp {A B₁ B₂ : SSet.{u}} (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂) (b₁ : P ⟶ B₁)
    (b₂ : P ⟶ B₂) {T U : SSet.{u}} (k : T ⟶ U) (g : U ⟶ pullback (lift f₁ f₂) (lift b₁ b₂)) :
    (pbPoints f₁ f₂ b₁ b₂ T (k ≫ g)).1 = k ≫ (pbPoints f₁ f₂ b₁ b₂ U g).1 :=
  Category.assoc _ _ _

/-- An isomorphism from a natural bijection of points. -/
@[expose] def isoOfPoints {A B : SSet.{u}} (e : ∀ T : SSet.{u}, (T ⟶ A) ≃ (T ⟶ B))
    (he : ∀ {T U : SSet.{u}} (k : T ⟶ U) (g : U ⟶ A), e T (k ≫ g) = k ≫ e U g) : A ≅ B where
  hom := e A (𝟙 A)
  inv := (e B).symm (𝟙 B)
  hom_inv_id := by
    apply (e A).injective
    rw [he, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← he, Category.comp_id, Equiv.apply_symm_apply]

theorem comp_isoOfPoints_hom {A B : SSet.{u}} (e : ∀ T : SSet.{u}, (T ⟶ A) ≃ (T ⟶ B))
    (he : ∀ {T U : SSet.{u}} (k : T ⟶ U) (g : U ⟶ A), e T (k ≫ g) = k ≫ e U g)
    {T : SSet.{u}} (g : T ⟶ A) : g ≫ (isoOfPoints e he).hom = e T g := by
  change g ≫ e A (𝟙 A) = _
  rw [← he, Category.comp_id]

theorem const_eq_tP {Y : SSet.{u}} (T : SSet.{u}) (x : Y _⦋0⦌) :
    (SSet.const x : T ⟶ Y) = tP T ≫ SSet.yonedaEquiv.symm x := by
  rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]

theorem kanComplex_of_iso {A B : SSet.{u}} [B.KanComplex] (e : A ≅ B) : A.KanComplex :=
  CartesianConeTransport.kanComplex_of_trivialKanFibrations (f := e.hom) (by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact MorphismProperty.of_isIso _ _)

theorem hasSimplicialHomotopyInverse_iso_hom {A B : SSet.{u}} (e : A ≅ B) :
    HasSimplicialHomotopyInverse e.hom :=
  CartesianConeTransport.hasSimplicialHomotopyInverse_of_trivialKanFibrations (by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact MorphismProperty.of_isIso _ _)

end Points

section Gamma

open MarkedSSet CartesianConeTransport
open LeanFormalizations.Quasicategories (cylinderMappingFiber cylinderMappingFiberHomEquiv
  cylinderMappingFiberHomEquiv_naturality leftCylinderEndpoint)

local notation "tP" => SSet.stdSimplex.isTerminalObj₀.from

variable {S : SSet.{u}}

/-- The map to `S♯`, the terminal marked simplicial set over `S`. -/
def toTop (A : MarkedSSetOver S) : A ⟶ sharpDiagram (𝟙 S) :=
  Over.homMk A.hom (by
    change A.hom ≫ sharp.map (𝟙 S) = A.hom
    rw [sharp.map_id, Category.comp_id])

theorem toTop_ext {A : MarkedSSetOver S} (f g : A ⟶ sharpDiagram (𝟙 S)) : f = g := by
  apply Over.OverMorphism.ext
  apply MarkedSSet.hom_ext
  have h := (congrArg MarkedSSet.Hom.hom (Over.w f)).trans
    (congrArg MarkedSSet.Hom.hom (Over.w g)).symm
  simpa using h

/-- The reordering `(Δ¹ × T) × L ⟶ T × (Δ¹ × L)`. -/
abbrev reord (T L : SSet.{u}) :
    ((Δ[1] : SSet.{u}) ⊗ T) ⊗ L ⟶ T ⊗ ((Δ[1] : SSet.{u}) ⊗ L) :=
  lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _))

/-- The reordering `T × (Δ¹ × L) ⟶ (Δ¹ × T) × L`. -/
abbrev reord' (T L : SSet.{u}) :
    T ⊗ ((Δ[1] : SSet.{u}) ⊗ L) ⟶ ((Δ[1] : SSet.{u}) ⊗ T) ⊗ L :=
  lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _)

theorem reord_reord' (T L : SSet.{u}) : reord T L ≫ reord' T L = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp

theorem reord'_reord (T L : SSet.{u}) : reord' T L ≫ reord T L = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

/-- `reord` as a marked map `(Δ¹ × T)♭ × L♯ ⟶ T♭ × ((Δ¹)♭ × L♯)`. -/
def mReord (T L : SSet.{u}) :
    flat.obj ((Δ[1] : SSet.{u}) ⊗ T) ⊗ sharp.obj L ⟶
      flat.obj T ⊗ (flat.obj (Δ[1] : SSet.{u}) ⊗ sharp.obj L) where
  hom := reord T L
  map_mem := fun {e} he ↦ by
    obtain ⟨e', rfl⟩ : ∃ e' : (Δ[1] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ T) ⊗ L, e' = e :=
      ⟨e, rfl⟩
    have h1 : e' ≫ fst ((Δ[1] : SSet.{u}) ⊗ T) L ∈ Set.range SSet.const := he.1
    obtain ⟨z, hz⟩ := h1
    change e' ≫ reord T L ∈ (flat.obj T ⊗ (flat.obj (Δ[1] : SSet.{u}) ⊗ sharp.obj L)).marked
    refine ⟨⟨(snd _ _ : (Δ[1] : SSet.{u}) ⊗ T ⟶ T).app _ z, ?_⟩,
      ⟨(fst _ _ : (Δ[1] : SSet.{u}) ⊗ T ⟶ Δ[1]).app _ z, ?_⟩, trivial⟩
    · have h : (e' ≫ reord T L) ≫ fst T _ = (e' ≫ fst _ L) ≫ snd _ T := by simp [reord]
      refine Eq.trans ?_ h.symm
      rw [← hz, SSet.const_comp]
    · have h : ((e' ≫ reord T L) ≫ snd T _) ≫ fst _ L = (e' ≫ fst _ L) ≫ fst _ T := by
        simp [reord]
      refine Eq.trans ?_ h.symm
      rw [← hz, SSet.const_comp]

/-- `reord'` as a marked map `T♭ × ((Δ¹)♭ × L♯) ⟶ (Δ¹ × T)♭ × L♯`. -/
def mReord' (T L : SSet.{u}) :
    flat.obj T ⊗ (flat.obj (Δ[1] : SSet.{u}) ⊗ sharp.obj L) ⟶
      flat.obj ((Δ[1] : SSet.{u}) ⊗ T) ⊗ sharp.obj L where
  hom := reord' T L
  map_mem := fun {e} he ↦ by
    obtain ⟨e', rfl⟩ : ∃ e' : (Δ[1] : SSet.{u}) ⟶ T ⊗ ((Δ[1] : SSet.{u}) ⊗ L), e' = e :=
      ⟨e, rfl⟩
    have h1 : e' ≫ fst T ((Δ[1] : SSet.{u}) ⊗ L) ∈ Set.range SSet.const := he.1
    have h2 : (e' ≫ snd T ((Δ[1] : SSet.{u}) ⊗ L)) ≫ fst _ L ∈ Set.range SSet.const := he.2.1
    obtain ⟨t, ht⟩ := h1
    obtain ⟨a, ha⟩ := h2
    change e' ≫ reord' T L ∈ (flat.obj ((Δ[1] : SSet.{u}) ⊗ T) ⊗ sharp.obj L).marked
    refine ⟨?_, trivial⟩
    have h : (e' ≫ reord' T L) ≫ fst _ L = lift (SSet.const a) (SSet.const t) := by
      rw [ha, ht]
      apply CartesianMonoidalCategory.hom_ext <;> simp [reord']
    change (e' ≫ reord' T L) ≫ fst _ L ∈ Set.range SSet.const
    rw [h, const_eq_tP, const_eq_tP, ← comp_lift]
    exact comp_vertex_mem (flat.obj _) _ _

theorem mReord_mReord' (T L : SSet.{u}) : mReord T L ≫ mReord' T L = 𝟙 _ :=
  MarkedSSet.hom_ext (reord_reord' T L)

theorem mReord'_mReord (T L : SSet.{u}) : mReord' T L ≫ mReord T L = 𝟙 _ :=
  MarkedSSet.hom_ext (reord'_reord T L)

variable (Y : MarkedSSetOver S) {L : SSet.{u}} (b : L ⟶ S) (τ : (Δ[2] : SSet.{u}) ⊗ L ⟶ S)

/-- The map from a vertex shape to `L♯` over `S`, given that the vertex lies over `b`. -/
@[expose] def hV (i : Fin 3) (hi : (standardTriangleVertex i ▷ L) ≫ τ = snd _ _ ≫ b) :
    Vx τ i ⟶ sharpDiagram b :=
  Over.homMk (snd _ _) (MarkedSSet.hom_ext hi.symm)

theorem hV_left (i : Fin 3) (hi : (standardTriangleVertex i ▷ L) ≫ τ = snd _ _ ≫ b) :
    (hV b τ i hi).left = snd _ _ := rfl

/-- Restricting along an endpoint of an edge, on transposes. -/
theorem edge_cond {T : SSet.{u}} {d : (Δ[1] : SSet.{u}) ⟶ Δ[2]} {i : Fin 3} {δ : P ⟶ Δ[1]}
    (hδ : (flat.map δ).hom ≫ d = standardTriangleVertex i)
    (m : T ⟶ (flatMapOver (sh τ (flat.obj Δ[1]) d) Y : SSet.{u}))
    (v : P ⟶ (flatMapOver (Vx τ i) Y : SSet.{u})) :
    m ≫ Mp Y (shM τ (flat.map δ) hδ) = tP T ≫ v ↔
      (T ◁ (δ ▷ L)) ≫ (flatMapOverEquiv T _ Y m).1.hom =
        (tP T ▷ _) ≫ (flatMapOverEquiv P _ Y v).1.hom := by
  rw [← (flatMapOverEquiv T (Vx τ i) Y).injective.eq_iff, Subtype.ext_iff,
    flatMapOverEquiv_comp_precomp, flatMapOverEquiv_comp_parameter, MarkedSSet.Hom.ext_iff]
  simp only [comp_hom, whiskerLeft_hom, whiskerRight_hom]
  rfl

/-- Restricting a cylinder to an end, on transposes. -/
theorem cyl_cond {T : SSet.{u}} (j : Fin 2)
    (f : (Δ[1] : SSet.{u}) ⊗ T ⟶ (flatMapOver (sharpDiagram b) Y : SSet.{u}))
    (w : (flatMapOver (sharpDiagram b) Y : SSet.{u}) _⦋0⦌) :
    leftCylinderEndpoint j T ≫ f = SSet.const w ↔
      (leftCylinderEndpoint j T ▷ L) ≫ (flatMapOverEquiv _ _ Y f).1.hom =
        (tP T ▷ L) ≫ (flatMapOverEquiv P _ Y (SSet.yonedaEquiv.symm w)).1.hom := by
  rw [const_eq_tP, ← (flatMapOverEquiv T (sharpDiagram b) Y).injective.eq_iff, Subtype.ext_iff,
    flatMapOverEquiv_comp_parameter, flatMapOverEquiv_comp_parameter, MarkedSSet.Hom.ext_iff]
  simp only [comp_hom, whiskerRight_hom]
  rfl

theorem bridge {T X' : SSet.{u}} (j : Fin 2) {δ : P ⟶ Δ[1]}
    (hj : δ = SSet.const (SSet.stdSimplex.obj₀Equiv.symm j))
    (φ : T ⊗ ((Δ[1] : SSet.{u}) ⊗ L) ⟶ X') (ψ : P ⊗ L ⟶ X') :
    (T ◁ (δ ▷ L)) ≫ φ = (tP T ▷ (P ⊗ L)) ≫ (P ◁ snd P L) ≫ ψ ↔
      (leftCylinderEndpoint j T ▷ L) ≫ reord T L ≫ φ = (tP T ▷ L) ≫ ψ := by
  have : IsIso (snd P L) := ⟨⟨lift (tP L) (𝟙 L), by
    apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp, by simp⟩⟩
  have e1 : (T ◁ (δ ▷ L)) = (T ◁ snd P L) ≫ (leftCylinderEndpoint j T ▷ L) ≫ reord T L := by
    subst hj
    apply CartesianMonoidalCategory.hom_ext
    · simp [leftCylinderEndpoint]
    · apply CartesianMonoidalCategory.hom_ext
      · simp [leftCylinderEndpoint]
      · simp [leftCylinderEndpoint]
  have e2 : (tP T ▷ (P ⊗ L)) ≫ (P ◁ snd P L) = (T ◁ snd P L) ≫ (tP T ▷ L) :=
    (whisker_exchange _ _).symm
  rw [e1, ← Category.assoc (tP T ▷ _), e2, Category.assoc, Category.assoc, Category.assoc,
    cancel_epi]

variable (hb : (SSet.stdSimplex.δ 2 ▷ L) ≫ τ = snd _ _ ≫ b)

include hb in
theorem hbv0 : (standardTriangleVertex 0 ▷ L) ≫ τ = snd _ _ ≫ b := by
  rw [← δ_comp_δ_vtx (i := 1) (j := 2) (by decide), comp_whiskerRight, Category.assoc, hb,
    whiskerRight_snd_assoc]

include hb in
theorem hbv1 : (standardTriangleVertex 1 ▷ L) ≫ τ = snd _ _ ≫ b := by
  rw [← δ_comp_δ_vtx (i := 0) (j := 2) (by decide), comp_whiskerRight, Category.assoc, hb,
    whiskerRight_snd_assoc]

include hb in
theorem over_to {T : SSet.{u}} (m : T ⟶ (flatMapOver (E01 τ) Y : SSet.{u})) :
    (mReord T L ≫ (flatMapOverEquiv T (E01 τ) Y m).1) ≫ Y.hom =
      snd _ _ ≫ (sharpDiagram b).hom := by
  rw [Category.assoc, (flatMapOverEquiv T _ Y m).2]
  apply MarkedSSet.hom_ext
  change reord T L ≫ snd _ _ ≫ (SSet.stdSimplex.δ 2 ▷ L) ≫ τ = snd _ _ ≫ b
  rw [hb]
  simp [reord]

include hb in
theorem over_from {T : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⊗ T ⟶ (flatMapOver (sharpDiagram b) Y : SSet.{u})) :
    (mReord' T L ≫ (flatMapOverEquiv _ (sharpDiagram b) Y f).1) ≫ Y.hom =
      snd _ _ ≫ (E01 τ).hom := by
  rw [Category.assoc, (flatMapOverEquiv _ _ Y f).2]
  apply MarkedSSet.hom_ext
  change reord' T L ≫ snd _ _ ≫ b = snd _ _ ≫ (SSet.stdSimplex.δ 2 ▷ L) ≫ τ
  rw [hb]
  simp [reord']

/-- A map into the `{0,1}`-edge mapping space as a cylinder in `Map♭_S(L♯, Y)`. -/
@[expose] def gToCyl {T : SSet.{u}} (m : T ⟶ (flatMapOver (E01 τ) Y : SSet.{u})) :
    (Δ[1] : SSet.{u}) ⊗ T ⟶ (flatMapOver (sharpDiagram b) Y : SSet.{u}) :=
  (flatMapOverEquiv _ _ Y).symm ⟨mReord T L ≫ (flatMapOverEquiv T _ Y m).1, over_to Y b τ hb m⟩

/-- A cylinder in `Map♭_S(L♯, Y)` as a map into the `{0,1}`-edge mapping space. -/
@[expose] def cylToG {T : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⊗ T ⟶ (flatMapOver (sharpDiagram b) Y : SSet.{u})) :
    T ⟶ (flatMapOver (E01 τ) Y : SSet.{u}) :=
  (flatMapOverEquiv T _ Y).symm ⟨mReord' T L ≫ (flatMapOverEquiv _ _ Y f).1,
    over_from Y b τ hb f⟩

theorem gToCyl_eq {T : SSet.{u}} (m : T ⟶ (flatMapOver (E01 τ) Y : SSet.{u})) :
    (flatMapOverEquiv _ _ Y (gToCyl Y b τ hb m)).1 = mReord T L ≫ (flatMapOverEquiv T _ Y m).1 := by
  rw [gToCyl, Equiv.apply_symm_apply]

theorem cylToG_eq {T : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⊗ T ⟶ (flatMapOver (sharpDiagram b) Y : SSet.{u})) :
    (flatMapOverEquiv T _ Y (cylToG Y b τ hb f)).1 =
      mReord' T L ≫ (flatMapOverEquiv _ _ Y f).1 := by
  rw [cylToG, Equiv.apply_symm_apply]

theorem gToCyl_cylToG {T : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⊗ T ⟶ (flatMapOver (sharpDiagram b) Y : SSet.{u})) :
    gToCyl Y b τ hb (cylToG Y b τ hb f) = f := by
  apply (flatMapOverEquiv _ _ Y).injective
  apply Subtype.ext
  rw [gToCyl_eq, cylToG_eq, ← Category.assoc, mReord_mReord', Category.id_comp]

theorem cylToG_gToCyl {T : SSet.{u}} (m : T ⟶ (flatMapOver (E01 τ) Y : SSet.{u})) :
    cylToG Y b τ hb (gToCyl Y b τ hb m) = m := by
  apply (flatMapOverEquiv _ _ Y).injective
  apply Subtype.ext
  rw [cylToG_eq, gToCyl_eq, ← Category.assoc, mReord'_mReord, Category.id_comp]

/-- The endpoint conditions match. -/
theorem gamma_cond {T : SSet.{u}} {i : Fin 3} (j : Fin 2) {δ : P ⟶ Δ[1]}
    (hδ : (flat.map δ).hom ≫ SSet.stdSimplex.δ 2 = standardTriangleVertex i)
    (hj : δ = SSet.const (SSet.stdSimplex.obj₀Equiv.symm j))
    (hi : (standardTriangleVertex i ▷ L) ≫ τ = snd _ _ ≫ b)
    (m : T ⟶ (flatMapOver (E01 τ) Y : SSet.{u}))
    (f : (Δ[1] : SSet.{u}) ⊗ T ⟶ (flatMapOver (sharpDiagram b) Y : SSet.{u}))
    (hf : (flatMapOverEquiv _ _ Y f).1 = mReord T L ≫ (flatMapOverEquiv T _ Y m).1)
    (w : (flatMapOver (sharpDiagram b) Y : SSet.{u}) _⦋0⦌) :
    m ≫ Mp Y (shM τ (flat.map δ) hδ) = tP T ≫ (SSet.yonedaEquiv.symm w ≫ Mp Y (hV b τ i hi)) ↔
      leftCylinderEndpoint j T ≫ f = SSet.const w := by
  rw [edge_cond, cyl_cond, hf, flatMapOverEquiv_comp_precomp]
  simp only [comp_hom, whiskerLeft_hom, hV_left, snd_hom]
  exact bridge j hj _ _

theorem gamma_cond0 {T : SSet.{u}} (m : T ⟶ (flatMapOver (E01 τ) Y : SSet.{u}))
    (f : (Δ[1] : SSet.{u}) ⊗ T ⟶ (flatMapOver (sharpDiagram b) Y : SSet.{u}))
    (hf : (flatMapOverEquiv _ _ Y f).1 = mReord T L ≫ (flatMapOverEquiv T _ Y m).1)
    (w : (flatMapOver (sharpDiagram b) Y : SSet.{u}) _⦋0⦌) :
    m ≫ Mp Y (e01₀ τ) = tP T ≫ (SSet.yonedaEquiv.symm w ≫ Mp Y (hV b τ 0 (hbv0 b τ hb))) ↔
      leftCylinderEndpoint 0 T ≫ f = SSet.const w :=
  gamma_cond Y b τ 0 (δ_comp_δ_vtx (by decide)) SSet.stdSimplex.δ_one_eq_const _ m f hf w

theorem gamma_cond1 {T : SSet.{u}} (m : T ⟶ (flatMapOver (E01 τ) Y : SSet.{u}))
    (f : (Δ[1] : SSet.{u}) ⊗ T ⟶ (flatMapOver (sharpDiagram b) Y : SSet.{u}))
    (hf : (flatMapOverEquiv _ _ Y f).1 = mReord T L ≫ (flatMapOverEquiv T _ Y m).1)
    (w : (flatMapOver (sharpDiagram b) Y : SSet.{u}) _⦋0⦌) :
    m ≫ Mp Y (e01₁ τ) = tP T ≫ (SSet.yonedaEquiv.symm w ≫ Mp Y (hV b τ 1 (hbv1 b τ hb))) ↔
      leftCylinderEndpoint 1 T ≫ f = SSet.const w :=
  gamma_cond Y b τ 1 (δ_comp_δ_vtx (by decide)) SSet.stdSimplex.δ_zero_eq_const _ m f hf w

theorem cylToG_inv {T : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⊗ T ⟶ (flatMapOver (sharpDiagram b) Y : SSet.{u})) :
    (flatMapOverEquiv _ _ Y f).1 = mReord T L ≫ (flatMapOverEquiv T _ Y (cylToG Y b τ hb f)).1 := by
  rw [cylToG_eq, ← Category.assoc, mReord_mReord', Category.id_comp]

variable (x y : (flatMapOver (sharpDiagram b) Y : SSet.{u}) _⦋0⦌)
  (u : P ⟶ (flatMapOver (Vx τ 0) Y : SSet.{u})) (v : P ⟶ (flatMapOver (Vx τ 1) Y : SSet.{u}))
  (hu : u = SSet.yonedaEquiv.symm x ≫ Mp Y (hV b τ 0 (hbv0 b τ hb)))
  (hv : v = SSet.yonedaEquiv.symm y ≫ Mp Y (hV b τ 1 (hbv1 b τ hb)))

/-- The forward map on points. -/
@[expose] def gFwd {T : SSet.{u}}
    (m : {m : T ⟶ (flatMapOver (E01 τ) Y : SSet.{u}) //
      m ≫ Mp Y (e01₀ τ) = tP T ≫ u ∧ m ≫ Mp Y (e01₁ τ) = tP T ≫ v}) :
    {f : (Δ[1] : SSet.{u}) ⊗ T ⟶ (flatMapOver (sharpDiagram b) Y : SSet.{u}) //
      leftCylinderEndpoint 0 T ≫ f = SSet.const x ∧ leftCylinderEndpoint 1 T ≫ f = SSet.const y} :=
  ⟨gToCyl Y b τ hb m.1,
    (gamma_cond0 Y b τ hb m.1 _ (gToCyl_eq Y b τ hb m.1) x).1 (by rw [← hu]; exact m.2.1),
    (gamma_cond1 Y b τ hb m.1 _ (gToCyl_eq Y b τ hb m.1) y).1 (by rw [← hv]; exact m.2.2)⟩

/-- The backward map on points. -/
@[expose] def gBwd {T : SSet.{u}}
    (f : {f : (Δ[1] : SSet.{u}) ⊗ T ⟶ (flatMapOver (sharpDiagram b) Y : SSet.{u}) //
      leftCylinderEndpoint 0 T ≫ f = SSet.const x ∧ leftCylinderEndpoint 1 T ≫ f = SSet.const y}) :
    {m : T ⟶ (flatMapOver (E01 τ) Y : SSet.{u}) //
      m ≫ Mp Y (e01₀ τ) = tP T ≫ u ∧ m ≫ Mp Y (e01₁ τ) = tP T ≫ v} :=
  ⟨cylToG Y b τ hb f.1,
    by rw [hu]; exact (gamma_cond0 Y b τ hb _ f.1 (cylToG_inv Y b τ hb f.1) x).2 f.2.1,
    by rw [hv]; exact (gamma_cond1 Y b τ hb _ f.1 (cylToG_inv Y b τ hb f.1) y).2 f.2.2⟩

/-- Points of the `{0,1}`-edge fiber are points of the cylinder mapping space. -/
@[expose] def gammaEquiv (T : SSet.{u}) :
    (T ⟶ pullback (lift (Mp Y (e01₀ τ)) (Mp Y (e01₁ τ))) (lift u v)) ≃
      (T ⟶ cylinderMappingFiber x y) :=
  (pbPoints _ _ u v T).trans (Equiv.trans
    ⟨gFwd Y b τ hb x y u v hu hv, gBwd Y b τ hb x y u v hu hv,
      fun m ↦ Subtype.ext (cylToG_gToCyl Y b τ hb m.1),
      fun f ↦ Subtype.ext (gToCyl_cylToG Y b τ hb f.1)⟩
    (cylinderMappingFiberHomEquiv x y).symm)

theorem gammaEquiv_val {T : SSet.{u}}
    (g : T ⟶ pullback (lift (Mp Y (e01₀ τ)) (Mp Y (e01₁ τ))) (lift u v)) :
    (cylinderMappingFiberHomEquiv x y (gammaEquiv Y b τ hb x y u v hu hv T g)).1 =
      gToCyl Y b τ hb (g ≫ pullback.fst _ _) := by
  simp [gammaEquiv]
  rfl

theorem gToCyl_comp {T U : SSet.{u}} (k : T ⟶ U)
    (m : U ⟶ (flatMapOver (E01 τ) Y : SSet.{u})) :
    gToCyl Y b τ hb (k ≫ m) = ((Δ[1] : SSet.{u}) ◁ k) ≫ gToCyl Y b τ hb m := by
  apply (flatMapOverEquiv _ _ Y).injective
  apply Subtype.ext
  rw [gToCyl_eq, flatMapOverEquiv_comp_parameter, flatMapOverEquiv_comp_parameter, gToCyl_eq,
    ← Category.assoc, ← Category.assoc]
  congr 1

theorem gammaEquiv_comp {T U : SSet.{u}} (k : T ⟶ U)
    (g : U ⟶ pullback (lift (Mp Y (e01₀ τ)) (Mp Y (e01₁ τ))) (lift u v)) :
    gammaEquiv Y b τ hb x y u v hu hv T (k ≫ g) = k ≫ gammaEquiv Y b τ hb x y u v hu hv U g := by
  apply (cylinderMappingFiberHomEquiv x y).injective
  apply Subtype.ext
  rw [cylinderMappingFiberHomEquiv_naturality, gammaEquiv_val, gammaEquiv_val, Category.assoc,
    gToCyl_comp]

/-- **The `{0,1}`-edge fiber is the cylinder mapping space** of `Map♭_S(L♯, Y)`. -/
@[expose] def gammaIso :
    pullback (lift (Mp Y (e01₀ τ)) (Mp Y (e01₁ τ))) (lift u v) ≅ cylinderMappingFiber x y :=
  isoOfPoints (gammaEquiv Y b τ hb x y u v hu hv) (gammaEquiv_comp Y b τ hb x y u v hu hv)

theorem gammaIso_hom_val :
    (cylinderMappingFiberHomEquiv x y (gammaIso Y b τ hb x y u v hu hv).hom).1 =
      gToCyl Y b τ hb (pullback.fst _ _) := by
  have h := gammaEquiv_val Y b τ hb x y u v hu hv (𝟙 _)
  rw [Category.id_comp] at h
  exact h

section Naturality

variable {L' : SSet.{u}} (ι : L' ⟶ L)

include hb in
theorem hb_restrict : (SSet.stdSimplex.δ 2 ▷ L') ≫ rτ ι τ = snd _ _ ≫ ι ≫ b := by
  rw [rτ, ← Category.assoc, ← whisker_exchange, Category.assoc, hb, whiskerLeft_snd_assoc]

theorem mReord_restrict (T : SSet.{u}) :
    mReord T L' ≫ (flat.obj T ◁ (flat.obj (Δ[1] : SSet.{u}) ◁ sharp.map ι)) =
      (flat.obj ((Δ[1] : SSet.{u}) ⊗ T) ◁ sharp.map ι) ≫ mReord T L := by
  have h : reord T L' ≫ (T ◁ ((Δ[1] : SSet.{u}) ◁ ι)) =
      (((Δ[1] : SSet.{u}) ⊗ T) ◁ ι) ≫ reord T L := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [reord]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [reord]
  apply MarkedSSet.hom_ext
  simp only [comp_hom, whiskerLeft_hom]
  exact h

theorem gToCyl_restrict {T : SSet.{u}} (m : T ⟶ (flatMapOver (E01 τ) Y : SSet.{u})) :
    gToCyl Y (ι ≫ b) (rτ ι τ) (hb_restrict b τ hb ι) (m ≫ Mp Y (rs ι τ _ _)) =
      gToCyl Y b τ hb m ≫ Mp Y (sharpDiagramRestriction ι b) := by
  apply (flatMapOverEquiv _ _ Y).injective
  apply Subtype.ext
  rw [gToCyl_eq, flatMapOverEquiv_comp_precomp, flatMapOverEquiv_comp_precomp, gToCyl_eq,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (mReord_restrict ι T)

theorem rs_hV (i : Fin 3) (hi : (standardTriangleVertex i ▷ L) ≫ τ = snd _ _ ≫ b)
    (hi' : (standardTriangleVertex i ▷ L') ≫ rτ ι τ = snd _ _ ≫ ι ≫ b) :
    rs ι τ _ _ ≫ hV b τ i hi = hV (ι ≫ b) (rτ ι τ) i hi' ≫ sharpDiagramRestriction ι b := by
  apply Over.OverMorphism.ext
  apply MarkedSSet.hom_ext
  change (flat.obj P ◁ sharp.map ι).hom ≫ snd _ _ = snd _ _ ≫ (sharp.map ι).hom
  rw [whiskerLeft_hom]
  exact whiskerLeft_snd _ _

variable (x y : (flatMapOver (sharpDiagram b) Y : SSet.{u}) _⦋0⦌)
  (u : P ⟶ (flatMapOver (Vx τ 0) Y : SSet.{u})) (v : P ⟶ (flatMapOver (Vx τ 1) Y : SSet.{u}))
  (hu : u = SSet.yonedaEquiv.symm x ≫ Mp Y (hV b τ 0 (hbv0 b τ hb)))
  (hv : v = SSet.yonedaEquiv.symm y ≫ Mp Y (hV b τ 1 (hbv1 b τ hb)))

theorem restrict_vertex_cond (i : Fin 3) (hi : (standardTriangleVertex i ▷ L) ≫ τ = snd _ _ ≫ b)
    (hi' : (standardTriangleVertex i ▷ L') ≫ rτ ι τ = snd _ _ ≫ ι ≫ b)
    (w : (flatMapOver (sharpDiagram b) Y : SSet.{u}) _⦋0⦌) :
    (SSet.yonedaEquiv.symm w ≫ Mp Y (hV b τ i hi)) ≫ Mp Y (rs ι τ _ _) =
      SSet.yonedaEquiv.symm ((Mp Y (sharpDiagramRestriction ι b)).app _ w) ≫
        Mp Y (hV (ι ≫ b) (rτ ι τ) i hi') := by
  rw [Category.assoc, ← Mp_comp, rs_hV, Mp_comp, ← Category.assoc, SSet.yonedaEquiv_symm_comp]

theorem restrict_hu_Γ (x₀ : (flatMapOver (sharpDiagram b) Y : SSet.{u}) _⦋0⦌)
    (u₀ : P ⟶ (flatMapOver (Vx τ 0) Y : SSet.{u}))
    (hu₀ : u₀ = SSet.yonedaEquiv.symm x₀ ≫ Mp Y (hV b τ 0 (hbv0 b τ hb))) :
    ru Y ι τ u₀ = SSet.yonedaEquiv.symm ((Mp Y (sharpDiagramRestriction ι b)).app _ x₀) ≫
      Mp Y (hV (ι ≫ b) (rτ ι τ) 0 (hbv0 (ι ≫ b) (rτ ι τ) (hb_restrict b τ hb ι))) := by
  rw [hu₀]
  exact restrict_vertex_cond Y b τ ι 0 _ _ x₀

theorem restrict_hv_Γ (α : P ⟶ (flatMapOver (E12 τ) Y : SSet.{u}))
    (hv : α ≫ Mp Y (e12₁ τ) = SSet.yonedaEquiv.symm y ≫ Mp Y (hV b τ 1 (hbv1 b τ hb))) :
    rα Y ι τ α ≫ Mp Y (e12₁ (rτ ι τ)) =
      SSet.yonedaEquiv.symm ((Mp Y (sharpDiagramRestriction ι b)).app _ y) ≫
        Mp Y (hV (ι ≫ b) (rτ ι τ) 1 (hbv1 (ι ≫ b) (rτ ι τ) (hb_restrict b τ hb ι))) := by
  change (α ≫ Mp Y (rs ι τ _ _)) ≫ Mp Y (e12₁ (rτ ι τ)) = _
  rw [Category.assoc, show Mp Y (rs ι τ _ _) ≫ Mp Y (e12₁ (rτ ι τ)) =
    Mp Y (e12₁ τ) ≫ Mp Y (rs ι τ _ _) from Mp_rs_shM Y ι τ _ _, ← Category.assoc, hv]
  exact restrict_vertex_cond Y b τ ι 1 _ _ y

/-- **Restriction of the `{0,1}`-edge fiber is the induced map of cylinder mapping spaces.** -/
theorem resΓ_gammaIso (α : P ⟶ (flatMapOver (E12 τ) Y : SSet.{u}))
    (hv : α ≫ Mp Y (e12₁ τ) = SSet.yonedaEquiv.symm y ≫ Mp Y (hV b τ 1 (hbv1 b τ hb))) :
    resΓ Y ι τ u α ≫ (gammaIso Y (ι ≫ b) (rτ ι τ) (hb_restrict b τ hb ι)
        ((Mp Y (sharpDiagramRestriction ι b)).app _ x)
        ((Mp Y (sharpDiagramRestriction ι b)).app _ y) (ru Y ι τ u)
        (rα Y ι τ α ≫ Mp Y (e12₁ (rτ ι τ)))
        (restrict_hu_Γ Y b τ hb ι x u hu) (restrict_hv_Γ Y b τ hb ι y α hv)).hom =
      (gammaIso Y b τ hb x y u (α ≫ Mp Y (e12₁ τ)) hu hv).hom ≫
        LeanFormalizations.Quasicategories.cylinderMappingFiberMap
          (Mp Y (sharpDiagramRestriction ι b)) x y := by
  apply (cylinderMappingFiberHomEquiv _ _).injective
  apply Subtype.ext
  rw [LeanFormalizations.Quasicategories.cylinderMappingFiberMap_homEquiv, gammaIso_hom_val,
    cylinderMappingFiberHomEquiv_naturality, gammaIso_hom_val, ← gToCyl_comp,
    ← gToCyl_restrict]
  congr 1
  simp [resΓ]

/-- On the `{0,1}`-edge fibers, restriction along `ι` is a homotopy equivalence exactly when the
induced map of cylinder mapping spaces is. Both fibers are Kan complexes. -/
theorem resΓ_pack [(flatMapOver (sharpDiagram b) Y : SSet.{u}).Quasicategory]
    [(flatMapOver (sharpDiagram (ι ≫ b)) Y : SSet.{u}).Quasicategory]
    (hu : u = SSet.yonedaEquiv.symm x ≫ Mp Y (hV b τ 0 (hbv0 b τ hb)))
    (α : P ⟶ (flatMapOver (E12 τ) Y : SSet.{u}))
    (hv : α ≫ Mp Y (e12₁ τ) = SSet.yonedaEquiv.symm y ≫ Mp Y (hV b τ 1 (hbv1 b τ hb))) :
    (fibΓ Y τ u α).KanComplex ∧ (fibΓ Y (rτ ι τ) (ru Y ι τ u) (rα Y ι τ α)).KanComplex ∧
      (HasSimplicialHomotopyInverse (resΓ Y ι τ u α) ↔
        HasSimplicialHomotopyInverse (LeanFormalizations.Quasicategories.cylinderMappingFiberMap
          (Mp Y (sharpDiagramRestriction ι b)) x y)) := by
  have := LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex x y
  have := LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex
    ((Mp Y (sharpDiagramRestriction ι b)).app _ x) ((Mp Y (sharpDiagramRestriction ι b)).app _ y)
  have h1 : (fibΓ Y τ u α).KanComplex :=
    kanComplex_of_iso (gammaIso Y b τ hb x y u (α ≫ Mp Y (e12₁ τ)) hu hv)
  have h2 : (fibΓ Y (rτ ι τ) (ru Y ι τ u) (rα Y ι τ α)).KanComplex :=
    kanComplex_of_iso (gammaIso Y (ι ≫ b) (rτ ι τ) (hb_restrict b τ hb ι) _ _ _ _
      (restrict_hu_Γ Y b τ hb ι x u hu) (restrict_hv_Γ Y b τ hb ι y α hv))
  refine ⟨h1, h2, ?_⟩
  exact CartesianConeTransport.hasSimplicialHomotopyInverse_square_iff _ _ _ _
    (resΓ_gammaIso Y b τ hb ι x y u hu α hv) (hasSimplicialHomotopyInverse_iso_hom _)
    (hasSimplicialHomotopyInverse_iso_hom _)

end Naturality

end Gamma

section Fside

open MarkedSSet CartesianConeTransport

local notation "tP" => SSet.stdSimplex.isTerminalObj₀.from

/-- The constant map at the vertex `j` of `Δ¹`. -/
abbrev intervalConst (A : SSet.{u}) (j : Fin 2) : A ⟶ Δ[1] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)

theorem eq_slice {A T L : SSet.{u}} (j : Fin 2) (a : A ⟶ T ⊗ ((Δ[1] : SSet.{u}) ⊗ L))
    (ha : a ≫ snd _ _ ≫ fst _ _ = intervalConst A j) :
    a = lift (a ≫ fst _ _) (lift (tP A) (a ≫ snd _ _ ≫ snd _ _)) ≫
      (T ◁ (intervalConst P j ▷ L)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerLeft_snd_assoc, whiskerRight_fst, SSet.comp_const, ha]
    · simp

/-- The reordering `(L × T) × Δ¹ ⟶ T × (Δ¹ × L)`. -/
abbrev cr (L T : SSet.{u}) : (L ⊗ T) ⊗ (Δ[1] : SSet.{u}) ⟶ T ⊗ ((Δ[1] : SSet.{u}) ⊗ L) :=
  lift (fst _ _ ≫ snd _ _) (lift (snd _ _) (fst _ _ ≫ fst _ _))

/-- The reordering `T × (Δ¹ × L) ⟶ (L × T) × Δ¹`. -/
abbrev cr' (L T : SSet.{u}) : T ⊗ ((Δ[1] : SSet.{u}) ⊗ L) ⟶ (L ⊗ T) ⊗ (Δ[1] : SSet.{u}) :=
  lift (lift (snd _ _ ≫ snd _ _) (fst _ _)) (snd _ _ ≫ fst _ _)

theorem cr_cr' (L T : SSet.{u}) : cr L T ≫ cr' L T = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp

theorem cr'_cr (L T : SSet.{u}) : cr' L T ≫ cr L T = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The reordering `T × (Δ⁰ × L) ⟶ L × T`. -/
abbrev sw' (L T : SSet.{u}) : T ⊗ (P ⊗ L) ⟶ L ⊗ T := lift (snd _ _ ≫ snd _ _) (fst _ _)

theorem slice0_cr' (L T : SSet.{u}) :
    (T ◁ (intervalConst P 0 ▷ L)) ≫ cr' L T = sw' L T ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀_fst]
  · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, whiskerRight_fst, SSet.ι₀_snd,
      SSet.comp_const]

theorem slice1_cr' (L T : SSet.{u}) :
    (T ◁ (intervalConst P 1 ▷ L)) ≫ cr' L T = sw' L T ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁_fst]
  · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, whiskerRight_fst, SSet.ι₁_snd,
      SSet.comp_const]

theorem δ1_cst : (SSet.stdSimplex.δ 1 : P ⟶ Δ[1]) = intervalConst P 0 :=
  SSet.stdSimplex.δ_one_eq_const
theorem δ0_cst : (SSet.stdSimplex.δ 0 : P ⟶ Δ[1]) = intervalConst P 1 :=
  SSet.stdSimplex.δ_zero_eq_const

theorem vtx1_cases (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    v = SSet.stdSimplex.obj₀Equiv.symm 0 ∨ v = SSet.stdSimplex.obj₀Equiv.symm 1 := by
  rw [← Equiv.symm_apply_apply SSet.stdSimplex.obj₀Equiv v]
  generalize SSet.stdSimplex.obj₀Equiv v = i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The reordering `L × T ⟶ T × (Δ⁰ × L)`. -/
abbrev sw (L T : SSet.{u}) : L ⊗ T ⟶ T ⊗ (P ⊗ L) := lift (snd _ _) (lift (tP _) (fst _ _))

theorem ι0_cr (L T : SSet.{u}) : SSet.ι₀ ≫ cr L T = sw L T ≫ (T ◁ (intervalConst P 0 ▷ L)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_snd, lift_fst, whiskerLeft_snd_assoc, whiskerRight_fst,
        SSet.ι₀_snd, SSet.comp_const]
    · simp

theorem ι1_cr (L T : SSet.{u}) : SSet.ι₁ ≫ cr L T = sw L T ≫ (T ◁ (intervalConst P 1 ▷ L)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_snd, lift_fst, whiskerLeft_snd_assoc, whiskerRight_fst,
        SSet.ι₁_snd, SSet.comp_const]
    · simp

variable {K X : SSet.{u}} (p : X ⟶ simplicialJoin K P) (hp : IsCartesianFibration p)

/-- Points of the fat undercategory fiber over a vertex are fat cones with that vertex. -/
@[expose] def fatFiberPoints {L : SSet.{u}} (β : L ⟶ X) (x : X _⦋0⦌) (T : SSet.{u}) :
    (T ⟶ fatUndercategoryFiber β (SSet.const x)) ≃
      {f : fatJoin L T ⟶ X // fatJoinInl L T ≫ f = β ∧ fatJoinInr L T ≫ f = SSet.const x} where
  toFun g := ⟨(fatUndercategoryHomEquiv β T (g ≫ pullback.fst _ _)).val,
    (fatUndercategoryHomEquiv β T (g ≫ pullback.fst _ _)).property, by
      rw [← fatUndercategoryProjection_homEquiv, Category.assoc, pullback.condition,
        ← Category.assoc, SSet.comp_const]⟩
  invFun f := pullback.lift ((fatUndercategoryHomEquiv β T).symm ⟨f.val, f.property.1⟩)
    (tP T) (by
      rw [fatUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, f.property.2,
        SSet.comp_const])
  left_inv g := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply (fatUndercategoryHomEquiv β T).injective
      rw [Equiv.apply_symm_apply]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv f := by
    apply Subtype.ext
    dsimp only
    rw [pullback.lift_fst, Equiv.apply_symm_apply]

theorem fatFiberPoints_naturality {L : SSet.{u}} (β : L ⟶ X) (x : X _⦋0⦌)
    {T U : SSet.{u}} (k : T ⟶ U) (f : U ⟶ fatUndercategoryFiber β (SSet.const x)) :
    (fatFiberPoints β x T (k ≫ f)).val = fatJoin.map (𝟙 L) k ≫ (fatFiberPoints β x U f).val := by
  change (fatUndercategoryHomEquiv β T ((k ≫ f) ≫ pullback.fst _ _)).val = _
  rw [Category.assoc, fatUndercategoryHomEquiv_naturality]
  rfl

/-- The marked fibration `X♮ ⟶ (K ⋆ Δ⁰)♯`. -/
abbrev Yn : MarkedSSetOver (simplicialJoin K P) := Over.mk (naturalHom p hp)

variable {L : SSet.{u}} (τ : (Δ[2] : SSet.{u}) ⊗ L ⟶ simplicialJoin K P)

/-- A map into the `{0,2}`-edge mapping space, as a map `T × Δ¹ × L ⟶ X`. -/
@[expose] def uncurryEdge02Map {T : SSet.{u}} (m : T ⟶ (flatMapOver (E02 τ) (Yn p hp) : SSet.{u})) :
    T ⊗ ((Δ[1] : SSet.{u}) ⊗ L) ⟶ X :=
  (flatMapOverEquiv T (E02 τ) (Yn p hp) m).1.hom

/-- A map into a vertex mapping space, as a map `Δ⁰ × L ⟶ X`. -/
@[expose] def uncurryVertexMap (i : Fin 3) (u : P ⟶ (flatMapOver (Vx τ i) (Yn p hp) : SSet.{u})) :
    P ⊗ (P ⊗ L) ⟶ X :=
  (flatMapOverEquiv P (Vx τ i) (Yn p hp) u).1.hom

variable (β : L ⟶ X) (x : X _⦋0⦌)

theorem cond0 {T : SSet.{u}} (m : T ⟶ (flatMapOver (E02 τ) (Yn p hp) : SSet.{u}))
    (u : P ⟶ (flatMapOver (Vx τ 0) (Yn p hp) : SSet.{u}))
    (hu : uncurryVertexMap p hp τ 0 u = snd _ _ ≫ snd _ _ ≫ β) :
    m ≫ Mp (Yn p hp) (e02₀ τ) = tP T ≫ u ↔
      (T ◁ (intervalConst P 0 ▷ L)) ≫ uncurryEdge02Map p hp τ m = snd _ _ ≫ snd _ _ ≫ β := by
  rw [edge_cond (Yn p hp) τ _ m u, ← δ1_cst]
  change _ = (tP T ▷ (P ⊗ L)) ≫ uncurryVertexMap p hp τ 0 u ↔ _
  rw [hu, whiskerRight_snd_assoc]
  rfl

theorem cond2 {T : SSet.{u}} (m : T ⟶ (flatMapOver (E02 τ) (Yn p hp) : SSet.{u}))
    (w : P ⟶ (flatMapOver (Vx τ 2) (Yn p hp) : SSet.{u}))
    (hw : uncurryVertexMap p hp τ 2 w = SSet.const x) :
    m ≫ Mp (Yn p hp) (e02₂ τ) = tP T ≫ w ↔
      (T ◁ (intervalConst P 1 ▷ L)) ≫ uncurryEdge02Map p hp τ m = SSet.const x := by
  rw [edge_cond (Yn p hp) τ _ m w, ← δ0_cst]
  change _ = (tP T ▷ (P ⊗ L)) ≫ uncurryVertexMap p hp τ 2 w ↔ _
  rw [hw, SSet.comp_const]
  rfl

/-- From the `{0,2}`-edge mapping space to fat cones. -/
@[expose] def fatOfF {T : SSet.{u}} (m : T ⟶ (flatMapOver (E02 τ) (Yn p hp) : SSet.{u}))
    (h₀ : (T ◁ (intervalConst P 0 ▷ L)) ≫ uncurryEdge02Map p hp τ m = snd _ _ ≫ snd _ _ ≫ β)
    (h₁ : (T ◁ (intervalConst P 1 ▷ L)) ≫ uncurryEdge02Map p hp τ m = SSet.const x) :
    fatJoin L T ⟶ X :=
  fatJoin.desc β (cr L T ≫ uncurryEdge02Map p hp τ m) (SSet.const x)
    (by rw [← Category.assoc, ι0_cr, Category.assoc, h₀]; simp)
    (by rw [← Category.assoc, ι1_cr, Category.assoc, h₁, SSet.comp_const, SSet.comp_const])

variable (h0 : (standardTriangleVertex 0 ▷ L) ≫ τ = snd _ _ ≫ β ≫ p)
  (h2 : (standardTriangleVertex 2 ▷ L) ≫ τ = tP _ ≫ simplicialJoinInr K P)
  (hx : (SSet.const x : P ⟶ X) ≫ p = simplicialJoinInr K P)
  (hβ : ∀ e : (Δ[1] : SSet.{u}) ⟶ L, IsCartesianEdge p (e ≫ β))

@[reassoc]
theorem cyl_slice0 {T : SSet.{u}} (f : fatJoin L T ⟶ X) (hf : fatJoinInl L T ≫ f = β) :
    (T ◁ (intervalConst P 0 ▷ L)) ≫ cr' L T ≫ fatJoinCylinder L T ≫ f = snd _ _ ≫ snd _ _ ≫ β := by
  rw [← Category.assoc, slice0_cr', Category.assoc, ι₀_fatJoinCylinder_assoc, hf]
  simp

@[reassoc]
theorem cyl_slice1 {T : SSet.{u}} (f : fatJoin L T ⟶ X)
    (hf : fatJoinInr L T ≫ f = SSet.const x) :
    (T ◁ (intervalConst P 1 ▷ L)) ≫ cr' L T ≫ fatJoinCylinder L T ≫ f = SSet.const x := by
  rw [← Category.assoc, slice1_cr', Category.assoc, ι₁_fatJoinCylinder_assoc, hf,
    SSet.comp_const, SSet.comp_const]

include hp hβ in
theorem cyl_marked {T : SSet.{u}} (f : fatJoin L T ⟶ X) (hf : fatJoinInl L T ≫ f = β)
    (hf' : fatJoinInr L T ≫ f = SSet.const x) {e : (Δ[1] : SSet.{u}) ⟶ T ⊗ ((Δ[1] : SSet.{u}) ⊗ L)}
    (he : (e ≫ snd _ _) ≫ fst _ _ ∈ Set.range SSet.const) :
    IsCartesianEdge p (e ≫ cr' L T ≫ fatJoinCylinder L T ≫ f) := by
  obtain ⟨v, hv⟩ := he
  rcases vtx1_cases v with rfl | rfl
  · rw [eq_slice 0 e (by rw [← Category.assoc, ← hv]), Category.assoc, cyl_slice0 β f hf,
      ← Category.assoc, ← Category.assoc]
    exact hβ _
  · rw [eq_slice 1 e (by rw [← Category.assoc, ← hv]), Category.assoc, cyl_slice1 x f hf',
      SSet.comp_const]
    exact hp.isCartesianEdge_const x

include h0 h2 hx in
theorem cyl_over {T : SSet.{u}} (f : fatJoin L T ⟶ X) (hf : fatJoinInl L T ≫ f = β)
    (hf' : fatJoinInr L T ≫ f = SSet.const x) :
    (cr' L T ≫ fatJoinCylinder L T ≫ f) ≫ p =
      snd _ _ ≫ (SSet.stdSimplex.δ 1 ▷ L) ≫ τ := by
  have hv0 : (intervalConst P 0 ▷ L) ≫ (SSet.stdSimplex.δ 1 ▷ L) ≫ τ =
      (standardTriangleVertex 0 ▷ L) ≫ τ := by
    rw [← δ1_cst, ← Category.assoc, ← comp_whiskerRight,
      δ_comp_δ_vtx (i := 1) (j := 1) (k := 0) (by decide)]
  have hv2 : (intervalConst P 1 ▷ L) ≫ (SSet.stdSimplex.δ 1 ▷ L) ≫ τ =
      (standardTriangleVertex 2 ▷ L) ≫ τ := by
    rw [← δ0_cst, ← Category.assoc, ← comp_whiskerRight,
      δ_comp_δ_vtx (i := 0) (j := 1) (k := 2) (by decide)]
  refine rightCone_hom_ext (snd _ _ ≫ fst _ _) (fun k a ha ↦ ?_) (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · rw [eq_slice 0 a ha]
    simp only [Category.assoc]
    rw [cyl_slice0_assoc β f hf, whiskerLeft_snd_assoc, hv0, h0]
  · rw [eq_slice 1 v hv]
    simp only [Category.assoc]
    rw [cyl_slice1_assoc x f hf', ← Category.assoc, SSet.comp_const, hx]
  · rw [eq_slice 1 v hv]
    simp only [Category.assoc]
    rw [whiskerLeft_snd_assoc, hv2, h2]
    simp only [← Category.assoc]
    exact (congrArg (· ≫ simplicialJoinInr K P)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _)

include h0 h2 hx hβ in
/-- From fat cones to the `{0,2}`-edge mapping space. -/
@[expose] def fOfFat {T : SSet.{u}}
    (f : {f : fatJoin L T ⟶ X // fatJoinInl L T ≫ f = β ∧ fatJoinInr L T ≫ f = SSet.const x}) :
    T ⟶ (flatMapOver (E02 τ) (Yn p hp) : SSet.{u}) :=
  (flatMapOverEquiv T (E02 τ) (Yn p hp)).symm
    ⟨{ hom := cr' L T ≫ fatJoinCylinder L T ≫ f.1
       map_mem := fun {_} he ↦ cyl_marked p hp β x hβ f.1 f.2.1 f.2.2 he.2.1 },
      MarkedSSet.hom_ext (cyl_over p τ β x h0 h2 hx f.1 f.2.1 f.2.2)⟩

theorem uncurryEdge02Map_fOfFat {T : SSet.{u}}
    (f : {f : fatJoin L T ⟶ X // fatJoinInl L T ≫ f = β ∧ fatJoinInr L T ≫ f = SSet.const x}) :
    uncurryEdge02Map p hp τ (fOfFat p hp τ β x h0 h2 hx hβ f) =
      cr' L T ≫ fatJoinCylinder L T ≫ f.1 := by
  rw [uncurryEdge02Map, fOfFat, Equiv.apply_symm_apply]
  rfl

theorem uncurryEdge02Map_comp {T U : SSet.{u}} (k : T ⟶ U)
    (m : U ⟶ (flatMapOver (E02 τ) (Yn p hp) : SSet.{u})) :
    uncurryEdge02Map p hp τ (k ≫ m) = (k ▷ _) ≫ uncurryEdge02Map p hp τ m := by
  unfold uncurryEdge02Map
  rw [flatMapOverEquiv_comp_parameter]
  rfl

theorem uncurryEdge02Map_inj {T : SSet.{u}} {m m' : T ⟶ (flatMapOver (E02 τ) (Yn p hp) : SSet.{u})}
    (h : uncurryEdge02Map p hp τ m = uncurryEdge02Map p hp τ m') : m = m' := by
  apply (flatMapOverEquiv T (E02 τ) (Yn p hp)).injective
  apply Subtype.ext
  exact MarkedSSet.hom_ext h

variable (u : P ⟶ (flatMapOver (Vx τ 0) (Yn p hp) : SSet.{u}))
  (w : P ⟶ (flatMapOver (Vx τ 2) (Yn p hp) : SSet.{u}))
  (hu : uncurryVertexMap p hp τ 0 u = snd _ _ ≫ snd _ _ ≫ β)
  (hw : uncurryVertexMap p hp τ 2 w = SSet.const x)

/-- Points of the `{0,2}`-edge fiber are fat cones. -/
@[expose] def fSub (T : SSet.{u}) :
    {m : T ⟶ (flatMapOver (E02 τ) (Yn p hp) : SSet.{u}) //
      m ≫ Mp (Yn p hp) (e02₀ τ) = tP T ≫ u ∧ m ≫ Mp (Yn p hp) (e02₂ τ) = tP T ≫ w} ≃
    {f : fatJoin L T ⟶ X // fatJoinInl L T ≫ f = β ∧ fatJoinInr L T ≫ f = SSet.const x} where
  toFun m := ⟨fatOfF p hp τ β x m.1 ((cond0 p hp τ β m.1 u hu).1 m.2.1)
      ((cond2 p hp τ x m.1 w hw).1 m.2.2), fatJoin.inl_desc _ _ _ _ _, fatJoin.inr_desc _ _ _ _ _⟩
  invFun f := ⟨fOfFat p hp τ β x h0 h2 hx hβ f,
    (cond0 p hp τ β _ u hu).2 (by rw [uncurryEdge02Map_fOfFat]; exact cyl_slice0 β f.1 f.2.1),
    (cond2 p hp τ x _ w hw).2 (by rw [uncurryEdge02Map_fOfFat]; exact cyl_slice1 x f.1 f.2.2)⟩
  left_inv m := by
    apply Subtype.ext
    apply uncurryEdge02Map_inj
    rw [uncurryEdge02Map_fOfFat]
    simp only [fatOfF, fatJoin.cylinder_desc]
    rw [← Category.assoc, cr'_cr, Category.id_comp]
  right_inv f := by
    apply Subtype.ext
    apply fatJoin.hom_ext
    · simp only [fatOfF, fatJoin.inl_desc]
      exact f.2.1.symm
    · simp only [fatOfF, fatJoin.cylinder_desc]
      rw [uncurryEdge02Map_fOfFat, ← Category.assoc, cr_cr', Category.id_comp]
    · simp only [fatOfF, fatJoin.inr_desc]
      exact f.2.2.symm

/-- Points of the `{0,2}`-edge fiber are points of the fat undercategory fiber. -/
@[expose] def fEquiv (T : SSet.{u}) :
    (T ⟶ pullback (lift (Mp (Yn p hp) (e02₀ τ)) (Mp (Yn p hp) (e02₂ τ))) (lift u w)) ≃
      (T ⟶ fatUndercategoryFiber β (SSet.const x)) :=
  (pbPoints _ _ u w T).trans ((fSub p hp τ β x h0 h2 hx hβ u w hu hw T).trans
    (fatFiberPoints β x T).symm)

theorem fEquiv_val {T : SSet.{u}}
    (g : T ⟶ pullback (lift (Mp (Yn p hp) (e02₀ τ)) (Mp (Yn p hp) (e02₂ τ))) (lift u w)) :
    (fatFiberPoints β x T (fEquiv p hp τ β x h0 h2 hx hβ u w hu hw T g)).1 =
      fatOfF p hp τ β x (g ≫ pullback.fst _ _)
        ((cond0 p hp τ β _ u hu).1 (pbPoints _ _ u w T g).2.1)
        ((cond2 p hp τ x _ w hw).1 (pbPoints _ _ u w T g).2.2) := by
  unfold fEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem fatOfF_comp {T U : SSet.{u}} (k : T ⟶ U)
    (m : U ⟶ (flatMapOver (E02 τ) (Yn p hp) : SSet.{u})) (h₀ h₁ h₀' h₁') :
    fatOfF p hp τ β x (k ≫ m) h₀' h₁' = fatJoin.map (𝟙 L) k ≫ fatOfF p hp τ β x m h₀ h₁ := by
  apply fatJoin.hom_ext
  · simp [fatOfF]
  · simp only [fatOfF, fatJoin.cylinder_desc, fatJoin.cylinder_map_assoc]
    rw [uncurryEdge02Map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
  · simp [fatOfF]

theorem fEquiv_comp {T U : SSet.{u}} (k : T ⟶ U)
    (g : U ⟶ pullback (lift (Mp (Yn p hp) (e02₀ τ)) (Mp (Yn p hp) (e02₂ τ))) (lift u w)) :
    fEquiv p hp τ β x h0 h2 hx hβ u w hu hw T (k ≫ g) =
      k ≫ fEquiv p hp τ β x h0 h2 hx hβ u w hu hw U g := by
  apply (fatFiberPoints β x T).injective
  apply Subtype.ext
  rw [fatFiberPoints_naturality, fEquiv_val, fEquiv_val]
  simp only [Category.assoc]
  exact fatOfF_comp p hp τ β x k _ _ _ _ _

/-- **The `{0,2}`-edge fiber is the fat undercategory fiber** `X^{β/} ×_X {x}`. -/
@[expose] def fIso :
    pullback (lift (Mp (Yn p hp) (e02₀ τ)) (Mp (Yn p hp) (e02₂ τ))) (lift u w) ≅
      fatUndercategoryFiber β (SSet.const x) :=
  isoOfPoints (fEquiv p hp τ β x h0 h2 hx hβ u w hu hw)
    (fEquiv_comp p hp τ β x h0 h2 hx hβ u w hu hw)

section Restriction

variable {L' : SSet.{u}} (ι : L' ⟶ L)

/-- Restriction of fat undercategory fibers along `ι : L' ⟶ L`. -/
@[expose] def fatRestrict : fatUndercategoryFiber β (SSet.const x) ⟶
    fatUndercategoryFiber (ι ≫ β) (SSet.const x) :=
  pullback.lift (pullback.fst _ _ ≫ fatUndercategoryChange β ι (𝟙 X) (by simp))
    (pullback.snd _ _) (by
      rw [Category.assoc, fatUndercategoryChange_projection, Category.comp_id, pullback.condition])

theorem fatFiberPoints_restrict {T : SSet.{u}} (g : T ⟶ fatUndercategoryFiber β (SSet.const x)) :
    (fatFiberPoints (ι ≫ β) x T (g ≫ fatRestrict β x ι)).1 =
      fatJoin.map ι (𝟙 T) ≫ (fatFiberPoints β x T g).1 := by
  change (fatUndercategoryHomEquiv (ι ≫ β) T ((g ≫ fatRestrict β x ι) ≫ pullback.fst _ _)).val = _
  rw [Category.assoc, fatRestrict, pullback.lift_fst, ← Category.assoc,
    fatUndercategoryHomEquiv_change, Category.comp_id]
  rfl

/-- The strict and fat restrictions agree along the comparison of HTT Corollary 4.2.1.7. -/
theorem fatRestrict_comparison :
    simplicialUndercategoryFiberRestrict β ι (SSet.const x) ≫
        fatUndercategoryFiberComparison (ι ≫ β) (SSet.const x) =
      fatUndercategoryFiberComparison β (SSet.const x) ≫ fatRestrict β x ι := by
  apply pullback.hom_ext
  · rw [Category.assoc, fatUndercategoryFiberComparison_fst, Category.assoc, fatRestrict,
      pullback.lift_fst, simplicialUndercategoryFiberChange_fst_assoc,
      fatUndercategoryFiberComparison_fst_assoc, fatUndercategoryComparison_change]
  · rw [Category.assoc, fatUndercategoryFiberComparison_snd, Category.assoc, fatRestrict,
      pullback.lift_snd, simplicialUndercategoryFiberChange_snd,
      fatUndercategoryFiberComparison_snd]

theorem uncurryEdge02Map_restrict {T : SSet.{u}}
    (m : T ⟶ (flatMapOver (E02 τ) (Yn p hp) : SSet.{u})) :
    uncurryEdge02Map p hp (rτ ι τ) (m ≫ Mp (Yn p hp) (rs ι τ _ _)) =
      (T ◁ ((Δ[1] : SSet.{u}) ◁ ι)) ≫ uncurryEdge02Map p hp τ m := by
  unfold uncurryEdge02Map
  rw [flatMapOverEquiv_comp_precomp]
  rfl

theorem uncurryVertexMap_restrict (i : Fin 3)
    (v : P ⟶ (flatMapOver (Vx τ i) (Yn p hp) : SSet.{u})) :
    uncurryVertexMap p hp (rτ ι τ) i (v ≫ Mp (Yn p hp) (rs ι τ _ _)) =
      (P ◁ (P ◁ ι)) ≫ uncurryVertexMap p hp τ i v := by
  unfold uncurryVertexMap
  rw [flatMapOverEquiv_comp_precomp]
  rfl

theorem fatOfF_restrict {T : SSet.{u}} (m : T ⟶ (flatMapOver (E02 τ) (Yn p hp) : SSet.{u}))
    (m' : T ⟶ (flatMapOver (E02 (rτ ι τ)) (Yn p hp) : SSet.{u}))
    (hm : m' = m ≫ Mp (Yn p hp) (rs ι τ _ _)) (h₀ h₁ h₀' h₁') :
    fatOfF p hp (rτ ι τ) (ι ≫ β) x m' h₀' h₁' =
      fatJoin.map ι (𝟙 T) ≫ fatOfF p hp τ β x m h₀ h₁ := by
  subst hm
  apply fatJoin.hom_ext
  · simp [fatOfF]
  · simp only [fatOfF, fatJoin.cylinder_desc, fatJoin.cylinder_map_assoc]
    rw [uncurryEdge02Map_restrict, ← Category.assoc, ← Category.assoc]
    congr 1
  · simp [fatOfF]

theorem fatOfF_congr {T : SSet.{u}} {m m' : T ⟶ (flatMapOver (E02 τ) (Yn p hp) : SSet.{u})}
    (hm : m = m') (h₀ h₁ h₀' h₁') :
    fatOfF p hp τ β x m h₀ h₁ = fatOfF p hp τ β x m' h₀' h₁' := by
  subst hm
  rfl

include h0 in
theorem restrict_h0 : (standardTriangleVertex 0 ▷ L') ≫ rτ ι τ = snd _ _ ≫ (ι ≫ β) ≫ p := by
  rw [rτ, ← Category.assoc, ← whisker_exchange, Category.assoc, h0, whiskerLeft_snd_assoc,
    Category.assoc]

include h2 in
theorem restrict_h2 : (standardTriangleVertex 2 ▷ L') ≫ rτ ι τ = tP _ ≫ simplicialJoinInr K P := by
  rw [rτ, ← Category.assoc, ← whisker_exchange, Category.assoc, h2, ← Category.assoc,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (tP _)]

include hβ in
theorem restrict_hβ : ∀ e : (Δ[1] : SSet.{u}) ⟶ L', IsCartesianEdge p (e ≫ ι ≫ β) :=
  fun e ↦ by rw [← Category.assoc]; exact hβ _

include hu in
theorem restrict_hu :
    uncurryVertexMap p hp (rτ ι τ) 0 (u ≫ Mp (Yn p hp) (rs ι τ _ _)) =
      snd _ _ ≫ snd _ _ ≫ ι ≫ β := by
  rw [uncurryVertexMap_restrict, hu, whiskerLeft_snd_assoc, whiskerLeft_snd_assoc]

include hw in
theorem restrict_hw :
    uncurryVertexMap p hp (rτ ι τ) 2 (w ≫ Mp (Yn p hp) (rs ι τ _ _)) = SSet.const x := by
  rw [uncurryVertexMap_restrict, hw, SSet.comp_const]

theorem fIso_hom_val (h₀ h₁) :
    (fatFiberPoints β x _ (fIso p hp τ β x h0 h2 hx hβ u w hu hw).hom).1 =
      fatOfF p hp τ β x (pullback.fst _ _) h₀ h₁ := by
  change (fatFiberPoints β x _ (fEquiv p hp τ β x h0 h2 hx hβ u w hu hw _ (𝟙 _))).1 = _
  rw [fEquiv_val]
  exact fatOfF_congr p hp τ β x (Category.id_comp _) _ _ _ _

theorem restrict_hw_α (α : P ⟶ (flatMapOver (E12 τ) (Yn p hp) : SSet.{u}))
    (hw : uncurryVertexMap p hp τ 2 (α ≫ Mp (Yn p hp) (e12₂ τ)) = SSet.const x) :
    uncurryVertexMap p hp (rτ ι τ) 2 (rα (Yn p hp) ι τ α ≫ Mp (Yn p hp) (e12₂ (rτ ι τ))) =
      SSet.const x := by
  change uncurryVertexMap p hp (rτ ι τ) 2 ((α ≫ Mp (Yn p hp) (rs ι τ _ _)) ≫
    Mp (Yn p hp) (e12₂ (rτ ι τ))) = _
  rw [Category.assoc, show Mp (Yn p hp) (rs ι τ _ _) ≫ Mp (Yn p hp) (e12₂ (rτ ι τ)) =
    Mp (Yn p hp) (e12₂ τ) ≫ Mp (Yn p hp) (rs ι τ _ _) from Mp_rs_shM _ ι τ _ _,
    ← Category.assoc]
  exact restrict_hw p hp τ x _ hw ι

/-- **Restriction of the `{0,2}`-edge fiber is restriction of fat undercategory fibers.** -/
theorem resF_fIso (α : P ⟶ (flatMapOver (E12 τ) (Yn p hp) : SSet.{u}))
    (hw : uncurryVertexMap p hp τ 2 (α ≫ Mp (Yn p hp) (e12₂ τ)) = SSet.const x) :
    resF (Yn p hp) ι τ u α ≫
        (fIso p hp (rτ ι τ) (ι ≫ β) x (restrict_h0 p τ β h0 ι) (restrict_h2 τ h2 ι) hx
          (restrict_hβ p β hβ ι) (ru (Yn p hp) ι τ u) (rα (Yn p hp) ι τ α ≫
            Mp (Yn p hp) (e12₂ (rτ ι τ))) (restrict_hu p hp τ β u hu ι)
            (restrict_hw_α p hp τ x ι α hw)).hom =
      (fIso p hp τ β x h0 h2 hx hβ u (α ≫ Mp (Yn p hp) (e12₂ τ)) hu hw).hom ≫
        fatRestrict β x ι := by
  apply (fatFiberPoints (ι ≫ β) x _).injective
  apply Subtype.ext
  rw [fatFiberPoints_restrict, fIso, comp_isoOfPoints_hom, fEquiv_val,
    show (fIso p hp τ β x h0 h2 hx hβ u _ hu hw).hom =
      fEquiv p hp τ β x h0 h2 hx hβ u _ hu hw _ (𝟙 _) from rfl, fEquiv_val]
  exact fatOfF_restrict p hp τ β x ι _ _ (by simp [resF]) _ _ _ _

/-- On the `{0,2}`-edge fibers, restriction along `ι` is a homotopy equivalence exactly when the
restriction of fat undercategory fibers is. Both fibers are Kan complexes. -/
theorem resF_pack [X.Quasicategory] (h0 : (standardTriangleVertex 0 ▷ L) ≫ τ = snd _ _ ≫ β ≫ p)
    (h2 : (standardTriangleVertex 2 ▷ L) ≫ τ = tP _ ≫ simplicialJoinInr K P)
    (hx : (SSet.const x : P ⟶ X) ≫ p = simplicialJoinInr K P)
    (hβ : ∀ e : (Δ[1] : SSet.{u}) ⟶ L, IsCartesianEdge p (e ≫ β))
    (u : P ⟶ (flatMapOver (Vx τ 0) (Yn p hp) : SSet.{u}))
    (hu : uncurryVertexMap p hp τ 0 u = snd _ _ ≫ snd _ _ ≫ β)
    (α : P ⟶ (flatMapOver (E12 τ) (Yn p hp) : SSet.{u}))
    (hw : uncurryVertexMap p hp τ 2 (α ≫ Mp (Yn p hp) (e12₂ τ)) = SSet.const x) :
    (fibF (Yn p hp) τ u α).KanComplex ∧
      (fibF (Yn p hp) (rτ ι τ) (ru (Yn p hp) ι τ u) (rα (Yn p hp) ι τ α)).KanComplex ∧
      (HasSimplicialHomotopyInverse (resF (Yn p hp) ι τ u α) ↔
        HasSimplicialHomotopyInverse (fatRestrict β x ι)) := by
  have := kanComplex_fatUndercategoryFiber β (SSet.const x)
  have := kanComplex_fatUndercategoryFiber (ι ≫ β) (SSet.const x)
  have h1 : (fibF (Yn p hp) τ u α).KanComplex :=
    kanComplex_of_iso (fIso p hp τ β x h0 h2 hx hβ u _ hu hw)
  have h2' : (fibF (Yn p hp) (rτ ι τ) (ru (Yn p hp) ι τ u) (rα (Yn p hp) ι τ α)).KanComplex :=
    kanComplex_of_iso (fIso p hp (rτ ι τ) (ι ≫ β) x (restrict_h0 p τ β h0 ι)
      (restrict_h2 τ h2 ι) hx (restrict_hβ p β hβ ι) _ _ (restrict_hu p hp τ β u hu ι)
      (restrict_hw_α p hp τ x ι α hw))
  refine ⟨h1, h2', ?_⟩
  exact CartesianConeTransport.hasSimplicialHomotopyInverse_square_iff _ _ _ _
    (resF_fIso p hp τ β x h0 h2 hx hβ u hu ι α hw) (hasSimplicialHomotopyInverse_iso_hom _)
    (hasSimplicialHomotopyInverse_iso_hom _)

/-- Over a quasicategory, the fat restriction is a homotopy equivalence exactly when the strict
restriction `X_{β/} ×_X {x} ⟶ X_{ιβ/} ×_X {x}` is. -/
theorem fatRestrict_iff [X.Quasicategory] :
    HasSimplicialHomotopyInverse (fatRestrict β x ι) ↔
      HasSimplicialHomotopyInverse (simplicialUndercategoryFiberRestrict β ι (SSet.const x)) := by
  have := kanComplex_fatUndercategoryFiber β (SSet.const x)
  have := kanComplex_fatUndercategoryFiber (ι ≫ β) (SSet.const x)
  have := kanComplex_simplicialUndercategoryFiber β (SSet.const x)
  have := kanComplex_simplicialUndercategoryFiber (ι ≫ β) (SSet.const x)
  exact (CartesianConeTransport.hasSimplicialHomotopyInverse_square_iff _ _ _ _
    (fatRestrict_comparison β x ι)
    (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison β (SSet.const x))
    (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison (ι ≫ β) (SSet.const x))).symm

end Restriction

end Fside

section Assembly

open MarkedSSet CartesianConeTransport
open LeanFormalizations.Quasicategories (cylinderMappingFiber cylinderMappingFiberMap)

local notation "tP" => SSet.stdSimplex.isTerminalObj₀.from

/-- The degeneracy `Δ² ⟶ Δ¹` collapsing the edge `0 → 1`. -/
abbrev σ₀ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.σ 0)

theorem δ2_σ₀ : (SSet.stdSimplex.δ 2 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ σ₀ = intervalConst Δ[1] 0 := by
  decide

theorem vtx0_σ₀ : (standardTriangleVertex 0 : P ⟶ Δ[2]) ≫ σ₀ = intervalConst P 0 := by
  decide

theorem vtx2_σ₀ : (standardTriangleVertex 2 : P ⟶ Δ[2]) ≫ σ₀ = intervalConst P 1 := by
  decide

theorem const_whiskerRight {A M : SSet.{u}} (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (SSet.const v : A ⟶ Δ[1]) ▷ M = snd _ _ ≫ lift (SSet.const v) (𝟙 M) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [whiskerRight_fst, Category.assoc, lift_fst, SSet.comp_const]
  · simp

variable (K : SSet.{u})

/-- The cylinder `Δ¹ × (K ⋆ Δ⁰) ⟶ K ⋆ Δ⁰` from the identity to the constant map at the cone
point. -/
@[expose] def cc : (Δ[1] : SSet.{u}) ⊗ simplicialJoin K P ⟶ simplicialJoin K P :=
  coneCylinder (simplicialJoin K P) ≫ (coneIdentityPointExtension K Δ[0]).1

theorem cc0 : lift (intervalConst _ 0) (𝟙 _) ≫ cc K = 𝟙 (simplicialJoin K P) := by
  rw [cc, ← Category.assoc, vertex_zero_coneCylinder, (coneIdentityPointExtension K Δ[0]).2.1]

theorem cc1 : lift (intervalConst _ 1) (𝟙 _) ≫ cc K = tP _ ≫ simplicialJoinInr K P := by
  rw [cc, ← Category.assoc, vertex_one_coneCylinder, Category.assoc,
    (coneIdentityPointExtension K Δ[0]).2.2, ← Category.assoc,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (tP _)]

/-- The base `Δ² × (K ⋆ Δ⁰) ⟶ K ⋆ Δ⁰` of the transport triangle: constant at the identity on the
edge `0 → 1`, and the cylinder `cc` on the edges to `2`. -/
@[expose] def τc : (Δ[2] : SSet.{u}) ⊗ simplicialJoin K P ⟶ simplicialJoin K P :=
  (σ₀ ▷ _) ≫ cc K

theorem τc_hb : (SSet.stdSimplex.δ 2 ▷ simplicialJoin K P) ≫ τc K = snd _ _ ≫ 𝟙 _ := by
  rw [τc, ← Category.assoc, ← comp_whiskerRight, δ2_σ₀, const_whiskerRight, Category.assoc,
    cc0]

theorem τc_h0 : (standardTriangleVertex 0 ▷ simplicialJoin K P) ≫ τc K = snd _ _ := by
  rw [τc, ← Category.assoc, ← comp_whiskerRight, vtx0_σ₀, const_whiskerRight, Category.assoc,
    cc0, Category.comp_id]

theorem τc_h2 :
    (standardTriangleVertex 2 ▷ simplicialJoin K P) ≫ τc K = tP _ ≫ simplicialJoinInr K P := by
  rw [τc, ← Category.assoc, ← comp_whiskerRight, vtx2_σ₀, const_whiskerRight, Category.assoc,
    cc1, ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (tP _)]

theorem fmVE_precomp {S : SSet.{u}} {A B C : MarkedSSetOver S} (f : A ⟶ B) (g : B ⟶ C) :
    flatMapOverVertexEquiv B C g ≫ flatMapOverPrecomp f C = flatMapOverVertexEquiv A C (f ≫ g) := by
  apply (flatMapOverEquiv (Δ[0] : SSet.{u}) A C).injective
  apply Subtype.ext
  rw [flatMapOverEquiv_comp_precomp, flatMapOverEquiv_vertex, flatMapOverEquiv_vertex,
    whiskerLeft_snd_assoc, Over.comp_left]

variable {K} {X : SSet.{u}} (p : X ⟶ simplicialJoin K P) (hp : IsCartesianFibration p)

theorem sec_p (sec : sharpDiagram (𝟙 (simplicialJoin K P)) ⟶ Yn p hp) :
    sec.left.hom ≫ p = 𝟙 _ := by
  have h : sec.left.hom ≫ (naturalHom p hp).hom = 𝟙 _ := by
    simpa using congrArg MarkedSSet.Hom.hom (Over.w sec)
  exact h

theorem uncurryVertexMap_u (sec : sharpDiagram (𝟙 (simplicialJoin K P)) ⟶ Yn p hp)
    (h : (standardTriangleVertex 0 ▷ simplicialJoin K P) ≫ τc K = snd _ _ ≫ 𝟙 _) :
    uncurryVertexMap p hp (τc K) 0
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ sec)) ≫
        Mp (Yn p hp) (hV (𝟙 _) (τc K) 0 h)) = snd _ _ ≫ snd _ _ ≫ sec.left.hom := by
  unfold uncurryVertexMap
  rw [Equiv.symm_apply_apply, fmVE_precomp, flatMapOverEquiv_vertex]
  rfl

theorem uncurryVertexMap_w (G : sharpDiagram (𝟙 (simplicialJoin K P)) ⟶ Yn p hp) (x : X _⦋0⦌)
    (hG : simplicialJoinInr K P ≫ G.left.hom = SSet.const x) :
    uncurryVertexMap p hp (τc K) 2
      ((SSet.yonedaEquiv.symm (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ G)) ≫
        Mp (Yn p hp) (toTop (E12 (τc K)))) ≫ Mp (Yn p hp) (e12₂ (τc K))) = SSet.const x := by
  unfold uncurryVertexMap
  rw [Equiv.symm_apply_apply, Category.assoc, ← Mp_comp,
    toTop_ext (e12₂ (τc K) ≫ toTop (E12 (τc K))) (toTop (Vx (τc K) 2)), fmVE_precomp,
    flatMapOverEquiv_vertex]
  change snd _ _ ≫ ((standardTriangleVertex 2 ▷ simplicialJoin K P) ≫ τc K) ≫ G.left.hom =
    SSet.const x
  rw [τc_h2, Category.assoc, hG]
  exact SSet.comp_const _ _

/-- **The comparison step of HTT Lemma 6.3.3.6, for a transport `G`.** Let `s̄` (`sec`) and `G` be
Cartesian sections of `p : X ⟶ K ⋆ Δ⁰`, with `G(∞) = x`. If the restriction
`θ₀ : Map_{C̄}(s̄, G) ⟶ Map_C(s̄|_K, G|_K)` is a homotopy equivalence, so is
`θ : Map_X(s̄(∞), x) ⟶ Map_{Fun(K, X)}(s̄|_K, δ x)`. -/
theorem theta_of_theta0 [X.Quasicategory] (sec G : sharpDiagram (𝟙 (simplicialJoin K P)) ⟶ Yn p hp)
    (x : X _⦋0⦌) (hx : (SSet.const x : P ⟶ X) ≫ p = simplicialJoinInr K P)
    (hG : simplicialJoinInr K P ≫ G.left.hom = SSet.const x)
    (hθ₀ : HasSimplicialHomotopyInverse (rightMappingSpaceMap
      (Mp (Yn p hp) (sharpDiagramRestriction (simplicialJoinInl K P) (𝟙 _)))
      (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ sec))
      (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ G)))) :
    HasSimplicialHomotopyInverse (colimitMappingSpaceComposition (C := X) sec.left.hom x) := by
  have hY : markedAnodyne.rlp (Yn p hp).hom := rlp_markedAnodyne_naturalHom hp
  have hb := τc_hb K
  have hv : (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ G)) ≫
      Mp (Yn p hp) (toTop (E12 (τc K)))) ≫ Mp (Yn p hp) (e12₁ (τc K)) =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ G)) ≫
        Mp (Yn p hp) (hV (𝟙 _) (τc K) 1 (hbv1 _ _ hb)) := by
    rw [Category.assoc, ← Mp_comp, toTop_ext (e12₁ (τc K) ≫ toTop (E12 (τc K)))]
  have : (flatMapOver (sharpDiagram (𝟙 (simplicialJoin K P))) (Yn p hp) : SSet.{u}).Quasicategory :=
    quasicategory_flatMapOver _ hY
  have : (flatMapOver (sharpDiagram (simplicialJoinInl K P ≫ 𝟙 (simplicialJoin K P))) (Yn p hp) :
      SSet.{u}).Quasicategory := quasicategory_flatMapOver _ hY
  obtain ⟨kΓ, kΓ', hΓ⟩ := resΓ_pack (Yn p hp) (𝟙 _) (τc K) hb (simplicialJoinInl K P)
    (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ sec))
    (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ G))
    (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ sec)) ≫
      Mp (Yn p hp) (hV (𝟙 _) (τc K) 0 (hbv0 _ _ hb))) rfl _ hv
  have hcyl : HasSimplicialHomotopyInverse (cylinderMappingFiberMap
      (Mp (Yn p hp) (sharpDiagramRestriction (simplicialJoinInl K P) (𝟙 _)))
      (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ sec))
      (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ G))) := by
    have := rightMappingSpace_kanComplex (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ sec))
      (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ G))
    have := rightMappingSpace_kanComplex
      ((Mp (Yn p hp) (sharpDiagramRestriction (simplicialJoinInl K P) (𝟙 _))).app _
        (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ sec)))
      ((Mp (Yn p hp) (sharpDiagramRestriction (simplicialJoinInl K P) (𝟙 _))).app _
        (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ G)))
    have := LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex
      (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ sec))
      (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ G))
    have := LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex
      ((Mp (Yn p hp) (sharpDiagramRestriction (simplicialJoinInl K P) (𝟙 _))).app _
        (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ sec)))
      ((Mp (Yn p hp) (sharpDiagramRestriction (simplicialJoinInl K P) (𝟙 _))).app _
        (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ G)))
    exact (CartesianConeTransport.hasSimplicialHomotopyInverse_square_iff _ _ _ _
      (rightMappingSpaceCylinderInclusion_naturality _ _ _).symm
      (hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion _ _)
      (hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion _ _)).1 hθ₀
  have hresΓ := hΓ.2 hcyl
  have h0 :
      (standardTriangleVertex 0 ▷ simplicialJoin K P) ≫ τc K = snd _ _ ≫ sec.left.hom ≫ p := by
    rw [τc_h0, sec_p, Category.comp_id]
    rfl
  have hβ : ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin K P, IsCartesianEdge p (e ≫ sec.left.hom) :=
    fun e ↦ sec.left.map_mem (e := e) trivial
  obtain ⟨kF, kF', hF⟩ := resF_pack p hp (τc K) sec.left.hom x (simplicialJoinInl K P) h0
    (τc_h2 K) hx hβ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ sec)) ≫
      Mp (Yn p hp) (hV (𝟙 _) (τc K) 0 (hbv0 _ _ hb))) (uncurryVertexMap_u p hp sec _) _
    (uncurryVertexMap_w p hp G x hG)
  have hresF := CartesianConeTransport.hasSimplicialHomotopyInverse_resF hY
    (simplicialJoinInl K P) (τc K) _ _ hresΓ
  have hstrict := (fatRestrict_iff (X := X) sec.left.hom x (simplicialJoinInl K P)).1 (hF.1 hresF)
  exact (hasSimplicialHomotopyInverse_coneFiberRestriction_iff_colimitMappingSpaceComposition
    (C := X) sec.left.hom x).1 hstrict

end Assembly

end CartesianSectionComparison

open MarkedSSet in
/-- **The comparison step of HTT Lemma 6.3.3.6.** For every vertex `x` of `X` over the cone point
and every Cartesian section `g` with value `x` at the cone point, the comparison
`θ : Map_X(s̄(∞), x) ⟶ Map_{Fun(K, X)}(s̄|_K, δ x)` is a homotopy equivalence whenever the
restriction `θ₀ : Map_{C̄}(s̄, g) ⟶ Map_C(s̄|_K, g|_K)` is one. -/
theorem cartesianSectionMappingComparison : CartesianSectionMappingComparison.{u} := by
  intro K X _ _ p hp s hs hcart x hx g hg hθ₀
  obtain ⟨G, rfl⟩ : ∃ G, SSet.yonedaEquiv (flatMapOverVertexEquiv _ _ G) = g :=
    ⟨(flatMapOverVertexEquiv _ _).symm (SSet.yonedaEquiv.symm g), by simp⟩
  have hcomp : rightConePointSection K ≫ G = coneVertexSection p hp x hx := by
    apply (flatMapOverVertexEquiv _ _).injective
    rw [← CartesianSectionComparison.fmVE_precomp]
    have h := congrArg SSet.yonedaEquiv.symm hg
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    exact h
  have hinr : rightConePointMap K = simplicialJoinInr K (Δ[0] : SSet.{u}) := by
    change SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K)) = _
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    rfl
  have hG : simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ G.left.hom = SSet.const x := by
    have h : rightConePointMap K ≫ G.left.hom = SSet.const x :=
      congrArg (fun f ↦ f.left.hom) hcomp
    rwa [hinr] at h
  have hx' : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p =
      simplicialJoinInr K (Δ[0] : SSet.{u}) := by
    rw [SSet.const_comp, hx]
    exact hinr
  exact CartesianSectionComparison.theta_of_theta0 p hp (cartesianConeSection p hp s hs hcart) G
    x hx' hG hθ₀

/-- **The comparison step of HTT Lemma 6.3.3.6 for one transport.** For every vertex `x` of `X`
over the cone point there is a Cartesian section `g` with value `x` at the cone point such that
`θ` is a homotopy equivalence whenever `θ₀` is one. -/
theorem cartesianSectionMappingComparisonAt : CartesianSectionMappingComparisonAt.{u} :=
  cartesianSectionMappingComparisonAt_of_comparison cartesianSectionMappingComparison

/-- **HTT Lemma 6.3.3.6 for a quasicategory `K`, from the restriction of Cartesian
sections.** Let `p : X ⟶ K ⋆ Δ⁰` be a Cartesian fibration whose restriction `C̄ ⟶ C` from
Cartesian sections over `K ⋆ Δ⁰` to Cartesian sections over `K` is a categorical equivalence,
and let `s` be a Cartesian section of `p`. Then `s` is a `p`-colimit diagram. By HTT
Proposition 3.3.3.1 the hypothesis holds when `p` is classified by a colimit diagram
`K ⋆ Δ⁰ ⟶ Cat∞ᵒᵖ`; HTT Lemma 6.3.3.6 for an arbitrary simplicial set `K` is
`isPRelativeColimitDiagram_of_isCartesianSection`
(`HigherToposTheory.Chapter6.CartesianSectionColimitBaseChange`). -/
theorem isPRelativeColimitDiagram_of_isCartesianSection_of_restriction {K X : SSet.{u}}
    [K.Quasicategory] (p : X ⟶ simplicialRightCone K) (hp : IsCartesianFibration p)
    (he : SSet.categoricalEquivalences (cartesianConeSectionRestriction p hp))
    (s : simplicialRightCone K ⟶ X) (hs : s ≫ p = 𝟙 _)
    (hcart : ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K, IsCartesianEdge p (e ≫ s)) :
    IsRelativeColimitDiagram p s :=
  isPRelativeColimitDiagram_of_isCartesianSection_of_comparison_of_restriction
    cartesianSectionMappingComparisonAt p hp he s hs hcart

end

end HigherToposTheory
