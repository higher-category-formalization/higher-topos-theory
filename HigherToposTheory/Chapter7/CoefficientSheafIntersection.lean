module

public import HigherToposTheory.Chapter5.Presheaves
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter7.SheafLimits

import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection

/-!
# Coefficient-sheaf intersection and currying over functor quasicategories (HTT 7.3.3.9 input)

Formalizes the simplicial-set-level identification of coefficient sheaves with the intersection of
two full subcategories of an ambient functor quasicategory, together with the canonical currying
isomorphism `Shv(X; Fun(D, E)) ≅ Fun(D, Shv(X; E))`
(first paragraph of the proof of
[HTT Theorem 7.3.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=785), April 9, 2017,
printed pp. 767–768; Hub `#4072`):

1. **Covering-sieve limit reflection, preservation, and parameterwise evaluation (`isSheaf_comp_iff`,
   `isSheaf_fullSubcategory_ι_iff`, `isSheaf_functor_iff`)**:
   - Any fully faithful functor `i : C ⟶ A` between quasicategories reflects `IsSheaf` on every
     diagram `F : nerve (Opens X)ᵒᵖ ⟶ C`; when `i` preserves covering-sieve limit cones (in
     particular when `i` has a left adjoint), `IsSheaf F ↔ IsSheaf (F ≫ i)`.
   - Any diagram `H : nerve (Opens X)ᵒᵖ ⟶ (ihom D).obj E` satisfies `IsSheaf H` if every vertex
     evaluation `H ≫ evalAtVertex d E` (`d : D _⦋0⦌`) satisfies `IsSheaf`; when `E` admits the
     required covering-sieve limits, `IsSheaf H ↔ ∀ d : D _⦋0⦌, IsSheaf (H ≫ evalAtVertex d E)`.
2. **Exact subcomplex intersection in `Fun(N(Opens X)ᵒᵖ, A)`
   (`range_ihom_map_fullSubcategory_ι_eq`, `range_sheavesOfSpace_comp_ihom_map_eq_inf`,
   `sheavesOfSpaceIsoIntersection`)**:
   - Internal hom `(ihom K)` preserves monomorphisms (`mono_ihom_map`), and for any literal full
     subcategory `P : ObjectProperty A.HomotopyCategory`,
     `Subcomplex.range ((ihom K).map (fullSubcategory A P).ι)` equals the full subcomplex
     `coefficientDiagrams K A P` on vertices whose entire `K`-diagram lands in
     `fullSubcategory A P`.
   - When `(fullSubcategory A P).ι` preserves covering-sieve limit cones, the monic composite
     inclusion `(sheavesOfSpace X (fullSubcategory A P)).ι ≫ (ihom (nerve (Opens X)ᵒᵖ)).map i`
     has exact range `Subcomplex.range ((ihom (nerve (Opens X)ᵒᵖ)).map i) ⊓ sheavesOfSpace X A`,
     identifying `sheavesOfSpace X (fullSubcategory A P)` canonically with that intersection.
3. **Canonical currying isomorphism (`functorSwapIso`, `sheafCurryingIso`) and specialization to
   reflective subcategories of `presheaves D₀` (`presheafSheafCurryingIso`,
   `range_reflectivePresheafSheaves_eq_inf`, `reflectivePresheafSheavesIsoIntersection`)**:
   - The ambient symmetry/currying isomorphism
     `(ihom (nerve (Opens X)ᵒᵖ)).obj ((ihom D).obj E) ≅ (ihom D).obj ((ihom (nerve (Opens X)ᵒᵖ)).obj E)`
     restricts to `(sheavesOfSpace X ((ihom D).obj E) : SSet.{u}) ≅
     (ihom D).obj (sheavesOfSpace X E : SSet.{u})` with exact ambient inclusion and open/parameter
     evaluation equations, and specializes to `E = spaces.{u}`, `A = presheaves D₀`, and any full
     reflective subcategory of `presheaves D₀` under explicit `FunctorToTypes.Small.{u}` covering
     hypotheses.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.CoefficientSheafIntersection

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Reflection, Preservation, and Parameterwise Evaluation of `IsSheaf` -/

/-- A simplicial map `i : C ⟶ A` preserves covering-sieve limit cones over `X` if for every diagram
`F : nerve (Opens X)ᵒᵖ ⟶ C` and every covering sieve `S` on `V : Opens X`, `i` sends the limit cone
`posetCone (· ∈ S) V ≫ F` to a limit cone in `A`. -/
def PreservesCoveringSieveLimits (X : Type u) [TopologicalSpace X] {C A : SSet.{u}}
    (i : C ⟶ A) : Prop :=
  ∀ (F : nerve (Opens X)ᵒᵖ ⟶ C) (V : Opens X) (S : Set (Opens X)),
    IsCoveringSieve V S →
      IsLimitDiagram (posetCone (· ∈ S) V ≫ F) →
      IsLimitDiagram ((posetCone (· ∈ S) V ≫ F) ≫ i)

/-- Every right adjoint between quasicategories preserves covering-sieve limit cones. -/
theorem preservesCoveringSieveLimits_of_rightAdjoint (X : Type u) [TopologicalSpace X]
    {C A : SSet.{u}} {L : A ⟶ C} {i : C ⟶ A} (hAdj : IsQuasicategoryLeftAdjoint L i) :
    PreservesCoveringSieveLimits X i :=
  fun F V S _ hLim ↦ hAdj.isLimitDiagram_comp (posetCone (· ∈ S) V ≫ F) hLim

/-- A simplicial set `E` admits covering-sieve limits over `X` if every diagram into `E` indexed by
the poset nerve `nerve (posetSubBelow (· ∈ S) V)ᵒᵖ` of a covering sieve `S` on `V : Opens X` admits
a limit cone in `E`. -/
def AdmitsCoveringSieveLimits (X : Type u) [TopologicalSpace X] (E : SSet.{u}) : Prop :=
  ∀ (V : Opens X) (S : Set (Opens X)), IsCoveringSieve V S →
    ∀ p : nerve (posetSubBelow (· ∈ S) V)ᵒᵖ ⟶ E,
      ∃ c : simplicialLeftCone (nerve (posetSubBelow (· ∈ S) V)ᵒᵖ) ⟶ E,
        simplicialLeftConeDiagram.app _ ≫ c = p ∧ IsLimitDiagram c

/-- If `E` admits covering-sieve limits over `X`, then so does any functor simplicial set
`(ihom D).obj E`. -/
theorem admitsCoveringSieveLimits_ihom {X : Type u} [TopologicalSpace X] (D : SSet.{u})
    {E : SSet.{u}} [E.Quasicategory] (hE : AdmitsCoveringSieveLimits X E) :
    AdmitsCoveringSieveLimits X ((ihom D).obj E) := by
  intro V S hS p
  obtain ⟨c, hc, hLim, -⟩ :=
    exists_pointwiseLimitDiagram p (fun d ↦ hE V S hS (p ≫ evalAtVertex d E))
  exact ⟨c, hc, hLim⟩

/-- Any fully faithful map `i : C ⟶ A` between quasicategories reflects `IsSheaf` on each actual
diagram `F : nerve (Opens X)ᵒᵖ ⟶ C`. -/
theorem isSheaf_of_comp_fullyFaithful {X : Type u} [TopologicalSpace X] {C A : SSet.{u}}
    [C.Quasicategory] [A.Quasicategory] {i : C ⟶ A} (hi : SimplicialMap.IsFullyFaithful i)
    {F : nerve (Opens X)ᵒᵖ ⟶ C} (hFi : IsSheaf (F ≫ i)) : IsSheaf F :=
  fun V S hS ↦
    isLimitDiagram_of_fullyFaithful hi (posetCone (· ∈ S) V ≫ F)
      ((Category.assoc (posetCone (· ∈ S) V) F i).symm ▸ hFi V S hS)

/-- If `i : C ⟶ A` preserves the covering-sieve limit cones of `F`, then `IsSheaf F` implies
`IsSheaf (F ≫ i)`. -/
theorem isSheaf_comp_of_preservesDiagram {X : Type u} [TopologicalSpace X] {C A : SSet.{u}}
    {i : C ⟶ A} {F : nerve (Opens X)ᵒᵖ ⟶ C}
    (hpres : ∀ (V : Opens X) (S : Set (Opens X)), IsCoveringSieve V S →
      IsLimitDiagram (posetCone (· ∈ S) V ≫ F) →
        IsLimitDiagram ((posetCone (· ∈ S) V ≫ F) ≫ i))
    (hF : IsSheaf F) : IsSheaf (F ≫ i) :=
  fun V S hS ↦ by
    rw [← Category.assoc]
    exact hpres V S hS (hF V S hS)

/-- Per-diagram `IsSheaf` equivalence along a fully faithful map `i : C ⟶ A` preserving the
covering-sieve limit cones of `F`. -/
theorem isSheaf_comp_iff_of_preservesDiagram {X : Type u} [TopologicalSpace X] {C A : SSet.{u}}
    [C.Quasicategory] [A.Quasicategory] {i : C ⟶ A} (hi : SimplicialMap.IsFullyFaithful i)
    (F : nerve (Opens X)ᵒᵖ ⟶ C)
    (hpres : ∀ (V : Opens X) (S : Set (Opens X)), IsCoveringSieve V S →
      IsLimitDiagram (posetCone (· ∈ S) V ≫ F) →
        IsLimitDiagram ((posetCone (· ∈ S) V ≫ F) ≫ i)) :
    IsSheaf F ↔ IsSheaf (F ≫ i) :=
  ⟨isSheaf_comp_of_preservesDiagram hpres, isSheaf_of_comp_fullyFaithful hi⟩

/-- Along a fully faithful map `i : C ⟶ A` preserving covering-sieve limit cones, each actual
diagram `F : nerve (Opens X)ᵒᵖ ⟶ C` satisfies `IsSheaf F` iff `F ≫ i` does. -/
theorem isSheaf_comp_iff {X : Type u} [TopologicalSpace X] {C A : SSet.{u}}
    [C.Quasicategory] [A.Quasicategory] {i : C ⟶ A} (hi : SimplicialMap.IsFullyFaithful i)
    (hpres : PreservesCoveringSieveLimits X i) (F : nerve (Opens X)ᵒᵖ ⟶ C) :
    IsSheaf F ↔ IsSheaf (F ≫ i) :=
  isSheaf_comp_iff_of_preservesDiagram hi F (hpres F)

/-- Literal full-subcategory form of `isSheaf_comp_iff` for `i = (fullSubcategory A P).ι`. -/
theorem isSheaf_fullSubcategory_ι_iff {X : Type u} [TopologicalSpace X] {A : SSet.{u}}
    [A.Quasicategory] (P : ObjectProperty A.HomotopyCategory)
    (hpres : PreservesCoveringSieveLimits X (fullSubcategory A P).ι)
    (F : nerve (Opens X)ᵒᵖ ⟶ (fullSubcategory A P : SSet.{u})) :
    IsSheaf F ↔ IsSheaf (F ≫ (fullSubcategory A P).ι) :=
  isSheaf_comp_iff (isFullyFaithful_fullSubcategory_ι P) hpres F

/-- Reflective full-subcategory form of `isSheaf_fullSubcategory_ι_iff`: when
`(fullSubcategory A P).ι` admits a left adjoint `L`, it preserves all covering-sieve limits, so
`IsSheaf F ↔ IsSheaf (F ≫ (fullSubcategory A P).ι)` holds unconditionally. -/
theorem isSheaf_fullSubcategory_ι_iff_of_rightAdjoint {X : Type u} [TopologicalSpace X]
    {A : SSet.{u}} [A.Quasicategory] (P : ObjectProperty A.HomotopyCategory)
    {L : A ⟶ (fullSubcategory A P : SSet.{u})}
    (hAdj : IsQuasicategoryLeftAdjoint L (fullSubcategory A P).ι)
    (F : nerve (Opens X)ᵒᵖ ⟶ (fullSubcategory A P : SSet.{u})) :
    IsSheaf F ↔ IsSheaf (F ≫ (fullSubcategory A P).ι) :=
  isSheaf_fullSubcategory_ι_iff P (preservesCoveringSieveLimits_of_rightAdjoint X hAdj) F

/-- Pointwise sheaf criterion (reverse direction, no limit existence assumed): a diagram
`H : nerve (Opens X)ᵒᵖ ⟶ (ihom D).obj E` into a functor quasicategory is a sheaf whenever every
vertex evaluation `H ≫ evalAtVertex d E` (`d : D _⦋0⦌`) is a sheaf. -/
theorem isSheaf_functor_of_pointwise {X : Type u} [TopologicalSpace X] {D E : SSet.{u}}
    [E.Quasicategory] (H : nerve (Opens X)ᵒᵖ ⟶ (ihom D).obj E)
    (h : ∀ d : D _⦋0⦌, IsSheaf (H ≫ evalAtVertex d E)) : IsSheaf H :=
  fun V S hS ↦
    isLimitDiagram_functor_of_pointwise (posetCone (· ∈ S) V ≫ H) fun d ↦ by
      rw [Category.assoc]
      exact h d V S hS

/-- Per-diagram parameterwise characterization of `IsSheaf` on `H : nerve (Opens X)ᵒᵖ ⟶ (ihom D).obj E`
assuming existence of limits in `E` for the value diagrams of `H` on covering sieves. -/
theorem isSheaf_functor_iff_of_exists_limits {X : Type u} [TopologicalSpace X] {D E : SSet.{u}}
    [E.Quasicategory] (H : nerve (Opens X)ᵒᵖ ⟶ (ihom D).obj E)
    (hLim : ∀ (V : Opens X) (S : Set (Opens X)), IsCoveringSieve V S → ∀ d : D _⦋0⦌,
      ∃ c' : simplicialLeftCone (nerve (posetSubBelow (· ∈ S) V)ᵒᵖ) ⟶ E,
        simplicialLeftConeDiagram.app _ ≫ c' =
          (simplicialLeftConeDiagram.app _ ≫ (posetCone (· ∈ S) V ≫ H)) ≫ evalAtVertex d E ∧
        IsLimitDiagram c') :
    IsSheaf H ↔ ∀ d : D _⦋0⦌, IsSheaf (H ≫ evalAtVertex d E) := by
  refine ⟨fun hH d V S hS ↦ ?_, isSheaf_functor_of_pointwise H⟩
  rw [← Category.assoc]
  exact (isLimitDiagram_functor_iff (posetCone (· ∈ S) V ≫ H) (hLim V S hS)).1 (hH V S hS) d

/-- Parameterwise characterization of `IsSheaf` for `H : nerve (Opens X)ᵒᵖ ⟶ (ihom D).obj E` when
`E` admits covering-sieve limits over `X`: `H` is a sheaf iff `H ≫ evalAtVertex d E` is a sheaf for
every parameter vertex `d : D _⦋0⦌`. -/
theorem isSheaf_functor_iff {X : Type u} [TopologicalSpace X] {D E : SSet.{u}}
    [E.Quasicategory] (hLim : AdmitsCoveringSieveLimits X E)
    (H : nerve (Opens X)ᵒᵖ ⟶ (ihom D).obj E) :
    IsSheaf H ↔ ∀ d : D _⦋0⦌, IsSheaf (H ≫ evalAtVertex d E) :=
  isSheaf_functor_iff_of_exists_limits H fun V S hS d ↦
    hLim V S hS ((simplicialLeftConeDiagram.app _ ≫ (posetCone (· ∈ S) V ≫ H)) ≫ evalAtVertex d E)

/-- Combined criterion for a diagram `F : nerve (Opens X)ᵒᵖ ⟶ fullSubcategory ((ihom D).obj E) P`
into a limit-preserving full subcategory of `(ihom D).obj E`. -/
theorem isSheaf_fullSubcategory_functor_iff {X : Type u} [TopologicalSpace X] {D E : SSet.{u}}
    [E.Quasicategory] (P : ObjectProperty ((ihom D).obj E).HomotopyCategory)
    (hpres : PreservesCoveringSieveLimits X (fullSubcategory ((ihom D).obj E) P).ι)
    (hLim : AdmitsCoveringSieveLimits X E)
    (F : nerve (Opens X)ᵒᵖ ⟶ (fullSubcategory ((ihom D).obj E) P : SSet.{u})) :
    IsSheaf F ↔
      ∀ d : D _⦋0⦌, IsSheaf (F ≫ (fullSubcategory ((ihom D).obj E) P).ι ≫ evalAtVertex d E) :=
  (isSheaf_fullSubcategory_ι_iff P hpres F).trans
    ((isSheaf_functor_iff hLim (F ≫ (fullSubcategory ((ihom D).obj E) P).ι)).trans
      (forall_congr' fun d ↦ by rw [Category.assoc]))

/-! ### Section 2: Monicity, Fullness of `range ((ihom K).map i)`, and Subcomplex Intersection -/

/-- Cartesian internal hom `(ihom K)` preserves monomorphisms in `SSet.{u}` (as a right adjoint). -/
theorem mono_ihom_map (K : SSet.{u}) {C A : SSet.{u}} (i : C ⟶ A) [Mono i] :
    Mono ((ihom K).map i) :=
  ⟨fun {Z} g₁ g₂ h ↦ by
    apply uncurry_injective
    apply (cancel_mono i).1
    have hId : uncurry ((ihom K).map i) = (ihom.ev K).app C ≫ i := by
      simpa only [Category.id_comp, uncurry_id_eq_ev] using
        uncurry_natural_right (𝟙 ((ihom K).obj C)) i
    have h₁ : uncurry (g₁ ≫ (ihom K).map i) = uncurry g₁ ≫ i := by
      rw [uncurry_natural_left, hId, ← Category.assoc, ← uncurry_eq]
    have h₂ : uncurry (g₂ ≫ (ihom K).map i) = uncurry g₂ ≫ i := by
      rw [uncurry_natural_left, hId, ← Category.assoc, ← uncurry_eq]
    rw [← h₁, ← h₂, h]⟩

/-- For any monomorphism `i : C ⟶ A`, the composite inclusion
`Shv(X; C) ↪ Fun(N(Opens X)ᵒᵖ, C) → Fun(N(Opens X)ᵒᵖ, A)` is a monomorphism. -/
theorem mono_sheavesOfSpace_ι_comp_ihom_map (X : Type u) [TopologicalSpace X]
    {C A : SSet.{u}} (i : C ⟶ A) [Mono i] :
    Mono ((sheavesOfSpace X C).ι ≫ (ihom (nerve (Opens X)ᵒᵖ)).map i) := by
  let : Mono ((ihom (nerve (Opens X)ᵒᵖ)).map i) := mono_ihom_map _ i
  exact mono_comp _ _

/-- The object predicate on `(ihom K).obj A` selecting diagrams `F : K ⟶ A` whose values at all
vertices of `K` satisfy `P` (equivalently, whose simplicial range lies in `fullSubcategory A P`). -/
def coefficientDiagramObjects (K A : SSet.{u}) (P : ObjectProperty A.HomotopyCategory) :
    ObjectProperty ((ihom K).obj A).HomotopyCategory :=
  fun x ↦ ∀ k : K _⦋0⦌,
    P (SSet.HomotopyCategory.mk
      (((functionSpaceVertexEquiv K A).symm (SSet.HomotopyCategory.objEquiv x)).app (op ⦋0⦌) k))

/-- The full subcomplex of `(ihom K).obj A` on vertices whose entire `K`-diagram takes values in
`fullSubcategory A P`. -/
abbrev coefficientDiagrams (K A : SSet.{u}) (P : ObjectProperty A.HomotopyCategory) :
    ((ihom K).obj A).Subcomplex :=
  fullSubcategory ((ihom K).obj A) (coefficientDiagramObjects K A P)

@[simp]
theorem mem_coefficientDiagrams_vertex {K A : SSet.{u}} (P : ObjectProperty A.HomotopyCategory)
    (F : K ⟶ A) :
    functionSpaceVertexEquiv K A F ∈ (coefficientDiagrams K A P).obj (op ⦋0⦌) ↔
      ∀ k : K _⦋0⦌, P (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) k)) := by
  rw [mem_fullSubcategory_obj_zero]
  change (∀ k : K _⦋0⦌, P (SSet.HomotopyCategory.mk
    (((functionSpaceVertexEquiv K A).symm (functionSpaceVertexEquiv K A F)).app (op ⦋0⦌) k))) ↔ _
  rw [Equiv.symm_apply_apply]

/-- Vertex membership in `coefficientDiagrams K A P` is equivalent to `Subcomplex.range F ≤
fullSubcategory A P`. -/
theorem mem_coefficientDiagrams_vertex_iff_range_le {K A : SSet.{u}}
    (P : ObjectProperty A.HomotopyCategory) (F : K ⟶ A) :
    functionSpaceVertexEquiv K A F ∈ (coefficientDiagrams K A P).obj (op ⦋0⦌) ↔
      Subcomplex.range F ≤ fullSubcategory A P := by
  rw [mem_coefficientDiagrams_vertex]
  refine ⟨range_le_fullSubcategory_of_vertices P F, fun h k ↦ ?_⟩
  exact (mem_fullSubcategory_obj_zero P _).1 (h (op ⦋0⦌) ⟨k, rfl⟩)

private theorem uncurry_yoneda_ihom_map {K C A : SSet.{u}} (i : C ⟶ A) {n : SimplexCategory}
    (τ : ((ihom K).obj C).obj (op n)) :
    uncurry (SSet.yonedaEquiv.symm (((ihom K).map i).app (op n) τ)) =
      uncurry (SSet.yonedaEquiv.symm τ) ≫ i := by
  have hy : SSet.yonedaEquiv.symm (((ihom K).map i).app (op n) τ) =
      SSet.yonedaEquiv.symm τ ≫ (ihom K).map i := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hy, uncurry_natural_left]
  have hId : uncurry ((ihom K).map i) = (ihom.ev K).app C ≫ i := by
    simpa only [Category.id_comp, uncurry_id_eq_ev] using
      uncurry_natural_right (𝟙 ((ihom K).obj C)) i
  rw [hId, ← Category.assoc, ← uncurry_eq]

private theorem uncurry_yoneda_app_zero_eq_vertex_eval {K A : SSet.{u}} {n : SimplexCategory}
    (σ : ((ihom K).obj A).obj (op n)) (k : K _⦋0⦌) (v : ⦋0⦌ ⟶ n) :
    (uncurry (SSet.yonedaEquiv.symm σ)).app (op ⦋0⦌)
        (SSet.yonedaEquiv (lift (SSet.const k) (SSet.stdSimplex.map v))) =
      ((functionSpaceVertexEquiv K A).symm (((ihom K).obj A).map v.op σ)).app (op ⦋0⦌) k := by
  let p := SSet.yonedaEquiv (lift (SSet.const k) (SSet.stdSimplex.map v))
  have hp : SSet.yonedaEquiv.symm p =
      lift (SSet.const k) (𝟙 (Δ[0] : SSet.{u})) ≫ (K ◁ SSet.stdSimplex.map v) := by
    rw [Equiv.symm_apply_apply]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, lift_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd, lift_snd_assoc, Category.id_comp]
  have hComp : SSet.yonedaEquiv.symm p ≫ uncurry (SSet.yonedaEquiv.symm σ) =
      SSet.yonedaEquiv.symm (((ihom K).obj A).map v.op σ) ≫ evalAtVertex k A := by
    rw [hp, Category.assoc, ← uncurry_natural_left, ← comp_evalAtVertex,
      SSet.yonedaEquiv_symm_naturality_left]
  have hApp := congrArg SSet.yonedaEquiv hComp
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hApp
  have hEv := evalAtVertex_app_functionSpaceVertexEquiv
    ((functionSpaceVertexEquiv K A).symm (((ihom K).obj A).map v.op σ)) k
  rw [Equiv.apply_symm_apply] at hEv
  exact hApp.trans hEv

/-- **Fullness of `range (Fun(K, i))` for a literal full subcategory `i = (fullSubcategory A P).ι`.**
In `(ihom K).obj A`, the simplicial range of `(ihom K).map (fullSubcategory A P).ι` is literally
the full subcomplex `coefficientDiagrams K A P` on vertices whose entire `K`-diagram lands in
`fullSubcategory A P`. -/
theorem range_ihom_map_fullSubcategory_ι_eq (K A : SSet.{u})
    (P : ObjectProperty A.HomotopyCategory) :
    Subcomplex.range ((ihom K).map (fullSubcategory A P).ι) = coefficientDiagrams K A P := by
  let i := (fullSubcategory A P).ι
  ext ⟨n⟩ σ
  constructor
  · rintro ⟨τ, rfl⟩ v k
    have hNat : ((ihom K).obj A).map v.op (((ihom K).map i).app (op n) τ) =
        ((ihom K).map i).app (op ⦋0⦌) (((ihom K).obj _).map v.op τ) :=
      (((ihom K).map i).naturality_apply v.op τ).symm
    rw [hNat]
    let F₀ := (functionSpaceVertexEquiv K (fullSubcategory A P : SSet.{u})).symm
      (((ihom K).obj _).map v.op τ)
    have hτ : ((ihom K).obj _).map v.op τ =
        functionSpaceVertexEquiv K (fullSubcategory A P : SSet.{u}) F₀ :=
      (Equiv.apply_symm_apply _ _).symm
    rw [hτ, SSet.functionSpaceVertexEquiv_post]
    change P (SSet.HomotopyCategory.mk
      (((functionSpaceVertexEquiv K A).symm (functionSpaceVertexEquiv K A (F₀ ≫ i))).app (op ⦋0⦌) k))
    rw [Equiv.symm_apply_apply]
    exact (mem_fullSubcategory_obj_zero P _).1 (F₀.app (op ⦋0⦌) k).property
  · intro hσ
    let g : K ⊗ SSet.stdSimplex.obj n ⟶ A := uncurry (SSet.yonedaEquiv.symm σ)
    have hgRange : Subcomplex.range g ≤ fullSubcategory A P := by
      apply range_le_fullSubcategory_of_vertices P g
      intro p
      let k : K _⦋0⦌ := (fst K (SSet.stdSimplex.obj n)).app (op ⦋0⦌) p
      let j : (SSet.stdSimplex.obj n) _⦋0⦌ := (snd K (SSet.stdSimplex.obj n)).app (op ⦋0⦌) p
      let v : ⦋0⦌ ⟶ n := SSet.stdSimplex.objEquiv j
      have hp : p = SSet.yonedaEquiv (lift (SSet.const k) (SSet.stdSimplex.map v)) := by
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
        · rw [lift_snd]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          apply SSet.stdSimplex.objEquiv.injective
          change v = SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (SSet.stdSimplex.map v))
          exact (Category.id_comp v).symm
      rw [hp, uncurry_yoneda_app_zero_eq_vertex_eval σ k v]
      exact hσ v k
    let gLift : K ⊗ SSet.stdSimplex.obj n ⟶ (fullSubcategory A P : SSet.{u}) :=
      Subcomplex.lift g hgRange
    let τ : ((ihom K).obj (fullSubcategory A P : SSet.{u})).obj (op n) :=
      SSet.yonedaEquiv (curry gLift)
    refine ⟨τ, ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    rw [uncurry_yoneda_ihom_map i τ]
    dsimp only [τ, gLift, g]
    rw [Equiv.symm_apply_apply, uncurry_curry, Subcomplex.lift_ι]

/-- **Literal coefficient-sheaf intersection in `Fun(N(Opens X)ᵒᵖ, A)` (HTT Theorem 7.3.3.9 input).**
When `(fullSubcategory A P).ι` preserves covering-sieve limit cones over `X`, the image of
`sheavesOfSpace X (fullSubcategory A P)` in `(ihom (nerve (Opens X)ᵒᵖ)).obj A` equals the literal
intersection `Subcomplex.range ((ihom (nerve (Opens X)ᵒᵖ)).map (fullSubcategory A P).ι) ⊓
sheavesOfSpace X A`. -/
theorem range_sheavesOfSpace_comp_ihom_map_eq_inf {X : Type u} [TopologicalSpace X]
    {A : SSet.{u}} [A.Quasicategory] (P : ObjectProperty A.HomotopyCategory)
    (hpres : PreservesCoveringSieveLimits X (fullSubcategory A P).ι) :
    Subcomplex.range
        ((sheavesOfSpace X (fullSubcategory A P : SSet.{u})).ι ≫
          (ihom (nerve (Opens X)ᵒᵖ)).map (fullSubcategory A P).ι) =
      Subcomplex.range ((ihom (nerve (Opens X)ᵒᵖ)).map (fullSubcategory A P).ι) ⊓
        sheavesOfSpace X A := by
  let U := nerve (Opens X)ᵒᵖ
  let C := (fullSubcategory A P : SSet.{u})
  let i := (fullSubcategory A P).ι
  ext ⟨n⟩ σ
  constructor
  · rintro ⟨τ, rfl⟩
    refine ⟨⟨(sheavesOfSpace X C).ι.app (op n) τ, rfl⟩, fun v ↦ ?_⟩
    have hNat : ((ihom U).obj A).map v.op
        (((sheavesOfSpace X C).ι ≫ (ihom U).map i).app (op n) τ) =
        ((ihom U).map i).app (op ⦋0⦌) (((sheavesOfSpace X C : SSet.{u}).map v.op τ).val) :=
      (((sheavesOfSpace X C).ι ≫ (ihom U).map i).naturality_apply v.op τ).symm
    rw [hNat]
    let τv := (sheavesOfSpace X C : SSet.{u}).map v.op τ
    let Fv : U ⟶ C := (functionSpaceVertexEquiv U C).symm τv.val
    have hτv : τv.val = functionSpaceVertexEquiv U C Fv := (Equiv.apply_symm_apply _ _).symm
    have hFv : IsSheaf Fv := (mem_sheavesOfSpace_vertex Fv).1 (hτv ▸ τv.property)
    rw [hτv, SSet.functionSpaceVertexEquiv_post]
    exact (mem_fullSubcategory_obj_zero (sheafObjects X A) _).1
      ((mem_sheavesOfSpace_vertex (Fv ≫ i)).2
        ((isSheaf_fullSubcategory_ι_iff P hpres Fv).1 hFv))
  · rintro ⟨⟨τ₀, rfl⟩, hSheaf⟩
    have hτ₀ : τ₀ ∈ (sheavesOfSpace X C).obj (op n) := by
      intro v
      let Fv : U ⟶ C := (functionSpaceVertexEquiv U C).symm (((ihom U).obj C).map v.op τ₀)
      have hEq : ((ihom U).obj C).map v.op τ₀ = functionSpaceVertexEquiv U C Fv :=
        (Equiv.apply_symm_apply _ _).symm
      have hNat : ((ihom U).obj A).map v.op (((ihom U).map i).app (op n) τ₀) =
          functionSpaceVertexEquiv U A (Fv ≫ i) := by
        rw [← ((ihom U).map i).naturality_apply v.op τ₀, hEq, SSet.functionSpaceVertexEquiv_post]
      have hFvi : IsSheaf (Fv ≫ i) := by
        have hv := hSheaf v
        rw [hNat] at hv
        exact (mem_sheavesOfSpace_vertex (Fv ≫ i)).1
          ((mem_fullSubcategory_obj_zero (sheafObjects X A) _).2 hv)
      have hFv : IsSheaf Fv := isSheaf_of_comp_fullyFaithful (isFullyFaithful_fullSubcategory_ι P) hFvi
      change sheafObjects X C (SSet.HomotopyCategory.mk (((ihom U).obj C).map v.op τ₀))
      rw [hEq]
      exact (mem_fullSubcategory_obj_zero (sheafObjects X C) _).1
        ((mem_sheavesOfSpace_vertex Fv).2 hFv)
    exact ⟨⟨τ₀, hτ₀⟩, rfl⟩

/-- Equivalent intersection formula writing the first factor explicitly as the full subcomplex
`coefficientDiagrams (nerve (Opens X)ᵒᵖ) A P`. -/
theorem range_sheavesOfSpace_comp_ihom_map_eq_coefficientDiagrams_inf
    {X : Type u} [TopologicalSpace X] {A : SSet.{u}} [A.Quasicategory]
    (P : ObjectProperty A.HomotopyCategory)
    (hpres : PreservesCoveringSieveLimits X (fullSubcategory A P).ι) :
    Subcomplex.range
        ((sheavesOfSpace X (fullSubcategory A P : SSet.{u})).ι ≫
          (ihom (nerve (Opens X)ᵒᵖ)).map (fullSubcategory A P).ι) =
      coefficientDiagrams (nerve (Opens X)ᵒᵖ) A P ⊓ sheavesOfSpace X A := by
  rw [range_sheavesOfSpace_comp_ihom_map_eq_inf P hpres,
    range_ihom_map_fullSubcategory_ι_eq]

/-- Right-adjoint / reflective specialization of `range_sheavesOfSpace_comp_ihom_map_eq_inf`. -/
theorem range_sheavesOfSpace_comp_ihom_map_eq_inf_of_rightAdjoint
    {X : Type u} [TopologicalSpace X] {A : SSet.{u}} [A.Quasicategory]
    (P : ObjectProperty A.HomotopyCategory)
    {L : A ⟶ (fullSubcategory A P : SSet.{u})}
    (hAdj : IsQuasicategoryLeftAdjoint L (fullSubcategory A P).ι) :
    Subcomplex.range
        ((sheavesOfSpace X (fullSubcategory A P : SSet.{u})).ι ≫
          (ihom (nerve (Opens X)ᵒᵖ)).map (fullSubcategory A P).ι) =
      Subcomplex.range ((ihom (nerve (Opens X)ᵒᵖ)).map (fullSubcategory A P).ι) ⊓
        sheavesOfSpace X A :=
  range_sheavesOfSpace_comp_ihom_map_eq_inf P
    (preservesCoveringSieveLimits_of_rightAdjoint X hAdj)

/-- Because `(sheavesOfSpace X C).ι ≫ (ihom (nerve (Opens X)ᵒᵖ)).map i` is monic whenever `[Mono i]`,
its `Subcomplex.toRange` is an isomorphism of simplicial sets. -/
def sheavesOfSpaceToRangeIso (X : Type u) [TopologicalSpace X] {C A : SSet.{u}}
    (i : C ⟶ A) [Mono i] :
    (sheavesOfSpace X C : SSet.{u}) ≅
      (Subcomplex.range ((sheavesOfSpace X C).ι ≫ (ihom (nerve (Opens X)ᵒᵖ)).map i) : SSet.{u}) := by
  let : Mono ((sheavesOfSpace X C).ι ≫ (ihom (nerve (Opens X)ᵒᵖ)).map i) :=
    mono_sheavesOfSpace_ι_comp_ihom_map X i
  exact asIso (Subcomplex.toRange ((sheavesOfSpace X C).ι ≫ (ihom (nerve (Opens X)ᵒᵖ)).map i))

@[reassoc (attr := simp)]
theorem sheavesOfSpaceToRangeIso_hom_ι (X : Type u) [TopologicalSpace X] {C A : SSet.{u}}
    (i : C ⟶ A) [Mono i] :
    (sheavesOfSpaceToRangeIso X i).hom ≫
        (Subcomplex.range ((sheavesOfSpace X C).ι ≫ (ihom (nerve (Opens X)ᵒᵖ)).map i)).ι =
      (sheavesOfSpace X C).ι ≫ (ihom (nerve (Opens X)ᵒᵖ)).map i :=
  rfl

/-- Canonical simplicial isomorphism identifying `sheavesOfSpace X (fullSubcategory A P)` with the
intersection subcomplex
`Subcomplex.range ((ihom (nerve (Opens X)ᵒᵖ)).map (fullSubcategory A P).ι) ⊓ sheavesOfSpace X A`
over the ambient functor category `(ihom (nerve (Opens X)ᵒᵖ)).obj A`. -/
def sheavesOfSpaceIsoIntersection {X : Type u} [TopologicalSpace X] {A : SSet.{u}}
    [A.Quasicategory] (P : ObjectProperty A.HomotopyCategory)
    (hpres : PreservesCoveringSieveLimits X (fullSubcategory A P).ι) :
    (sheavesOfSpace X (fullSubcategory A P : SSet.{u}) : SSet.{u}) ≅
      ((Subcomplex.range ((ihom (nerve (Opens X)ᵒᵖ)).map (fullSubcategory A P).ι) ⊓
          sheavesOfSpace X A : ((ihom (nerve (Opens X)ᵒᵖ)).obj A).Subcomplex) : SSet.{u}) :=
  sheavesOfSpaceToRangeIso X (fullSubcategory A P).ι ≪≫
    Subcomplex.eqToIso (range_sheavesOfSpace_comp_ihom_map_eq_inf P hpres)

private theorem subcomplex_eqToIso_hom_ι {Y : SSet.{u}} {S₁ S₂ : Y.Subcomplex} (h : S₁ = S₂) :
    (Subcomplex.eqToIso h).hom ≫ S₂.ι = S₁.ι := by
  subst h
  exact Category.id_comp _

@[reassoc (attr := simp)]
theorem sheavesOfSpaceIsoIntersection_hom_ι {X : Type u} [TopologicalSpace X] {A : SSet.{u}}
    [A.Quasicategory] (P : ObjectProperty A.HomotopyCategory)
    (hpres : PreservesCoveringSieveLimits X (fullSubcategory A P).ι) :
    (sheavesOfSpaceIsoIntersection P hpres).hom ≫
        (Subcomplex.range ((ihom (nerve (Opens X)ᵒᵖ)).map (fullSubcategory A P).ι) ⊓
          sheavesOfSpace X A).ι =
      (sheavesOfSpace X (fullSubcategory A P : SSet.{u})).ι ≫
        (ihom (nerve (Opens X)ᵒᵖ)).map (fullSubcategory A P).ι := by
  dsimp only [sheavesOfSpaceIsoIntersection, Iso.trans_hom]
  rw [Category.assoc, subcomplex_eqToIso_hom_ι, sheavesOfSpaceToRangeIso_hom_ι]

@[reassoc (attr := simp)]
theorem sheavesOfSpaceIsoIntersection_inv_comp {X : Type u} [TopologicalSpace X] {A : SSet.{u}}
    [A.Quasicategory] (P : ObjectProperty A.HomotopyCategory)
    (hpres : PreservesCoveringSieveLimits X (fullSubcategory A P).ι) :
    (sheavesOfSpaceIsoIntersection P hpres).inv ≫
        (sheavesOfSpace X (fullSubcategory A P : SSet.{u})).ι ≫
        (ihom (nerve (Opens X)ᵒᵖ)).map (fullSubcategory A P).ι =
      (Subcomplex.range ((ihom (nerve (Opens X)ᵒᵖ)).map (fullSubcategory A P).ι) ⊓
        sheavesOfSpace X A).ι := by
  rw [← sheavesOfSpaceIsoIntersection_hom_ι P hpres, Iso.inv_hom_id_assoc]

/-! ### Section 3: Ambient Currying / Swapping Isomorphism and Restriction to Sheaves -/

/-- The canonical symmetry/associator `K ⊗ (D ⊗ Z) ⟶ D ⊗ (K ⊗ Z)` swapping the first two Cartesian
factors. -/
def swapTensor (K D Z : SSet.{u}) : K ⊗ (D ⊗ Z) ⟶ D ⊗ (K ⊗ Z) :=
  lift (snd K (D ⊗ Z) ≫ fst D Z) (lift (fst K (D ⊗ Z)) (snd K (D ⊗ Z) ≫ snd D Z))

/-- `swapTensor K D Z` coincides with `(α_ K D Z).inv ≫ ((β_ K D).hom ▷ Z) ≫ (α_ D K Z).hom`. -/
theorem swapTensor_eq_associator_braiding (K D Z : SSet.{u}) :
    swapTensor K D Z = (α_ K D Z).inv ≫ ((β_ K D).hom ▷ Z) ≫ (α_ D K Z).hom := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [swapTensor]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [swapTensor]

@[reassoc (attr := simp)]
theorem swapTensor_swapTensor (K D Z : SSet.{u}) :
    swapTensor K D Z ≫ swapTensor D K Z = 𝟙 (K ⊗ (D ⊗ Z)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [swapTensor]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [swapTensor]

@[reassoc]
private theorem whiskerLeft_whiskerLeft_swapTensor (K D : SSet.{u}) {Z₁ Z₂ : SSet.{u}}
    (f : Z₁ ⟶ Z₂) :
    (K ◁ (D ◁ f)) ≫ swapTensor K D Z₂ = swapTensor K D Z₁ ≫ (D ◁ (K ◁ f)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [swapTensor]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [swapTensor]

/-- The canonical currying/swapping map `(ihom K).obj ((ihom D).obj E) ⟶ (ihom D).obj ((ihom K).obj E)`. -/
def functorSwapHom (K D E : SSet.{u}) :
    (ihom K).obj ((ihom D).obj E) ⟶ (ihom D).obj ((ihom K).obj E) :=
  curry (curry (swapTensor K D ((ihom K).obj ((ihom D).obj E)) ≫
    uncurry (uncurry (𝟙 ((ihom K).obj ((ihom D).obj E))))))

/-- Double uncurrying of `g ≫ functorSwapHom K D E` swaps the first two Cartesian factors via
`swapTensor K D Z`. -/
theorem uncurry_uncurry_comp_functorSwapHom {K D E Z : SSet.{u}}
    (g : Z ⟶ (ihom K).obj ((ihom D).obj E)) :
    uncurry (uncurry (g ≫ functorSwapHom K D E)) =
      swapTensor K D Z ≫ uncurry (uncurry g) := by
  dsimp only [functorSwapHom]
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry,
    ← Category.assoc, whiskerLeft_whiskerLeft_swapTensor, Category.assoc,
    ← uncurry_natural_left, ← uncurry_natural_left, Category.comp_id]

@[reassoc (attr := simp)]
theorem functorSwapHom_comp_functorSwapHom (K D E : SSet.{u}) :
    functorSwapHom K D E ≫ functorSwapHom D K E = 𝟙 ((ihom K).obj ((ihom D).obj E)) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_functorSwapHom,
    show functorSwapHom K D E = 𝟙 _ ≫ functorSwapHom K D E from (Category.id_comp _).symm,
    uncurry_uncurry_comp_functorSwapHom, swapTensor_swapTensor_assoc]

/-- The canonical currying/swapping isomorphism
`(ihom K).obj ((ihom D).obj E) ≅ (ihom D).obj ((ihom K).obj E)`. -/
def functorSwapIso (K D E : SSet.{u}) :
    (ihom K).obj ((ihom D).obj E) ≅ (ihom D).obj ((ihom K).obj E) where
  hom := functorSwapHom K D E
  inv := functorSwapHom D K E
  hom_inv_id := functorSwapHom_comp_functorSwapHom K D E
  inv_hom_id := functorSwapHom_comp_functorSwapHom D K E

@[simp]
theorem functorSwapIso_symm (K D E : SSet.{u}) :
    (functorSwapIso K D E).symm = functorSwapIso D K E :=
  rfl

/-- Evaluating `(functorSwapIso K D E).hom` at `d : D _⦋0⦌` is postcomposition by
`evalAtVertex d E`. -/
@[reassoc (attr := simp)]
theorem functorSwapIso_hom_evalAtVertex (K D E : SSet.{u}) (d : D _⦋0⦌) :
    (functorSwapIso K D E).hom ≫ evalAtVertex d ((ihom K).obj E) =
      (ihom K).map (evalAtVertex d E) := by
  apply uncurry_injective
  rw [comp_evalAtVertex, uncurry_natural_left]
  change (K ◁ lift (SSet.const d) (𝟙 _)) ≫
      uncurry (uncurry (𝟙 _ ≫ functorSwapHom K D E)) =
    uncurry ((ihom K).map (evalAtVertex d E))
  rw [uncurry_uncurry_comp_functorSwapHom]
  have hSwap : (K ◁ lift (SSet.const d) (𝟙 ((ihom K).obj ((ihom D).obj E)))) ≫
      swapTensor K D ((ihom K).obj ((ihom D).obj E)) =
      lift (SSet.const d) (𝟙 (K ⊗ (ihom K).obj ((ihom D).obj E))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [swapTensor, SSet.comp_const]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [swapTensor]
  rw [← Category.assoc, hSwap, ← comp_evalAtVertex]
  simpa only [Category.id_comp] using
    (uncurry_natural_right (𝟙 ((ihom K).obj ((ihom D).obj E))) (evalAtVertex d E)).symm

/-- Evaluating `(functorSwapIso K D E).inv` at `k : K _⦋0⦌` is postcomposition by
`evalAtVertex k E`. -/
@[reassoc (attr := simp)]
theorem functorSwapIso_inv_evalAtVertex (K D E : SSet.{u}) (k : K _⦋0⦌) :
    (functorSwapIso K D E).inv ≫ evalAtVertex k ((ihom D).obj E) =
      (ihom D).map (evalAtVertex k E) :=
  functorSwapIso_hom_evalAtVertex D K E k

/-- Double evaluation after `(functorSwapIso K D E).hom` swaps the two evaluation steps. -/
@[reassoc]
theorem functorSwapIso_hom_double_evalAtVertex (K D E : SSet.{u})
    (k : K _⦋0⦌) (d : D _⦋0⦌) :
    (functorSwapIso K D E).hom ≫ evalAtVertex d ((ihom K).obj E) ≫ evalAtVertex k E =
      evalAtVertex k ((ihom D).obj E) ≫ evalAtVertex d E := by
  rw [functorSwapIso_hom_evalAtVertex_assoc, ihom_map_comp_evalAtVertex]

/-- Action of `(functorSwapIso K D E).hom` on a vertex `H : K ⟶ (ihom D).obj E`, evaluated at
`d : D _⦋0⦌`. -/
theorem functorSwapIso_hom_vertex_eval {K D E : SSet.{u}} (H : K ⟶ (ihom D).obj E) (d : D _⦋0⦌) :
    ((functionSpaceVertexEquiv D ((ihom K).obj E)).symm
      ((functorSwapIso K D E).hom.app (op ⦋0⦌)
        (functionSpaceVertexEquiv K ((ihom D).obj E) H))).app (op ⦋0⦌) d =
      functionSpaceVertexEquiv K E (H ≫ evalAtVertex d E) := by
  let y := (functorSwapIso K D E).hom.app (op ⦋0⦌)
    (functionSpaceVertexEquiv K ((ihom D).obj E) H)
  have hy : y = functionSpaceVertexEquiv D ((ihom K).obj E)
      ((functionSpaceVertexEquiv D ((ihom K).obj E)).symm y) :=
    (Equiv.apply_symm_apply _ y).symm
  rw [← evalAtVertex_app_functionSpaceVertexEquiv, ← hy]
  change ((functorSwapIso K D E).hom ≫ evalAtVertex d ((ihom K).obj E)).app (op ⦋0⦌)
      (functionSpaceVertexEquiv K ((ihom D).obj E) H) = _
  rw [functorSwapIso_hom_evalAtVertex, SSet.functionSpaceVertexEquiv_post]

/-- Unconditional uncurrying map `(ihom D).obj (sheavesOfSpace X E) ⟶ sheavesOfSpace X ((ihom D).obj E)`
obtained by restricting `(functorSwapIso (nerve (Opens X)ᵒᵖ) D E).inv` (no limit existence in `E`
required). -/
def sheafUncurryHom (X : Type u) [TopologicalSpace X] (D E : SSet.{u}) [E.Quasicategory] :
    (ihom D).obj (sheavesOfSpace X E : SSet.{u}) ⟶
      (sheavesOfSpace X ((ihom D).obj E) : SSet.{u}) :=
  Subcomplex.lift
    ((ihom D).map (sheavesOfSpace X E).ι ≫ (functorSwapIso (nerve (Opens X)ᵒᵖ) D E).inv)
    (by
      let U := nerve (Opens X)ᵒᵖ
      apply range_le_fullSubcategory_of_vertices
      intro w
      let y := (((ihom D).map (sheavesOfSpace X E).ι ≫
        (functorSwapIso U D E).inv)).app (op ⦋0⦌) w
      let H : U ⟶ (ihom D).obj E := (functionSpaceVertexEquiv U ((ihom D).obj E)).symm y
      have hy : y = functionSpaceVertexEquiv U ((ihom D).obj E) H :=
        (Equiv.apply_symm_apply _ y).symm
      apply (mem_fullSubcategory_obj_zero (sheafObjects X ((ihom D).obj E)) y).1
      rw [hy, mem_sheavesOfSpace_vertex]
      refine isSheaf_functor_of_pointwise H fun d ↦ ?_
      have hEval : functionSpaceVertexEquiv U E (H ≫ evalAtVertex d E) =
          ((evalAtVertex d (sheavesOfSpace X E : SSet.{u})).app (op ⦋0⦌) w).val := by
        rw [← SSet.functionSpaceVertexEquiv_post, ← hy,
          ← functorSwapIso_hom_evalAtVertex U D E d]
        change (((ihom D).map (sheavesOfSpace X E).ι ≫ (functorSwapIso U D E).inv) ≫
          (functorSwapIso U D E).hom ≫ evalAtVertex d ((ihom U).obj E)).app (op ⦋0⦌) w = _
        rw [Category.assoc, Iso.inv_hom_id_assoc, ihom_map_comp_evalAtVertex]
        rfl
      exact (mem_sheavesOfSpace_vertex _).1
        (hEval.symm ▸ ((evalAtVertex d (sheavesOfSpace X E : SSet.{u})).app (op ⦋0⦌) w).property))

@[reassoc (attr := simp)]
theorem sheafUncurryHom_ι (X : Type u) [TopologicalSpace X] (D E : SSet.{u}) [E.Quasicategory] :
    sheafUncurryHom X D E ≫ (sheavesOfSpace X ((ihom D).obj E)).ι =
      (ihom D).map (sheavesOfSpace X E).ι ≫ (functorSwapIso (nerve (Opens X)ᵒᵖ) D E).inv :=
  Subcomplex.lift_ι _ _

/-- Currying map `sheavesOfSpace X ((ihom D).obj E) ⟶ (ihom D).obj (sheavesOfSpace X E)` when `E`
admits covering-sieve limits over `X`. -/
def sheafCurryHom (X : Type u) [TopologicalSpace X] (D E : SSet.{u}) [E.Quasicategory]
    (hLim : AdmitsCoveringSieveLimits X E) :
    (sheavesOfSpace X ((ihom D).obj E) : SSet.{u}) ⟶
      (ihom D).obj (sheavesOfSpace X E : SSet.{u}) :=
  curry (Subcomplex.lift
    (uncurry ((sheavesOfSpace X ((ihom D).obj E)).ι ≫
      (functorSwapIso (nerve (Opens X)ᵒᵖ) D E).hom))
    (by
      let U := nerve (Opens X)ᵒᵖ
      let Z := (sheavesOfSpace X ((ihom D).obj E) : SSet.{u})
      let f : Z ⟶ (ihom D).obj ((ihom U).obj E) :=
        (sheavesOfSpace X ((ihom D).obj E)).ι ≫ (functorSwapIso U D E).hom
      apply range_le_fullSubcategory_of_vertices
      intro p
      let d : D _⦋0⦌ := (fst D Z).app (op ⦋0⦌) p
      let z : Z _⦋0⦌ := (snd D Z).app (op ⦋0⦌) p
      have hp : SSet.yonedaEquiv.symm p =
          SSet.yonedaEquiv.symm z ≫ lift (SSet.const d) (𝟙 Z) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, SSet.comp_const]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
        · rw [Category.assoc, lift_snd, Category.comp_id]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hVal : (uncurry f).app (op ⦋0⦌) p =
          (f ≫ evalAtVertex d ((ihom U).obj E)).app (op ⦋0⦌) z := by
        have hComp := congrArg SSet.yonedaEquiv
          (show SSet.yonedaEquiv.symm p ≫ uncurry f =
              SSet.yonedaEquiv.symm z ≫ (f ≫ evalAtVertex d ((ihom U).obj E)) by
            rw [hp, Category.assoc, ← comp_evalAtVertex])
        rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hComp
      rw [hVal]
      have hfEval : f ≫ evalAtVertex d ((ihom U).obj E) =
          (sheavesOfSpace X ((ihom D).obj E)).ι ≫ (ihom U).map (evalAtVertex d E) := by
        dsimp only [f]
        rw [Category.assoc, functorSwapIso_hom_evalAtVertex]
      rw [hfEval]
      let Hz : U ⟶ (ihom D).obj E := (functionSpaceVertexEquiv U ((ihom D).obj E)).symm z.val
      have hzVal : z.val = functionSpaceVertexEquiv U ((ihom D).obj E) Hz :=
        (Equiv.apply_symm_apply _ z.val).symm
      have hHz : IsSheaf Hz := (mem_sheavesOfSpace_vertex Hz).1 (hzVal ▸ z.property)
      have hApp : ((sheavesOfSpace X ((ihom D).obj E)).ι ≫
            (ihom U).map (evalAtVertex d E)).app (op ⦋0⦌) z =
          functionSpaceVertexEquiv U E (Hz ≫ evalAtVertex d E) := by
        change ((ihom U).map (evalAtVertex d E)).app (op ⦋0⦌) z.val = _
        rw [hzVal, SSet.functionSpaceVertexEquiv_post]
      rw [hApp]
      exact (mem_fullSubcategory_obj_zero (sheafObjects X E) _).1
        ((mem_sheavesOfSpace_vertex _).2 ((isSheaf_functor_iff hLim Hz).1 hHz d))))

@[reassoc (attr := simp)]
theorem sheafCurryHom_comp_ihom_map_ι (X : Type u) [TopologicalSpace X] (D E : SSet.{u})
    [E.Quasicategory] (hLim : AdmitsCoveringSieveLimits X E) :
    sheafCurryHom X D E hLim ≫ (ihom D).map (sheavesOfSpace X E).ι =
      (sheavesOfSpace X ((ihom D).obj E)).ι ≫ (functorSwapIso (nerve (Opens X)ᵒᵖ) D E).hom := by
  apply uncurry_injective
  have hNat : uncurry (sheafCurryHom X D E hLim ≫ (ihom D).map (sheavesOfSpace X E).ι) =
      uncurry (sheafCurryHom X D E hLim) ≫ (sheavesOfSpace X E).ι := by
    rw [uncurry_natural_left]
    have hId : uncurry ((ihom D).map (sheavesOfSpace X E).ι) =
        (ihom.ev D).app (sheavesOfSpace X E : SSet.{u}) ≫ (sheavesOfSpace X E).ι := by
      simpa only [Category.id_comp, uncurry_id_eq_ev] using
        uncurry_natural_right (𝟙 ((ihom D).obj (sheavesOfSpace X E : SSet.{u})))
          (sheavesOfSpace X E).ι
    rw [hId, ← Category.assoc, ← uncurry_eq]
  rw [hNat]
  dsimp only [sheafCurryHom]
  rw [uncurry_curry, Subcomplex.lift_ι]

/-- **Canonical currying isomorphism `Shv(X; Fun(D, E)) ≅ Fun(D, Shv(X; E))`
(HTT Theorem 7.3.3.9 input).**
Restricts the ambient symmetry/currying isomorphism `functorSwapIso (nerve (Opens X)ᵒᵖ) D E` to an
isomorphism of simplicial sets between `sheavesOfSpace X ((ihom D).obj E)` and
`(ihom D).obj (sheavesOfSpace X E)`. -/
def sheafCurryingIso (X : Type u) [TopologicalSpace X] (D E : SSet.{u}) [E.Quasicategory]
    (hLim : AdmitsCoveringSieveLimits X E) :
    (sheavesOfSpace X ((ihom D).obj E) : SSet.{u}) ≅
      (ihom D).obj (sheavesOfSpace X E : SSet.{u}) where
  hom := sheafCurryHom X D E hLim
  inv := sheafUncurryHom X D E
  hom_inv_id := by
    apply (cancel_mono (sheavesOfSpace X ((ihom D).obj E)).ι).1
    rw [Category.assoc, sheafUncurryHom_ι, sheafCurryHom_comp_ihom_map_ι_assoc,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    let : Mono ((ihom D).map (sheavesOfSpace X E).ι) := mono_ihom_map D (sheavesOfSpace X E).ι
    apply (cancel_mono ((ihom D).map (sheavesOfSpace X E).ι)).1
    rw [Category.assoc, sheafCurryHom_comp_ihom_map_ι, sheafUncurryHom_ι_assoc,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]

@[reassoc (attr := simp)]
theorem sheafCurryingIso_hom_comp_ihom_map_ι (X : Type u) [TopologicalSpace X] (D E : SSet.{u})
    [E.Quasicategory] (hLim : AdmitsCoveringSieveLimits X E) :
    (sheafCurryingIso X D E hLim).hom ≫ (ihom D).map (sheavesOfSpace X E).ι =
      (sheavesOfSpace X ((ihom D).obj E)).ι ≫ (functorSwapIso (nerve (Opens X)ᵒᵖ) D E).hom :=
  sheafCurryHom_comp_ihom_map_ι X D E hLim

@[reassoc (attr := simp)]
theorem sheafCurryingIso_inv_comp_ι (X : Type u) [TopologicalSpace X] (D E : SSet.{u})
    [E.Quasicategory] (hLim : AdmitsCoveringSieveLimits X E) :
    (sheafCurryingIso X D E hLim).inv ≫ (sheavesOfSpace X ((ihom D).obj E)).ι =
      (ihom D).map (sheavesOfSpace X E).ι ≫ (functorSwapIso (nerve (Opens X)ᵒᵖ) D E).inv :=
  sheafUncurryHom_ι X D E

/-- Under `functorSwapIso (nerve (Opens X)ᵒᵖ) D E`, the image of `sheavesOfSpace X ((ihom D).obj E)`
inside `(ihom D).obj ((ihom (nerve (Opens X)ᵒᵖ)).obj E)` is literally
`Subcomplex.range ((ihom D).map (sheavesOfSpace X E).ι)` (and hence the full subcomplex
`coefficientDiagrams D ((ihom (nerve (Opens X)ᵒᵖ)).obj E) (sheafObjects X E)`). -/
theorem range_sheavesOfSpace_comp_functorSwapIso_eq (X : Type u) [TopologicalSpace X]
    (D E : SSet.{u}) [E.Quasicategory] (hLim : AdmitsCoveringSieveLimits X E) :
    Subcomplex.range
        ((sheavesOfSpace X ((ihom D).obj E)).ι ≫
          (functorSwapIso (nerve (Opens X)ᵒᵖ) D E).hom) =
      Subcomplex.range ((ihom D).map (sheavesOfSpace X E).ι) := by
  rw [← sheafCurryingIso_hom_comp_ihom_map_ι X D E hLim]
  ext ⟨n⟩ σ
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(sheafCurryingIso X D E hLim).hom.app (op n) x, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨(sheafCurryingIso X D E hLim).inv.app (op n) y, ?_⟩
    change (((sheafCurryingIso X D E hLim).inv ≫ (sheafCurryingIso X D E hLim).hom) ≫
      (ihom D).map (sheavesOfSpace X E).ι).app (op n) y = _
    rw [(sheafCurryingIso X D E hLim).inv_hom_id, Category.id_comp]

/-- Parameter evaluation of `(sheafCurryingIso X D E hLim).hom` followed by `(sheavesOfSpace X E).ι`
agrees with postcomposing underlying presheaves by `evalAtVertex d E`. -/
@[reassoc]
theorem sheafCurryingIso_hom_evalAtVertex_ι (X : Type u) [TopologicalSpace X] (D E : SSet.{u})
    [E.Quasicategory] (hLim : AdmitsCoveringSieveLimits X E) (d : D _⦋0⦌) :
    (sheafCurryingIso X D E hLim).hom ≫ evalAtVertex d (sheavesOfSpace X E : SSet.{u}) ≫
        (sheavesOfSpace X E).ι =
      (sheavesOfSpace X ((ihom D).obj E)).ι ≫
        (ihom (nerve (Opens X)ᵒᵖ)).map (evalAtVertex d E) := by
  rw [← ihom_map_comp_evalAtVertex, ← Category.assoc, sheafCurryingIso_hom_comp_ihom_map_ι,
    Category.assoc, functorSwapIso_hom_evalAtVertex]

/-- Evaluating `(sheafCurryingIso X D E hLim).hom` at parameter `d : D _⦋0⦌` and open `V : Opens X`
equals evaluating at `V` and then at `d`. -/
@[reassoc]
theorem sheafCurryingIso_hom_evalAtVertex_sheafEvaluation (X : Type u) [TopologicalSpace X]
    (D E : SSet.{u}) [E.Quasicategory] (hLim : AdmitsCoveringSieveLimits X E)
    (d : D _⦋0⦌) (V : Opens X) :
    (sheafCurryingIso X D E hLim).hom ≫ evalAtVertex d (sheavesOfSpace X E : SSet.{u}) ≫
        sheafEvaluation E V =
      sheafEvaluation ((ihom D).obj E) V ≫ evalAtVertex d E := by
  dsimp only [sheafEvaluation]
  rw [sheafCurryingIso_hom_evalAtVertex_ι_assoc, ihom_map_comp_evalAtVertex, Category.assoc]

/-- Evaluating `(sheafCurryingIso X D E hLim).inv` at open `V : Opens X` is `(ihom D).map` applied
to `sheafEvaluation E V`. -/
@[reassoc]
theorem sheafCurryingIso_inv_sheafEvaluation (X : Type u) [TopologicalSpace X]
    (D E : SSet.{u}) [E.Quasicategory] (hLim : AdmitsCoveringSieveLimits X E) (V : Opens X) :
    (sheafCurryingIso X D E hLim).inv ≫ sheafEvaluation ((ihom D).obj E) V =
      (ihom D).map (sheafEvaluation E V) := by
  dsimp only [sheafEvaluation]
  rw [sheafCurryingIso_inv_comp_ι_assoc, functorSwapIso_inv_evalAtVertex,
    ← Functor.map_comp]

/-- Postcomposing `(sheafCurryingIso X D E hLim).hom` with `(ihom D).map (sheafEvaluation E V)`
recovers `sheafEvaluation ((ihom D).obj E) V`. -/
@[reassoc]
theorem sheafCurryingIso_hom_ihom_map_sheafEvaluation (X : Type u) [TopologicalSpace X]
    (D E : SSet.{u}) [E.Quasicategory] (hLim : AdmitsCoveringSieveLimits X E) (V : Opens X) :
    (sheafCurryingIso X D E hLim).hom ≫ (ihom D).map (sheafEvaluation E V) =
      sheafEvaluation ((ihom D).obj E) V := by
  rw [← sheafCurryingIso_inv_sheafEvaluation X D E hLim V, Iso.hom_inv_id_assoc]

/-- Double evaluation of `(sheafCurryingIso X D E hLim).inv` at open `V : Opens X` and parameter
`d : D _⦋0⦌`. -/
@[reassoc]
theorem sheafCurryingIso_inv_sheafEvaluation_evalAtVertex (X : Type u) [TopologicalSpace X]
    (D E : SSet.{u}) [E.Quasicategory] (hLim : AdmitsCoveringSieveLimits X E)
    (V : Opens X) (d : D _⦋0⦌) :
    (sheafCurryingIso X D E hLim).inv ≫ sheafEvaluation ((ihom D).obj E) V ≫ evalAtVertex d E =
      evalAtVertex d (sheavesOfSpace X E : SSet.{u}) ≫ sheafEvaluation E V := by
  rw [← Category.assoc, sheafCurryingIso_inv_sheafEvaluation, ihom_map_comp_evalAtVertex]

/-! ### Section 4: Specialization to `presheaves D₀` and Full Reflective Subcategories -/

/-- If `X : Type (u + 1)` is `u`-small (`[Small.{u} X]`), then `Opens X` is `u`-small. -/
theorem small_opens_of_small (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    Small.{u} (Opens X) :=
  small_of_injective (β := Set (Shrink.{u} X))
    (f := fun U : Opens X ↦ (equivShrink.{u} X) '' (U : Set X))
    (fun _ _ h ↦ SetLike.coe_injective ((Set.image_injective.2 (equivShrink.{u} X).injective) h))

/-- If `Opens X` is `u`-small, every covering-sieve poset nerve
`nerve (posetSubBelow (· ∈ S) V)ᵒᵖ` is degreewise `u`-small (`FunctorToTypes.Small.{u}`). -/
theorem small_nerve_posetSubBelow_of_small_opens {X : Type (u + 1)} [TopologicalSpace X]
    [Small.{u} (Opens X)] (V : Opens X) (S : Set (Opens X)) :
    FunctorToTypes.Small.{u} (nerve (posetSubBelow (· ∈ S) V)ᵒᵖ) := by
  let : Small.{u} (posetSubBelow (· ∈ S) V) :=
    small_of_injective (f := (Subtype.val : posetSubBelow (· ∈ S) V → Opens X))
      Subtype.val_injective
  rintro ⟨n⟩
  exact small_of_injective
    (β := Fin (n.len + 1) → Shrink.{u} (posetSubBelow (· ∈ S) V))
    (f := fun F k ↦ equivShrink.{u} (posetSubBelow (· ∈ S) V) (F.obj k).unop)
    (fun F₁ F₂ h ↦ CategoryTheory.Functor.ext
      (fun k ↦ Opposite.unop_injective ((equivShrink.{u} _).injective (congrFun h k)))
      (fun _ _ _ ↦ Subsingleton.elim _ _))

/-- If `X : Type (u + 1)` is `u`-small (for instance `ULift.{u + 1} X₀` for `X₀ : Type u`), every
covering-sieve poset nerve over `X` satisfies `FunctorToTypes.Small.{u}`. -/
theorem small_nerve_posetSubBelow_of_small {X : Type (u + 1)} [TopologicalSpace X]
    [Small.{u} X] (V : Opens X) (S : Set (Opens X)) :
    FunctorToTypes.Small.{u} (nerve (posetSubBelow (· ∈ S) V)ᵒᵖ) := by
  let : Small.{u} (Opens X) := small_opens_of_small X
  exact small_nerve_posetSubBelow_of_small_opens V S

/-- Under an explicit `FunctorToTypes.Small.{u}` hypothesis on covering-sieve shapes over
`X : Type (u + 1)`, the quasicategory `spaces.{u}` admits covering-sieve limits over `X`. -/
theorem admitsCoveringSieveLimits_spaces {X : Type (u + 1)} [TopologicalSpace X]
    (hSmall : ∀ (V : Opens X) (S : Set (Opens X)), IsCoveringSieve V S →
      FunctorToTypes.Small.{u} (nerve (posetSubBelow (· ∈ S) V)ᵒᵖ)) :
    AdmitsCoveringSieveLimits X spaces.{u} := by
  intro V S hS p
  let : FunctorToTypes.Small.{u} (nerve (posetSubBelow (· ∈ S) V)ᵒᵖ) := hSmall V S hS
  obtain ⟨q, hq, -, hLim⟩ := exists_limitDiagram_spaces p
  exact ⟨q, hq, hLim⟩

/-- For any `u`-small space `X : Type (u + 1)` (`[Small.{u} X]`), `spaces.{u}` admits all
covering-sieve limits over `X`. -/
theorem admitsCoveringSieveLimits_spaces_of_small (X : Type (u + 1)) [TopologicalSpace X]
    [Small.{u} X] : AdmitsCoveringSieveLimits X spaces.{u} :=
  admitsCoveringSieveLimits_spaces fun V S _ ↦ small_nerve_posetSubBelow_of_small V S

/-- Parameterwise `IsSheaf` criterion for diagrams `H : nerve (Opens X)ᵒᵖ ⟶ presheaves D₀` into
the presheaf quasicategory on any small simplicial set `D₀ : SSet.{u}`, under explicit
`FunctorToTypes.Small.{u}` covering shapes. -/
theorem isSheaf_presheaves_iff {X : Type (u + 1)} [TopologicalSpace X]
    (hSmall : ∀ (V : Opens X) (S : Set (Opens X)), IsCoveringSieve V S →
      FunctorToTypes.Small.{u} (nerve (posetSubBelow (· ∈ S) V)ᵒᵖ))
    (D₀ : SSet.{u}) (H : nerve (Opens X)ᵒᵖ ⟶ presheaves D₀) :
    IsSheaf H ↔
      ∀ d : D₀.op _⦋0⦌,
        IsSheaf (H ≫ evalAtVertex (ULift.up d : ((SSet.uliftFunctor.{u + 1, u}).obj D₀.op) _⦋0⦌)
          spaces.{u}) :=
  (isSheaf_functor_iff (admitsCoveringSieveLimits_spaces hSmall) H).trans
    ⟨fun h d ↦ h (ULift.up d), fun h ⟨d⟩ ↦ h d⟩

/-- Canonical currying isomorphism
`Shv(X; P(D₀)) ≅ Fun((uliftFunctor.obj D₀ᵒᵖ), Shv(X; spaces.{u}))` for any small simplicial set
`D₀ : SSet.{u}` (in particular any small quasicategory or `nerve 𝒟`), over
`functorSwapIso (nerve (Opens X)ᵒᵖ) ((SSet.uliftFunctor.{u + 1, u}).obj D₀.op) spaces.{u}`. -/
def presheafSheafCurryingIso {X : Type (u + 1)} [TopologicalSpace X]
    (hSmall : ∀ (V : Opens X) (S : Set (Opens X)), IsCoveringSieve V S →
      FunctorToTypes.Small.{u} (nerve (posetSubBelow (· ∈ S) V)ᵒᵖ))
    (D₀ : SSet.{u}) :
    (sheavesOfSpace X (presheaves D₀) : SSet.{u + 1}) ≅
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj D₀.op)).obj
        (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
  sheafCurryingIso X ((SSet.uliftFunctor.{u + 1, u}).obj D₀.op) spaces.{u}
    (admitsCoveringSieveLimits_spaces hSmall)

@[reassoc (attr := simp)]
theorem presheafSheafCurryingIso_hom_comp_ihom_map_ι {X : Type (u + 1)} [TopologicalSpace X]
    (hSmall : ∀ (V : Opens X) (S : Set (Opens X)), IsCoveringSieve V S →
      FunctorToTypes.Small.{u} (nerve (posetSubBelow (· ∈ S) V)ᵒᵖ))
    (D₀ : SSet.{u}) :
    (presheafSheafCurryingIso hSmall D₀).hom ≫
        (ihom ((SSet.uliftFunctor.{u + 1, u}).obj D₀.op)).map (sheavesOfSpace X spaces.{u}).ι =
      (sheavesOfSpace X (presheaves D₀)).ι ≫
        (functorSwapIso (nerve (Opens X)ᵒᵖ) ((SSet.uliftFunctor.{u + 1, u}).obj D₀.op)
          spaces.{u}).hom :=
  sheafCurryingIso_hom_comp_ihom_map_ι X _ spaces.{u} (admitsCoveringSieveLimits_spaces hSmall)

theorem presheafSheafCurryingIso_hom_evalAtVertex_sheafEvaluation
    {X : Type (u + 1)} [TopologicalSpace X]
    (hSmall : ∀ (V : Opens X) (S : Set (Opens X)), IsCoveringSieve V S →
      FunctorToTypes.Small.{u} (nerve (posetSubBelow (· ∈ S) V)ᵒᵖ))
    (D₀ : SSet.{u}) (d : D₀.op _⦋0⦌) (V : Opens X) :
    (presheafSheafCurryingIso hSmall D₀).hom ≫
        evalAtVertex (ULift.up d : ((SSet.uliftFunctor.{u + 1, u}).obj D₀.op) _⦋0⦌)
          (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ≫
        sheafEvaluation spaces.{u} V =
      sheafEvaluation (presheaves D₀) V ≫
        evalAtVertex (ULift.up d : ((SSet.uliftFunctor.{u + 1, u}).obj D₀.op) _⦋0⦌) spaces.{u} :=
  sheafCurryingIso_hom_evalAtVertex_sheafEvaluation X ((SSet.uliftFunctor.{u + 1, u}).obj D₀.op)
    spaces.{u} (admitsCoveringSieveLimits_spaces hSmall) (ULift.up d) V

/-- For any full reflective subcategory `C = fullSubcategory (presheaves D₀) P` with reflector `L`,
`IsSheaf` on `C`-valued presheaves agrees with `IsSheaf` after composing with `C.ι` and is detected
pointwise on `D₀.op _⦋0⦌` under `hSmall`. -/
theorem isSheaf_reflectivePresheafSubcategory_iff {X : Type (u + 1)} [TopologicalSpace X]
    (hSmall : ∀ (V : Opens X) (S : Set (Opens X)), IsCoveringSieve V S →
      FunctorToTypes.Small.{u} (nerve (posetSubBelow (· ∈ S) V)ᵒᵖ))
    {D₀ : SSet.{u}} (P : ObjectProperty (presheaves D₀).HomotopyCategory)
    {L : presheaves D₀ ⟶ (fullSubcategory (presheaves D₀) P : SSet.{u + 1})}
    (hAdj : IsQuasicategoryLeftAdjoint L (fullSubcategory (presheaves D₀) P).ι)
    (F : nerve (Opens X)ᵒᵖ ⟶ (fullSubcategory (presheaves D₀) P : SSet.{u + 1})) :
    IsSheaf F ↔
      ∀ d : D₀.op _⦋0⦌,
        IsSheaf (F ≫ (fullSubcategory (presheaves D₀) P).ι ≫
          evalAtVertex (ULift.up d : ((SSet.uliftFunctor.{u + 1, u}).obj D₀.op) _⦋0⦌)
            spaces.{u}) :=
  (isSheaf_fullSubcategory_ι_iff_of_rightAdjoint P hAdj F).trans
    ((isSheaf_presheaves_iff hSmall D₀ (F ≫ (fullSubcategory (presheaves D₀) P).ι)).trans
      (forall_congr' fun _ ↦ by rw [Category.assoc]))

/-- **First paragraph of HTT Theorem 7.3.3.9 (intersection identification for a reflective
subcategory of presheaves).**
For any small simplicial set `D₀ : SSet.{u}` (no finite-limit assumption on `D₀` required) and any
full reflective subcategory `C = fullSubcategory (presheaves D₀) P` with reflector `L`, the image
of `Shv(X; C)` in `Fun(N(Opens X)ᵒᵖ, P(D₀))` equals the literal intersection
`Subcomplex.range ((ihom (nerve (Opens X)ᵒᵖ)).map C.ι) ⊓ sheavesOfSpace X (presheaves D₀)`. -/
theorem range_reflectivePresheafSheaves_eq_inf (X : Type (u + 1)) [TopologicalSpace X]
    {D₀ : SSet.{u}} (P : ObjectProperty (presheaves D₀).HomotopyCategory)
    {L : presheaves D₀ ⟶ (fullSubcategory (presheaves D₀) P : SSet.{u + 1})}
    (hAdj : IsQuasicategoryLeftAdjoint L (fullSubcategory (presheaves D₀) P).ι) :
    Subcomplex.range
        ((sheavesOfSpace X (fullSubcategory (presheaves D₀) P : SSet.{u + 1})).ι ≫
          (ihom (nerve (Opens X)ᵒᵖ)).map (fullSubcategory (presheaves D₀) P).ι) =
      Subcomplex.range ((ihom (nerve (Opens X)ᵒᵖ)).map (fullSubcategory (presheaves D₀) P).ι) ⊓
        sheavesOfSpace X (presheaves D₀) :=
  range_sheavesOfSpace_comp_ihom_map_eq_inf_of_rightAdjoint P hAdj

/-- Canonical simplicial isomorphism between `Shv(X; C)` and the intersection
`Subcomplex.range ((ihom (nerve (Opens X)ᵒᵖ)).map C.ι) ⊓ sheavesOfSpace X (presheaves D₀)` for any
full reflective subcategory `C = fullSubcategory (presheaves D₀) P`. -/
def reflectivePresheafSheavesIsoIntersection (X : Type (u + 1)) [TopologicalSpace X]
    {D₀ : SSet.{u}} (P : ObjectProperty (presheaves D₀).HomotopyCategory)
    {L : presheaves D₀ ⟶ (fullSubcategory (presheaves D₀) P : SSet.{u + 1})}
    (hAdj : IsQuasicategoryLeftAdjoint L (fullSubcategory (presheaves D₀) P).ι) :
    (sheavesOfSpace X (fullSubcategory (presheaves D₀) P : SSet.{u + 1}) : SSet.{u + 1}) ≅
      ((Subcomplex.range
          ((ihom (nerve (Opens X)ᵒᵖ)).map (fullSubcategory (presheaves D₀) P).ι) ⊓
          sheavesOfSpace X (presheaves D₀) :
        ((ihom (nerve (Opens X)ᵒᵖ)).obj (presheaves D₀)).Subcomplex) : SSet.{u + 1}) :=
  sheavesOfSpaceIsoIntersection P (preservesCoveringSieveLimits_of_rightAdjoint X hAdj)

/-- Nerve-opposite specialization `D₀ = nerve 𝒟` for an ordinary small category `𝒟 : Type u`
(`[SmallCategory 𝒟]`), identifying `Shv(X; P(N(𝒟)))` with
`Fun(uliftFunctor.obj (nerve 𝒟ᵒᵖ), Shv(X; spaces.{u}))` via `nerveOpIso 𝒟`. -/
def presheafNerveSheafCurryingIso {X : Type (u + 1)} [TopologicalSpace X]
    (hSmall : ∀ (V : Opens X) (S : Set (Opens X)), IsCoveringSieve V S →
      FunctorToTypes.Small.{u} (nerve (posetSubBelow (· ∈ S) V)ᵒᵖ))
    (𝒟 : Type u) [SmallCategory 𝒟] :
    (sheavesOfSpace X (presheaves (nerve 𝒟)) : SSet.{u + 1}) ≅
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve 𝒟ᵒᵖ))).obj
        (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
  presheafSheafCurryingIso hSmall (nerve 𝒟) ≪≫
    { hom := (pre ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso 𝒟).hom)).app _
      inv := (pre ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso 𝒟).inv)).app _
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← Functor.map_comp,
          Iso.inv_hom_id, CategoryTheory.Functor.map_id, MonoidalClosed.pre_id, NatTrans.id_app]
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← Functor.map_comp,
          Iso.hom_inv_id, CategoryTheory.Functor.map_id, MonoidalClosed.pre_id, NatTrans.id_app] }

end

end HigherToposTheory.CoefficientSheafIntersection
