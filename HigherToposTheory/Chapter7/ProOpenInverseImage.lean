module

public import HigherToposTheory.Chapter7.InverseImageSheaves
public import HigherToposTheory.Chapter7.MonotoneCollage
public import HigherToposTheory.Chapter7.PosetSquareFamilies
public import HigherToposTheory.Chapter7.ProOpenSheafRestriction

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.LeftAdjointSpaces
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.CompactOrOpenSubsets
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter7.CoherentGlobalSections
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.SheafKSheafEquivalence

/-!
# Inverse images to pro-open subspaces of spectral spaces

Let `X` be a spectral space and `T = ⋂ 𝓕` the pro-open subspace cut out by a compact-open filter
`𝓕` (`Chapter7/ProOpenSheafRestriction.lean`). Let `j : T ⟶ X` be the inclusion and `j^*` the
Book's inverse image `sheafPullback j`, which is chosen as some left adjoint of the direct image.
For every sheaf of spaces `F` on `X` and every compact open `K` of `T` we show
```
  colim_{U ∈ N_X(K)} F(U) ≃ (j^* F)(K),
```
where `N_X(K)` is the set of compact opens `U` of `X` with `K ⊆ U ∩ T`, ordered by shrinking. In
particular `Γ(T, j^* F)` is the colimit of `F(U)` over the members `U` of `𝓕`. This is part (b) of
[Hub #4112](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4112),
a prerequisite towards
[HTT Remark 7.3.6.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=804) (printed p. 786).
It follows the plan of the issue (§2), with binary unions in place of finite covers.

## Main results

- `CompactOpenFilter.trace`: the lattice map `U ↦ U ∩ T` from the compact opens of `X` to those of
  `T`.
- `CompactOpenFilter.isCompactOpenSheaf_extension`: the left Kan extension along `trace` of a
  presheaf on the compact opens of `X` satisfies the conditions of
  [HTT Theorem 7.3.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=797) whenever the
  presheaf does.
- `CompactOpenFilter.areHomotopic_sheafPullback_coherentSheafRestriction`: under the equivalences
  of HTT Theorem 7.3.5.2 the inverse image `j^*` corresponds to this left Kan extension.
- `CompactOpenFilter.exists_isColimitDiagram_sheafPullback`: the colimit formula. The base of the
  colimit diagram is the restriction of `F` itself to `N_X(K)` and its cone point is the value of
  `j^* F` at `K`.
- `CompactOpenFilter.exists_isColimitDiagram_sheafPullback_top`: the global sections
  `Γ(T, j^* F)` are the colimit of `F` over the members of `𝓕`.

## Proof

The left Kan extension `E(F)` along `trace` exists, is left exact and is left adjoint to the
precomposition with `trace` (`exists_leftAdjoint_collage`). It is computed on the collage of
`trace`, so that its values `E(F)(K) = colim_{U ∈ N_X(K)} F(U)` come with their colimit cones.

Let `F` satisfy the conditions of HTT Theorem 7.3.5.2. The empty open of `X` is the least element
of `N_X(∅)`, so `E(F)(∅) ≃ F(∅)` is final. For compact opens `K₁` and `K₂` of `T` consider the pairs
`(U₁, U₂)` of compact opens of `X` with `Kᵢ ⊆ Uᵢ ∩ T`. They are directed downwards, and the squares
of `U₁ ∪ U₂`, `U₁`, `U₂` and `U₁ ∩ U₂` are pullback squares. The unions, the components and the
intersections of these pairs are cofinal in `N_X(K₁ ∪ K₂)`, `N_X(K₁)`, `N_X(K₂)` and `N_X(K₁ ∩ K₂)`.
For the intersections this is patch compactness: given a compact open `W` with `K₁ ∩ K₂ ⊆ W`,
choose compact opens `Vᵢ` with trace `Kᵢ`; the patch closed set `(V₁ ∩ V₂) \ W` misses `T`, hence
it misses a member `U₀` of `𝓕`, and `Uᵢ = Vᵢ ∩ U₀` works. Filtered colimits of spaces are left
exact, so the square of `E(F)` at `(K₁, K₂)` is a pullback square
(`PosetSquareFamily.isPullbackSquare_of_isColimitDiagram`).

Precomposition with `trace` corresponds to the direct image `j_*` under the restrictions to compact
opens, on the nose. The adjunction restricts to compact-open sheaves, and transporting it along the
equivalences of HTT Theorem 7.3.5.2 gives a left adjoint of `j_*`. By uniqueness of left adjoints
it is homotopic to `sheafPullback j`.

## Scope

The colimit diagram has the actual values and restriction maps of `F` as its base, and the actual
value of the chosen `j^* F` as its cone point. Its legs come from the homotopy between `j^*` and
the transported Kan extension; they are not identified here with the unit `F ⟶ j_* j^* F` followed
by restrictions, and naturality in `K` and in the filter is not formalized. Nothing about
Berkovich or Zariski–Riemann spaces of HTT Remark 7.3.6.12 is formalized.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace Topology MonoidalClosed
open HigherToposTheory.FunctorFilteredColimits
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.ProOpenSheafRestriction

noncomputable section

open MonotoneCollage

/-! ### Maps of collages -/

section CollageMap

variable {P Q P' Q' : Type (u + 1)} [PartialOrder P] [PartialOrder Q] [PartialOrder P']
  [PartialOrder Q'] {f : Q →o P} {f' : Q' →o P'}

/-- A map of collages, given by monotone maps of the sources and of the targets which are
compatible with `f` and `f'` up to `≤`. -/
@[expose] def collageMap (α : Q' →o Q) (β : P' →o P) (h : ∀ q, β (f' q) ≤ f (α q)) :
    MonotoneCollage f' →o MonotoneCollage f where
  toFun
    | source q => source (α q)
    | target p => target (β p)
  monotone' x y hxy := by
    cases x <;> cases y
    · exact α.monotone hxy
    · exact hxy.elim
    · exact (β.monotone hxy).trans (h _)
    · exact β.monotone hxy

@[simp] theorem collageMap_source (α : Q' →o Q) (β : P' →o P) (h : ∀ q, β (f' q) ≤ f (α q))
    (q : Q') : collageMap α β h (source q) = source (α q) := rfl

@[simp] theorem collageMap_target (α : Q' →o Q) (β : P' →o P) (h : ∀ q, β (f' q) ≤ f (α q))
    (p : P') : collageMap α β h (target p) = target (β p) := rfl

end CollageMap

namespace CompactOpenFilter

variable {X : Type (u + 1)} [TopologicalSpace X] [SpectralSpace X] (𝓕 : CompactOpenFilter X)

/-- The pro-open subspace of a compact-open filter is spectral. -/
instance spectralSpace_core' : SpectralSpace 𝓕.core := 𝓕.spectralSpace_core

/-! ### The trace map -/

/-- The trace `U ↦ U ∩ T` of a compact open of `X` on the core `T` of the filter. -/
@[expose] def trace : CompactOpen X →o CompactOpen 𝓕.core where
  toFun U := ⟨⟨(↑) ⁻¹' (U.1 : Set X), (𝓕.isOpen_isCompact_trace U.1.isOpen U.2).1⟩,
    (𝓕.isOpen_isCompact_trace U.1.isOpen U.2).2⟩
  monotone' _ _ h _ hx := h hx

@[simp] theorem coe_trace (U : CompactOpen X) :
    ((𝓕.trace U).1 : Set 𝓕.core) = (↑) ⁻¹' (U.1 : Set X) := rfl

theorem trace_bot : 𝓕.trace ⊥ = ⊥ := rfl

theorem trace_sup (U V : CompactOpen X) : 𝓕.trace (U ⊔ V) = 𝓕.trace U ⊔ 𝓕.trace V := rfl

theorem trace_inf (U V : CompactOpen X) : 𝓕.trace (U ⊓ V) = 𝓕.trace U ⊓ 𝓕.trace V := rfl

/-- `N_X(K)` is nonempty: the whole space lies in it. -/
theorem exists_le_trace (K : CompactOpen 𝓕.core) : ∃ U, K ≤ 𝓕.trace U := ⟨⊤, le_top⟩

/-- `N_X(K)` is directed downwards. -/
theorem exists_le_trace_inf (K : CompactOpen 𝓕.core) (U₁ U₂ : CompactOpen X)
    (h₁ : K ≤ 𝓕.trace U₁) (h₂ : K ≤ 𝓕.trace U₂) :
    ∃ U, U ≤ U₁ ∧ U ≤ U₂ ∧ K ≤ 𝓕.trace U :=
  ⟨U₁ ⊓ U₂, inf_le_left, inf_le_right, (le_inf h₁ h₂).trans_eq (𝓕.trace_inf U₁ U₂).symm⟩

/-- **Simultaneous shrinking for two compact opens.** If `K₁ ∩ K₂ ⊆ W ∩ T`, then there are compact
opens `U₁` and `U₂` with `Kᵢ ⊆ Uᵢ ∩ T` and `U₁ ∩ U₂ ⊆ W`. -/
theorem exists_inf_le (K₁ K₂ : CompactOpen 𝓕.core) (W : CompactOpen X)
    (h : K₁ ⊓ K₂ ≤ 𝓕.trace W) :
    ∃ U₁ U₂ : CompactOpen X, K₁ ≤ 𝓕.trace U₁ ∧ K₂ ≤ 𝓕.trace U₂ ∧ U₁ ⊓ U₂ ≤ W := by
  obtain ⟨V₁, hV₁o, hV₁c, -, hV₁⟩ := 𝓕.exists_trace_subset K₁.1.isOpen K₁.2 isOpen_univ
    (Set.subset_univ _)
  obtain ⟨V₂, hV₂o, hV₂c, -, hV₂⟩ := 𝓕.exists_trace_subset K₂.1.isOpen K₂.2 isOpen_univ
    (Set.subset_univ _)
  have hbad : IsClosed[constructibleTopology X] ((V₁ ∩ V₂) \ (W.1 : Set X)) :=
    @IsClosed.sdiff X _ _ (constructibleTopology X)
      (@IsClosed.inter X _ _ (constructibleTopology X)
        (hV₁c.isClosed_constructibleTopology_of_isOpen hV₁o)
        (hV₂c.isClosed_constructibleTopology_of_isOpen hV₂o))
      (W.2.isOpen_constructibleTopology_of_isOpen W.1.isOpen)
  have hdisj : Disjoint ((V₁ ∩ V₂) \ (W.1 : Set X)) 𝓕.core := by
    refine Set.disjoint_left.2 fun x hx hxT ↦ hx.2 ?_
    have hx₁ : (⟨x, hxT⟩ : 𝓕.core) ∈ (K₁.1 : Set 𝓕.core) := by rw [← hV₁]; exact hx.1.1
    have hx₂ : (⟨x, hxT⟩ : 𝓕.core) ∈ (K₂.1 : Set 𝓕.core) := by rw [← hV₂]; exact hx.1.2
    exact h ⟨hx₁, hx₂⟩
  obtain ⟨U₀, hU₀, hd⟩ := 𝓕.exists_mem_disjoint hbad hdisj
  have hU₀o := 𝓕.isOpen_of_mem U₀ hU₀
  have hU₀c := 𝓕.isCompact_of_mem U₀ hU₀
  let U₁ : CompactOpen X := ⟨⟨V₁ ∩ U₀, hV₁o.inter hU₀o⟩,
    QuasiSeparatedSpace.inter_isCompact _ _ hV₁o hV₁c hU₀o hU₀c⟩
  let U₂ : CompactOpen X := ⟨⟨V₂ ∩ U₀, hV₂o.inter hU₀o⟩,
    QuasiSeparatedSpace.inter_isCompact _ _ hV₂o hV₂c hU₀o hU₀c⟩
  refine ⟨U₁, U₂, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine ⟨?_, 𝓕.core_subset hU₀ x.2⟩
    change x ∈ (↑) ⁻¹' V₁
    rw [hV₁]
    exact hx
  · refine ⟨?_, 𝓕.core_subset hU₀ x.2⟩
    change x ∈ (↑) ⁻¹' V₂
    rw [hV₂]
    exact hx
  · by_contra hxW
    exact Set.disjoint_left.1 hd ⟨⟨hx.1.1, hx.2.1⟩, hxW⟩ hx.1.2


/-! ### The left Kan extension along the trace map -/

variable [Small.{u} X]

/-- The left Kan extension of presheaves of spaces along `trace`, as presheaves on the collage of
`trace`. On the compact opens of `X` it is the identity, and its value at a compact open `K` of `T`
is the colimit of the values at the compact opens `U` of `X` with `K ⊆ U ∩ T`. -/
def extension : (ihom (nerve (CompactOpen X)ᵒᵖ)).obj spaces.{u} ⟶
    (ihom (nerve (MonotoneCollage 𝓕.trace)ᵒᵖ)).obj spaces.{u} :=
  (exists_leftAdjoint_collage 𝓕.trace 𝓕.exists_le_trace 𝓕.exists_le_trace_inf).choose

/-- The left Kan extension along `trace`, as presheaves on the compact opens of `T`. -/
abbrev traceExtension : (ihom (nerve (CompactOpen X)ᵒᵖ)).obj spaces.{u} ⟶
    (ihom (nerve (CompactOpen 𝓕.core)ᵒᵖ)).obj spaces.{u} :=
  𝓕.extension ≫ (pre (nerveMap (targetHom 𝓕.trace).monotone.functor.op)).app spaces.{u}

/-- The left Kan extension along `trace` is left adjoint to the precomposition with `trace`. -/
theorem traceExtension_isLeftAdjoint :
    IsQuasicategoryLeftAdjoint 𝓕.traceExtension
      ((pre (nerveMap 𝓕.trace.monotone.functor.op)).app spaces.{u}) :=
  (exists_leftAdjoint_collage 𝓕.trace 𝓕.exists_le_trace 𝓕.exists_le_trace_inf).choose_spec.1

/-- The left Kan extension along `trace` is left exact. -/
theorem isLeftExact_traceExtension : IsLeftExact 𝓕.traceExtension :=
  (exists_leftAdjoint_collage 𝓕.trace 𝓕.exists_le_trace 𝓕.exists_le_trace_inf).choose_spec.2.1

theorem extension_comp_pre_source :
    𝓕.extension ≫ (pre (nerveMap (sourceOrderHom 𝓕.trace).monotone.functor.op)).app spaces.{u} =
      𝟙 _ :=
  (exists_leftAdjoint_collage 𝓕.trace 𝓕.exists_le_trace 𝓕.exists_le_trace_inf).choose_spec.2.2.1

/-- The extension of a presheaf `F₀` on the compact opens of `X` to the collage of `trace`. -/
@[expose] def extensionDiagram (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) :
    nerve (MonotoneCollage 𝓕.trace)ᵒᵖ ⟶ spaces.{u} :=
  (functionSpaceVertexEquiv _ spaces.{u}).symm
    (𝓕.extension.app (op ⦋0⦌) (functionSpaceVertexEquiv _ spaces.{u} F₀))

/-- The values of the extension are colimits over the compact opens of `X`. -/
theorem isColimitDiagram_extensionDiagram (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u})
    (x : MonotoneCollage 𝓕.trace) :
    IsColimitDiagram (posetCocone (IsSource 𝓕.trace) x ≫ 𝓕.extensionDiagram F₀) :=
  (exists_leftAdjoint_collage 𝓕.trace 𝓕.exists_le_trace
    𝓕.exists_le_trace_inf).choose_spec.2.2.2 _ x

/-- The extension restricts to `F₀` on the compact opens of `X`. -/
theorem sourceOrderHom_comp_extensionDiagram (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) :
    nerveMap (sourceOrderHom 𝓕.trace).monotone.functor.op ≫ 𝓕.extensionDiagram F₀ = F₀ := by
  apply (functionSpaceVertexEquiv _ spaces.{u}).injective
  rw [← functionSpaceVertexEquiv_pre, extensionDiagram, Equiv.apply_symm_apply]
  have h := ConcreteCategory.congr_hom (congr_app 𝓕.extension_comp_pre_source (op ⦋0⦌))
    (functionSpaceVertexEquiv _ spaces.{u} F₀)
  exact h

theorem extensionDiagram_source (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) (U : CompactOpen X) :
    (𝓕.extensionDiagram F₀).app (op ⦋0⦌) (posetOpVertex (source U)) =
      F₀.app (op ⦋0⦌) (posetOpVertex U) := by
  have h := ConcreteCategory.congr_hom
    (congr_app (𝓕.sourceOrderHom_comp_extensionDiagram F₀) (op ⦋0⦌)) (posetOpVertex U)
  exact h

/-- The cone point of a cocone of the form `posetCocone Q u ≫ G`. -/
private theorem colimitConeApex_posetCocone {P : Type (u + 1)} [PartialOrder P] (Q : P → Prop)
    (u : P) (G : nerve Pᵒᵖ ⟶ spaces.{u}) :
    colimitConeApex (posetCocone Q u ≫ G) = G.app (op ⦋0⦌) (posetOpVertex u) := by
  change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ posetCocone Q u ≫ G) = _
  rw [posetCocone_inr_assoc, SSet.const_comp, SSet.yonedaEquiv_const]

/-- **The value at the empty set.** If `F₀(∅)` is final, then so is the value of the extension at
the empty compact open of `T`. The empty open of `X` is the least element of `N_X(∅)`. -/
theorem isFinal_extensionDiagram_target_bot {F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}}
    (hF : IsFinal spaces.{u} (F₀.app (op ⦋0⦌) (posetOpVertex (⊥ : CompactOpen X)))) :
    IsFinal spaces.{u}
      ((𝓕.extensionDiagram F₀).app (op ⦋0⦌) (posetOpVertex (target (⊥ : CompactOpen 𝓕.core)))) := by
  let G := 𝓕.extensionDiagram F₀
  let Q := IsSource 𝓕.trace
  have hsrc {x : MonotoneCollage 𝓕.trace} (hx : Q x) : source ⊥ ≤ x := by
    obtain ⟨q, rfl⟩ := hx
    exact (bot_le : ⊥ ≤ q)
  have htgt {x : MonotoneCollage 𝓕.trace} (hx : Q x) : target ⊥ ≤ x := by
    obtain ⟨q, rfl⟩ := hx
    exact (bot_le : ⊥ ≤ 𝓕.trace q)
  let o : posetSubAbove Q (target ⊥) ≃o posetSubAbove Q (source ⊥) :=
    { toFun x := ⟨x.1, hsrc x.2.2, x.2.2⟩
      invFun x := ⟨x.1, htgt x.2.2, x.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  let e := nerveOpOrderIso o
  let g : simplicialJoin (nerve (posetSubAbove Q (target ⊥))ᵒᵖ) (Δ[0] : SSet.{u + 1}) ⟶
      simplicialJoin (nerve (posetSubAbove Q (source ⊥))ᵒᵖ) (Δ[0] : SSet.{u + 1}) :=
    simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))
  have h₁ : IsColimitDiagram (posetCocone Q (target ⊥) ≫ G) :=
    𝓕.isColimitDiagram_extensionDiagram F₀ _
  have h₂ : IsColimitDiagram (g ≫ posetCocone Q (source ⊥) ≫ G) :=
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) _).1
      (isColimitDiagram_posetCocone_of_prop G ⟨⊥, rfl⟩)
  have hb₀ : simplicialJoinInl (nerve (posetSubAbove Q (target ⊥))ᵒᵖ) (Δ[0] : SSet.{u + 1}) ≫
      posetCocone Q (target ⊥) ≫ G =
      simplicialJoinInl (nerve (posetSubAbove Q (target ⊥))ᵒᵖ) (Δ[0] : SSet.{u + 1}) ≫ g ≫
        posetCocone Q (source ⊥) ≫ G := by
    rw [reassoc_of% (joinInl_map e.hom (𝟙 (Δ[0] : SSet.{u + 1})) :
      simplicialJoinInl _ _ ≫ g = e.hom ≫ simplicialJoinInl _ _), posetCocone_inl_assoc,
      posetCocone_inl_assoc]
    rfl
  have hb : simplicialRightConeDiagram.app _ ≫ posetCocone Q (target ⊥) ≫ G =
      simplicialRightConeDiagram.app _ ≫ g ≫ posetCocone Q (source ⊥) ≫ G := hb₀
  have ha₂ : colimitConeApex (g ≫ posetCocone Q (source ⊥) ≫ G) =
      G.app (op ⦋0⦌) (posetOpVertex (source ⊥)) := by
    change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ g ≫ posetCocone Q (source ⊥) ≫ G) = _
    rw [reassoc_of% (joinInr_map e.hom (𝟙 (Δ[0] : SSet.{u + 1})) :
      simplicialJoinInr _ _ ≫ g = 𝟙 _ ≫ simplicialJoinInr _ _),
      posetCocone_inr_assoc, SSet.const_comp, SSet.yonedaEquiv_const]
  obtain ⟨i⟩ := h₁.nonempty_apex_iso h₂
    ((congrArg (fun t ↦ AreHomotopic t
      (simplicialRightConeDiagram.app _ ≫ g ≫ posetCocone Q (source ⊥) ≫ G)) hb).mpr
        (AreHomotopic.refl _))
  have ha₁ : colimitConeApex (posetCocone Q (target ⊥) ≫ G) =
      G.app (op ⦋0⦌) (posetOpVertex (target ⊥)) := colimitConeApex_posetCocone _ _ _
  refine isFinal_of_nonempty_iso ?_
    ⟨(eqToIso (congrArg HomotopyCategory.mk ha₁.symm) ≪≫ i ≪≫
      eqToIso (congrArg HomotopyCategory.mk ha₂)).symm⟩
  rw [𝓕.extensionDiagram_source]
  exact hF

/-! ### Pairs of compact opens -/

/-- The union of a pair of compact opens. -/
private def supHom (Y : Type (u + 1)) [TopologicalSpace Y] :
    CompactOpen Y × CompactOpen Y →o CompactOpen Y :=
  ⟨fun p ↦ p.1 ⊔ p.2, fun _ _ h ↦ sup_le_sup h.1 h.2⟩

/-- The intersection of a pair of compact opens. -/
private def infHom (Y : Type (u + 1)) [TopologicalSpace Y] [QuasiSeparatedSpace Y] :
    CompactOpen Y × CompactOpen Y →o CompactOpen Y :=
  ⟨fun p ↦ p.1 ⊓ p.2, fun _ _ h ↦ inf_le_inf h.1 h.2⟩

/-- The pairs of compact opens of `X`, and of `T`, as the collage of the trace on both factors. -/
private abbrev Pairs := MonotoneCollage (𝓕.trace.prodMap 𝓕.trace)

/-- The squares of `U₁ ∪ U₂`, `U₁`, `U₂` and `U₁ ∩ U₂` for pairs of compact opens of `X`, and the
same for pairs of compact opens of `T`, in the collage of `trace`. -/
private def pairSquares : PosetSquareFamily 𝓕.Pairs (MonotoneCollage 𝓕.trace) where
  w := collageMap (supHom X) (supHom 𝓕.core) fun _ ↦ le_rfl
  u := collageMap OrderHom.fst OrderHom.fst fun _ ↦ le_rfl
  v := collageMap OrderHom.snd OrderHom.snd fun _ ↦ le_rfl
  t := collageMap (infHom X) (infHom 𝓕.core) fun _ ↦ le_rfl
  hu x := by
    cases x with
    | source q => exact (le_sup_left : q.1 ≤ q.1 ⊔ q.2)
    | target p => exact (le_sup_left : p.1 ≤ p.1 ⊔ p.2)
  hv x := by
    cases x with
    | source q => exact (le_sup_right : q.2 ≤ q.1 ⊔ q.2)
    | target p => exact (le_sup_right : p.2 ≤ p.1 ⊔ p.2)
  htu x := by
    cases x with
    | source q => exact (inf_le_left : q.1 ⊓ q.2 ≤ q.1)
    | target p => exact (inf_le_left : p.1 ⊓ p.2 ≤ p.1)
  htv x := by
    cases x with
    | source q => exact (inf_le_right : q.1 ⊓ q.2 ≤ q.2)
    | target p => exact (inf_le_right : p.1 ⊓ p.2 ≤ p.2)

omit [Small.{u} X] in
private theorem isSource_corner (p : SquarePoset.{u + 1}) {a : 𝓕.Pairs}
    (ha : IsSource _ a) : IsSource 𝓕.trace (𝓕.pairSquares.corner p a) := by
  obtain ⟨q, rfl⟩ := ha
  obtain ⟨⟨i, j⟩⟩ := p
  fin_cases i <;> fin_cases j <;> exact ⟨_, rfl⟩

omit [Small.{u} X] in
/-- Pairs of compact opens of `X` above a pair of compact opens of `T` are directed downwards, also
below a given bound for a corner. -/
private theorem directedOn_pairs {r : 𝓕.Pairs} {B : 𝓕.Pairs → Prop}
    (hB : ∀ a b, a ≤ b → B b → B a) :
    DirectedOn (· ≥ ·) {a | r ≤ a ∧ IsSource _ a ∧ B a} := by
  rintro a ⟨ha, ⟨qa, rfl⟩, haB⟩ b ⟨hb, ⟨qb, rfl⟩, -⟩
  let c : 𝓕.Pairs := source (qa.1 ⊓ qb.1, qa.2 ⊓ qb.2)
  have hca : c ≤ source qa := (⟨inf_le_left, inf_le_left⟩ : (qa.1 ⊓ qb.1, qa.2 ⊓ qb.2) ≤ qa)
  have hcb : c ≤ source qb := (⟨inf_le_right, inf_le_right⟩ : (qa.1 ⊓ qb.1, qa.2 ⊓ qb.2) ≤ qb)
  refine ⟨c, ⟨?_, ⟨_, rfl⟩, hB c _ hca haB⟩, hca, hcb⟩
  cases r with
  | source q => exact le_inf (α := CompactOpen X × CompactOpen X) ha hb
  | target p => exact le_inf (α := CompactOpen 𝓕.core × CompactOpen 𝓕.core) ha hb

/-- **Pullback squares on `T`.** If `F₀` sends the squares of compact opens of `X` to pullback
squares, then its extension sends the squares of `K₁ ∪ K₂`, `K₁`, `K₂` and `K₁ ∩ K₂` to pullback
squares, for compact opens `K₁` and `K₂` of `T`. -/
private theorem isPullbackSquare_extensionDiagram {F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}}
    (hF : IsCompactOpenSheaf F₀) (K₁ K₂ : CompactOpen 𝓕.core) :
    IsPullbackSquare (posetSquare (𝓕.pairSquares.hu (target (K₁, K₂)))
      (𝓕.pairSquares.hv (target (K₁, K₂))) (𝓕.pairSquares.htu (target (K₁, K₂)))
      (𝓕.pairSquares.htv (target (K₁, K₂))) ≫ 𝓕.extensionDiagram F₀) := by
  let r : 𝓕.Pairs := target (K₁, K₂)
  let Q : 𝓕.Pairs → Prop := IsSource _
  let G := 𝓕.extensionDiagram F₀
  have := small_nerve_op_posetSubAbove.{u + 1, u} Q r
  have hfilt : IsFiltered (nerve (posetSubAbove Q r)ᵒᵖ) := by
    refine isFiltered_nerve_op_posetSubAbove ⟨source (⊤, ⊤), ?_, ⟨_, rfl⟩⟩ ?_
    · exact (⟨fun _ _ ↦ Set.mem_univ _, fun _ _ ↦ Set.mem_univ _⟩ :
        (K₁, K₂) ≤ (𝓕.trace ⊤, 𝓕.trace ⊤))
    · simpa only [and_true] using 𝓕.directedOn_pairs (r := r) (B := fun _ ↦ True)
        fun _ _ _ ↦ id
  obtain ⟨L⟩ := hasLeftExactFilteredColimits_spaces.{u} _ hfilt
  refine 𝓕.pairSquares.isPullbackSquare_of_isColimitDiagram G (Q := Q) (r := r) L
    (fun p ↦ ?_) fun a _ ha ↦ ?_
  · -- Each corner is the colimit over the compact opens of `X` around the corner on `T`.
    refine (isColimitDiagram_posetCocone_comp_iff (𝓕.pairSquares.corner p) G
      (Q' := IsSource 𝓕.trace) (fun a _ ha ↦ 𝓕.isSource_corner p ha)
      fun b hb hbQ ↦ ⟨?_, .inr (𝓕.directedOn_pairs fun a c hac hc ↦
        ((𝓕.pairSquares.corner p).monotone hac).trans hc)⟩).2
      (𝓕.isColimitDiagram_extensionDiagram F₀ _)
    obtain ⟨W, rfl⟩ := hbQ
    obtain ⟨⟨i, j⟩⟩ := p
    fin_cases i <;> fin_cases j
    · exact ⟨source (W, W), (⟨le_sup_left.trans hb, le_sup_right.trans hb⟩ :
        (K₁, K₂) ≤ (𝓕.trace W, 𝓕.trace W)), ⟨_, rfl⟩, (sup_le le_rfl le_rfl : W ⊔ W ≤ W)⟩
    · exact ⟨source (⊤, W), (⟨fun _ _ ↦ Set.mem_univ _, hb⟩ :
        (K₁, K₂) ≤ (𝓕.trace ⊤, 𝓕.trace W)), ⟨_, rfl⟩, (le_rfl : W ≤ W)⟩
    · exact ⟨source (W, ⊤), (⟨hb, fun _ _ ↦ Set.mem_univ _⟩ :
        (K₁, K₂) ≤ (𝓕.trace W, 𝓕.trace ⊤)), ⟨_, rfl⟩, (le_rfl : W ≤ W)⟩
    · obtain ⟨U₁, U₂, h₁, h₂, h⟩ := 𝓕.exists_inf_le K₁ K₂ W hb
      exact ⟨source (U₁, U₂), (⟨h₁, h₂⟩ : (K₁, K₂) ≤ (𝓕.trace U₁, 𝓕.trace U₂)), ⟨_, rfl⟩,
        (h : U₁ ⊓ U₂ ≤ W)⟩
  · -- The squares over pairs of compact opens of `X` are the squares of `F₀`.
    obtain ⟨⟨U₁, U₂⟩, rfl⟩ := ha
    have h := hF.isPullback_union U₁ U₂
    rw [← 𝓕.sourceOrderHom_comp_extensionDiagram F₀, ← Category.assoc,
      posetSquare_comp_nerveMap] at h
    exact h

/-- **The left Kan extension along `trace` preserves the conditions of HTT Theorem 7.3.5.2.** -/
theorem isCompactOpenSheaf_extension {F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}}
    (hF : IsCompactOpenSheaf F₀) :
    IsCompactOpenSheaf
      (nerveMap (targetHom 𝓕.trace).monotone.functor.op ≫ 𝓕.extensionDiagram F₀) where
  isFinal_empty := 𝓕.isFinal_extensionDiagram_target_bot hF.isFinal_empty
  isPullback_union K₁ K₂ := by
    rw [← Category.assoc, posetSquare_comp_nerveMap]
    exact 𝓕.isPullbackSquare_extensionDiagram hF K₁ K₂

omit [Small.{u} X] in
/-- Precomposition with `trace` preserves the conditions of HTT Theorem 7.3.5.2. -/
theorem isCompactOpenSheaf_comp_trace {G₀ : nerve (CompactOpen 𝓕.core)ᵒᵖ ⟶ spaces.{u}}
    (hG : IsCompactOpenSheaf G₀) :
    IsCompactOpenSheaf (nerveMap 𝓕.trace.monotone.functor.op ≫ G₀) where
  isFinal_empty := hG.isFinal_empty
  isPullback_union U V := by
    rw [← Category.assoc, posetSquare_comp_nerveMap]
    exact hG.isPullback_union (𝓕.trace U) (𝓕.trace V)

/-! ### The adjunction on compact-open sheaves -/

/-- The left Kan extension along `trace` on compact-open sheaves. -/
def compactOpenExtension : (compactOpenSheaves X spaces.{u} : SSet.{u + 1}) ⟶
    (compactOpenSheaves 𝓕.core spaces.{u} : SSet.{u + 1}) :=
  Subcomplex.lift ((compactOpenSheaves X spaces.{u}).ι ≫ 𝓕.traceExtension) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    let F₀ := (functionSpaceVertexEquiv (nerve (CompactOpen X)ᵒᵖ) spaces.{u}).symm x.val
    have hx : functionSpaceVertexEquiv _ spaces.{u} F₀ = x.val := Equiv.apply_symm_apply _ _
    have hF : IsCompactOpenSheaf F₀ := (mem_compactOpenSheaves_vertex F₀).1 (hx ▸ x.property)
    change IsCompactOpenSheaf ((functionSpaceVertexEquiv _ spaces.{u}).symm
      (((pre (nerveMap (targetHom 𝓕.trace).monotone.functor.op)).app spaces.{u}).app (op ⦋0⦌)
        (𝓕.extension.app (op ⦋0⦌) x.val)))
    rw [← hx, ← Equiv.apply_symm_apply (functionSpaceVertexEquiv _ spaces.{u})
      (𝓕.extension.app (op ⦋0⦌) _), functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
    exact 𝓕.isCompactOpenSheaf_extension hF)

theorem compactOpenExtension_ι : 𝓕.compactOpenExtension ≫ (compactOpenSheaves 𝓕.core spaces.{u}).ι =
    (compactOpenSheaves X spaces.{u}).ι ≫ 𝓕.traceExtension :=
  Subcomplex.lift_ι _ _

/-- Precomposition with `trace` on compact-open sheaves. -/
def compactOpenTrace : (compactOpenSheaves 𝓕.core spaces.{u} : SSet.{u + 1}) ⟶
    (compactOpenSheaves X spaces.{u} : SSet.{u + 1}) :=
  Subcomplex.lift ((compactOpenSheaves 𝓕.core spaces.{u}).ι ≫
      (pre (nerveMap 𝓕.trace.monotone.functor.op)).app spaces.{u}) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    let G₀ := (functionSpaceVertexEquiv (nerve (CompactOpen 𝓕.core)ᵒᵖ) spaces.{u}).symm x.val
    have hx : functionSpaceVertexEquiv _ spaces.{u} G₀ = x.val := Equiv.apply_symm_apply _ _
    have hG : IsCompactOpenSheaf G₀ := (mem_compactOpenSheaves_vertex G₀).1 (hx ▸ x.property)
    change IsCompactOpenSheaf ((functionSpaceVertexEquiv _ spaces.{u}).symm
      (((pre (nerveMap 𝓕.trace.monotone.functor.op)).app spaces.{u}).app (op ⦋0⦌) x.val))
    rw [← hx, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
    exact 𝓕.isCompactOpenSheaf_comp_trace hG)

omit [Small.{u} X] in
theorem compactOpenTrace_ι : 𝓕.compactOpenTrace ≫ (compactOpenSheaves X spaces.{u}).ι =
    (compactOpenSheaves 𝓕.core spaces.{u}).ι ≫
      (pre (nerveMap 𝓕.trace.monotone.functor.op)).app spaces.{u} :=
  Subcomplex.lift_ι _ _

/-- The left Kan extension along `trace` is left adjoint to the precomposition with `trace`, on
compact-open sheaves. -/
theorem compactOpenExtension_isLeftAdjoint :
    IsQuasicategoryLeftAdjoint 𝓕.compactOpenExtension 𝓕.compactOpenTrace := by
  let : ((ihom (nerve (CompactOpen X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (CompactOpen 𝓕.core)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  exact 𝓕.traceExtension_isLeftAdjoint.restrict_fullSubcategories 𝓕.compactOpenExtension_ι
    𝓕.compactOpenTrace_ι

/-! ### Comparison with the inverse image -/

/-- The inclusion `j : T ⟶ X` of the pro-open subspace. -/
@[expose] def inclusion : C(𝓕.core, X) := ⟨Subtype.val, continuous_subtype_val⟩

omit [Small.{u} X] in
/-- Under the restrictions to compact opens, the direct image `j_*` is the precomposition with
`trace`, on the nose. -/
theorem sheafDirectImage_coherentSheafRestriction :
    sheafDirectImage 𝓕.inclusion spaces.{u} ≫ coherentSheafRestriction X spaces.{u} =
      coherentSheafRestriction 𝓕.core spaces.{u} ≫ 𝓕.compactOpenTrace := by
  apply (cancel_mono (compactOpenSheaves X spaces.{u}).ι).1
  rw [Category.assoc, coherentSheafRestriction_ι, sheafDirectImage_ι_assoc, Category.assoc,
    compactOpenTrace_ι, coherentSheafRestriction_ι_assoc, ← NatTrans.comp_app,
    ← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← MonoidalClosed.pre_map]
  rfl

/-- **The inverse image corresponds to the left Kan extension along `trace`.** Under the
restrictions to compact opens (the equivalences of HTT Theorem 7.3.5.2), the inverse image
`sheafPullback j` and the left Kan extension along `trace` are homotopic functors
`Shv(X) ⟶ Shv_c(T)`. -/
theorem areHomotopic_sheafPullback_coherentSheafRestriction :
    AreHomotopic (sheafPullback 𝓕.inclusion ≫ coherentSheafRestriction 𝓕.core spaces.{u})
      (coherentSheafRestriction X spaces.{u} ≫ 𝓕.compactOpenExtension) := by
  let a := coherentSheafRestriction X spaces.{u}
  let b := coherentSheafRestriction 𝓕.core spaces.{u}
  have ha := categoricalEquivalences_coherentSheafRestriction X spaces.{u} exists_compactOpenLimit
  have hb := categoricalEquivalences_coherentSheafRestriction 𝓕.core spaces.{u}
    exists_compactOpenLimit
  obtain ⟨b', -, hb₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hb
  have hb₂ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hb₂
  let I := a ≫ 𝓕.compactOpenExtension ≫ b'
  have hIb : AreHomotopic (I ≫ b) (a ≫ 𝓕.compactOpenExtension) := by
    simpa only [I, Category.assoc, Category.comp_id] using
      hb₂.comp_left (a ≫ 𝓕.compactOpenExtension)
  have hI : IsQuasicategoryLeftAdjoint I (sheafDirectImage 𝓕.inclusion spaces.{u}) :=
    𝓕.compactOpenExtension_isLeftAdjoint.of_categoricalEquivalences ha hb hIb
      (𝓕.sheafDirectImage_coherentSheafRestriction ▸ AreHomotopic.refl _)
  exact ((sheafPullback_isLeftAdjoint 𝓕.inclusion).areHomotopic_of_commonRightAdjoint hI).comp_right
    b |>.trans hIb


/-! ### The colimit formula -/

/-- The value of the restriction of a sheaf to compact opens at a compact open. -/
private theorem coherentSheafRestriction_evalAtVertex {Y : Type (u + 1)} [TopologicalSpace Y]
    [QuasiSeparatedSpace Y] [PrespectralSpace Y] (K : CompactOpen Y)
    (G : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (coherentSheafRestriction Y spaces.{u} ≫ (compactOpenSheaves Y spaces.{u}).ι ≫
      evalAtVertex (posetOpVertex K) spaces.{u}).app (op ⦋0⦌) G = sheafValue G K.1 := by
  rw [reassoc_of% coherentSheafRestriction_ι, ← Category.assoc, compactValues_evalAtVertex,
    sheafEvaluation_app_vertex]
  rfl

/-- The value of the left Kan extension along `trace` of the restriction of a sheaf `F` at a
compact open `K` of `T` is the value of the extension of `F` to the collage at `K`. -/
private theorem compactOpenExtension_evalAtVertex (K : CompactOpen 𝓕.core)
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    ((coherentSheafRestriction X spaces.{u} ≫ 𝓕.compactOpenExtension) ≫
      (compactOpenSheaves 𝓕.core spaces.{u}).ι ≫
        evalAtVertex (posetOpVertex K) spaces.{u}).app (op ⦋0⦌) F =
      (𝓕.extensionDiagram (compactOpensInclusion X ≫ sheafDiagram F)).app (op ⦋0⦌)
        (posetOpVertex (target K)) := by
  have h : (coherentSheafRestriction X spaces.{u} ≫ 𝓕.compactOpenExtension) ≫
      (compactOpenSheaves 𝓕.core spaces.{u}).ι ≫ evalAtVertex (posetOpVertex K) spaces.{u} =
      (sheavesOfSpace X spaces.{u}).ι ≫ (pre (compactOpensInclusion X)).app spaces.{u} ≫
        𝓕.extension ≫
          (pre (nerveMap (targetHom 𝓕.trace).monotone.functor.op)).app spaces.{u} ≫
            evalAtVertex (posetOpVertex K) spaces.{u} := by
    rw [Category.assoc, reassoc_of% 𝓕.compactOpenExtension_ι,
      reassoc_of% coherentSheafRestriction_ι]
  rw [h]
  change (evalAtVertex (posetOpVertex K) spaces.{u}).app (op ⦋0⦌)
    (((pre (nerveMap (targetHom 𝓕.trace).monotone.functor.op)).app spaces.{u}).app (op ⦋0⦌)
      (𝓕.extension.app (op ⦋0⦌)
        (((pre (compactOpensInclusion X)).app spaces.{u}).app (op ⦋0⦌) F.val))) = _
  rw [show F.val = functionSpaceVertexEquiv _ spaces.{u} (sheafDiagram F) from
      (Equiv.apply_symm_apply _ _).symm, functionSpaceVertexEquiv_pre,
    ← Equiv.apply_symm_apply (functionSpaceVertexEquiv _ spaces.{u}) (𝓕.extension.app (op ⦋0⦌) _),
    functionSpaceVertexEquiv_pre, evalAtVertex_app_functionSpaceVertexEquiv]
  rfl

/-- **The colimit formula for the inverse image to a pro-open subspace**, for any indexing
predicate `P` which describes `N_X(K)`. -/
theorem exists_isColimitDiagram_sheafPullback_of_iff
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓕.core)
    (P : CompactOpen X → Prop) (hP : ∀ U, P U ↔ K ≤ 𝓕.trace U) :
    ∃ q : simplicialRightCone (nerve (posetSub P)ᵒᵖ) ⟶ spaces.{u},
      simplicialRightConeDiagram.app _ ≫ q =
        nerveMap (posetSubIncl P) ≫ compactOpensInclusion X ≫ sheafDiagram F ∧
      IsColimitDiagram q ∧
      colimitConeApex q = sheafValue ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F) K.1 := by
  let F₀ := compactOpensInclusion X ≫ sheafDiagram F
  let G := 𝓕.extensionDiagram F₀
  let Q := IsSource 𝓕.trace
  let o : posetSub P ≃o posetSubAbove Q (target K) :=
    { toFun U := ⟨source U.1, (hP U.1).1 U.2, U.1, rfl⟩
      invFun x := ⟨x.2.2.choose, by
        have h := x.2.1
        rw [← x.2.2.choose_spec] at h
        exact (hP _).2 h⟩
      left_inv U := by
        have h : ∃ q, source q = (source U.1 : MonotoneCollage 𝓕.trace) := ⟨U.1, rfl⟩
        have := h.choose_spec
        injection this with this
        exact Subtype.ext this
      right_inv x := Subtype.ext x.2.2.choose_spec
      map_rel_iff' := Iff.rfl }
  let e := nerveOpOrderIso o
  let g : simplicialJoin (nerve (posetSub P)ᵒᵖ) (Δ[0] : SSet.{u + 1}) ⟶
      simplicialJoin (nerve (posetSubAbove Q (target K))ᵒᵖ) (Δ[0] : SSet.{u + 1}) :=
    simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))
  have hcolim : IsColimitDiagram (g ≫ posetCocone Q (target K) ≫ G) :=
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) _).1
      (𝓕.isColimitDiagram_extensionDiagram F₀ _)
  have hbase₀ : simplicialJoinInl (nerve (posetSub P)ᵒᵖ) (Δ[0] : SSet.{u + 1}) ≫ g ≫
      posetCocone Q (target K) ≫ G = nerveMap (posetSubIncl P) ≫ F₀ := by
    rw [reassoc_of% (joinInl_map e.hom (𝟙 (Δ[0] : SSet.{u + 1})) :
      simplicialJoinInl _ _ ≫ g = e.hom ≫ simplicialJoinInl _ _), posetCocone_inl_assoc]
    refine Eq.trans ?_ (congrArg (nerveMap (posetSubIncl P) ≫ ·)
      (𝓕.sourceOrderHom_comp_extensionDiagram F₀))
    rfl
  have hbase : simplicialRightConeDiagram.app _ ≫ g ≫ posetCocone Q (target K) ≫ G =
      nerveMap (posetSubIncl P) ≫ F₀ := hbase₀
  have hapex : colimitConeApex (g ≫ posetCocone Q (target K) ≫ G) =
      G.app (op ⦋0⦌) (posetOpVertex (target K)) := by
    change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ g ≫ posetCocone Q (target K) ≫ G) = _
    rw [reassoc_of% (joinInr_map e.hom (𝟙 (Δ[0] : SSet.{u + 1})) :
      simplicialJoinInr _ _ ≫ g = 𝟙 _ ≫ simplicialJoinInr _ _),
      posetCocone_inr_assoc, SSet.const_comp, SSet.yonedaEquiv_const]
  obtain ⟨i⟩ := (𝓕.areHomotopic_sheafPullback_coherentSheafRestriction.comp_right
    ((compactOpenSheaves 𝓕.core spaces.{u}).ι ≫
      evalAtVertex (posetOpVertex K) spaces.{u})).nonempty_vertex_iso F
  have h₁ : ((sheafPullback 𝓕.inclusion ≫ coherentSheafRestriction 𝓕.core spaces.{u}) ≫
      (compactOpenSheaves 𝓕.core spaces.{u}).ι ≫
        evalAtVertex (posetOpVertex K) spaces.{u}).app (op ⦋0⦌) F =
      sheafValue ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F) K.1 :=
    coherentSheafRestriction_evalAtVertex K _
  obtain ⟨q, hq, hq', hqa⟩ := hcolim.exists_apex_eq
    (eqToIso (congrArg HomotopyCategory.mk
      (hapex.trans (𝓕.compactOpenExtension_evalAtVertex K F).symm)) ≪≫ i.symm ≪≫
        eqToIso (congrArg HomotopyCategory.mk h₁))
  exact ⟨q, hq.trans hbase, hq', hqa⟩

/-- **The colimit formula for the inverse image to a pro-open subspace** (Hub #4112 (b)). Let `F`
be a sheaf of spaces on `X` and `K` a compact open of `T`. There is a colimit diagram whose base is
the restriction of `F` to the compact opens `U` of `X` with `K ⊆ U ∩ T`, with the restriction maps
of `F`, and whose cone point is the value at `K` of the inverse image `j^* F = sheafPullback j F`. -/
theorem exists_isColimitDiagram_sheafPullback
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓕.core) :
    ∃ q : simplicialRightCone (nerve (posetSub fun U : CompactOpen X ↦ K ≤ 𝓕.trace U)ᵒᵖ) ⟶
        spaces.{u},
      simplicialRightConeDiagram.app _ ≫ q =
        nerveMap (posetSubIncl _) ≫ compactOpensInclusion X ≫ sheafDiagram F ∧
      IsColimitDiagram q ∧
      colimitConeApex q = sheafValue ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F) K.1 :=
  𝓕.exists_isColimitDiagram_sheafPullback_of_iff F K _ fun _ ↦ Iff.rfl

/-- **Global sections of the inverse image to a pro-open subspace.** The global sections
`Γ(T, j^* F)` are the colimit of the values `F(U)` over the members `U` of the filter `𝓕`. -/
theorem exists_isColimitDiagram_sheafPullback_top
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ q : simplicialRightCone
        (nerve (posetSub fun U : CompactOpen X ↦ (U.1 : Set X) ∈ 𝓕.carrier)ᵒᵖ) ⟶ spaces.{u},
      simplicialRightConeDiagram.app _ ≫ q =
        nerveMap (posetSubIncl _) ≫ compactOpensInclusion X ≫ sheafDiagram F ∧
      IsColimitDiagram q ∧
      colimitConeApex q = sheafValue ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F) ⊤ :=
  𝓕.exists_isColimitDiagram_sheafPullback_of_iff F ⊤ _ fun U ↦
    (𝓕.mem_iff_core_subset U.1.isOpen U.2).trans
      ⟨fun h x _ ↦ h x.2, fun h x hx ↦ h (Set.mem_univ (⟨x, hx⟩ : 𝓕.core))⟩

end CompactOpenFilter

end

end HigherToposTheory.ProOpenSheafRestriction
