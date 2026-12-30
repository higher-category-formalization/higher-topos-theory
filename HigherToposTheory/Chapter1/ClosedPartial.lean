module

public import Mathlib.Topology.ContinuousMap.Basic

/-!
# The closed-partial-map classifier

For a topological space `W`, the space `PartialClassifier W` adjoins to `W` one new point
`outside`. Its closed sets are the whole space and the closed subsets of `W`. This is the
closed-partial-map classifier of May–Sigurdsson, *Parametrized Homotopy Theory*,
[§1.3, Definitions 1.3.6–1.3.7](https://ncatlab.org/nlab/files/MaySigurdsson_ParametrizedHomotopyTheory.pdf#page=29):
continuous maps `E → PartialClassifier W` correspond to continuous maps `D → W` on closed
subspaces `D ⊆ E`, via `ClosedPartial.extension` and `ClosedPartial.restriction`.

No separation condition is imposed on `E` or `W`. For nonempty `W` the point `outside` is not
closed (`ClosedPartial.outside_notClosed`), so `PartialClassifier W` is not weakly Hausdorff.

This is used for the right adjoint to base change in
[HTT Remark 7.1.5.4, printed p. 707](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=725).
-/

@[expose] public section

open Set

universe u v w

namespace HigherToposTheory.ClosedPartial

/-- The underlying type of the closed-partial-map classifier: `W` with one point adjoined. -/
def PartialClassifier (W : Type u) : Type u := Option W

/-- The inclusion of `W` into `PartialClassifier W`. -/
def incl {W : Type u} (x : W) : PartialClassifier W := some x

/-- The adjoined point of `PartialClassifier W`, the value of a partial map outside its domain. -/
def outside {W : Type u} : PartialClassifier W := none

theorem incl_injective {W : Type u} : Function.Injective (@incl W) := by
  intro x y h
  exact Option.some.inj h

theorem incl_ne_outside {W : Type u} (x : W) : incl x ≠ (outside : PartialClassifier W) := by
  intro h
  cases h

theorem cases_point {W : Type u} (z : PartialClassifier W) : z = outside ∨ ∃ x, incl x = z := by
  change Option W at z
  cases z with
  | none => exact Or.inl rfl
  | some x => exact Or.inr ⟨x, rfl⟩

/-- The closed sets of `PartialClassifier W`: the whole space, and the sets avoiding `outside` whose
trace on `W` is closed. -/
def closedFamily (W : Type u) [TopologicalSpace W] : Set (Set (PartialClassifier W)) :=
  {s | s = univ ∨ outside ∉ s ∧ IsClosed (incl ⁻¹' s)}

instance (W : Type u) [TopologicalSpace W] : TopologicalSpace (PartialClassifier W) :=
  TopologicalSpace.ofClosed (closedFamily W)
    (Or.inr ⟨by simp, by simp⟩)
    (by
      intro A hA
      classical
      by_cases ho : (outside : PartialClassifier W) ∈ ⋂₀ A
      · left
        apply eq_univ_of_forall
        intro z
        refine mem_sInter.mpr fun s hs => ?_
        rcases hA hs with he | hn
        · rw [he]; exact mem_univ _
        · exact False.elim (hn.1 (mem_sInter.mp ho s hs))
      · right
        refine ⟨ho, ?_⟩
        rw [preimage_sInter]
        refine isClosed_iInter fun s => isClosed_iInter fun hs => ?_
        rcases hA hs with he | hn
        · simp [he]
        · exact hn.2)
    (by
      intro a ha b hb
      rcases ha with he | ha
      · left; simp [he]
      rcases hb with he | hb
      · left; simp [he]
      right
      exact ⟨by simpa only [mem_union, not_or] using And.intro ha.1 hb.1,
        by rw [preimage_union]; exact ha.2.union hb.2⟩)

theorem isClosed_iff {W : Type u} [TopologicalSpace W] (s : Set (PartialClassifier W)) :
    IsClosed s ↔ s = univ ∨ outside ∉ s ∧ IsClosed (incl ⁻¹' s) := by
  rw [← isOpen_compl_iff]
  change sᶜᶜ ∈ closedFamily W ↔ _
  simp [closedFamily]

theorem isClosed_incl_image {W : Type u} [TopologicalSpace W] {s : Set W}
    (hs : IsClosed s) : IsClosed (incl '' s : Set (PartialClassifier W)) := by
  apply (isClosed_iff _).2
  right
  refine ⟨?_, ?_⟩
  · rintro ⟨x, _, hx⟩
    exact incl_ne_outside x hx
  · rwa [preimage_image_eq _ incl_injective]

theorem isClosed_range_incl {W : Type u} [TopologicalSpace W] :
    IsClosed (range (@incl W)) := by
  rw [← image_univ]
  exact isClosed_incl_image isClosed_univ

theorem continuous_incl {W : Type u} [TopologicalSpace W] : Continuous (@incl W) := by
  apply continuous_iff_isClosed.2
  intro s hs
  rcases (isClosed_iff s).1 hs with he | h
  · simp [he]
  · exact h.2

/-- The inclusion `W → PartialClassifier W` as a continuous map. -/
def inclMap (W : Type u) [TopologicalSpace W] : C(W, PartialClassifier W) :=
  ⟨incl, continuous_incl⟩

/-- The inclusion `W → PartialClassifier W` is a closed embedding: `W` is a closed subspace of
`PartialClassifier W` with its original topology. -/
theorem isClosedEmbedding_incl {W : Type u} [TopologicalSpace W] :
    Topology.IsClosedEmbedding (@incl W) := by
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_incl
    incl_injective ?_
  intro s hs
  exact isClosed_incl_image hs

variable {E : Type v} {W : Type u} [TopologicalSpace E] [TopologicalSpace W]

/-- Extend a map on a subset `d ⊆ E` by `outside`. -/
noncomputable def extend {d : Set E} (f : C(d, W)) (x : E) : PartialClassifier W := by
  classical
  exact if hx : x ∈ d then incl (f ⟨x, hx⟩) else outside

theorem extend_mem {d : Set E} (f : C(d, W)) {x : E} (hx : x ∈ d) :
    extend f x = incl (f ⟨x, hx⟩) := by
  classical
  simp [extend, hx]

theorem extend_notMem {d : Set E} (f : C(d, W)) {x : E} (hx : x ∉ d) :
    extend f x = outside := by
  classical
  simp [extend, hx]

theorem continuous_extend {d : Set E} (hd : IsClosed d) (f : C(d, W)) :
    Continuous (extend f) := by
  apply continuous_iff_isClosed.2
  intro s hs
  rcases (isClosed_iff s).1 hs with h | ⟨hn, hc⟩
  · simp [h]
  have eq : extend f ⁻¹' s = (Subtype.val : d → E) '' (f ⁻¹' (incl ⁻¹' s)) := by
    ext x
    constructor
    · intro hx
      by_cases hxd : x ∈ d
      · refine ⟨⟨x, hxd⟩, ?_, rfl⟩
        simpa only [mem_preimage, extend_mem f hxd] using hx
      · exact False.elim (hn (by simpa only [mem_preimage, extend_notMem f hxd] using hx))
    · rintro ⟨⟨x, hxd⟩, hx, rfl⟩
      simpa only [mem_preimage, extend_mem f hxd] using hx
  rw [eq]
  exact hd.isClosedEmbedding_subtypeVal.isClosedMap _ (hc.preimage f.continuous)

/-- The extension by `outside` of a continuous map on a closed subspace. -/
noncomputable def extension {d : Set E} (hd : IsClosed d) (f : C(d, W)) :
    C(E, PartialClassifier W) :=
  ⟨extend f, continuous_extend hd f⟩

/-- The domain of a partial map `E → PartialClassifier W`: the points not sent to `outside`. -/
def domain (g : C(E, PartialClassifier W)) : Set E := g ⁻¹' range incl

theorem domain_closed (g : C(E, PartialClassifier W)) : IsClosed (domain g) :=
  isClosed_range_incl.preimage g.continuous

theorem domain_extension {d : Set E} (hd : IsClosed d) (f : C(d, W)) :
    domain (extension hd f) = d := by
  ext x
  change extend f x ∈ range incl ↔ x ∈ d
  by_cases hx : x ∈ d
  · rw [extend_mem f hx]
    simp [hx]
  · rw [extend_notMem f hx]
    refine ⟨?_, fun e => False.elim (hx e)⟩
    rintro ⟨y, hy⟩
    exact False.elim (incl_ne_outside y hy)

/-- The underlying function of the restriction of a partial map to its domain. -/
noncomputable def restrictFun (g : C(E, PartialClassifier W)) (x : domain g) : W :=
  Classical.choose x.property

theorem incl_restrictFun (g : C(E, PartialClassifier W)) (x : domain g) :
    incl (restrictFun g x) = g x.val :=
  Classical.choose_spec x.property

theorem continuous_restrictFun (g : C(E, PartialClassifier W)) :
    Continuous (restrictFun g) := by
  apply continuous_iff_isClosed.2
  intro s hs
  have eq : restrictFun g ⁻¹' s = (fun x : domain g => g x.val) ⁻¹' (incl '' s) := by
    ext x
    change restrictFun g x ∈ s ↔ g x.val ∈ incl '' s
    rw [← incl_restrictFun g x]
    exact ⟨fun hx => ⟨_, hx, rfl⟩,
      fun ⟨y, hy, h⟩ => incl_injective h ▸ hy⟩
  rw [eq]
  exact (isClosed_incl_image hs).preimage (g.continuous.comp continuous_subtype_val)

/-- The restriction of a partial map to its closed domain. -/
noncomputable def restriction (g : C(E, PartialClassifier W)) : C(domain g, W) :=
  ⟨restrictFun g, continuous_restrictFun g⟩

theorem extension_restriction (g : C(E, PartialClassifier W)) :
    extension (domain_closed g) (restriction g) = g := by
  ext x
  change extend (restriction g) x = g x
  by_cases hx : x ∈ domain g
  · rw [extend_mem _ hx]
    exact incl_restrictFun g ⟨x, hx⟩
  · rw [extend_notMem _ hx]
    rcases cases_point (g x) with h | ⟨y, hy⟩
    · exact h.symm
    · exact False.elim (hx ⟨y, hy⟩)

theorem restriction_extension_apply {d : Set E} (hd : IsClosed d) (f : C(d, W)) (x : d) :
    restriction (extension hd f) ⟨x.val, by rw [domain_extension hd f]; exact x.prop⟩ =
      f x := by
  apply incl_injective
  change incl (restrictFun (extension hd f) _) = incl (f x)
  rw [incl_restrictFun]
  exact extend_mem f x.prop

variable {V : Type w} [TopologicalSpace V] {T : Type*} [TopologicalSpace T]

/-- The underlying function of
`mapPart f : PartialClassifier W → PartialClassifier V`. -/
def mapFun (f : C(W, V)) (z : PartialClassifier W) : PartialClassifier V :=
  Option.map f z

theorem mapFun_incl (f : C(W, V)) (x : W) : mapFun f (incl x) = incl (f x) := rfl

theorem mapFun_outside (f : C(W, V)) : mapFun f outside = outside := rfl

theorem mapFun_id (z : PartialClassifier W) : mapFun (ContinuousMap.id W) z = z := by
  rcases cases_point z with h | ⟨x, rfl⟩
  · rw [h]; rfl
  · rfl

theorem mapFun_comp {U : Type*} [TopologicalSpace U] (f : C(W, V)) (g : C(V, U))
    (z : PartialClassifier W) : mapFun (g.comp f) z = mapFun g (mapFun f z) := by
  rcases cases_point z with h | ⟨x, rfl⟩
  · rw [h]; rfl
  · rfl

theorem continuous_mapFun (f : C(W, V)) : Continuous (mapFun f) := by
  apply continuous_iff_isClosed.2
  intro s hs
  apply (isClosed_iff _).2
  rcases (isClosed_iff s).1 hs with he | ⟨hn, hc⟩
  · exact Or.inl (by simp [he])
  · right
    refine ⟨?_, ?_⟩
    · change mapFun f outside ∉ s
      rwa [mapFun_outside]
    · change IsClosed (f ⁻¹' (incl ⁻¹' s))
      exact hc.preimage f.continuous

/-- Postcomposition of partial maps with a continuous map. -/
def mapPart (f : C(W, V)) : C(PartialClassifier W, PartialClassifier V) :=
  ⟨mapFun f, continuous_mapFun f⟩

theorem domain_postcomp (f : C(W, V)) (g : C(E, PartialClassifier W)) :
    domain ((mapPart f).comp g) = domain g := by
  ext x
  change mapFun f (g x) ∈ range incl ↔ g x ∈ range incl
  rcases cases_point (g x) with he | ⟨y, hy⟩
  · rw [he, mapFun_outside]
    exact ⟨fun ⟨y, hy⟩ => False.elim (incl_ne_outside y hy),
      fun ⟨y, hy⟩ => False.elim (incl_ne_outside y hy)⟩
  · rw [← hy, mapFun_incl]
    exact ⟨fun _ => ⟨y, rfl⟩, fun _ => ⟨f y, rfl⟩⟩

theorem extension_postcomp {d : Set E} (hd : IsClosed d) (g : C(d, W)) (f : C(W, V)) :
    (mapPart f).comp (extension hd g) = extension hd (f.comp g) := by
  ext x
  change mapFun f (extend g x) = extend (f.comp g) x
  by_cases hx : x ∈ d
  · rw [extend_mem g hx, mapFun_incl, extend_mem _ hx]
    rfl
  · rw [extend_notMem g hx, mapFun_outside, extend_notMem _ hx]

theorem domain_precomp (a : C(T, E)) (g : C(E, PartialClassifier W)) :
    domain (g.comp a) = a ⁻¹' domain g := rfl

theorem restriction_precomp_apply (a : C(T, E)) (g : C(E, PartialClassifier W))
    (x : domain (g.comp a)) :
    restriction (g.comp a) x = restriction g ⟨a x.val, x.prop⟩ := by
  apply incl_injective
  change incl (restrictFun (g.comp a) x) = incl (restrictFun g _)
  rw [incl_restrictFun, incl_restrictFun]
  rfl

theorem restriction_postcomp_apply (f : C(W, V)) (g : C(E, PartialClassifier W))
    (x : domain ((mapPart f).comp g)) :
    restriction ((mapPart f).comp g) x = f (restriction g ⟨x.val,
      by rw [← domain_postcomp f g]; exact x.prop⟩) := by
  apply incl_injective
  change incl (restrictFun ((mapPart f).comp g) x) = incl (f (restrictFun g _))
  rw [incl_restrictFun, ← mapFun_incl, incl_restrictFun]
  rfl

/-- For nonempty `W`, the adjoined point is not closed, so `PartialClassifier W` is not T₁. -/
theorem outside_notClosed [Nonempty W] :
    ¬ IsClosed ({outside} : Set (PartialClassifier W)) := by
  intro hc
  rcases (isClosed_iff _).1 hc with he | hh
  · let x : W := Classical.choice ‹Nonempty W›
    have hx : incl x ∈ ({outside} : Set (PartialClassifier W)) := by rw [he]; exact mem_univ _
    exact incl_ne_outside _ (mem_singleton_iff.mp hx)
  · exact hh.1 (mem_singleton _)

end HigherToposTheory.ClosedPartial
