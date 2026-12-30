module

public import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
public import HigherToposTheory.Chapter6.HypercompletionWhitehead
public import HigherToposTheory.Chapter7.PullbackSquareFibres

import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter5.PrecompositionTransport
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter6.OrthogonalityPrecomposition
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter6.ArrowSquares
import all HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import all HigherToposTheory.Chapter6.DisjointCoproductPullback

/-!
# Hypercomplete morphisms

[HTT Remark 6.5.2.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=691) (April 9, 2017,
printed p. 673). A morphism of an ∞-topos is *hypercomplete* if it is right orthogonal to every
`∞`-connective morphism.

* `isHypercompleteMorphism_iff_mem_hypercompletion`: a morphism `f : x ⟶ y` is hypercomplete exactly
  when it is a hypercomplete object of the slice over `y`.
* `mem_hypercompletion_iff_isHypercompleteMorphism`: an object `x` is hypercomplete exactly when the
  morphism from `x` to a final object is.
* Hypercomplete morphisms contain the equivalences and the truncated morphisms
  (`ConnectivityAmbient.isHypercompleteMorphism_of_isTruncatedMorphism`) and are stable under
  composition, left cancellation, retracts, base change and limits. These are the closure properties
  of [HTT Proposition 5.2.8.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=389).
* `isIso_homMk_of_isNConnective_top_of_isHypercompleteMorphism`: a hypercomplete `∞`-connective
  morphism is an equivalence.
* `ConnectivityAmbient.isFactorizationSystem_infinityConnective_hypercomplete_iff`: the
  `∞`-connective and the hypercomplete morphisms form a factorization system if and only if every
  object of every slice has a localization to the hypercomplete objects with an `∞`-connective unit.
  We do not prove here that these localizations exist. The source gets the factorization system from
  HTT Proposition 5.5.5.7, because the class of `∞`-connective morphisms of an ∞-topos is saturated
  and of small generation (HTT Proposition 6.5.2.8). For an ∞-topos the localizations are
  constructed in `HigherToposTheory.Chapter7.HypercompletionExistence`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison
  (compStruct_of_homMk_comp_eq evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The class of hypercomplete morphisms of `C`: the morphisms which are right orthogonal to every
`∞`-connective morphism. -/
@[expose] def hypercompleteEdges (C : SSet.{u}) : Set ((Δ[1] : SSet.{u}) ⟶ C) :=
  rightOrthogonal (connectiveEdges C ⊤)

variable {C : SSet.{u}}

/-- **HTT Remark 6.5.2.21**, the definition. A morphism is hypercomplete if it is right orthogonal
to every `∞`-connective morphism. -/
@[expose] def IsHypercompleteMorphism {x y : C _⦋0⦌} (f : Edge x y) : Prop :=
  SSet.yonedaEquiv.symm f.edge ∈ hypercompleteEdges C

/-- Hypercompleteness depends only on the underlying `1`-simplex. -/
theorem isHypercompleteMorphism_iff_of_edge_eq {x y x' y' : C _⦋0⦌} {f : Edge x y}
    {f' : Edge x' y'} (h : f.edge = f'.edge) :
    IsHypercompleteMorphism f ↔ IsHypercompleteMorphism f' := by
  rw [IsHypercompleteMorphism, IsHypercompleteMorphism, h]

variable [C.Quasicategory]

/-! ### Hypercomplete objects of slices -/

private theorem mem_hypercompleteEdges_iff_aux (g : (Δ[1] : SSet.{u}) ⟶ C) {y : C _⦋0⦌}
    (hy : edgeTarget g = y)
    [(simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory]
    (v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (hv : overcategoryVertexToEdge y v = g) : g ∈ hypercompleteEdges C ↔
      ∀ l : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C),
        l ≫ simplicialOvercategoryProjection _ ∈ connectiveEdges C ⊤ →
          IsIso (nativePrecomposition v l) := by
  subst hy
  obtain rfl := edgeToOvercategoryVertex_eq_of_overcategoryVertexToEdge v hv rfl
  constructor
  · exact fun h l hl ↦ (isOrthogonal_iff_forall_isIso_nativePrecomposition _ g).1 (h _ hl) l rfl
  · exact fun h f hf ↦ (isOrthogonal_iff_forall_isIso_nativePrecomposition f g).2
      fun l hl ↦ h l (hl.symm ▸ hf)

/-- A morphism `f : x ⟶ y` is hypercomplete if and only if the object `f` of the slice over `y` is
local for the morphisms `l` of the slice whose image in `C` is `∞`-connective. -/
theorem isHypercompleteMorphism_iff_forall_isIso {x y : C _⦋0⦌} (f : Edge x y)
    [(simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory] :
    IsHypercompleteMorphism f ↔
      ∀ l : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C),
        l ≫ simplicialOvercategoryProjection _ ∈ connectiveEdges C ⊤ →
          IsIso (nativePrecomposition (overcategoryVertex f) l) := by
  refine mem_hypercompleteEdges_iff_aux _ ?_ _ ?_
  · refine (edgeMap_target f)
  · apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact overVertexEdgeStruct_overcategoryVertex f

/-- **HTT Remark 6.5.2.21.** A morphism `f : x ⟶ y` is hypercomplete if and only if it is a
hypercomplete object of the slice over `y`. The hypothesis on `C` holds in every ∞-topos. -/
theorem isHypercompleteMorphism_iff_mem_hypercompletion
    (hC : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c)
    {x y : C _⦋0⦌} (f : Edge x y) : IsHypercompleteMorphism f ↔
      overcategoryVertex f ∈ (hypercompletion
        (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))).obj (op ⦋0⦌) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  rw [isHypercompleteMorphism_iff_forall_isIso, mem_hypercompletion_vertex_iff_nativePrecomposition]
  refine forall_congr' fun l ↦ imp_congr_left ?_
  refine Iff.trans ?_ (isNConnective_iff_map_sliceProjection _ hC _ ⊤).symm
  exact isNConnective_iff_of_edge_eq (SSet.yonedaEquiv_comp _ _) ⊤

/-- An object `x` is hypercomplete if and only if the morphism from `x` to a final object is
hypercomplete. -/
theorem mem_hypercompletion_iff_isHypercompleteMorphism {x t : C _⦋0⦌} (ht : IsFinal C t)
    (f : Edge x t) : x ∈ (hypercompletion C).obj (op ⦋0⦌) ↔ IsHypercompleteMorphism f := by
  let S := simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
  let π : S ⟶ C := simplicialOvercategoryProjection _
  let : S.Quasicategory := quasicategory_simplicialOvercategory _
  have hπ : trivialKanFibrations π :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  have key (l : (Δ[1] : SSet.{u}) ⟶ S) : IsIso (nativePrecomposition x (l ≫ π)) ↔
      IsIso (nativePrecomposition (overcategoryVertex f) l) := by
    rw [← isIso_nativePrecomposition_comp_iff_of_trivialKanFibrations hπ,
      show π.app (op ⦋0⦌) (overcategoryVertex f) = x from
      simplicialOvercategoryProjection_overcategoryVertex f]
  rw [mem_hypercompletion_vertex_iff_nativePrecomposition, isHypercompleteMorphism_iff_forall_isIso]
  refine ⟨fun h l hl ↦ (key l).1 (h _ hl), fun h g hg ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hπ
  obtain ⟨l, rfl⟩ : ∃ l, l ≫ π = g := ⟨g ≫ s, by rw [Category.assoc, hs, Category.comp_id]⟩
  exact (key l).2 (h l hg)

/-! ### Closure properties -/

/-- Equivalences are hypercomplete. -/
theorem isHypercompleteMorphism_of_isIso {x y : C _⦋0⦌} (f : Edge x y) (hf : IsIso (homMk f)) :
    IsHypercompleteMorphism f :=
  mem_rightOrthogonal_of_isEquivalenceEdge
    ((isIso_homMk_mk'_iff (Equiv.apply_symm_apply _ _).symm).2 hf)

/-- **Composition and cancellation.** Let `h` be a composite of `f` and `g`, and let `g` be
hypercomplete. Then `f` is hypercomplete if and only if `h` is. -/
theorem isHypercompleteMorphism_iff_of_homMk_comp_eq {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} (hfg : homMk f ≫ homMk g = homMk h) (hg : IsHypercompleteMorphism g) :
    IsHypercompleteMorphism f ↔ IsHypercompleteMorphism h := by
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq hfg
  have := mem_rightOrthogonal_triangle_iff (S := connectiveEdges C ⊤)
    (SSet.yonedaEquiv.symm t.simplex) (by rwa [t.δ_zero_yonedaEquiv_symm])
  rwa [t.δ_two_yonedaEquiv_symm, t.δ_one_yonedaEquiv_symm] at this

/-- Hypercompleteness is invariant under equivalences of arrows. -/
theorem isHypercompleteMorphism_iff_of_commSq {x y x' y' : C _⦋0⦌} {f : Edge x y} {g : Edge x' y'}
    (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk x')
    (j : HomotopyCategory.mk y ≅ HomotopyCategory.mk y') (w : homMk f ≫ j.hom = i.hom ≫ homMk g) :
    IsHypercompleteMorphism f ↔ IsHypercompleteMorphism g := by
  have key {x y x' y' : C _⦋0⦌} {f : Edge x y} {g : Edge x' y'}
      (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk x')
      (j : HomotopyCategory.mk y ≅ HomotopyCategory.mk y') (w : homMk f ≫ j.hom = i.hom ≫ homMk g)
      (hg : IsHypercompleteMorphism g) : IsHypercompleteMorphism f := by
    obtain ⟨i', hi⟩ := SliceClassification.exists_homMk_eq i.hom
    obtain ⟨j', hj⟩ := SliceClassification.exists_homMk_eq j.hom
    obtain ⟨h, hh⟩ := SliceClassification.exists_homMk_eq (homMk f ≫ j.hom)
    refine (isHypercompleteMorphism_iff_of_homMk_comp_eq (h := h) (by rw [hj]; exact hh.symm)
      (isHypercompleteMorphism_of_isIso j' (hj ▸ j.isIso_hom))).2 ?_
    exact (isHypercompleteMorphism_iff_of_homMk_comp_eq (f := i') (by rw [hi, hh, w]) hg).1
      (isHypercompleteMorphism_of_isIso i' (hi ▸ i.isIso_hom))
  refine ⟨key i.symm j.symm ?_, key i j w⟩
  rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, w, Iso.inv_hom_id_assoc]

/-- Hypercompleteness depends only on the class of a morphism in the homotopy category. -/
theorem isHypercompleteMorphism_iff_of_homMk_eq {x y : C _⦋0⦌} {f g : Edge x y}
    (h : homMk f = homMk g) : IsHypercompleteMorphism f ↔ IsHypercompleteMorphism g :=
  isHypercompleteMorphism_iff_of_commSq (Iso.refl _) (Iso.refl _)
    (by rw [h, Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])

/-- **Retracts.** A retract of a hypercomplete morphism is hypercomplete. -/
theorem mem_hypercompleteEdges_of_isEdgeRetract {f' f : (Δ[1] : SSet.{u}) ⟶ C}
    (hr : IsEdgeRetract f' f) (hf : f ∈ hypercompleteEdges C) : f' ∈ hypercompleteEdges C :=
  mem_rightOrthogonal_of_isEdgeRetract hr hf

/-- **Base change.** In a pullback square with left side `f'` and right side `f`, if `f` is
hypercomplete, then so is `f'`. -/
theorem IsPullbackSquare.isHypercompleteMorphism_left {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hs : IsPullbackSquare s) {x' x y' y : C _⦋0⦌} {f' : Edge x' y'} {q' : Edge x' x}
    {q : Edge y' y} {f : Edge x y} (h : IsSquareWithSides s f' q' q f)
    (hf : IsHypercompleteMorphism f) : IsHypercompleteMorphism f' := by
  obtain ⟨v, w, F, hF, ⟨-, -, hv⟩, ⟨-, -, hw⟩, -, -⟩ := SliceClassification.exists_edge_of_sides h
  have hside (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
      SSet.yonedaEquiv.symm (evaluatedEdge v).edge = edgeOfArrowVertex v := by
    rw [SliceClassification.evaluatedEdge_edge_eq]
    exact Equiv.symm_apply_apply _ _
  rw [IsHypercompleteMorphism, hv, hside]
  rw [IsHypercompleteMorphism, hw, hside] at hf
  have hs' := isCartesianEdge_arrowTarget_iff_isLimitDiagram _ |>.1 (hF.1 hs)
  have := mem_rightOrthogonal_of_isPullback (S := connectiveEdges C ⊤) hs'
    (by rwa [show edgeTarget _ = w from edgeMap_target F])
  rwa [show edgeSource _ = v from edgeMap_source F] at this

/-- **Limits.** Let `C` have limits of shape `K`. A limit of hypercomplete morphisms in `Fun(Δ¹, C)`
is hypercomplete. -/
theorem mem_hypercompleteEdges_of_isLimitDiagram {K : SSet.{u}}
    (hC : ∀ r : K ⟶ C, ∃ c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C,
      simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c = r ∧ IsLimitDiagram c)
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : IsLimitDiagram q)
    (h : ∀ k : K _⦋0⦌, edgeOfArrowVertex
      (q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) k)) ∈
        hypercompleteEdges C) :
    edgeOfArrowVertex (q.app (op ⦋0⦌) ((simplicialJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0))) ∈ hypercompleteEdges C :=
  mem_rightOrthogonal_of_isLimitDiagram hC hq h

/-- A morphism which is `∞`-connective and hypercomplete is an equivalence. -/
theorem isIso_homMk_of_isNConnective_top_of_isHypercompleteMorphism {x y : C _⦋0⦌} {f : Edge x y}
    (hf : IsNConnective ⊤ f) (hf' : IsHypercompleteMorphism f) : IsIso (homMk f) :=
  (isIso_homMk_mk'_iff (Equiv.apply_symm_apply _ _).symm).1
    (isEquivalenceEdge_of_isOrthogonal_self
      (hf' _ ((yonedaEquiv_symm_edge_mem_connectiveEdges_iff f).2 hf)))

/-- **Truncated morphisms are hypercomplete.** This is the relative form of
[HTT Lemma 6.5.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=687). -/
theorem ConnectivityAmbient.isHypercompleteMorphism_of_isTruncatedMorphism
    (hC : ConnectivityAmbient C) {n : ℤ} {x y : C _⦋0⦌} {f : Edge x y}
    (hf : IsTruncatedMorphism n f) : IsHypercompleteMorphism f := fun g hg ↦
  hC.isOrthogonal_of_mem (n := n)
    (IsNConnective.mono (show IsNConnective ⊤ (Edge.mk' (SSet.yonedaEquiv g)) from hg) le_top)
    ((yonedaEquiv_symm_edge_mem_truncatedEdges_iff f).2 hf)

/-! ### Hypercomplete ∞-categories -/

/-- If every object of `C` is hypercomplete, then every morphism of `C` is hypercomplete. -/
theorem isHypercompleteMorphism_of_hypercompletion_eq_top (hC : hypercompletion C = ⊤)
    {x y : C _⦋0⦌} (f : Edge x y) : IsHypercompleteMorphism f := fun _ hg ↦
  isOrthogonal_of_isEquivalenceEdge_left (hypercompletion_eq_top_iff.1 hC _ hg)

/-! ### The factorization system -/

/-- Let `w` be a hypercomplete object. An `∞`-connective morphism `x ⟶ w` exhibits `w` as a
localization of `x` with respect to the hypercomplete objects. -/
theorem isLocalizationMorphism_of_isNConnective_top {x w : C _⦋0⦌} (e : Edge x w)
    (he : IsNConnective ⊤ e) (hw : w ∈ (hypercompletion C).obj (op ⦋0⦌)) :
    IsLocalizationMorphism (fun z : C.HomotopyCategory ↦
      IsLocal (infinityConnectiveEdges C) (HomotopyCategory.objEquiv z))
        (SSet.yonedaEquiv.symm e.edge) := by
  refine (isLocalizationMorphism_iff_mem_arrowsInvertedBy _ _).2 ⟨?_, fun z hz ↦ ?_⟩
  · rw [show edgeTarget _ = w from edgeMap_target e]
    exact (mem_hypercompletion_vertex_iff w).1 hw
  · exact (isIso_nativePrecomposition_iff_representedEdge _ _).1
      ((isLocal_iff_nativePrecomposition _ z).1 hz _
        ((yonedaEquiv_symm_edge_mem_connectiveEdges_iff e).2 he))

omit [C.Quasicategory] in
private theorem homMk_comp_ofEq {a a' b c : C _⦋0⦌} (h : a = a') {e : Edge a b} {p : Edge b c}
    {f : Edge a c} {f' : Edge a' c} (hf : f.edge = f'.edge) (w : homMk e ≫ homMk p = homMk f) :
    homMk (e.ofEq h rfl) ≫ homMk p = homMk f' := by
  subst h
  rw [← Edge.ext hf]
  exact w

/-- A morphism `f : x ⟶ y` is an `∞`-connective morphism followed by a hypercomplete one if and only
if the object `f` of the slice over `y` has a localization with respect to the hypercomplete objects
of the slice whose unit is `∞`-connective. The hypothesis on `C` holds in every ∞-topos. -/
theorem exists_infinityConnective_hypercomplete_iff
    (hC : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c)
    {x y : C _⦋0⦌} (f : Edge x y) :
    (∃ (z : C _⦋0⦌) (g : Edge x z) (p : Edge z y), homMk g ≫ homMk p = homMk f ∧
      IsNConnective ⊤ g ∧ IsHypercompleteMorphism p) ↔
    ∃ (w : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
      (e : Edge (overcategoryVertex f) w), IsNConnective ⊤ e ∧
        IsLocalizationMorphism (fun z : (simplicialOvercategory
          (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory ↦
            IsLocal (infinityConnectiveEdges _) (HomotopyCategory.objEquiv z))
          (SSet.yonedaEquiv.symm e.edge) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  constructor
  · rintro ⟨z, g, p, hgp, hg, hp⟩
    obtain ⟨e, he⟩ := exists_edge_overcategoryVertex hgp
    have hw := (isHypercompleteMorphism_iff_mem_hypercompletion hC p).1 hp
    have he' : IsNConnective ⊤ e := (isNConnective_iff_map_sliceProjection _ hC e ⊤).2
      ((isNConnective_iff_of_areHomotopic he ⊤).2 hg)
    exact ⟨_, e, he', isLocalizationMorphism_of_isNConnective_top e he' hw⟩
  · rintro ⟨w, e, he, hw⟩
    let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
    have hx : π.app (op ⦋0⦌) (overcategoryVertex f) = x :=
      simplicialOvercategoryProjection_overcategoryVertex f
    have hw' := ((isLocalizationMorphism_iff_mem_arrowsInvertedBy _ _).1 hw).1
    rw [show edgeTarget _ = w from edgeMap_target e] at hw'
    refine ⟨_, (e.map π).ofEq hx rfl, overVertexEdgeStruct y w, ?_, ?_, ?_⟩
    · exact homMk_comp_ofEq hx (overVertexEdgeStruct_overcategoryVertex f) (overEdge_comp_homMk y e)
    · exact (isNConnective_iff_of_edge_eq (by rfl) ⊤).1
        ((isNConnective_iff_map_sliceProjection _ hC e ⊤).1 he)
    · rw [isHypercompleteMorphism_iff_mem_hypercompletion hC,
        overcategoryVertex_overVertexEdgeStruct]
      exact (mem_hypercompletion_vertex_iff w).2 hw'

/-- The factorization system of **HTT Remark 6.5.2.21** and localizations. The `∞`-connective and
the hypercomplete morphisms form a factorization system if and only if for every morphism
`f : x ⟶ y` the object `f` of the slice over `y` has a localization with respect to the
hypercomplete objects of the slice whose unit is `∞`-connective. This is a reformulation: it does
not prove that the factorization system exists. -/
theorem ConnectivityAmbient.isFactorizationSystem_infinityConnective_hypercomplete_iff
    (hC : ConnectivityAmbient C) :
    IsFactorizationSystem (connectiveEdges C ⊤) (hypercompleteEdges C) ↔
      ∀ ⦃x y : C _⦋0⦌⦄ (f : Edge x y),
      ∃ (w : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
        (e : Edge (overcategoryVertex f) w), IsNConnective ⊤ e ∧
          IsLocalizationMorphism (fun z : (simplicialOvercategory
            (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory ↦
              IsLocal (infinityConnectiveEdges _) (HomotopyCategory.objEquiv z))
            (SSet.yonedaEquiv.symm e.edge) := by
  refine ⟨fun F x y f ↦ (exists_infinityConnective_hypercomplete_iff
    hC.exists_isInfinityColimit f).1 ?_, fun h ↦ ?_⟩
  · obtain ⟨z, g, p, hgp, hg, hp⟩ := F.exists_homMk_comp_eq f
    exact ⟨z, g, p, hgp, (yonedaEquiv_symm_edge_mem_connectiveEdges_iff g).1 hg, hp⟩
  refine isFactorizationSystem_of_isOrthogonal_of_exists (fun hf hg ↦ hg _ hf) (fun f ↦ ?_)
    (fun σ h₂ h₀ ↦ ?_) fun σ h₀ h₂ ↦ ?_
  · obtain ⟨z, g, p, hgp, hg, hp⟩ := (exists_infinityConnective_hypercomplete_iff
      hC.exists_isInfinityColimit (Edge.mk' (SSet.yonedaEquiv f))).2 (h _)
    obtain ⟨t⟩ := compStruct_of_homMk_comp_eq hgp
    refine ⟨SSet.yonedaEquiv.symm t.simplex, ?_, ?_, ?_⟩
    · rw [t.δ_one_yonedaEquiv_symm, Edge.mk'_edge, Equiv.symm_apply_apply]
    · rwa [t.δ_two_yonedaEquiv_symm, yonedaEquiv_symm_edge_mem_connectiveEdges_iff]
    · rwa [t.δ_zero_yonedaEquiv_symm]
  · obtain ⟨x, y, z, f, g, h, hfg, e₂, e₀, e₁⟩ := exists_edges σ
    rw [← e₂, yonedaEquiv_symm_edge_mem_connectiveEdges_iff] at h₂
    rw [← e₁, yonedaEquiv_symm_edge_mem_connectiveEdges_iff]
    rw [← e₀, isIso_homMk_mk'_iff (Equiv.apply_symm_apply _ _).symm] at h₀
    exact hC.isNConnective_comp hfg h₂ (isNConnective_of_isIso g h₀ _)
  · exact (mem_rightOrthogonal_triangle_iff σ h₀).1 (mem_rightOrthogonal_of_isEquivalenceEdge h₂)

/-- If every object of `C` is hypercomplete, then the `∞`-connective morphisms are the equivalences,
every morphism is hypercomplete, and the two classes form a factorization system. -/
theorem isFactorizationSystem_infinityConnective_hypercomplete_of_hypercompletion_eq_top
    (hC : hypercompletion C = ⊤) :
    IsFactorizationSystem (connectiveEdges C ⊤) (hypercompleteEdges C) := by
  have h₁ : connectiveEdges C ⊤ = Set.ofPred (IsEquivalenceEdge (C := C)) := by
    refine Set.Subset.antisymm (hypercompletion_eq_top_iff.1 hC) fun f hf ↦ ?_
    exact (isNConnective_of_isIso (Edge.mk' (SSet.yonedaEquiv f)) hf ⊤ : IsNConnective _ _)
  have h₂ : hypercompleteEdges C = Set.univ := by
    refine Set.eq_univ_of_forall fun f g hg ↦ ?_
    exact isOrthogonal_of_isEquivalenceEdge_left (hypercompletion_eq_top_iff.1 hC _ hg)
  rw [h₁, h₂]
  exact trivialFactorizationSystem C

end

end HigherToposTheory
