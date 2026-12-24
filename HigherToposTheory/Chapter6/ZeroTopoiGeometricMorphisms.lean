module

public import HigherToposTheory.Chapter6.LocalicTopoi
public import HigherToposTheory.Chapter6.PosetNerveFunctors
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Sober

import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.NCategoryCharacterizations
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import Mathlib.CategoryTheory.Category.GaloisConnection

/-!
# Geometric morphisms between `0`-topoi

[HTT Remark 6.4.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=672) describes the
∞-category `Fun_*(X, Y)` of geometric morphisms (`geometricMorphisms X Y`) between two `0`-topoi.
A `0`-topos is an ∞-category equivalent to the nerve of a small locale. For locales `A` and `B`, a
functor `N(A) ⟶ N(B)` is a monotone map `g_* : A → B`, and it is a geometric morphism iff it is
right adjoint to a homomorphism of locales `g^* : B → A`, a map which preserves finite meets and
arbitrary joins.

**The order.** The edges of `Fun_*(N(A), N(B))` are the relations `f_* ≤ g_*`, and `f_* ≤ g_*` iff
`g^* ≤ f^*`. So `Fun_*` is the nerve of the *opposite* of the set of homomorphisms `B → A` with the
pointwise order. The Remark does not name an order on this set. For `A = Opens X` and `B = Opens Y`
with `Y` sober, `g^* = g^{-1}` for a continuous map `g : X → Y`, and `f_* ≤ g_*` iff `f x ⤳ g x` for
every `x : X`, that is, `g x` is a specialization of `f x`. This is the order by specialization of
the second assertion; it is the opposite of Mathlib's `specializationPreorder`. Only `Y` needs to be
sober.

## Main results

- `isGeometricPushforward_nerve_iff`: geometric morphisms between nerves of locales.
- `exists_geometricMorphisms_nerve_iso`: `Fun_*(N(A), N(B))` is isomorphic to the nerve of the
  opposite of `FrameHom B A`.
- `exists_geometricMorphisms_equivalence`, `exists_geometricMorphisms_zeroTopos_equivalence` and
  `IsNTopos.exists_geometricMorphisms_equivalence`: the same for ∞-categories equivalent to nerves
  of locales, and for all `0`-topoi.
- `SpecializationOrderedMap X Y`: continuous maps ordered by specialization.
- `quasiSober_and_t0Space_iff_bijective_comap`: `Y` is sober iff all homomorphisms
  `Opens Y → Opens X` come from unique continuous maps `X → Y`, for all `X`.
- `exists_geometricMorphisms_nerve_opens_iso` and `exists_geometricMorphisms_opens_equivalence`: the
  second assertion of the Remark.
- `categoricalEquivalences_geometricPrecomp` and `categoricalEquivalences_geometricPostcomp`:
  `Fun_*(X, Y)` is invariant under equivalences of `X` and `Y`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite OrderDual SSet
open TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Full subcategories -/

/-- A full subcategory of an `n`-category is an `n`-category, for `n ≥ -1`. -/
theorem IsNCategory.fullSubcategory {n : ℤ} {C : SSet.{u}} (h : IsNCategory n C) (hn : -1 ≤ n)
    (P : ObjectProperty C.HomotopyCategory) :
    IsNCategory n (HigherToposTheory.fullSubcategory C P : SSet.{u}) where
  nonempty_iso_of_le hn' := by omega
  quasicategory := by
    have := h.quasicategory
    exact fullSubcategory_quasicategory _
  eq_of_isHomotopicRelOver k hk σ σ' hσ := by
    apply (cancel_mono (HigherToposTheory.fullSubcategory C P).ι).1
    apply h.eq_of_isHomotopicRelOver k hk
    simpa only [Category.assoc] using
      isHomotopicRelOver_map hσ (HigherToposTheory.fullSubcategory C P).ι
  eq_of_boundary_eq m hm σ σ' hσ := by
    apply (cancel_mono (HigherToposTheory.fullSubcategory C P).ι).1
    apply h.eq_of_boundary_eq m hm
    rw [← Category.assoc, hσ, Category.assoc]

/-- Edges of a full subcategory are edges of the ambient simplicial set. -/
private theorem nonempty_edge_fullSubcategory_iff {C : SSet.{u}}
    {P : ObjectProperty C.HomotopyCategory} {x y : (fullSubcategory C P : SSet.{u}) _⦋0⦌} :
    Nonempty (Edge x y) ↔ Nonempty (Edge x.val y.val) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨e.map (fullSubcategory C P).ι⟩, fun ⟨e⟩ ↦ ?_⟩
  have he : e.edge ∈ (fullSubcategory C P).obj (op ⦋1⦌) := by
    intro v
    have hv := SimplexCategory.eq_const_of_zero v
    generalize v.toOrderHom 0 = i at hv
    subst hv
    match i with
    | 0 =>
      rw [← SimplexCategory.δ_one_eq_const]
      have := (mem_fullSubcategory_obj_zero P _).1 x.property
      rwa [← e.src_eq] at this
    | 1 =>
      rw [← SimplexCategory.δ_zero_eq_const]
      have := (mem_fullSubcategory_obj_zero P _).1 y.property
      rwa [← e.tgt_eq] at this
  exact ⟨Edge.mk ⟨e.edge, he⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)⟩

/-- A categorical equivalence restricts to an equivalence of full subcategories if it is
essentially surjective on them. -/
private theorem categoricalEquivalences_restrict {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {F : C ⟶ D} (hF : categoricalEquivalences F)
    {P : ObjectProperty C.HomotopyCategory} {Q : ObjectProperty D.HomotopyCategory}
    {G : (fullSubcategory C P : SSet.{u}) ⟶ (fullSubcategory D Q : SSet.{u})}
    (h : G ≫ (fullSubcategory D Q).ι = (fullSubcategory C P).ι ≫ F)
    (hs : ∀ y : D _⦋0⦌, Q (HomotopyCategory.mk y) → ∃ x : C _⦋0⦌, P (HomotopyCategory.mk x) ∧
      Nonempty (HomotopyCategory.mk (F.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk y)) :
    categoricalEquivalences G := by
  have hF' := (SimplicialMap.isGeometricEquivalence_iff F).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hF)
  refine categoricalEquivalences_of_isFullyFaithful
    (isFullyFaithful_restrict_fullSubcategories hF'.1 h) ⟨fun y ↦ ?_⟩
  induction y using HomotopyCategory.rec with
  | mk y =>
    obtain ⟨x, hx, ⟨i⟩⟩ := hs y.val ((mem_fullSubcategory_obj_zero Q _).1 y.property)
    let x' : (fullSubcategory C P : SSet.{u}) _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero P x).2 hx⟩
    obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι Q).ordinary
    have hx' : (G.app (op ⦋0⦌) x').val = F.app (op ⦋0⦌) x :=
      congrArg (fun k ↦ k.app (op ⦋0⦌) x') h
    exact ⟨HomotopyCategory.mk x', ⟨ff.preimageIso
      (eqToIso (congrArg HomotopyCategory.mk hx') ≪≫ i)⟩⟩

/-! ### Invariance of `Fun_*(X, Y)` under equivalence -/

section Invariance

variable {A X Y Z : SSet.{u}}

/-- An equivalence of ∞-categories has a homotopy inverse. -/
private theorem exists_inverse_areHomotopic {e : X ⟶ Y} [X.Quasicategory] [Y.Quasicategory]
    (he : categoricalEquivalences e) :
    ∃ s : Y ⟶ X, categoricalEquivalences s ∧ AreHomotopic (e ≫ s) (𝟙 X) ∧
      AreHomotopic (s ≫ e) (𝟙 Y) := by
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact ⟨s, (categoricalEquivalences_iff_exists_inverse s).2 ⟨e, h₂, h₁⟩,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

/-- Homotopic maps are isomorphic as vertices of the function space. -/
private theorem AreHomotopic.nonempty_iso_vertex {f g : X ⟶ Y} (h : AreHomotopic f g) :
    Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv X Y f) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv X Y g)) := by
  rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact h

/-- Precomposition with a categorical equivalence `e : A ⟶ Z` is an equivalence
`Fun_*(Z, X) ⟶ Fun_*(A, X)`. -/
theorem categoricalEquivalences_geometricPrecomp [A.Quasicategory] [Z.Quasicategory]
    [X.Quasicategory] (e : A ⟶ Z) (he : categoricalEquivalences e) :
    categoricalEquivalences (geometricPrecomp (X := X) e he) := by
  have : ((ihom Z).obj X).Quasicategory := functorSimplicialSet_quasicategory Z X
  have : ((ihom A).obj X).Quasicategory := functorSimplicialSet_quasicategory A X
  refine categoricalEquivalences_restrict ((categoricalEquivalences_iff_pre e).1 he X)
    (geometricPrecomp_ι e he) fun y hy ↦ ?_
  obtain ⟨g, rfl⟩ := (functionSpaceVertexEquiv A X).surjective y
  obtain ⟨s, hs, h₁, -⟩ := exists_inverse_areHomotopic he
  have hg : IsGeometricPushforward g :=
    (functionSpaceVertexEquiv_mem_geometricMorphisms g).1 ((mem_fullSubcategory_obj_zero _ _).2 hy)
  refine ⟨functionSpaceVertexEquiv Z X (s ≫ g), (mem_fullSubcategory_obj_zero _ _).1
    ((functionSpaceVertexEquiv_mem_geometricMorphisms _).2
      ((isGeometricPushforward_of_categoricalEquivalences hs).comp hg)), ?_⟩
  rw [functionSpaceVertexEquiv_pre]
  have := h₁.comp_right g
  rw [Category.assoc, Category.id_comp] at this
  exact this.nonempty_iso_vertex

/-- Postcomposition with a categorical equivalence `e : X ⟶ Y` is an equivalence
`Fun_*(A, X) ⟶ Fun_*(A, Y)`. -/
theorem categoricalEquivalences_geometricPostcomp [X.Quasicategory] [Y.Quasicategory]
    (e : X ⟶ Y) (he : categoricalEquivalences e) :
    categoricalEquivalences (geometricPostcomp (A := A) e he) := by
  have : ((ihom A).obj X).Quasicategory := functorSimplicialSet_quasicategory A X
  have : ((ihom A).obj Y).Quasicategory := functorSimplicialSet_quasicategory A Y
  refine categoricalEquivalences_restrict (he.ihom_map A) (geometricPostcomp_ι e he) fun y hy ↦ ?_
  obtain ⟨g, rfl⟩ := (functionSpaceVertexEquiv A Y).surjective y
  obtain ⟨s, hs, -, h₂⟩ := exists_inverse_areHomotopic he
  have hg : IsGeometricPushforward g :=
    (functionSpaceVertexEquiv_mem_geometricMorphisms g).1 ((mem_fullSubcategory_obj_zero _ _).2 hy)
  refine ⟨functionSpaceVertexEquiv A X (g ≫ s), (mem_fullSubcategory_obj_zero _ _).1
    ((functionSpaceVertexEquiv_mem_geometricMorphisms _).2
      (hg.comp (isGeometricPushforward_of_categoricalEquivalences hs))), ?_⟩
  rw [functionSpaceVertexEquiv_post]
  have := h₂.comp_left g
  rw [← Category.assoc, Category.comp_id] at this
  exact this.nonempty_iso_vertex

end Invariance

/-! ### Geometric morphisms between nerves of locales -/

section Frames

variable {A B : Type u} [Order.Frame A] [Order.Frame B]

/-- Every homomorphism of locales has a right adjoint. -/
private theorem exists_galoisConnection_frameHom (f : FrameHom B A) :
    ∃ r : A →o B, GaloisConnection f r := by
  have gc : GaloisConnection f fun a ↦ sSup {b | f b ≤ a} := fun b a ↦ by
    refine ⟨fun h ↦ le_sSup h, fun h ↦ (OrderHomClass.mono f h).trans ?_⟩
    rw [map_sSup]
    exact sSup_le (by rintro _ ⟨b', hb', rfl⟩; exact hb')
  exact ⟨⟨_, gc.monotone_u⟩, gc⟩

/-- **Geometric morphisms between `0`-topoi.** A functor `g : N(A) ⟶ N(B)` between the nerves of two
locales has a left exact left adjoint iff the monotone map `g : A → B` is right adjoint to a
homomorphism of locales `B → A`, that is, a map preserving finite meets and arbitrary joins. -/
theorem isGeometricPushforward_nerve_iff (g : nerve A ⟶ nerve B) :
    IsGeometricPushforward g ↔
      ∃ f : FrameHom B A, GaloisConnection f (posetNerveOrderHom g) := by
  constructor
  · rintro ⟨φ, hφ, hex⟩
    have gc := (isQuasicategoryLeftAdjoint_nerve_iff φ g).1 hφ
    have hex := (isLeftExact_nerve_iff_isGLB φ).1 hex
    exact ⟨{
      toFun := posetNerveOrderHom φ
      map_inf' := fun a b ↦ by
        have := hex {a, b} (a ⊓ b) (Set.toFinite _) isGLB_pair
        rw [Set.image_pair] at this
        exact this.unique isGLB_pair
      map_top' := by
        have := hex ∅ ⊤ Set.finite_empty isGLB_empty
        rw [Set.image_empty] at this
        exact this.unique isGLB_empty
      map_sSup' := fun s ↦ by rw [gc.l_sSup, sSup_image] }, gc⟩
  · rintro ⟨f, hf⟩
    refine ⟨nerveMap (OrderHom.ofClass f).monotone.functor,
      (isQuasicategoryLeftAdjoint_nerve_iff _ g).2 ?_, (isLeftExact_nerve_iff_isGLB _).2 ?_⟩
    · rw [posetNerveOrderHom_nerveMap]
      exact hf
    · intro s a hs ha
      rw [posetNerveOrderHom_nerveMap]
      obtain ⟨t, rfl⟩ := hs.exists_finset_coe
      rw [ha.unique Finset.isGLB_inf_id]
      change IsGLB (f '' t) (f (t.inf id))
      rw [map_finset_inf]
      classical
      have := Finset.isGLB_inf_id (s := t.image f)
      rwa [Finset.inf_image, Finset.coe_image] at this

/-- The isomorphism of nerves given by an isomorphism of partially ordered sets. -/
private def posetNerveIso {P Q : Type u} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    nerve P ≅ nerve Q where
  hom := nerveMap e.monotone.functor
  inv := nerveMap e.symm.monotone.functor
  hom_inv_id := nerve_poset_hom_ext fun x ↦
    nerveEquiv.injective (e.symm_apply_apply (nerveEquiv x))
  inv_hom_id := nerve_poset_hom_ext fun x ↦
    nerveEquiv.injective (e.apply_symm_apply (nerveEquiv x))

/-- **HTT Remark 6.4.5.3 for nerves of locales.** Let `R` be a partially ordered set isomorphic to
the *opposite* of the set of homomorphisms of locales `B → A` with the pointwise order. Then
`Fun_*(N(A), N(B))` is isomorphic to `N(R)`. The isomorphism sends `g_* : A → B` to its left
adjoint `g^* : B → A`. -/
theorem exists_geometricMorphisms_nerve_iso {R : Type u} [PartialOrder R]
    (r : R ≃o (FrameHom B A)ᵒᵈ) :
    ∃ Θ : (geometricMorphisms (nerve A) (nerve B) : SSet.{u}) ≅ nerve R,
      ∀ x : (geometricMorphisms (nerve A) (nerve B) : SSet.{u}) _⦋0⦌,
        GaloisConnection (ofDual (r (posetNerveEval Θ.hom x)) : FrameHom B A)
          (posetNerveOrderHom ((functionSpaceVertexEquiv (nerve A) (nerve B)).symm x.val)) := by
  let G (x : (geometricMorphisms (nerve A) (nerve B) : SSet.{u}) _⦋0⦌) : A →o B :=
    posetNerveOrderHom ((functionSpaceVertexEquiv (nerve A) (nerve B)).symm x.val)
  have hG (x) : ∃ f : FrameHom B A, GaloisConnection f (G x) :=
    (isGeometricPushforward_nerve_iff _).1 (isGeometricPushforward_vertex x)
  choose F hF using hG
  have h₀ : IsNCategory 0 (geometricMorphisms (nerve A) (nerve B) : SSet.{u}) :=
    (isNCategory_functorSimplicialSet (isNCategory_zero_nerve B) (nerve A)).fullSubcategory
      (by norm_num) _
  have hedge (x y) : Nonempty (Edge x y) ↔ G x ≤ G y := by
    refine nonempty_edge_fullSubcategory_iff.trans ?_
    refine Iff.trans ?_ (nonempty_edge_functorSimplicialSet_nerve_iff _ _)
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have hle (x y) : F y ≤ F x ↔ G x ≤ G y :=
    ⟨fun h a ↦ (hF y _ _).1 ((h _).trans ((hF x).l_u_le a)),
      fun h b ↦ (hF y _ _).2 (((hF x).le_u_l b).trans (h _))⟩
  let := h₀.vertexPartialOrder
  let ρ : (geometricMorphisms (nerve A) (nerve B) : SSet.{u}) _⦋0⦌ ≃o (FrameHom B A)ᵒᵈ :=
    { toEquiv := Equiv.ofBijective (fun x ↦ toDual (F x)) ⟨fun x y hxy ↦ by
          have h : F x = F y := toDual.injective hxy
          have e₁ := (hedge x y).2 ((hle x y).1 h.ge)
          have e₂ := (hedge y x).2 ((hle y x).1 h.le)
          exact h₀.eq_of_edge_of_edge e₁.some e₂.some, fun f ↦ by
          obtain ⟨g, hg⟩ := exists_galoisConnection_frameHom (ofDual f)
          let g' := nerveMap g.monotone.functor
          have hg' : IsGeometricPushforward g' := (isGeometricPushforward_nerve_iff g').2
            ⟨ofDual f, by rw [posetNerveOrderHom_nerveMap]; exact hg⟩
          let x : (geometricMorphisms (nerve A) (nerve B) : SSet.{u}) _⦋0⦌ :=
            ⟨functionSpaceVertexEquiv _ _ g',
              (functionSpaceVertexEquiv_mem_geometricMorphisms _).2 hg'⟩
          have hx : G x = g := by
            dsimp only [G, x]
            rw [Equiv.symm_apply_apply, posetNerveOrderHom_nerveMap]
          have h := hF x
          rw [hx] at h
          exact ⟨x, congrArg toDual (DFunLike.ext _ _ fun b ↦ h.l_unique hg fun _ ↦ rfl)⟩⟩
      map_rel_iff' := fun {x y} ↦ (hle x y).trans (hedge x y).symm }
  obtain ⟨e, he⟩ := h₀.exists_iso_nerve_vertexPartialOrder
  refine ⟨e ≪≫ posetNerveIso (ρ.trans r.symm), fun x ↦ ?_⟩
  have hx : posetNerveEval (e ≪≫ posetNerveIso (ρ.trans r.symm)).hom x = r.symm (ρ x) := by
    change r.symm (ρ (nerveEquiv (e.hom.app (op ⦋0⦌) x))) = _
    rw [he]
  rw [hx, OrderIso.apply_symm_apply]
  exact hF x

/-- **HTT Remark 6.4.5.3 for ∞-categories equivalent to nerves of locales.** Let `X ≃ N(A)` and
`Y ≃ N(B)`, and let `R` be as in `exists_geometricMorphisms_nerve_iso`. Then `Fun_*(X, Y)` is
equivalent to `N(R)`, by `g_* ↦ g^*` with `g^* b ≤ a ↔ b ≤ g_* a`. -/
theorem exists_geometricMorphisms_equivalence {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {R : Type u} [PartialOrder R] (r : R ≃o (FrameHom B A)ᵒᵈ)
    (e : X ⟶ nerve A) (he : categoricalEquivalences e)
    (e' : Y ⟶ nerve B) (he' : categoricalEquivalences e') :
    ∃ θ : (geometricMorphisms X Y : SSet.{u}) ⟶ nerve R, categoricalEquivalences θ ∧
      ∀ (x : (geometricMorphisms X Y : SSet.{u}) _⦋0⦌) (b : B) (a : X _⦋0⦌),
        (ofDual (r (posetNerveEval θ x)) : FrameHom B A) b ≤ posetNerveEval e a ↔
          b ≤ posetNerveEval e'
            (((functionSpaceVertexEquiv X Y).symm x.val).app (op ⦋0⦌) a) := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
    (trivialKanFibrations_of_categoricalEquivalences_nerve_poset e he)
  have hs' : categoricalEquivalences s := categoricalEquivalences.of_postcomp s e he
    (by rw [hs]; exact categoricalEquivalences.id_mem _)
  obtain ⟨Θ, hΘ⟩ := exists_geometricMorphisms_nerve_iso r
  refine ⟨geometricPostcomp e' he' ≫ geometricPrecomp s hs' ≫ Θ.hom,
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_geometricPostcomp e' he')
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_geometricPrecomp s hs')
        (categoricalEquivalences.of_isIso _)), fun x b a ↦ ?_⟩
  let g := (functionSpaceVertexEquiv X Y).symm x.val
  let x' := (geometricPrecomp s hs').app (op ⦋0⦌) ((geometricPostcomp e' he').app (op ⦋0⦌) x)
  have hx' : x'.val = functionSpaceVertexEquiv _ _ (s ≫ g ≫ e') := by
    have h₁ : ((geometricPostcomp (A := X) e' he').app (op ⦋0⦌) x).val =
        functionSpaceVertexEquiv _ _ (g ≫ e') := by
      rw [← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
      exact congrArg (fun k ↦ k.app (op ⦋0⦌) x) (geometricPostcomp_ι (A := X) e' he')
    rw [← functionSpaceVertexEquiv_pre, ← h₁]
    exact congrArg (fun k ↦ k.app (op ⦋0⦌) ((geometricPostcomp e' he').app (op ⦋0⦌) x))
      (geometricPrecomp_ι (X := nerve B) s hs')
  have gc := hΘ x' b (posetNerveEval e a)
  rw [hx', Equiv.symm_apply_apply] at gc
  refine gc.trans (iff_of_eq (congrArg (b ≤ ·) ?_))
  have hea : posetNerveEval e (s.app (op ⦋0⦌) (e.app (op ⦋0⦌) a)) = posetNerveEval e a :=
    congrArg (fun k : nerve A ⟶ nerve A ↦ nerveEquiv (k.app (op ⦋0⦌) (e.app (op ⦋0⦌) a))) hs
  change posetNerveOrderHom (s ≫ g ≫ e') (nerveEquiv (e.app (op ⦋0⦌) a)) = _
  rw [posetNerveOrderHom_nerveEquiv]
  exact le_antisymm (posetNerveEval_le_of_categoricalEquivalences he (g ≫ e') hea.le)
    (posetNerveEval_le_of_categoricalEquivalences he (g ≫ e') hea.ge)

end Frames

/-! ### `0`-topoi -/

section ZeroTopoi

variable {A B : Type u} [Order.Frame A] [Order.Frame B]

/-- The locale structure of a universe lift. Its order is the instance on `ULift A`. -/
private abbrev uliftFrame (A : Type u) [Order.Frame A] : Order.Frame (ULift.{u + 1} A) where
  __ := ULift.instCompleteLattice
  himp a b := ULift.up (a.down ⇨ b.down)
  le_himp_iff _ _ _ := le_himp_iff (α := A)
  compl a := ULift.up a.downᶜ
  himp_bot a := congrArg ULift.up (himp_bot a.down)

/-- The universe lift of a partially ordered set is isomorphic to it. -/
private def uliftOrderIso (P : Type u) [PartialOrder P] : ULift.{u + 1} P ≃o P :=
  ⟨Equiv.ulift, Iff.rfl⟩

attribute [local instance] uliftFrame in
/-- Homomorphisms between the universe lifts of two locales are homomorphisms of the locales. -/
private def frameHomULiftOrderIso (A B : Type u) [Order.Frame A] [Order.Frame B] :
    FrameHom B A ≃o FrameHom (ULift.{u + 1} B) (ULift.{u + 1} A) where
  toFun f :=
    { toFun := fun b ↦ ULift.up (f b.down)
      map_inf' := fun _ _ ↦ congrArg ULift.up (map_inf f _ _)
      map_top' := congrArg ULift.up (map_top f)
      map_sSup' := fun s ↦ by
        refine congrArg ULift.up ((map_sSup f _).trans (congrArg sSup ?_))
        ext a
        exact ⟨fun ⟨b, hb, h⟩ ↦ ⟨ULift.up b, hb, congrArg ULift.up h⟩,
          fun ⟨b, hb, h⟩ ↦ ⟨b.down, hb, congrArg ULift.down h⟩⟩ }
  invFun f :=
    { toFun := fun b ↦ (f (ULift.up b)).down
      map_inf' := fun _ _ ↦ congrArg ULift.down (map_inf f _ _)
      map_top' := congrArg ULift.down (map_top f)
      map_sSup' := fun s ↦ by
        have h : (ULift.up (sSup s) : ULift.{u + 1} B) = sSup (ULift.down ⁻¹' s) := rfl
        rw [h, map_sSup]
        refine congrArg sSup ?_
        ext a
        exact ⟨fun ⟨b, hb, h⟩ ↦ ⟨b.down, hb, congrArg ULift.down h⟩,
          fun ⟨b, hb, h⟩ ↦ ⟨ULift.up b, hb, congrArg ULift.up h⟩⟩ }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h b ↦ h (ULift.up b), fun h b ↦ h b.down⟩

attribute [local instance] uliftFrame in
/-- **HTT Remark 6.4.5.3, first assertion.** Let `X` and `Y` be ∞-categories equivalent to the
nerves of the locales `A` and `B`. Then `Fun_*(X, Y)` is equivalent to the nerve of the *opposite*
of the set of homomorphisms of locales `B → A` with the pointwise order: `f_* ≤ g_*` iff `g^* ≤ f^*`.
More precisely, let `R` be any partially ordered set isomorphic to this opposite, in the universe of
`Fun_*(X, Y)`. There is an equivalence `Fun_*(X, Y) ⟶ N(R)` which sends `g_*` to its left adjoint
`g^*`, characterized by `g^* b ≤ a ↔ b ≤ g_* a`. -/
theorem exists_geometricMorphisms_zeroTopos_equivalence {X Y : SSet.{u + 1}} [X.Quasicategory]
    [Y.Quasicategory] {R : Type (u + 1)} [PartialOrder R] (r : R ≃o (FrameHom B A)ᵒᵈ)
    (e : X ⟶ nerve (ULift.{u + 1} A)) (he : categoricalEquivalences e)
    (e' : Y ⟶ nerve (ULift.{u + 1} B)) (he' : categoricalEquivalences e') :
    ∃ θ : (geometricMorphisms X Y : SSet.{u + 1}) ⟶ nerve R, categoricalEquivalences θ ∧
      ∀ (x : (geometricMorphisms X Y : SSet.{u + 1}) _⦋0⦌) (b : B) (a : X _⦋0⦌),
        (ofDual (r (posetNerveEval θ x)) : FrameHom B A) b ≤ (posetNerveEval e a).down ↔
          b ≤ (posetNerveEval e'
            (((functionSpaceVertexEquiv X Y).symm x.val).app (op ⦋0⦌) a)).down := by
  obtain ⟨θ, hθ, h⟩ := exists_geometricMorphisms_equivalence
    (r.trans (frameHomULiftOrderIso A B).dual) e he e' he'
  exact ⟨θ, hθ, fun x b a ↦ h x (ULift.up b) a⟩

/-- Every `0`-topos is equivalent to the nerve of a small locale (HTT Corollary 6.4.2.6). -/
theorem IsNTopos.exists_frame_equivalence {X : SSet.{u + 1}} (hX : IsNTopos.{u, u + 1} 0 X) :
    ∃ (A : Type u) (_ : Order.Frame A) (e : X ⟶ nerve (ULift.{u + 1} A)),
      categoricalEquivalences e := by
  have := hX.quasicategory
  obtain ⟨A, hA, hl, e, he⟩ := isLiteralZeroTopos_iff_exists_locale.1
    (isNTopos_zero_iff_isLiteralZeroTopos.1 hX)
  obtain ⟨F, rfl⟩ := hl.exists_frame
  exact ⟨A, F, e ≫ (EndpointChain.posetNerveULiftIso A).hom,
    categoricalEquivalences.comp_mem _ _ he (categoricalEquivalences.of_isIso _)⟩

/-- The nerve of a small locale is a `0`-topos (HTT Corollary 6.4.2.6). -/
theorem isNTopos_zero_nerve_ulift (A : Type u) [Order.Frame A] :
    IsNTopos.{u, u + 1} 0 (nerve (ULift.{u + 1} A)) :=
  isNTopos_zero_iff_isLiteralZeroTopos.2 (isLiteralZeroTopos_iff_exists_locale.2
    ⟨A, inferInstance, Order.Frame.isLocale A, (EndpointChain.posetNerveULiftIso A).inv,
      categoricalEquivalences.of_isIso _⟩)

/-- **HTT Remark 6.4.5.3, first assertion**, for `0`-topoi `X` and `Y`. There are small locales `A`
and `B` with equivalences `X ≃ N(A)` and `Y ≃ N(B)`, and `Fun_*(X, Y)` is equivalent to the nerve
of the opposite of the set of homomorphisms of locales `B → A`, by `g_* ↦ g^*`. -/
theorem IsNTopos.exists_geometricMorphisms_equivalence {X Y : SSet.{u + 1}}
    (hX : IsNTopos.{u, u + 1} 0 X) (hY : IsNTopos.{u, u + 1} 0 Y) :
    ∃ (A B : Type u) (_ : Order.Frame A) (_ : Order.Frame B)
      (e : X ⟶ nerve (ULift.{u + 1} A)) (e' : Y ⟶ nerve (ULift.{u + 1} B))
      (θ : (geometricMorphisms X Y : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1} (FrameHom B A)ᵒᵈ)),
      categoricalEquivalences e ∧ categoricalEquivalences e' ∧ categoricalEquivalences θ ∧
      ∀ (x : (geometricMorphisms X Y : SSet.{u + 1}) _⦋0⦌) (b : B) (a : X _⦋0⦌),
        (ofDual (posetNerveEval θ x).down : FrameHom B A) b ≤ (posetNerveEval e a).down ↔
          b ≤ (posetNerveEval e'
            (((functionSpaceVertexEquiv X Y).symm x.val).app (op ⦋0⦌) a)).down := by
  have := hX.quasicategory
  have := hY.quasicategory
  obtain ⟨A, _, e, he⟩ := hX.exists_frame_equivalence
  obtain ⟨B, _, e', he'⟩ := hY.exists_frame_equivalence
  obtain ⟨θ, hθ, h⟩ :=
    exists_geometricMorphisms_zeroTopos_equivalence (uliftOrderIso _) e he e' he'
  exact ⟨A, B, _, _, e, e', θ, he, he', hθ, h⟩

end ZeroTopoi

/-! ### Topological spaces -/

section Spaces

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The set of continuous maps `X → Y`, ordered by specialization: `f ≤ g` if `f x ⤳ g x` for every
`x`, that is, if `g x` belongs to the closure of `f x`. -/
@[expose] def SpecializationOrderedMap (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    Type u := C(X, Y)

namespace SpecializationOrderedMap

/-- The underlying continuous map. -/
@[expose] def toContinuousMap (f : SpecializationOrderedMap X Y) : C(X, Y) := f

/-- The specialization preorder on continuous maps. -/
instance : Preorder (SpecializationOrderedMap X Y) where
  le f g := ∀ x, f.toContinuousMap x ⤳ g.toContinuousMap x
  le_refl _ _ := specializes_rfl
  le_trans _ _ _ h k x := (h x).trans (k x)

theorem le_iff {f g : SpecializationOrderedMap X Y} :
    f ≤ g ↔ ∀ x, f.toContinuousMap x ⤳ g.toContinuousMap x :=
  Iff.rfl

/-- If `Y` is `T₀`, then specialization is a partial order. -/
instance [T0Space Y] : PartialOrder (SpecializationOrderedMap X Y) where
  le_antisymm _ _ h k := ContinuousMap.ext fun x ↦ ((h x).antisymm (k x)).eq

end SpecializationOrderedMap

/-- `f^{-1} V ≤ g^{-1} V` for all open subsets `V` iff `g x` specializes to `f x` for all `x`. -/
theorem opens_comap_le_comap_iff {f g : C(X, Y)} :
    Opens.comap f ≤ Opens.comap g ↔ ∀ x, g x ⤳ f x := by
  constructor
  · exact fun h x ↦ specializes_iff_forall_open.2 fun V hV hx ↦
      h ⟨V, hV⟩ (show x ∈ Opens.comap f ⟨V, hV⟩ from hx)
  · intro h V x hx
    exact (h x).mem_open V.isOpen hx

/-- **Sober spaces.** A topological space `Y` is sober iff for every topological space `X` each
homomorphism of locales `Opens Y → Opens X` is `f^{-1}` for a unique continuous map `f : X → Y`. -/
theorem quasiSober_and_t0Space_iff_bijective_comap (Y : Type u) [TopologicalSpace Y] :
    (QuasiSober Y ∧ T0Space Y) ↔ ∀ (X : Type u) [TopologicalSpace X],
      Function.Bijective (Opens.comap : C(X, Y) → FrameHom (Opens Y) (Opens X)) := by
  let η := topToLocaleAdjunction.unit.app (TopCat.of Y)
  -- Composition with the unit is `f ↦ f^{-1}` up to the adjunction bijection.
  have key (X : Type u) [TopologicalSpace X] :
      Function.Bijective (Opens.comap : C(X, Y) → FrameHom (Opens Y) (Opens X)) ↔
        Function.Bijective (fun f : TopCat.of X ⟶ TopCat.of Y ↦ f ≫ η) := by
    let e₁ : C(X, Y) ≃ (TopCat.of X ⟶ TopCat.of Y) :=
      ⟨TopCat.ofHom, TopCat.Hom.hom, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let e₂ : FrameHom (Opens Y) (Opens X) ≃
        (topToLocale.obj (TopCat.of X) ⟶ topToLocale.obj (TopCat.of Y)) :=
      ⟨fun f ↦ (Frm.ofHom f).op, fun f ↦ f.unop.hom, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let e₃ := topToLocaleAdjunction.homEquiv (TopCat.of X) (topToLocale.obj (TopCat.of Y))
    have h : (fun f : TopCat.of X ⟶ TopCat.of Y ↦ f ≫ η) ∘ e₁ = (e₃ ∘ e₂) ∘ Opens.comap := by
      funext f
      change e₁ f ≫ η = e₃ (topToLocale.map (e₁ f))
      rw [Adjunction.homEquiv_unit]
      exact topToLocaleAdjunction.unit.naturality (e₁ f)
    rw [← Equiv.bijective_comp e₁, h, Function.comp_assoc, Equiv.comp_bijective,
      Equiv.comp_bijective]
  refine (isIso_topToLocaleAdjunction_unit_iff (TopCat.of Y)).symm.trans
    ⟨fun h X _ ↦ (key X).2 ?_, fun h ↦ ?_⟩
  · exact ((asIso η).homToEquiv).bijective
  · exact isIso_of_yoneda_map_bijective η fun T ↦ (key T).1 (h T)

/-- If `Y` is sober, then continuous maps `X → Y`, ordered by specialization, are the *opposite* of
the set of homomorphisms of locales `Opens Y → Opens X` with the pointwise order. -/
def specializationOrderIsoFrameHom (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [QuasiSober Y] [T0Space Y] :
    SpecializationOrderedMap X Y ≃o (FrameHom (Opens Y) (Opens X))ᵒᵈ where
  toEquiv := (Equiv.ofBijective _ ((quasiSober_and_t0Space_iff_bijective_comap Y).1
    ⟨inferInstance, inferInstance⟩ X)).trans toDual
  map_rel_iff' := opens_comap_le_comap_iff

@[simp]
theorem specializationOrderIsoFrameHom_apply [QuasiSober Y] [T0Space Y]
    (f : SpecializationOrderedMap X Y) :
    specializationOrderIsoFrameHom X Y f = toDual (Opens.comap f.toContinuousMap) := by
  rfl

/-- **HTT Remark 6.4.5.3, second assertion**, for nerves. If `Y` is sober, then
`Fun_*(N(Opens X), N(Opens Y))` is isomorphic to the nerve of the set of continuous maps `X → Y`
ordered by specialization. The isomorphism sends `g_*` to the continuous map `f` with
`g^* = f^{-1}`, that is, `f^{-1} V ≤ U ↔ V ≤ g_* U`. No condition on `X` is needed. -/
theorem exists_geometricMorphisms_nerve_opens_iso (X Y : Type u) [TopologicalSpace X]
    [TopologicalSpace Y] [QuasiSober Y] [T0Space Y] :
    ∃ Θ : (geometricMorphisms (nerve (Opens X)) (nerve (Opens Y)) : SSet.{u}) ≅
        nerve (SpecializationOrderedMap X Y),
      ∀ x : (geometricMorphisms (nerve (Opens X)) (nerve (Opens Y)) : SSet.{u}) _⦋0⦌,
        GaloisConnection (Opens.comap (posetNerveEval Θ.hom x).toContinuousMap)
          (posetNerveOrderHom ((functionSpaceVertexEquiv _ _).symm x.val)) :=
  exists_geometricMorphisms_nerve_iso (specializationOrderIsoFrameHom X Y)

/-- **HTT Remark 6.4.5.3, second assertion.** Let `𝒳` and `𝒴` be the `0`-topoi associated to
topological spaces `X` and `Y` with `Y` sober. Then `Fun_*(𝒳, 𝒴)` is equivalent to the nerve of the
set of continuous maps `X → Y`, ordered by specialization: `f_* ≤ g_*` iff `f x ⤳ g x` for all `x`.
The equivalence sends `g_*` to the continuous map `f` with `f^{-1} V ≤ U ↔ V ≤ g_* U`. -/
theorem exists_geometricMorphisms_opens_equivalence [QuasiSober Y] [T0Space Y]
    {𝒳 𝒴 : SSet.{u + 1}} [𝒳.Quasicategory] [𝒴.Quasicategory]
    (e : 𝒳 ⟶ nerve (ULift.{u + 1} (Opens X))) (he : categoricalEquivalences e)
    (e' : 𝒴 ⟶ nerve (ULift.{u + 1} (Opens Y))) (he' : categoricalEquivalences e') :
    ∃ θ : (geometricMorphisms 𝒳 𝒴 : SSet.{u + 1}) ⟶
        nerve (ULift.{u + 1} (SpecializationOrderedMap X Y)), categoricalEquivalences θ ∧
      ∀ (x : (geometricMorphisms 𝒳 𝒴 : SSet.{u + 1}) _⦋0⦌) (V : Opens Y) (U : 𝒳 _⦋0⦌),
        Opens.comap (posetNerveEval θ x).down.toContinuousMap V ≤ (posetNerveEval e U).down ↔
          V ≤ (posetNerveEval e'
            (((functionSpaceVertexEquiv 𝒳 𝒴).symm x.val).app (op ⦋0⦌) U)).down :=
  exists_geometricMorphisms_zeroTopos_equivalence
    ((uliftOrderIso _).trans (specializationOrderIsoFrameHom X Y)) e he e' he'

end Spaces

end

end HigherToposTheory
