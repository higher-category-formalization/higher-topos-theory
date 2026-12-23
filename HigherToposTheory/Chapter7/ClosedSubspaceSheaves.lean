module

public import HigherToposTheory.Chapter7.DirectImageSheaves

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter6.SquareShapeComparison
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.IrreducibleSpaceShape

/-!
# Sheaves on a closed subspace

Let `X` be a topological space, `U` an open subset, and `Z = X ∖ U` with the subspace topology. For
sheaves with values in a quasicategory `C`
([HTT Definition 7.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=781)) we prove the
second half of [HTT Corollary 7.3.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=779) in
the following form: the direct image identifies the sheaves on `Z` with the sheaves on `X` whose
sections over every open subset of `U` are a final object. No limits are assumed in `C`. For sheaves
of spaces, `ClosedSubspaceClosedComplement` identifies the latter with the closed complement
`Shv(X)/U`.

The direct image functor of a continuous map is `sheafDirectImage`, from `DirectImageSheaves`.

* `sheavesTrivialOn C U`: the full subcategory of the sheaves `F` with `F(V)` final for all `V ⊆ U`.
* `closedDirectImage`, `closedRestriction`: the direct image as a functor from `Shv(Z; C)` to
  `sheavesTrivialOn C U`, and the functor in the other direction, which sends `F` to
  `W ↦ F(W ∪ U)`.
* `IsSheaf.opensUnion_comp_iff`: for a sheaf `F` on `X`, the presheaf `W ↦ F(W ∪ U)` on `Z` is a
  sheaf if and only if `F(U)` is final.
* `IsSheaf.isIso_restriction_sup`: `F(V ∪ U) ⟶ F(V)` is an equivalence if `F(U)` and `F(V ∩ U)`
  are final.
* `categoricalEquivalences_closedDirectImage`, `categoricalEquivalences_closedRestriction`: the two
  functors are equivalences.
* `exists_iso_sheafDirectImage_iff`: the essential image of the direct image functor.

## Proof

Write `i⁻¹ V = V ∩ Z`. Then `V ⊆ W ∪ U` if and only if `i⁻¹ V ⊆ W`, and `i⁻¹ (W ∪ U) = W`. So one
composite of the two functors is equal to the identity. The other one sends `F` to `V ↦ F(V ∪ U)`,
and the restrictions `F(V ∪ U) ⟶ F(V)` form a natural transformation to the identity. It is an
equivalence if `F` is trivial on `U`, by the pullback square of the cover of `V ∪ U` by `V` and `U`.

A covering sieve of `W` that is not empty generates a covering sieve of `W ∪ U`. The empty sieve
covers only `W = ∅`. It gives the condition that `F(U)` is final.

## Assumptions

The subspace is given by a continuous map `f : Z ⟶ X` such that `Z` has the induced topology and the
image of `f` is the complement of `U`. This includes the inclusion of the subtype and its lifts to
other universes. In this generality `W ∪ U` stands for `f(W) ∪ U`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace Topology
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z] {C : SSet.{u}}

/-- The empty open subset is covered by the empty sieve, so a sheaf has a final value there. -/
theorem IsSheaf.isFinal_bot [C.Quasicategory] {F : nerve (Opens X)ᵒᵖ ⟶ C} (hF : IsSheaf F) :
    IsFinal C (F.app (op ⦋0⦌) (posetOpVertex ⊥)) := by
  have : IsEmpty (posetSubBelow (· ∈ (∅ : Set (Opens X))) ⊥) := ⟨fun x ↦ x.2.2⟩
  exact (isFinal_iff_isLimitDiagram_posetCone_empty _ F ⊥).2
    (hF ⊥ ∅ ⟨fun _ _ _ h ↦ h, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩)

/-! ### Adding the open complement -/

section Union

variable (f : C(Z, X)) (U : Opens X) (hf : IsInducing f) (hU : Set.range f = (U : Set X)ᶜ)

/-- The open subset `f(W) ∪ U` of `X` for an open subset `W` of the closed complement of `U`. -/
@[expose] def opensUnion : Opens Z →o Opens X where
  toFun W := ⟨f '' W ∪ U, by
    obtain ⟨O, hO, hOW⟩ := hf.isOpen_iff.1 W.isOpen
    convert hO.union U.isOpen using 1
    ext x
    rw [← hOW]
    by_cases hx : x ∈ (U : Set X)
    · simp only [Set.mem_union, hx, or_true]
    · obtain ⟨z, rfl⟩ : x ∈ Set.range f := hU ▸ hx
      simp only [Set.mem_union, hx, or_false]
      exact ⟨fun ⟨z', hz', h⟩ ↦ h ▸ hz', fun h ↦ ⟨z, h, rfl⟩⟩⟩
  monotone' _ _ h := Set.union_subset_union_left _ (Set.image_mono h)

@[simp]
theorem coe_opensUnion (W : Opens Z) : (opensUnion f U hf hU W : Set X) = f '' W ∪ U := rfl

/-- `V ⊆ f(W) ∪ U` if and only if `f⁻¹(V) ⊆ W`. -/
theorem le_opensUnion_iff {V : Opens X} {W : Opens Z} :
    V ≤ opensUnion f U hf hU W ↔ preimageOpens f V ≤ W := by
  constructor
  · intro h z hz
    obtain ⟨z', hz', hzz'⟩ | hz' := h hz
    · obtain ⟨O, _, hOW⟩ := hf.isOpen_iff.1 W.isOpen
      have hW (z : Z) : z ∈ W ↔ f z ∈ O := (Set.ext_iff.1 hOW z).symm
      exact (hW z).2 (hzz' ▸ (hW z').1 hz')
    · exact absurd hz' (hU.subset (Set.mem_range_self z))
  · intro h x hx
    by_cases hxU : x ∈ (U : Set X)
    · exact .inr hxU
    · obtain ⟨z, rfl⟩ : x ∈ Set.range f := hU ▸ hxU
      exact .inl ⟨z, h hx, rfl⟩

@[simp]
theorem preimageOpens_opensUnion (W : Opens Z) :
    preimageOpens f (opensUnion f U hf hU W) = W :=
  le_antisymm ((le_opensUnion_iff f U hf hU).1 le_rfl) fun z hz ↦ .inl ⟨z, hz, rfl⟩

@[simp]
theorem opensUnion_preimageOpens (V : Opens X) :
    opensUnion f U hf hU (preimageOpens f V) = V ⊔ U := by
  refine le_antisymm (fun x hx ↦ ?_)
    (sup_le ((le_opensUnion_iff f U hf hU).2 le_rfl) fun x hx ↦ .inr hx)
  obtain ⟨z, hz, rfl⟩ | hx := hx
  · exact .inl hz
  · exact .inr hx

theorem opensUnion_bot : opensUnion f U hf hU ⊥ = U := by
  ext x
  simp

include hf hU in
theorem preimageOpens_eq_bot {V : Opens X} (hV : V ≤ U) : preimageOpens f V = ⊥ :=
  le_bot_iff.1 ((le_opensUnion_iff f U hf hU).1 (hV.trans_eq (opensUnion_bot f U hf hU).symm))

/-- **Restriction to the closed complement of `U`.** For a sheaf `F` on `X` the presheaf
`W ↦ F(f(W) ∪ U)` on `Z` is a sheaf if and only if `F(U)` is a final object. -/
theorem IsSheaf.opensUnion_comp_iff [C.Quasicategory] {F : nerve (Opens X)ᵒᵖ ⟶ C}
    (hF : IsSheaf F) :
    IsSheaf (nerveMap (opensUnion f U hf hU).monotone.functor.op ≫ F) ↔
      IsFinal C (F.app (op ⦋0⦌) (posetOpVertex U)) := by
  have hbot : (nerveMap (opensUnion f U hf hU).monotone.functor.op ≫ F).app (op ⦋0⦌)
      (posetOpVertex ⊥) = F.app (op ⦋0⦌) (posetOpVertex U) :=
    congrArg (F.app (op ⦋0⦌)) (ComposableArrows.ext₀ (congrArg op (opensUnion_bot f U hf hU)))
  refine ⟨fun h ↦ hbot ▸ h.isFinal_bot, fun h W S hS ↦ ?_⟩
  obtain rfl | ⟨W₀, hW₀⟩ := S.eq_empty_or_nonempty
  · -- The empty sieve covers only the empty subset.
    obtain rfl : W = ⊥ := le_bot_iff.1 fun z hz ↦ by simpa using hS.2.2 hz
    have : IsEmpty (posetSubBelow (· ∈ (∅ : Set (Opens Z))) ⊥) := ⟨fun x ↦ x.2.2⟩
    exact (isFinal_iff_isLimitDiagram_posetCone_empty _ _ ⊥).1 (hbot.symm ▸ h)
  · have hT : IsCoveringSieve (opensUnion f U hf hU W)
        {V | ∃ W' ∈ S, V ≤ opensUnion f U hf hU W'} := by
      refine ⟨fun V V' h ⟨W', hW', hV⟩ ↦ ⟨W', hW', h.trans hV⟩, fun V ⟨W', hW', hV⟩ ↦
        hV.trans ((opensUnion f U hf hU).monotone (hS.2.1 W' hW')), fun x hx ↦ ?_⟩
      rw [Set.mem_iUnion₂]
      obtain ⟨z, hz, rfl⟩ | hx := hx
      · obtain ⟨W', hW', hzW'⟩ := Set.mem_iUnion₂.1 (hS.2.2 hz)
        exact ⟨_, ⟨W', hW', le_rfl⟩, .inl ⟨z, hzW', rfl⟩⟩
      · exact ⟨_, ⟨W₀, hW₀, le_rfl⟩, .inr hx⟩
    refine (isLimitDiagram_posetCone_comp_iff (opensUnion f U hf hU) F
      (fun W' _ hW' ↦ ⟨W', hW', le_rfl⟩) fun V _ ⟨W', hW', hV⟩ ↦
        ⟨⟨W', hS.2.1 W' hW', hW', hV⟩, .inr fun W₁ h₁ W₂ h₂ ↦ ?_⟩).2 (hF _ _ hT)
    refine ⟨W₁ ⊓ W₂, ⟨inf_le_left.trans h₁.1, hS.1 inf_le_left h₁.2.1, ?_⟩,
      inf_le_left, inf_le_right⟩
    exact (le_opensUnion_iff f U hf hU).2 (le_inf ((le_opensUnion_iff f U hf hU).1 h₁.2.2)
      ((le_opensUnion_iff f U hf hU).1 h₂.2.2))

end Union

/-! ### Restriction from `V ∪ U` to `V` -/

/-- An edge between final objects is an equivalence. -/
private theorem isIso_homMk_of_isFinal [C.Quasicategory] {x y : C _⦋0⦌} (hx : IsFinal C x)
    (hy : IsFinal C y) (e : SSet.Edge x y) : IsIso (HomotopyCategory.homMk e) :=
  (isTruncatedMorphism_neg_two_iff_isIso e).1 ((isTruncatedObject_source_iff_isTruncatedMorphism
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hy) e).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hx))

/-- **Excision.** If a sheaf `F` has final values on `U` and on `V ∩ U`, then the restriction
`F(V ∪ U) ⟶ F(V)` is an equivalence. -/
theorem IsSheaf.isIso_restriction_sup [C.Quasicategory] {F : nerve (Opens X)ᵒᵖ ⟶ C}
    (hF : IsSheaf F) {U : Opens X} (V : Opens X)
    (hU : IsFinal C (F.app (op ⦋0⦌) (posetOpVertex U)))
    (hVU : IsFinal C (F.app (op ⦋0⦌) (posetOpVertex (V ⊓ U)))) :
    IsIso (HomotopyCategory.homMk
      ((nerve.edgeMk (homOfLE (le_sup_left : V ≤ V ⊔ U)).op).map F)) := by
  let σ := posetSquare (w := V ⊔ U) (u := V) (v := U) (t := V ⊓ U)
    le_sup_left le_sup_right inf_le_left inf_le_right
  have hS : IsCoveringSieve (V ⊔ U) {W | W ≤ V ∨ W ≤ U} := by
    refine ⟨fun W W' h hW ↦ hW.imp h.trans h.trans, fun W hW ↦
      hW.elim (·.trans le_sup_left) (·.trans le_sup_right), fun x hx ↦ ?_⟩
    rw [Set.mem_iUnion₂]
    exact hx.elim (fun h ↦ ⟨V, .inl le_rfl, h⟩) fun h ↦ ⟨U, .inr le_rfl, h⟩
  have hpb : IsPullbackSquare (σ ≫ F) :=
    (isLimitDiagram_posetCone_union_iff_isPullbackSquare (· ∈ {W | W ≤ V ∨ W ≤ U}) F
      le_sup_left le_sup_right inf_le_left inf_le_right (fun _ ↦ le_inf) fun _ _ ↦ Iff.rfl).1
        (hF _ _ hS)
  rw [← uncurry_curry (σ ≫ F), ← isCartesianEdge_arrowTarget_iff_isPullbackSquare] at hpb
  have key (i : Fin 2) {a b : Opens X} (h : b ≤ a)
      (hab : lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ i) ≫
        σ = SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE h).op).edge) :
      IsEquivalenceEdge (arrowVertexEquiv C (SSet.yonedaEquiv
        (stdSimplex.δ i ≫ curry (σ ≫ F)))) ↔
          IsIso (HomotopyCategory.homMk ((nerve.edgeMk (homOfLE h).op).map F)) := by
    rw [arrowVertexEquiv_δ_comp, uncurry_curry, ← Category.assoc, hab]
    have he : (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
        (nerve.edgeMk (homOfLE h).op).edge ≫ F))).edge =
          ((nerve.edgeMk (homOfLE h).op).map F).edge := by
      refine (SSet.yonedaEquiv_comp _ _).trans ?_
      rw [Equiv.apply_symm_apply]
      rfl
    exact ⟨isIso_homMk_of_edge_eq _ _ he, isIso_homMk_of_edge_eq _ _ he.symm⟩
  refine (key 1 le_sup_left ?_).1 (isEquivalenceEdge_source_of_isCartesianEdge hpb
    ((key 0 inf_le_right ?_).2 (isIso_homMk_of_isFinal hU hVU _)))
  · exact SSet.yonedaEquiv.injective (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
  · exact SSet.yonedaEquiv.injective (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))

/-! ### The functors -/

/-- The functor on presheaves given by precomposition with a monotone map `g` of open subsets. -/
private abbrev presheafPrecomp (g : Opens X →o Opens Z) (C : SSet.{u}) :
    (ihom (nerve (Opens Z)ᵒᵖ)).obj C ⟶ (ihom (nerve (Opens X)ᵒᵖ)).obj C :=
  (pre (nerveMap g.monotone.functor.op)).app C

private theorem presheafPrecomp_vertex (g : Opens X →o Opens Z)
    (G : (sheavesOfSpace Z C : SSet.{u}) _⦋0⦌) :
    (presheafPrecomp g C).app (op ⦋0⦌) G.val = functionSpaceVertexEquiv _ C
      (nerveMap g.monotone.functor.op ≫ sheafDiagram G) := by
  rw [← functionSpaceVertexEquiv_pre, sheafDiagram, Equiv.apply_symm_apply]

variable (C) in
/-- The full subcategory of `Shv(X; C)` on the sheaves whose sections over every open subset of `U`
are a final object. For sheaves of spaces it is the closed complement of the subterminal sheaf of
`U`, see `closedComplement_openSubterminal`. -/
def sheavesTrivialOn (U : Opens X) : (sheavesOfSpace X C : SSet.{u}).Subcomplex :=
  fullSubcategory (sheavesOfSpace X C : SSet.{u})
    fun F ↦ ∀ V ≤ U, IsFinal C (sheafValue (HomotopyCategory.objEquiv F) V)

@[simp]
theorem mem_sheavesTrivialOn_iff {U : Opens X} (F : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌) :
    F ∈ (sheavesTrivialOn C U).obj (op ⦋0⦌) ↔ ∀ V ≤ U, IsFinal C (sheafValue F V) :=
  mem_fullSubcategory_obj_zero _ F

instance [C.Quasicategory] (U : Opens X) : (sheavesTrivialOn C U : SSet.{u}).Quasicategory := by
  unfold sheavesTrivialOn
  infer_instance

section Closed

variable (f : C(Z, X)) (U : Opens X) (hf : IsInducing f) (hU : Set.range f = (U : Set X)ᶜ)

include hf hU in
/-- The direct image of a sheaf on the closed complement of `U` has final sections over the open
subsets of `U`. -/
theorem isFinal_sheafValue_sheafDirectImage [C.Quasicategory]
    (G : (sheavesOfSpace Z C : SSet.{u}) _⦋0⦌) {V : Opens X} (hV : V ≤ U) :
    IsFinal C (sheafValue ((sheafDirectImage f C).app (op ⦋0⦌) G) V) := by
  rw [sheafValue_sheafDirectImage, preimageOpens_eq_bot f U hf hU hV]
  exact (isSheaf_sheafDiagram G).isFinal_bot

variable (C) in
/-- The direct image from the closed complement of `U`, as a functor to the sheaves which are
trivial on `U`. -/
def closedDirectImage [C.Quasicategory] :
    (sheavesOfSpace Z C : SSet.{u}) ⟶ (sheavesTrivialOn C U : SSet.{u}) :=
  Subcomplex.lift (sheafDirectImage f C) (range_le_fullSubcategory_of_vertices _ _ fun G _ hV ↦
    isFinal_sheafValue_sheafDirectImage f U hf hU G hV)

@[reassoc (attr := simp)]
theorem closedDirectImage_ι [C.Quasicategory] :
    closedDirectImage C f U hf hU ≫ (sheavesTrivialOn C U).ι = sheafDirectImage f C :=
  Subcomplex.lift_ι _ _

variable (C) in
/-- Restriction to the closed complement of `U` of the sheaves which are trivial on `U`: it sends
`F` to `W ↦ F(f(W) ∪ U)`. -/
def closedRestriction [C.Quasicategory] :
    (sheavesTrivialOn C U : SSet.{u}) ⟶ (sheavesOfSpace Z C : SSet.{u}) :=
  Subcomplex.lift ((sheavesTrivialOn C U).ι ≫ (sheavesOfSpace X C).ι ≫
    (pre (nerveMap (opensUnion f U hf hU).monotone.functor.op)).app C) (by
      refine range_le_fullSubcategory_of_vertices _ _ fun F ↦
        (mem_fullSubcategory_obj_zero _ _).1 ?_
      change (presheafPrecomp (opensUnion f U hf hU) C).app (op ⦋0⦌) F.val.val ∈ _
      rw [presheafPrecomp_vertex, mem_sheavesOfSpace_vertex]
      exact ((isSheaf_sheafDiagram F.val).opensUnion_comp_iff f U hf hU).2
        ((mem_sheavesTrivialOn_iff F.val).1 F.property U le_rfl))

@[reassoc (attr := simp)]
theorem closedRestriction_ι [C.Quasicategory] :
    closedRestriction C f U hf hU ≫ (sheavesOfSpace Z C).ι = (sheavesTrivialOn C U).ι ≫
      (sheavesOfSpace X C).ι ≫ (pre (nerveMap (opensUnion f U hf hU).monotone.functor.op)).app C :=
  Subcomplex.lift_ι _ _

/-- The sections over `W` of the restriction of `F` are the sections of `F` over `f(W) ∪ U`. -/
@[simp]
theorem sheafValue_closedRestriction [C.Quasicategory]
    (F : (sheavesTrivialOn C U : SSet.{u}) _⦋0⦌) (W : Opens Z) :
    sheafValue ((closedRestriction C f U hf hU).app (op ⦋0⦌) F) W =
      sheafValue F.val (opensUnion f U hf hU W) := by
  have h : sheafDiagram ((closedRestriction C f U hf hU).app (op ⦋0⦌) F) =
      nerveMap (opensUnion f U hf hU).monotone.functor.op ≫ sheafDiagram F.val :=
    (functionSpaceVertexEquiv _ C).symm_apply_eq.2
      (presheafPrecomp_vertex (opensUnion f U hf hU) F.val)
  rw [sheafValue, h]
  exact congrArg ((sheafDiagram F.val).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- Restricting a direct image gives back the sheaf, as an equality of functors. -/
@[reassoc (attr := simp)]
theorem closedDirectImage_closedRestriction [C.Quasicategory] :
    closedDirectImage C f U hf hU ≫ closedRestriction C f U hf hU = 𝟙 _ := by
  apply (cancel_mono (sheavesOfSpace Z C).ι).1
  rw [Category.assoc, closedRestriction_ι, closedDirectImage_ι_assoc, sheafDirectImage_ι_assoc,
    ← NatTrans.comp_app, ← pre_map, Category.id_comp]
  have h : nerveMap (opensUnion f U hf hU).monotone.functor.op ≫
      nerveMap (preimageOpens f).monotone.functor.op = 𝟙 (nerve (Opens Z)ᵒᵖ) :=
    congrArg nerveMap (CategoryTheory.Functor.ext
      (F := (opensUnion f U hf hU).monotone.functor.op ⋙ (preimageOpens f).monotone.functor.op)
      (G := 𝟭 _) (fun W ↦ congrArg op (preimageOpens_opensUnion f U hf hU W.unop))
      fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [h, pre_id, NatTrans.id_app]
  exact Category.comp_id _

/-- The inclusions `V ⊆ f(f⁻¹ V) ∪ U` as a cylinder on the nerve of the open subsets. -/
private def supCylinder : nerve (Opens X)ᵒᵖ ⊗ Δ[1] ⟶ nerve (Opens X)ᵒᵖ :=
  nerveNatTransCylinder
    (F := (preimageOpens f).monotone.functor.op ⋙ (opensUnion f U hf hU).monotone.functor.op)
    (G := 𝟭 _)
    { app V := (homOfLE ((le_opensUnion_iff f U hf hU).2 le_rfl :
        V.unop ≤ opensUnion f U hf hU (preimageOpens f V.unop))).op
      naturality _ _ _ := Subsingleton.elim _ _ }

/-- At a presheaf `F` and an index `a`, the cylinder obtained by precomposition with `h` is the
image under `F` of the edge of `h` at `a`. -/
private theorem cylinderEdge_preCylinder {A B D : SSet.{u}} (h : A ⊗ Δ[1] ⟶ B)
    (F : ((ihom B).obj D) _⦋0⦌) (a : A _⦋0⦌) :
    cylinderEdge (IrreducibleSpaceShape.preCylinder h D ≫ evalAtVertex a D) F =
      ((functionSpaceVertexEquiv B D).symm F).app (op ⦋1⦌) (cylinderEdge h a) := by
  obtain ⟨g, rfl⟩ := (functionSpaceVertexEquiv B D).surjective F
  rw [Equiv.symm_apply_apply, ← cylinderEdge_comp]
  refine congrArg SSet.yonedaEquiv ?_
  let G := SSet.yonedaEquiv.symm (functionSpaceVertexEquiv B D g)
  have hc : (SSet.const (functionSpaceVertexEquiv B D g) : (Δ[1] : SSet.{u}) ⟶ _) =
      stdSimplex.isTerminalObj₀.from _ ≫ G := by
    rw [show G = SSet.const _ from SSet.yonedaEquiv_symm_zero _, SSet.comp_const]
  have hG : B ◁ G ≫ (ihom.ev B).app D = fst _ _ ≫ g :=
    (uncurry_eq G).symm.trans (uncurry_functionSpaceVertex g)
  let p : (Δ[1] : SSet.{u}) ⟶ B := lift (SSet.const a) (𝟙 _) ≫ h
  calc
    _ = (lift p (stdSimplex.isTerminalObj₀.from _) ≫ B ◁ G) ≫ (ihom.ev B).app D := by
      rw [lift_whiskerLeft, ← hc, ← Category.assoc, comp_evalAtVertex, uncurry_natural_left,
        IrreducibleSpaceShape.preCylinder, uncurry_curry]
      rfl
    _ = p ≫ g := by rw [Category.assoc, hG, lift_fst_assoc]
    _ = _ := Category.assoc _ _ _

/-- A cylinder whose two ends lie in a full subcategory lies in it. -/
private theorem exists_cylinder_lift {A E : SSet.{u}} (P : ObjectProperty A.HomotopyCategory)
    (K : E ⊗ Δ[1] ⟶ A) (g₀ g₁ : E ⟶ (fullSubcategory A P : SSet.{u}))
    (h₀ : ι₀ ≫ K = g₀ ≫ (fullSubcategory A P).ι) (h₁ : ι₁ ≫ K = g₁ ≫ (fullSubcategory A P).ι) :
    ∃ K' : E ⊗ Δ[1] ⟶ (fullSubcategory A P : SSet.{u}),
      K' ≫ (fullSubcategory A P).ι = K ∧ ι₀ ≫ K' = g₀ ∧ ι₁ ≫ K' = g₁ := by
  have hK : Subcomplex.range K ≤ fullSubcategory A P := by
    refine range_le_fullSubcategory_of_vertices _ _ fun z ↦ (mem_fullSubcategory_obj_zero _ _).1 ?_
    rcases IrreducibleSpaceShape.intervalCases z with hz | hz <;> rw [hz]
    · exact (ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) z.1).symm ▸
        (g₀.app (op ⦋0⦌) z.1).property
    · exact (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) z.1).symm ▸
        (g₁.app (op ⦋0⦌) z.1).property
  refine ⟨Subcomplex.lift K hK, Subcomplex.lift_ι _ _, ?_, ?_⟩ <;>
    apply (cancel_mono (fullSubcategory A P).ι).1
  · rw [Category.assoc, Subcomplex.lift_ι, h₀]
  · rw [Category.assoc, Subcomplex.lift_ι, h₁]

/-- The inclusion of a full subcategory reflects equivalences. -/
private theorem isIso_homMk_of_fullSubcategory {A : SSet.{u}} [A.Quasicategory]
    (P : ObjectProperty A.HomotopyCategory) {x y : (fullSubcategory A P : SSet.{u}) _⦋0⦌}
    (e : SSet.Edge x y) (h : IsIso (HomotopyCategory.homMk (e.map (fullSubcategory A P).ι))) :
    IsIso (HomotopyCategory.homMk e) :=
  have := (isFullyFaithful_fullSubcategory_ι P).ordinary.some.reflectsIsomorphisms
  have : IsIso ((SSet.mapHomotopyCategory (fullSubcategory A P).ι).map
    (HomotopyCategory.homMk e)) := h
  isIso_of_reflects_iso _ (SSet.mapHomotopyCategory (fullSubcategory A P).ι)

/-- On sheaves which are trivial on `U`, restriction to the closed complement of `U` followed by
direct image is naturally equivalent to the identity, by the restrictions
`F(V ∪ U) ⟶ F(V)`. -/
theorem functionSpaceIsoClass_closedRestriction_closedDirectImage [C.Quasicategory] :
    functionSpaceIsoClass (closedRestriction C f U hf hU ≫ closedDirectImage C f U hf hU) =
      functionSpaceIsoClass (𝟙 (sheavesTrivialOn C U : SSet.{u})) := by
  let j := (sheavesTrivialOn C U).ι ≫ (sheavesOfSpace X C).ι
  let K := j ▷ (Δ[1] : SSet.{u}) ≫ IrreducibleSpaceShape.preCylinder (supCylinder f U hf hU) C
  have h₀ : ι₀ ≫ K = (closedRestriction C f U hf hU ≫ closedDirectImage C f U hf hU) ≫ j := by
    have h : ι₀ ≫ K = j ≫ ι₀ ≫ IrreducibleSpaceShape.preCylinder (supCylinder f U hf hU) C := rfl
    rw [h, IrreducibleSpaceShape.preCylinder_endpoint _ _ ι₀ _ rfl, supCylinder,
      ι₀_nerveNatTransCylinder, Category.assoc (closedRestriction C f U hf hU),
      closedDirectImage_ι_assoc, sheafDirectImage_ι, closedRestriction_ι_assoc,
      ← NatTrans.comp_app, ← pre_map]
    exact Category.assoc _ _ _
  have h₁ : ι₁ ≫ K = 𝟙 _ ≫ j := by
    have h : ι₁ ≫ K = j ≫ ι₁ ≫ IrreducibleSpaceShape.preCylinder (supCylinder f U hf hU) C := rfl
    rw [h, IrreducibleSpaceShape.preCylinder_endpoint _ _ ι₁ _ rfl, supCylinder,
      ι₁_nerveNatTransCylinder, show nerveMap (𝟭 (Opens X)ᵒᵖ) = 𝟙 _ from rfl, pre_id,
      NatTrans.id_app, Category.id_comp]
    exact Category.comp_id j
  obtain ⟨K', hK', h₀', h₁'⟩ := exists_cylinder_lift _ K (_ ≫ (sheavesTrivialOn C U).ι)
    (_ ≫ (sheavesTrivialOn C U).ι) (h₀.trans (Category.assoc _ _ _).symm)
      (h₁.trans (Category.assoc _ _ _).symm)
  obtain ⟨K'', hK'', h₀'', h₁''⟩ := exists_cylinder_lift _ K' _ _ h₀' h₁'
  rw [← h₀'', ← h₁'']
  refine functionSpaceIsoClass_eq_of_cylinder K'' fun F ↦
    (isIso_homMk_iff_nonempty_invStruct _).1
      (isIso_homMk_of_fullSubcategory _ _ (isIso_homMk_of_fullSubcategory _ _ ?_))
  refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2 fun a ↦ ?_
  obtain ⟨V, rfl⟩ := nerveVertex_surjective a
  have hF := (mem_sheavesTrivialOn_iff F.val).1 F.property
  have key {V' : Opens X} (h : V.unop ≤ V') (hV' : V' = V.unop ⊔ U) :
      IsIso (HomotopyCategory.homMk ((nerve.edgeMk (homOfLE h).op).map (sheafDiagram F.val))) := by
    subst hV'
    exact (isSheaf_sheafDiagram F.val).isIso_restriction_sup V.unop (hF U le_rfl)
      (hF _ inf_le_right)
  refine isIso_homMk_of_edge_eq _ _ ?_ (key ((le_opensUnion_iff f U hf hU).2 le_rfl)
    (opensUnion_preimageOpens f U hf hU V.unop))
  have h : cylinderEdge (K ≫ evalAtVertex (nerveVertex V) C) F =
      (sheafDiagram F.val).app (op ⦋1⦌) (cylinderEdge (supCylinder f U hf hU) (nerveVertex V)) := by
    rw [Category.assoc, cylinderEdge_whiskerRight, cylinderEdge_preCylinder]
    rfl
  refine Eq.trans ?_ (h.symm.trans ?_)
  · exact congrArg ((sheafDiagram F.val).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
  · rw [← hK', ← hK'', cylinderEdge_comp, cylinderEdge_comp, cylinderEdge_comp]
    rfl

/-- **Sheaves on a closed subspace, with arbitrary coefficients.** The direct image identifies the
sheaves on the closed complement of `U` with the sheaves on `X` which are trivial on `U`. -/
theorem categoricalEquivalences_closedDirectImage [C.Quasicategory] :
    categoricalEquivalences (closedDirectImage C f U hf hU) :=
  (categoricalEquivalences_iff_exists_inverse _).2 ⟨closedRestriction C f U hf hU,
    by rw [closedDirectImage_closedRestriction],
    functionSpaceIsoClass_closedRestriction_closedDirectImage f U hf hU⟩

/-- The inverse equivalence is given by `F ↦ (W ↦ F(f(W) ∪ U))`. -/
theorem categoricalEquivalences_closedRestriction [C.Quasicategory] :
    categoricalEquivalences (closedRestriction C f U hf hU) :=
  (categoricalEquivalences_iff_exists_inverse _).2 ⟨closedDirectImage C f U hf hU,
    functionSpaceIsoClass_closedRestriction_closedDirectImage f U hf hU,
    by rw [closedDirectImage_closedRestriction]⟩

/-- Functors preserve equivalences between objects. -/
private def mapVertexIso {A B : SSet.{u}} (p : A ⟶ B) {x y : A _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    HomotopyCategory.mk (p.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (p.app (op ⦋0⦌) y) :=
  (SSet.mapHomotopyCategory p).mapIso e

include hf hU in
/-- **The essential image of the direct image.** A sheaf on `X` is equivalent to a direct image from
the closed complement of `U` if and only if it is trivial on `U`. -/
theorem exists_iso_sheafDirectImage_iff [C.Quasicategory]
    (F : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌) :
    (∃ G, Nonempty (HomotopyCategory.mk ((sheafDirectImage f C).app (op ⦋0⦌) G) ≅
      HomotopyCategory.mk F)) ↔ ∀ V ≤ U, IsFinal C (sheafValue F V) := by
  constructor
  · rintro ⟨G, ⟨e⟩⟩ V hV
    have h : IsFinal C (sheafValue ((sheafDirectImage f C).app (op ⦋0⦌) G) V) :=
      isFinal_sheafValue_sheafDirectImage f U hf hU G hV
    rw [← isTruncatedObject_neg_two_iff_isFinal] at h ⊢
    have h' := (isTruncatedObject_iff_of_iso (mapVertexIso (sheafEvaluation C V) e) (-2)).1
    rw [sheafEvaluation_app_vertex, sheafEvaluation_app_vertex] at h'
    exact h' h
  · intro hF
    have h := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_closedDirectImage (C := C) f U hf hU)
    have := h.isEquivalence_mapHomotopyCategory
    let F' : (sheavesTrivialOn C U : SSet.{u}) _⦋0⦌ := ⟨F, (mem_sheavesTrivialOn_iff F).2 hF⟩
    obtain ⟨G, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
      (F := SSet.mapHomotopyCategory (closedDirectImage C f U hf hU)) (HomotopyCategory.mk F')
    exact ⟨HomotopyCategory.objEquiv G, ⟨mapVertexIso (sheavesTrivialOn C U).ι e⟩⟩

end Closed

end
end HigherToposTheory
