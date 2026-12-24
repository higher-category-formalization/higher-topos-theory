module

public import HigherToposTheory.Chapter7.LeftAdjointableReflections
public import HigherToposTheory.Chapter7.PosetColimitTransitivity
public import HigherToposTheory.Chapter7.ProperDirectImage

import all HigherToposTheory.Chapter7.IrreducibleSpaceShape
import all HigherToposTheory.Chapter7.KSheafLocality

/-!
# Restriction of `K`-sheaves to closed subspaces

Let `i : Z ⟶ Y` be a continuous injective map of locally compact Hausdorff spaces and `G` a
`K`-sheaf on `Y` with values in a quasicategory `C`
([HTT Definition 7.3.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=786)). The image of a
compact subset `K` of `Z` is compact, and we show that `(i^* G)(K) = G(i(K))` defines a `K`-sheaf
on `Z`. No sheafification is needed.

If `i` is a closed embedding, then `i(K) ⊆ L` if and only if `K ⊆ i⁻¹(L)`, so `i^*` is left adjoint
to the direct image `(i_* H)(L) = H(i⁻¹(L))`. The unit `G ⟶ i_* i^* G` is the restriction
`G(L) ⟶ G(L ∩ i(Z))`, and `i^* i_*` is equal to the identity.

For a proper map `p : X ⟶ Y` with base change `p'` along `i`, the functors `i^* p_*` and `p'_* i'^*`
on `K`-sheaves are equal. This gives proper base change along closed embeddings for `K`-sheaves.
For sheaves see `ClosedBaseChange`.

## The third axiom

We have to show that `G(i(K))` is the colimit of `G(i(K'))` over the compact sets `K'` of `Z` with
`K ⋐ K'`. The sets `i(K')` need not be neighbourhoods of `i(K)` in `Y`. Consider instead the
partially ordered set of all compact subsets `K'` of `Z` and `L` of `Y`, where `K'` is smaller than
`L` if `i(K') ⋐ L`. The value `G(i(K'))` is the colimit of the values `G(L)` with `i(K') ⋐ L`. So
the colimits over the sets `L` with `i(K) ⋐ L`, and over these together with the sets `K'` with
`K ⋐ K'`, agree by transitivity. The sets `K'` are cofinal among both kinds, because `Z` is locally
compact.

## Main definitions and results

- `kSheafRestriction hi C : Shv_K(Y; C) ⟶ Shv_K(Z; C)` for injective `i`, with the sheaf condition
  `KSheafLocality.IsKSheaf.comp_imageCompactsNerve`. Here only `Z` has to be locally compact.
- `kSheafDirectImage_kSheafRestriction`: `i^* i_* = id` for a closed embedding `i`.
- `kSheafRestrictionUnit` and `kSheafRestriction_isLeftAdjoint`: the adjunction of `i^*` and `i_*`.
- `kSheafDirectImage_kSheafRestriction_baseChange`: `i^* p_* = p'_* i'^*`, for injective `i`.
- `isLeftAdjointableSquare_kSheafDirectImage`: the canonical map from `i^* p_*` to `p'_* i'^*` is an
  equivalence, for closed embeddings `i`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace Topology
open CartesianMonoidalCategory (fst)
open HigherToposTheory.KSheafLocality
open LeanFormalizations.Quasicategories (IsFinal simplicialHomotopyOfCylinder)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

variable {Z Y : Type u} [TopologicalSpace Z] [TopologicalSpace Y]

/-! ### Images of compact subsets -/

/-- The image of compact subsets under a continuous map, as a monotone map. -/
@[expose] def imageCompacts (i : C(Z, Y)) : CompactSubsets Z →o CompactSubsets Y where
  toFun K := ⟨i '' K.1, K.2.image i.continuous⟩
  monotone' _ _ h := Set.image_mono h

@[simp] theorem coe_imageCompacts (i : C(Z, Y)) (K : CompactSubsets Z) :
    (imageCompacts i K).1 = i '' K.1 := rfl

/-- The map `N(K(Z))ᵒᵖ ⟶ N(K(Y))ᵒᵖ` given by the image of compact subsets. Its source and target are
opposites of nerves, as in the definition of `IsKSheaf`. -/
abbrev imageCompactsNerve (i : C(Z, Y)) :
    (nerve (CompactSubsets Z)).op ⟶ (nerve (CompactSubsets Y)).op :=
  SSet.opFunctor.map (nerveMap (imageCompacts i).monotone.functor)

/-- The image of compact subsets on the nerve of the opposite and on the opposite of the nerve. -/
@[reassoc]
theorem nerveOpIso_hom_comp_imageCompactsNerve (i : C(Z, Y)) :
    (nerveOpIso _).hom ≫ imageCompactsNerve i =
      nerveMap (imageCompacts i).monotone.functor.op ≫ (nerveOpIso _).hom :=
  (nerveMap_op_comp_nerveOpIso_hom _).symm

/-- On vertices, `imageCompactsNerve` is the image of compact subsets. -/
theorem imageCompactsNerve_vertex (i : C(Z, Y)) (K : CompactSubsets Z) :
    (imageCompactsNerve i).app (op ⦋0⦌) (compactVertex K) = compactVertex (imageCompacts i K) := by
  have h := ConcreteCategory.congr_hom
    (congr_app (nerveOpIso_hom_comp_imageCompactsNerve i) (op ⦋0⦌)) (posetOpVertex K)
  rw [compactVertex, compactVertex, ← nerveOpIso_hom_nerveVertex, ← nerveOpIso_hom_nerveVertex]
  exact h.trans (congrArg ((nerveOpIso (CompactSubsets Y)).hom.app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl))

/-! ### The restriction of a `K`-sheaf -/

section Axioms

variable (i : C(Z, Y))

/-- The compact subsets of `Z` and of `Y` as one partially ordered set. A compact subset `K` of `Z`
is smaller than a compact subset `L` of `Y` if `i(K) ⋐ L`. -/
private def MixedCompacts (_ : C(Z, Y)) : Type u := CompactSubsets Z ⊕ CompactSubsets Y

private def mixedLE (a b : MixedCompacts i) : Prop :=
  match a, b with
  | .inl K, .inl K' => K ≤ K'
  | .inl K, .inr L => WayBelow (i '' K.1) L.1
  | .inr _, .inl _ => False
  | .inr L, .inr L' => L ≤ L'

private instance : PartialOrder (MixedCompacts i) where
  le := mixedLE i
  le_refl
    | .inl _ => le_refl (α := CompactSubsets Z) _
    | .inr _ => le_refl (α := CompactSubsets Y) _
  le_trans
    | .inl _, .inl _, .inl _, h, h' => le_trans (α := CompactSubsets Z) h h'
    | .inl _, .inl _, .inr _, h, ⟨U, hU, h₁, h₂⟩ => ⟨U, hU, (Set.image_mono h).trans h₁, h₂⟩
    | .inl _, .inr _, .inr _, ⟨U, hU, h₁, h₂⟩, h' => ⟨U, hU, h₁, h₂.trans h'⟩
    | .inr _, .inr _, .inr _, h, h' => le_trans (α := CompactSubsets Y) h h'
    | .inl _, .inr _, .inl _, _, h' => h'.elim
    | .inr _, .inl _, _, h, _ => h.elim
    | .inr _, .inr _, .inl _, _, h' => h'.elim
  le_antisymm
    | .inl _, .inl _, h, h' => congrArg Sum.inl (le_antisymm (α := CompactSubsets Z) h h')
    | .inr _, .inr _, h, h' => congrArg Sum.inr (le_antisymm (α := CompactSubsets Y) h h')
    | .inl _, .inr _, _, h' => h'.elim
    | .inr _, .inl _, h, _ => h.elim

private def mixedInl : CompactSubsets Z →o MixedCompacts i where
  toFun := .inl
  monotone' _ _ h := h

private def mixedToCompacts : MixedCompacts i →o CompactSubsets Y where
  toFun := Sum.elim (imageCompacts i) id
  monotone'
    | .inl _, .inl _, h => (imageCompacts i).monotone h
    | .inl _, .inr _, h => wayBelow_subset h
    | .inr _, .inl _, h => h.elim
    | .inr _, .inr _, h => h

variable {i}

/-- A compact neighbourhood `K'` of `K` in `Z` with `i(K') ⋐ L`, if `i(K) ⋐ L`. -/
private theorem exists_wayBelow_image [LocallyCompactSpace Z] {K : CompactSubsets Z} {L : Set Y}
    (h : WayBelow (i '' K.1) L) :
    ∃ K' : CompactSubsets Z, WayBelow K.1 K'.1 ∧ WayBelow (i '' K'.1) L := by
  obtain ⟨V, hV, hKV, hVL⟩ := h
  obtain ⟨K', hK', hKK', hK'V⟩ :=
    exists_compact_between K.2 (hV.preimage i.continuous) (Set.image_subset_iff.1 hKV)
  exact ⟨⟨K', hK'⟩, ⟨interior K', isOpen_interior, hKK', interior_subset⟩,
    V, hV, Set.image_subset_iff.2 hK'V, hVL⟩

private theorem wayBelow_union_right {T : Type u} [TopologicalSpace T] {A B D : Set T}
    (h : WayBelow A B) : WayBelow A (B ∪ D) :=
  h.imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.trans Set.subset_union_left⟩

private theorem wayBelow_image_union {K K' : Set Z} {L : Set Y} (h : WayBelow (i '' K) L)
    (h' : WayBelow (i '' K') L) : WayBelow (i '' (K ∪ K')) L := by
  obtain ⟨U, hU, h₁, h₂⟩ := h
  obtain ⟨U', hU', h₁', h₂'⟩ := h'
  exact ⟨U ∪ U', hU.union hU', by rw [Set.image_union]; exact Set.union_subset_union h₁ h₁',
    Set.union_subset h₂ h₂'⟩

/-- **The third axiom for a restriction.** Let `i : Z ⟶ Y` be continuous with `Z` locally compact,
and let `F` be a presheaf on the compact subsets of `Y` such that `F(L)` is the colimit of `F(L')`
for `L ⋐ L'`. Then `F(i(K))` is the colimit of `F(i(K'))` over the compact sets `K'` of `Z` with
`K ⋐ K'`. -/
theorem isColimitDiagram_posetCocone_imageCompacts [LocallyCompactSpace Z] {C : SSet.{u}}
    [C.Quasicategory] (F : nerve (CompactSubsets Y)ᵒᵖ ⟶ C)
    (hF : ∀ L : CompactSubsets Y, IsColimitDiagram
      (posetCocone (fun L' : CompactSubsets Y ↦ WayBelow L.1 L'.1) L ≫ F))
    (K : CompactSubsets Z) :
    IsColimitDiagram (posetCocone (fun K' : CompactSubsets Z ↦ WayBelow K.1 K'.1) K ≫
      nerveMap (imageCompacts i).monotone.functor.op ≫ F) := by
  let G := nerveMap (mixedToCompacts i).monotone.functor.op ≫ F
  -- The compact neighbourhoods of `K` in `Z`, and all compact subsets of `Y`.
  let Q₀ (a : MixedCompacts i) : Prop := ∃ K' : CompactSubsets Z, WayBelow K.1 K'.1 ∧ .inl K' = a
  let Q₁ (a : MixedCompacts i) : Prop := ∃ L : CompactSubsets Y, .inr L = a
  let Q (a : MixedCompacts i) : Prop := Q₀ a ∨ Q₁ a
  -- The value at a compact subset of `Z` is the colimit over the larger compact subsets of `Y`.
  have h₁ (K' : CompactSubsets Z) :
      IsColimitDiagram (posetCocone Q₁ (.inl K' : MixedCompacts i) ≫ G) := by
    refine (isColimitDiagram_posetCocone_comp_iff (mixedToCompacts i) F ?_ ?_).2
      (hF (imageCompacts i K'))
    · rintro _ h ⟨L, rfl⟩
      exact h
    · intro L _ hL
      refine ⟨⟨.inr L, hL, ⟨L, rfl⟩, le_refl L⟩, .inl ?_⟩
      rintro _ ⟨h, ⟨L₁, rfl⟩, h₁⟩ _ ⟨h', ⟨L₂, rfl⟩, h₂⟩
      exact ⟨.inr L, ⟨hL, ⟨L, rfl⟩, le_refl L⟩, h₁, h₂⟩
  have h₂ : IsColimitDiagram (posetCocone Q (.inl K : MixedCompacts i) ≫ G) := by
    refine (isColimitDiagram_posetCocone_iff_of_middle G (fun _ _ ↦ .inr) ?_).2 (h₁ K)
    rintro _ _ (⟨K', _, rfl⟩ | h)
    · exact h₁ K'
    · exact isColimitDiagram_posetCocone_of_prop G h
  have h₃ : IsColimitDiagram (posetCocone Q₀ (.inl K : MixedCompacts i) ≫ G) := by
    refine (isColimitDiagram_posetCocone_iff_of_subset G (fun _ _ ↦ .inl) ?_).2 h₂
    rintro b hb hb'
    refine ⟨?_, .inl ?_⟩
    · rcases hb' with ⟨K', hK', rfl⟩ | ⟨L, rfl⟩
      · exact ⟨.inl K', hb, ⟨K', hK', rfl⟩, le_rfl⟩
      · obtain ⟨K', hK', hL⟩ := exists_wayBelow_image hb
        exact ⟨.inl K', wayBelow_subset hK', ⟨K', hK', rfl⟩, hL⟩
    · rintro _ ⟨h, ⟨K₁, hK₁, rfl⟩, hb₁⟩ _ ⟨h', ⟨K₂, hK₂, rfl⟩, hb₂⟩
      refine ⟨.inl (unionCompact K₁ K₂), ⟨le_trans (α := CompactSubsets Z) h
        (le_unionCompact_left K₁ K₂), ⟨_, wayBelow_union_right hK₁, rfl⟩, ?_⟩,
        le_unionCompact_left K₁ K₂, le_unionCompact_right K₁ K₂⟩
      rcases b with K' | L
      · exact Set.union_subset hb₁ hb₂
      · exact wayBelow_image_union hb₁ hb₂
  exact (isColimitDiagram_posetCocone_comp_iff_of_embedding (mixedInl i) (fun h ↦ h) G
    (fun K' _ ↦ ⟨fun h ↦ ⟨K', h, rfl⟩, fun ⟨_, h, h'⟩ ↦ Sum.inl_injective h' ▸ h⟩)
    fun _ _ ⟨K', _, h⟩ ↦ ⟨K', h⟩).2 h₃

/-- **The restriction of a `K`-sheaf.** Let `i : Z ⟶ Y` be a continuous injective map of Hausdorff
spaces with `Z` locally compact. If `G` is a `K`-sheaf on `Y` with values in a quasicategory, then
`K ↦ G(i(K))` is a `K`-sheaf on `Z`. -/
theorem KSheafLocality.IsKSheaf.comp_imageCompactsNerve [T2Space Z] [T2Space Y]
    [LocallyCompactSpace Z] (hi : Function.Injective i) {C : SSet.{u}} [C.Quasicategory]
    {G : (nerve (CompactSubsets Y)).op ⟶ C} (hG : IsKSheaf G) :
    IsKSheaf (imageCompactsNerve i ≫ G) := by
  rw [isKSheaf_iff_posetCocone] at hG ⊢
  refine ⟨?_, fun K K' ↦ ?_, fun K ↦ ?_⟩
  · have h : imageCompacts i emptyCompact = emptyCompact := Subtype.ext (Set.image_empty i)
    refine (congrArg (fun x ↦ IsFinal C (G.app (op ⦋0⦌) x))
      ((imageCompactsNerve_vertex i emptyCompact).trans (congrArg compactVertex h))).mpr ?_
    exact hG.1
  · rw [nerveOpIso_hom_comp_imageCompactsNerve_assoc, ← Category.assoc, posetSquare_comp_nerveMap]
    have h₁ : imageCompacts i (unionCompact K K') =
        unionCompact (imageCompacts i K) (imageCompacts i K') := Subtype.ext (Set.image_union _ _ _)
    have h₂ : imageCompacts i (interCompact K K') =
        interCompact (imageCompacts i K) (imageCompacts i K') :=
      Subtype.ext (Set.image_inter hi)
    have h := hG.2.1 (imageCompacts i K) (imageCompacts i K')
    revert h
    generalize_proofs a b c d a' b' c' d'
    revert a b c d a' b' c' d'
    rw [h₁, h₂]
    exact fun _ _ _ _ _ _ _ _ h ↦ h
  · rw [nerveOpIso_hom_comp_imageCompactsNerve_assoc]
    exact isColimitDiagram_posetCocone_imageCompacts _ hG.2.2 K

end Axioms

section Restriction

variable [T2Space Z] [T2Space Y] [LocallyCompactSpace Z] {i : C(Z, Y)}
  (hi : Function.Injective i) (C : SSet.{u}) [C.Quasicategory]

/-- **The restriction of `K`-sheaves** along a continuous injective map `i : Z ⟶ Y`: the functor
`i^* : Shv_K(Y; C) ⟶ Shv_K(Z; C)` with `(i^* G)(K) = G(i(K))`. -/
def kSheafRestriction : (kSheaves Y C : SSet.{u}) ⟶ (kSheaves Z C : SSet.{u}) :=
  fullSubcategoryPre (imageCompactsNerve i) fun G hG ↦
    (CompactOrOpen.mem_kSheaves_vertex _).2
      (((CompactOrOpen.mem_kSheaves_vertex G).1 hG).comp_imageCompactsNerve hi)

/-- The restriction is precomposition with `K ↦ i(K)` on underlying presheaves. -/
@[reassoc]
theorem kSheafRestriction_ι : kSheafRestriction hi C ≫ (kSheaves Z C).ι =
    (kSheaves Y C).ι ≫ (pre (imageCompactsNerve i)).app C :=
  fullSubcategoryPre_ι _ _

/-- The value of the restriction at `K` is the value at `i(K)`, as an equality of functors on
`Shv_K(Y; C)`. -/
@[reassoc]
theorem kSheafRestriction_kSheafEvaluation (K : CompactSubsets Z) :
    kSheafRestriction hi C ≫ kSheafEvaluation C K = kSheafEvaluation C (imageCompacts i K) := by
  rw [kSheafEvaluation, kSheafEvaluation, ← imageCompactsNerve_vertex]
  exact fullSubcategoryPre_evalAtVertex _ _ _

variable {C}

/-- The diagram of the restriction of a `K`-sheaf. -/
theorem kSheafDiagram_kSheafRestriction (G : (kSheaves Y C : SSet.{u}) _⦋0⦌) :
    CompactOrOpen.kSheafDiagram ((kSheafRestriction hi C).app (op ⦋0⦌) G) =
      imageCompactsNerve i ≫ CompactOrOpen.kSheafDiagram G :=
  fullSubcategoryPre_vertex _ _ G

end Restriction

/-! ### Restriction and direct image -/

/-- Composites of the maps on nerves given by monotone maps of compact subsets. -/
private theorem opNerve_comp {P P' P'' : Type u} [PartialOrder P] [PartialOrder P']
    [PartialOrder P''] (f : P →o P') (g : P' →o P'') :
    SSet.opFunctor.map (nerveMap f.monotone.functor) ≫
        SSet.opFunctor.map (nerveMap g.monotone.functor) =
      SSet.opFunctor.map (nerveMap (g.comp f).monotone.functor) :=
  (SSet.opFunctor.map_comp _ _).symm

section Counit

variable [T2Space Z] [T2Space Y] [LocallyCompactSpace Z] [LocallyCompactSpace Y] {i : C(Z, Y)}
  (hi : IsClosedEmbedding i) (C : SSet.{u}) [C.Quasicategory]

/-- **The counit is the identity.** For a closed embedding `i`, restricting a direct image gives
back the `K`-sheaf: `i^* i_* = id`, because `i⁻¹ (i(K)) = K`. -/
@[reassoc]
theorem kSheafDirectImage_kSheafRestriction :
    kSheafDirectImage hi.isProperMap C ≫ kSheafRestriction hi.injective C = 𝟙 _ := by
  apply (cancel_mono (kSheaves Z C).ι).1
  have h : imageCompactsNerve i ≫ preimageCompactsNerve hi.isProperMap = 𝟙 _ := by
    rw [opNerve_comp, show (preimageCompacts hi.isProperMap).comp (imageCompacts i) = OrderHom.id
      from OrderHom.ext _ _ (funext fun K ↦
        Subtype.ext (Set.preimage_image_eq K.1 hi.injective))]
    exact SSet.opFunctor.map_id _
  rw [Category.assoc, kSheafRestriction_ι, kSheafDirectImage_ι_assoc, ← NatTrans.comp_app,
    ← MonoidalClosed.pre_map, h, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id,
    Category.id_comp]

end Counit

/-! ### The unit -/

section LowerCylinder

variable {P A : Type u} [PartialOrder P] [PartialOrder A] (r : P →o P) (hr : ∀ a, r a ≤ a)

private abbrev opNerve {P P' : Type u} [PartialOrder P] [PartialOrder P'] (f : P →o P') :
    (nerve P).op ⟶ (nerve P').op :=
  SSet.opFunctor.map (nerveMap f.monotone.functor)

private def lowerTransformation : r.monotone.functor ⟶ 𝟭 P where
  app a := homOfLE (hr a)
  naturality _ _ _ := Subsingleton.elim _ _

/-- The homotopy on `N(P)ᵒᵖ` from the identity to `r`, for a monotone map `r` with `r a ≤ a`. -/
private def lowerCylinder : (nerve P).op ⊗ Δ[1] ⟶ (nerve P).op :=
  ((nerveOpIso P).inv ▷ (Δ[1] : SSet.{u})) ≫
    nerveNatTransCylinder (NatTrans.op (lowerTransformation r hr)) ≫ (nerveOpIso P).hom

private theorem lowerCylinder_start : SSet.ι₀ ≫ lowerCylinder r hr = 𝟙 _ := by
  have hs : (SSet.ι₀ : (nerve P).op ⟶ _) ≫ ((nerveOpIso P).inv ▷ (Δ[1] : SSet.{u})) =
      (nerveOpIso P).inv ≫ SSet.ι₀ := rfl
  rw [lowerCylinder, ← Category.assoc, hs, Category.assoc, ← Category.assoc SSet.ι₀,
    ι₀_nerveNatTransCylinder]
  change (nerveOpIso P).inv ≫ 𝟙 _ ≫ (nerveOpIso P).hom = 𝟙 _
  rw [Category.id_comp]
  exact (nerveOpIso P).inv_hom_id

private theorem lowerCylinder_end : SSet.ι₁ ≫ lowerCylinder r hr = opNerve r := by
  have hs : (SSet.ι₁ : (nerve P).op ⟶ _) ≫ ((nerveOpIso P).inv ▷ (Δ[1] : SSet.{u})) =
      (nerveOpIso P).inv ≫ SSet.ι₁ := rfl
  rw [lowerCylinder, ← Category.assoc, hs, Category.assoc, ← Category.assoc SSet.ι₁,
    ι₁_nerveNatTransCylinder, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]

private theorem lowerCylinderFunctor_obj (a : P) (t : ULift.{u} (Fin 2)) :
    (natTransCylinderFunctor (NatTrans.op (lowerTransformation r hr))).obj (op a, t) = op a ∨
      (natTransCylinderFunctor (NatTrans.op (lowerTransformation r hr))).obj (op a, t) =
        op (r a) := by
  obtain ⟨t⟩ := t
  have ht : t = 0 ∨ t = 1 := by omega
  rcases ht with rfl | rfl
  · exact .inl (natTransCylinderFunctor_obj_zero _ _)
  · exact .inr (natTransCylinderFunctor_obj_one _ _)

private theorem lowerCylinder_pre (j : A →o P) (hj : ∀ a, r (j a) = j a) :
    (opNerve j ▷ (Δ[1] : SSet.{u})) ≫ lowerCylinder r hr = fst _ _ ≫ opNerve j := by
  have h : (nerveMap j.monotone.functor.op ▷ (Δ[1] : SSet.{u})) ≫
      nerveNatTransCylinder (NatTrans.op (lowerTransformation r hr)) =
        fst _ (Δ[1] : SSet.{u}) ≫ nerveMap j.monotone.functor.op := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    apply CategoryTheory.Functor.ext (h_obj := fun k ↦ ?_)
      (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
    exact (lowerCylinderFunctor_obj r hr (j (z.1.obj k).unop)
      (((SSet.stdSimplex.isoNerve 1).hom.app d z.2).obj k)).elim id
        fun h ↦ h.trans (congrArg op (hj _))
  rw [lowerCylinder, ← Category.assoc, ← comp_whiskerRight,
    IrreducibleSpaceShape.nerveOpIso_inv_naturality, comp_whiskerRight, Category.assoc,
    reassoc_of% h, CartesianMonoidalCategory.whiskerRight_fst_assoc,
    nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]

private theorem lowerCylinder_post (s : P →o A) (hs : ∀ a, s (r a) = s a) :
    lowerCylinder r hr ≫ opNerve s = fst _ _ ≫ opNerve s := by
  have h : nerveNatTransCylinder (NatTrans.op (lowerTransformation r hr)) ≫
      nerveMap s.monotone.functor.op =
        fst _ (Δ[1] : SSet.{u}) ≫ nerveMap s.monotone.functor.op := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    apply CategoryTheory.Functor.ext (h_obj := fun k ↦ ?_)
      (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
    exact (lowerCylinderFunctor_obj r hr (z.1.obj k).unop
      (((SSet.stdSimplex.isoNerve 1).hom.app d z.2).obj k)).elim
        (fun h ↦ congrArg s.monotone.functor.op.obj h)
        fun h ↦ (congrArg s.monotone.functor.op.obj h).trans (congrArg op (hs _))
  rw [lowerCylinder, Category.assoc, Category.assoc, ← nerveMap_op_comp_nerveOpIso_hom,
    reassoc_of% h, CartesianMonoidalCategory.whiskerRight_fst_assoc,
    nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]

end LowerCylinder

section FullSubcategoryHomotopy

variable {E T : SSet.{u}} {S : T.Subcomplex} {P : ObjectProperty T.HomotopyCategory}
  (hS : S = fullSubcategory T P) {f g : E ⟶ (S : SSet.{u})}
  (β : SSet.Homotopy (f ≫ S.ι) (g ≫ S.ι))

include hS in
private theorem range_homotopy_le : Subcomplex.range β.h ≤ S := by
  subst hS
  apply range_le_fullSubcategory_of_vertices
  intro z
  rcases IrreducibleSpaceShape.intervalCases z with hz | hz
  · rw [hz, show β.h.app (op ⦋0⦌) (SSet.ι₀.app (op ⦋0⦌) z.1) = (f.app (op ⦋0⦌) z.1).val from
      congrArg (fun k : E ⟶ T ↦ k.app (op ⦋0⦌) z.1) β.h₀]
    exact (mem_fullSubcategory_obj_zero _ _).1 (f.app (op ⦋0⦌) z.1).property
  · rw [hz, show β.h.app (op ⦋0⦌) (SSet.ι₁.app (op ⦋0⦌) z.1) = (g.app (op ⦋0⦌) z.1).val from
      congrArg (fun k : E ⟶ T ↦ k.app (op ⦋0⦌) z.1) β.h₁]
    exact (mem_fullSubcategory_obj_zero _ _).1 (g.app (op ⦋0⦌) z.1).property

/-- A homotopy of functors to a full subcategory is a homotopy of the underlying functors. -/
private def fullSubcategoryHomotopy : SSet.Homotopy f g :=
  simplicialHomotopyOfCylinder (Subcomplex.lift β.h (range_homotopy_le hS β))
    (by
      apply (cancel_mono S.ι).1
      rw [Category.assoc, Subcomplex.lift_ι, β.h₀])
    (by
      apply (cancel_mono S.ι).1
      rw [Category.assoc, Subcomplex.lift_ι, β.h₁])

private theorem fullSubcategoryHomotopy_ι : (fullSubcategoryHomotopy hS β).h ≫ S.ι = β.h :=
  Subcomplex.lift_ι β.h (range_homotopy_le hS β)

end FullSubcategoryHomotopy

/-- The ∞-category of `K`-sheaves. -/
instance quasicategory_kSheaves (X : Type u) [TopologicalSpace X] [T2Space X] (C : SSet.{u})
    [C.Quasicategory] : (kSheaves X C : SSet.{u}).Quasicategory :=
  have : ((ihom (nerve (CompactSubsets X)).op).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ C
  inferInstanceAs (fullSubcategory _ (kSheafProperty X C) : SSet.{u}).Quasicategory

section Adjunction

variable [T2Space Z] [T2Space Y] [LocallyCompactSpace Z] [LocallyCompactSpace Y] {i : C(Z, Y)}
  (hi : IsClosedEmbedding i) (C : SSet.{u}) [C.Quasicategory]

/-- The map `L ↦ i(i⁻¹(L)) = L ∩ i(Z)` on the compact subsets of `Y`. -/
private abbrev closedPart : CompactSubsets Y →o CompactSubsets Y :=
  (imageCompacts i).comp (preimageCompacts hi.isProperMap)

omit [T2Space Z] [T2Space Y] [LocallyCompactSpace Z] [LocallyCompactSpace Y] in
private theorem closedPart_le (L : CompactSubsets Y) : closedPart hi L ≤ L :=
  Set.image_preimage_subset i L.1

/-- The transformation `G(L) ⟶ G(L ∩ i(Z))` on presheaves. -/
private abbrev restrictionCylinder : (kSheaves Y C : SSet.{u}) ⊗ Δ[1] ⟶
    (ihom (nerve (CompactSubsets Y)).op).obj C :=
  ((kSheaves Y C).ι ▷ (Δ[1] : SSet.{u})) ≫
    IrreducibleSpaceShape.preCylinder (lowerCylinder (closedPart hi) (closedPart_le hi)) C

/-- **The unit `G ⟶ i_* i^* G`** for a closed embedding `i`. At a compact subset `L` it is the
restriction `G(L) ⟶ G(L ∩ i(Z))`. -/
def kSheafRestrictionUnit : AdjunctionUnitTransformation (kSheafRestriction hi.injective C)
    (kSheafDirectImage hi.isProperMap C) :=
  fullSubcategoryHomotopy (S := kSheaves Y C) rfl (simplicialHomotopyOfCylinder
    (restrictionCylinder hi C)
    (by
      have h : (SSet.ι₀ : (kSheaves Y C : SSet.{u}) ⟶ _) ≫
          ((kSheaves Y C).ι ▷ (Δ[1] : SSet.{u})) = (kSheaves Y C).ι ≫ SSet.ι₀ := rfl
      rw [← Category.assoc, h, Category.assoc,
        IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₀ _ rfl, lowerCylinder_start,
        MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp])
    (by
      have h : (SSet.ι₁ : (kSheaves Y C : SSet.{u}) ⟶ _) ≫
          ((kSheaves Y C).ι ▷ (Δ[1] : SSet.{u})) = (kSheaves Y C).ι ≫ SSet.ι₁ := rfl
      rw [← Category.assoc, h, Category.assoc,
        IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₁ _ rfl, lowerCylinder_end,
        Category.assoc, kSheafDirectImage_ι, kSheafRestriction_ι_assoc, ← NatTrans.comp_app,
        ← MonoidalClosed.pre_map, opNerve_comp]))

private theorem kSheafRestrictionUnit_ι :
    (kSheafRestrictionUnit hi C).h ≫ (kSheaves Y C).ι = restrictionCylinder hi C :=
  fullSubcategoryHomotopy_ι (S := kSheaves Y C) rfl _

/-- The unit transformation is the unit of an adjunction. -/
theorem kSheafRestrictionUnit_isUnit : (kSheafRestrictionUnit hi C).IsUnit := by
  refine AdjunctionUnitTransformation.isUnit_of_strict _
    (kSheafDirectImage_kSheafRestriction hi C) ?_ ?_
  · -- Both sides send `G` to the presheaf `K ↦ G(i(K))`, because `i(i⁻¹(i(K))) = i(K)`.
    apply (cancel_mono (kSheaves Z C).ι).1
    rw [Category.assoc, kSheafRestriction_ι, reassoc_of% (kSheafRestrictionUnit_ι hi C),
      Category.assoc, IrreducibleSpaceShape.preCylinder_pre,
      lowerCylinder_pre (closedPart hi) (closedPart_le hi) (imageCompacts i) fun K ↦
        Subtype.ext (congrArg (i '' ·) (Set.preimage_image_eq K.1 hi.injective)),
      IrreducibleSpaceShape.preCylinder_fst, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      kSheafRestriction_ι]
  · -- Both sides send `H` to the presheaf `L ↦ H(i⁻¹(L))`, because `i⁻¹(i(i⁻¹(L))) = i⁻¹(L)`.
    apply (cancel_mono (kSheaves Y C).ι).1
    rw [Category.assoc, kSheafRestrictionUnit_ι, ← Category.assoc, ← comp_whiskerRight,
      kSheafDirectImage_ι, comp_whiskerRight, Category.assoc,
      IrreducibleSpaceShape.pre_preCylinder,
      lowerCylinder_post (closedPart hi) (closedPart_le hi) (preimageCompacts hi.isProperMap)
        fun L ↦ Subtype.ext (Set.preimage_image_eq _ hi.injective),
      IrreducibleSpaceShape.preCylinder_fst, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      Category.assoc, kSheafDirectImage_ι]

/-- **Restriction is left adjoint to the direct image.** For a closed embedding `i : Z ⟶ Y` of
locally compact Hausdorff spaces, `i^* : Shv_K(Y; C) ⟶ Shv_K(Z; C)` is left adjoint to `i_*`. -/
theorem kSheafRestriction_isLeftAdjoint :
    IsQuasicategoryLeftAdjoint (kSheafRestriction hi.injective C)
      (kSheafDirectImage hi.isProperMap C) :=
  (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
    ⟨kSheafRestrictionUnit hi C, kSheafRestrictionUnit_isUnit hi C⟩

end Adjunction

/-! ### Base change -/

section BaseChange

variable {X W : Type u} [TopologicalSpace X] [TopologicalSpace W] [T2Space Z] [T2Space Y]
  [T2Space X] [T2Space W] [LocallyCompactSpace Z] [LocallyCompactSpace Y] [LocallyCompactSpace W]
  {p : C(X, Y)} {i : C(Z, Y)} {p' : C(W, Z)} {i' : C(W, X)} (C : SSet.{u}) [C.Quasicategory]

/-- **Base change, strict form.** Consider a commutative square of locally compact Hausdorff spaces
```
  W --i'--> X
  |p'       |p
  Z --i-->  Y
```
such that `W` maps onto the fibre product, and suppose that `p` and `p'` are proper and that `i` and
`i'` are injective. Then `i^* p_* = p'_* i'^*` on `K`-sheaves, because `p⁻¹(i(K)) = i'(p'⁻¹(K))` for
every compact subset `K` of `Z`. -/
theorem kSheafDirectImage_kSheafRestriction_baseChange (hp : IsProperMap p) (hp' : IsProperMap p')
    (hi : Function.Injective i) (hi' : Function.Injective i') (h : ∀ w, p (i' w) = i (p' w))
    (hW : ∀ x z, p x = i z → ∃ w, i' w = x ∧ p' w = z) :
    kSheafDirectImage hp C ≫ kSheafRestriction hi C =
      kSheafRestriction hi' C ≫ kSheafDirectImage hp' C := by
  have hset : (preimageCompacts hp).comp (imageCompacts i) =
      (imageCompacts i').comp (preimageCompacts hp') := by
    refine OrderHom.ext _ _ (funext fun K ↦ Subtype.ext (Set.ext fun x ↦ ⟨?_, ?_⟩))
    · rintro ⟨z, hz, hx⟩
      obtain ⟨w, rfl, rfl⟩ := hW x z hx.symm
      exact ⟨w, hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨p' w, hw, (h w).symm⟩
  apply (cancel_mono (kSheaves Z C).ι).1
  rw [Category.assoc, Category.assoc, kSheafRestriction_ι, kSheafDirectImage_ι,
    kSheafDirectImage_ι_assoc, kSheafRestriction_ι_assoc, ← NatTrans.comp_app,
    ← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← MonoidalClosed.pre_map, opNerve_comp,
    opNerve_comp, hset]

omit [LocallyCompactSpace W] in
/-- Direct images of `K`-sheaves along a commutative square of proper maps. -/
theorem kSheafDirectImage_square [LocallyCompactSpace X]
    (hp : IsProperMap p) (hp' : IsProperMap p') (hi : IsProperMap i) (hi' : IsProperMap i')
    (h : ∀ w, p (i' w) = i (p' w)) : kSheafDirectImage hi' C ≫ kSheafDirectImage hp C =
      kSheafDirectImage hp' C ≫ kSheafDirectImage hi C := by
  have hc : p.comp i' = i.comp p' := ContinuousMap.ext h
  rw [← kSheafDirectImage_comp hi' C hp, ← kSheafDirectImage_comp hp' C hi]
  simp only [hc]

/-- **Proper base change for `K`-sheaves along a closed embedding**
([HTT Corollary 7.3.1.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=774)). Let
```
  W --i'--> X
  |p'       |p
  Z --i-->  Y
```
be a commutative square of locally compact Hausdorff spaces such that `W` maps onto the fibre
product, with `p` and `p'` proper and with closed embeddings `i` and `i'`. Then the square of direct
images of `K`-sheaves is left adjointable: the canonical map `i^* p_* ⟶ p'_* i'^*`, the mate of
`p_* i'_* = i_* p'_*`, is an equivalence. -/
theorem isLeftAdjointableSquare_kSheafDirectImage [LocallyCompactSpace X] (hp : IsProperMap p)
    (hp' : IsProperMap p') (hi : IsClosedEmbedding i) (hi' : IsClosedEmbedding i')
    (h : ∀ w, p (i' w) = i (p' w)) (hW : ∀ x z, p x = i z → ∃ w, i' w = x ∧ p' w = z) :
    IsLeftAdjointableSquare (strictSquareIso
      (kSheafDirectImage_square C hp hp' hi.isProperMap hi'.isProperMap h)) :=
  isLeftAdjointableSquare_of_areHomotopic (kSheafRestriction_isLeftAdjoint hi C)
    (kSheafRestriction_isLeftAdjoint hi' C)
    (kSheafDirectImage_kSheafRestriction hi C ▸ AreHomotopic.refl _)
    (kSheafDirectImage_kSheafRestriction hi' C ▸ AreHomotopic.refl _)
    (kSheafDirectImage_kSheafRestriction_baseChange C hp hp' hi.injective hi'.injective h hW ▸
      AreHomotopic.refl _) _

end BaseChange

end

end HigherToposTheory
