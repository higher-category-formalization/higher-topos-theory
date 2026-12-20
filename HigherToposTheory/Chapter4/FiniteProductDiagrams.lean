module

public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter2.RelativeOvercategories
import HigherToposTheory.Chapter2.CartesianEdges
import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter4.KappaSmallColimits
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity

/-!
# Finite product diagrams

General facts about products in ∞-categories, used for group objects in HTT §7.2.2 (April 9,
2017, [PDF pp. 742–743](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=742)).

* `trivialKanFibrations_restrict_inl_of_isFinal`: for a cone `Q : M ⋆ Δ⁰ ⟶ C` whose cone point
  is final, restricting cones on `Q` to cones on `Q|M` is a trivial Kan fibration.
* `isIso_simplicialOvercategoryRestrict`: restriction of cones along an isomorphism of shapes
  is an isomorphism.
* `isIso_simplicialOvercategoryProjection_of_isInitial` and
  `isLimitDiagram_iff_isFinal_of_isInitial`: a cone over an empty shape is a limit diagram exactly
  when its cone point is final, so final objects are the products of the empty family
  (`isFinal_iff_isProductDiagram_emptyProductCone`).
* `PreservesFiniteProductDiagrams` and `AdmitsFiniteProducts`, the finite-product forms of the
  preservation and existence of limits, with `PreservesFiniteProductDiagrams.isFinal_image`.
* `isLimitDiagram_of_fullSubcategory`, the limit dual of HTT Remark 1.2.13.7 for cones: a cone in
  a full subcategory that is a limit in the ambient simplicial set is a limit there.
* `isLimitDiagram_comp_of_isLimitDiagram_comp`: if a map to an ∞-category carries one limit cone
  over a diagram to a limit cone, it carries every limit cone over that diagram to one.
* `IsStableUnderFiniteProductDiagrams` and `preservesFiniteProductDiagrams_fullSubcategory_ι`:
  the inclusion of a full subcategory stable under finite products preserves finite products.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped CategoryTheory.Prod Simplicial
open LeanFormalizations.Quasicategories (IsFinal)

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Restriction of cones whose cone point is final -/

/-- The join associator, typed with the Book's joins. -/
private abbrev assocIso (X Y Z : SSet.{u}) :
    simplicialJoin (simplicialJoin X Y) Z ≅ simplicialJoin X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator X Y Z

private theorem assocIso_naturality {X X' Y Y' Z Z' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') :
    simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (f ×ₘ g) ×ₘ h) ≫
        (assocIso X' Y' Z').hom =
      (assocIso X Y Z).hom ≫
        simplicialJoinBifunctor.map (f ×ₘ simplicialJoinBifunctor.map (g ×ₘ h)) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality f g h

private theorem mapInr_assocIso (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInr X Y ×ₘ 𝟙 Z) ≫ (assocIso X Y Z).hom =
      simplicialJoinInr X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator X Y Z

private theorem inl_assocIso (X Y Z : SSet.{u}) :
    simplicialJoinInl (simplicialJoin X Y) Z ≫ (assocIso X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator X Y Z

private theorem inr_assocIso (X Y Z : SSet.{u}) :
    simplicialJoinInr (simplicialJoin X Y) Z ≫ (assocIso X Y Z).hom =
      simplicialJoinInr Y Z ≫ simplicialJoinInr X (simplicialJoin Y Z) := by
  rw [← mapInr_assocIso, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

/-- Let `Q : M ⋆ Δ⁰ ⟶ C` be a diagram whose cone point goes to a strongly final vertex of `C`.
Restricting cones on `Q` to cones on its base `M` is a trivial Kan fibration. -/
theorem trivialKanFibrations_restrict_inl_of_isFinal {M C : SSet.{u}}
    (Q : simplicialJoin M (Δ[0] : SSet.{u}) ⟶ C)
    (hQ : IsFinal C (SSet.yonedaEquiv (simplicialJoinInr M Δ[0] ≫ Q))) :
    trivialKanFibrations
      (simplicialOvercategoryRestrict (simplicialJoinInl M Δ[0]) (p := Q) rfl) := by
  let c := simplicialJoinInr M (Δ[0] : SSet.{u}) ≫ Q
  have hc : SSet.const (SSet.yonedaEquiv c) = c := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  have hπ : (monomorphisms SSet.{u}).rlp (simplicialOvercategoryProjection c) := by
    rw [SSet.rlp_monomorphisms]
    have h := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 hQ
    rwa [hc] at h
  change SSet.modelCategoryQuillen.I.rlp _
  rw [← SSet.rlp_monomorphisms]
  intro A B j hj
  have : Mono j := hj
  refine ⟨fun {a b} sq ↦ ?_⟩
  let α := assocIso.{u}
  let a' := simplicialOvercategoryHomEquiv Q A a
  let b' := simplicialOvercategoryHomEquiv (simplicialJoinInl M Δ[0] ≫ Q) B b
  let F := (α A M Δ[0]).hom ≫ a'.val
  have hF : simplicialJoinInr (simplicialJoin A M) Δ[0] ≫ F = c := by
    dsimp only [F, α, c]
    rw [reassoc_of% inr_assocIso, a'.property]
  let f := (simplicialOvercategoryHomEquiv c (simplicialJoin A M)).symm ⟨F, hF⟩
  have hf : (simplicialOvercategoryHomEquiv c (simplicialJoin A M) f).val = F := by
    simp only [f, Equiv.apply_symm_apply]
  let jM := simplicialJoinBifunctor.map (j ×ₘ 𝟙 M)
  have : Mono jM := LeanFormalizations.Quasicategories.simplicialJoin_map_mono j (𝟙 M)
  have hw : f ≫ simplicialOvercategoryProjection c = jM ≫ b'.val := by
    rw [simplicialOvercategoryProjection_homEquiv, hf]
    have hs := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv
      (simplicialJoinInl M Δ[0] ≫ Q) A z).val) sq.w
    rw [simplicialOvercategoryHomEquiv_restrict] at hs
    rw [simplicialOvercategoryHomEquiv_naturality] at hs
    dsimp only [F, α]
    rw [reassoc_of% inl_assocIso]
    exact hs
  obtain ⟨ℓ⟩ := ((hπ jM (monomorphisms.infer_property jM)).sq_hasLift ⟨hw⟩).exists_lift
  let L' := (simplicialOvercategoryHomEquiv c (simplicialJoin B M) ℓ.l).val
  let L := (α B M Δ[0]).inv ≫ L'
  have hL : simplicialJoinInr B (simplicialJoin M Δ[0]) ≫ L = Q := by
    have h1 : simplicialJoinInr B (simplicialJoin M Δ[0]) ≫ (α B M Δ[0]).inv =
        simplicialJoinBifunctor.map (simplicialJoinInr B M ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      rw [Iso.comp_inv_eq]
      exact (mapInr_assocIso B M Δ[0]).symm
    have h2 : simplicialJoinInr B M = simplicialJoinInr A M ≫ jM :=
      ((simplicialJoinInr_naturality j (𝟙 M)).trans (Category.id_comp _)).symm
    have h3 : simplicialJoinInr A (simplicialJoin M Δ[0]) =
        simplicialJoinBifunctor.map (simplicialJoinInr A M ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (α A M Δ[0]).hom :=
      (mapInr_assocIso A M Δ[0]).symm
    have h4 : simplicialJoinInr B M ≫ ℓ.l = simplicialJoinInr A M ≫ f :=
      (congrArg (· ≫ ℓ.l) h2).trans (by rw [Category.assoc, ℓ.fac_left])
    dsimp only [L, L']
    rw [reassoc_of% h1, ← simplicialOvercategoryHomEquiv_naturality, h4,
      simplicialOvercategoryHomEquiv_naturality, hf]
    dsimp only [F]
    rw [← Category.assoc, ← h3]
    exact a'.property
  let l := (simplicialOvercategoryHomEquiv Q B).symm ⟨L, hL⟩
  have hl : (simplicialOvercategoryHomEquiv Q B l).val = L := by
    simp only [l, Equiv.apply_symm_apply]
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · apply (simplicialOvercategoryHomEquiv Q A).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, hl]
    have hn : simplicialJoinBifunctor.map (j ×ₘ 𝟙 (simplicialJoin M Δ[0])) ≫ (α B M Δ[0]).inv =
        (α A M Δ[0]).inv ≫ simplicialJoinBifunctor.map (jM ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      rw [Iso.comp_inv_eq, Category.assoc, assocIso_naturality, Iso.inv_hom_id_assoc]
      congr 2
      exact (CategoryTheory.Functor.map_id _ _).symm
    dsimp only [L, L']
    rw [reassoc_of% hn, ← simplicialOvercategoryHomEquiv_naturality, ℓ.fac_left, hf]
    dsimp only [F]
    rw [Iso.inv_hom_id_assoc]
  · apply (simplicialOvercategoryHomEquiv (simplicialJoinInl M Δ[0] ≫ Q) B).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict, hl]
    have hi : simplicialJoinBifunctor.map (𝟙 B ×ₘ simplicialJoinInl M Δ[0]) ≫ (α B M Δ[0]).inv =
        simplicialJoinInl (simplicialJoin B M) Δ[0] := by
      rw [Iso.comp_inv_eq]
      exact (inl_assocIso B M Δ[0]).symm
    dsimp only [L, L']
    rw [reassoc_of% hi, ← simplicialOvercategoryProjection_homEquiv]
    exact ℓ.fac_right

/-- Restriction of cones along an isomorphism of diagram shapes is an isomorphism. -/
theorem isIso_simplicialOvercategoryRestrict {S' S C : SSet.{u}} (k : S' ⟶ S) [IsIso k]
    (σ : S ⟶ C) : IsIso (simplicialOvercategoryRestrict k (p := σ) rfl) := by
  have := LeanFormalizations.Quasicategories.isIso_leftJoinExtensionsRestrict k σ
  have h := simplicialOvercategoryRestrict_isoShared k σ
  exact (MorphismProperty.isomorphisms SSet).arrow_mk_iso_iff
    (Arrow.isoMk (simplicialOvercategoryIsoShared σ) (simplicialOvercategoryIsoShared (k ≫ σ))
      h.symm) |>.2 ‹_›

/-! ### Final objects as empty products -/

/-- The overcategory projection of a diagram on an initial shape is an isomorphism, the dual of
`isIso_simplicialUndercategoryProjection_of_isInitial`. The proof follows the private lemma of
the same name in `HigherToposTheory.Chapter5.TruncatedMorphisms`. -/
theorem isIso_simplicialOvercategoryProjection_of_isInitial {E C : SSet.{u}}
    (hE : Limits.IsInitial E) (p : E ⟶ C) :
    IsIso (simplicialOvercategoryProjection p) := by
  have hInlIso (T : SSet.{u}) : IsIso (simplicialJoinInl T E) :=
    (simplicialJoinRightUnitIso hE T).isIso_hom
  let invMap : C ⟶ simplicialOvercategory p :=
    (simplicialOvercategoryHomEquiv p C).symm
      ⟨inv (simplicialJoinInl C E), hE.hom_ext _ _⟩
  have hRI : invMap ≫ simplicialOvercategoryProjection p = 𝟙 C := by
    rw [simplicialOvercategoryProjection_homEquiv]
    dsimp only [invMap]
    rw [Equiv.apply_symm_apply, IsIso.hom_inv_id]
  have hLI : simplicialOvercategoryProjection p ≫ invMap = 𝟙 _ := by
    apply (simplicialOvercategoryHomEquiv p (simplicialOvercategory p)).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality]
    dsimp only [invMap]
    rw [Equiv.apply_symm_apply]
    apply (cancel_epi (simplicialJoinInl (simplicialOvercategory p) E)).1
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
    exact (Category.id_comp _).symm.trans (simplicialOvercategoryProjection_homEquiv p (𝟙 _))
  exact ⟨⟨invMap, hLI, hRI⟩⟩

/-- A cone over an empty diagram is a limit diagram exactly when its cone point is final. -/
theorem isLimitDiagram_iff_isFinal_of_isInitial {K C : SSet.{u}} (hK : Limits.IsInitial K)
    (g : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram g ↔
      IsFinal C (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ g)) := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ g
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨g, rfl⟩
  have : IsIso (simplicialOvercategoryProjection p) :=
    isIso_simplicialOvercategoryProjection_of_isInitial hK p
  have hproj : (simplicialOvercategoryProjection p).app (op ⦋0⦌) c =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ g) := by
    have h1 := simplicialOvercategoryProjection_homEquiv p
      ((simplicialOvercategoryHomEquiv p Δ[0]).symm ⟨g, rfl⟩)
    rw [Equiv.apply_symm_apply] at h1
    have h2 : SSet.yonedaEquiv.symm c = (simplicialOvercategoryHomEquiv p Δ[0]).symm ⟨g, rfl⟩ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact simplicialOvercategoryVertexEquiv_symm_apply p ⟨g, rfl⟩
    rw [← h1, ← h2, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change IsFinal (simplicialOvercategory p) c ↔ _
  rw [← hproj]
  constructor
  · intro h
    exact h.map_iso (asIso (simplicialOvercategoryProjection p))
  · intro h
    have h' := h.map_iso (asIso (simplicialOvercategoryProjection p)).symm
    change IsFinal _ ((asIso (simplicialOvercategoryProjection p)).inv.app (op ⦋0⦌)
      ((asIso (simplicialOvercategoryProjection p)).hom.app (op ⦋0⦌) c)) at h'
    rwa [Iso.hom_inv_id_app_apply] at h'

/-- The cone over the empty family with cone point `x`. -/
def emptyProductCone {C : SSet.{u}} (x : C _⦋0⦌) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete PEmpty.{u + 1})) ⟶ C :=
  (simplicialJoinRightUnitIso isInitialNerveDiscretePEmpty Δ[0]).inv ≫ SSet.yonedaEquiv.symm x

/-- The cone point of `emptyProductCone x` is `x`. -/
theorem inl_emptyProductCone {C : SSet.{u}} (x : C _⦋0⦌) :
    simplicialJoinInl _ _ ≫ emptyProductCone x = SSet.yonedaEquiv.symm x := by
  rw [emptyProductCone, ← simplicialJoinRightUnitIso_hom isInitialNerveDiscretePEmpty,
    Iso.hom_inv_id_assoc]

/-- The image of `emptyProductCone x` under `f` is the empty cone at the image of `x`. -/
theorem emptyProductCone_comp {C D : SSet.{u}} (x : C _⦋0⦌) (f : C ⟶ D) :
    emptyProductCone x ≫ f = emptyProductCone (f.app (op ⦋0⦌) x) := by
  rw [emptyProductCone, emptyProductCone, Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A vertex is final exactly when it is a product of the empty family. -/
theorem isFinal_iff_isProductDiagram_emptyProductCone {C : SSet.{u}} (x : C _⦋0⦌) :
    IsFinal C x ↔ IsProductDiagram (emptyProductCone x) := by
  rw [IsProductDiagram, isLimitDiagram_iff_isFinal_of_isInitial isInitialNerveDiscretePEmpty,
    inl_emptyProductCone, Equiv.apply_symm_apply]

/-! ### Finite products -/

/-- A map `f : C ⟶ D` preserves finite products if it carries every product diagram of a
finite family of objects of `C` to a product diagram in `D`. -/
@[expose] def PreservesFiniteProductDiagrams {C D : SSet.{u}} (f : C ⟶ D) : Prop :=
  ∀ (A : Type u) [Finite A] (g : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C),
    IsProductDiagram g → IsProductDiagram (g ≫ f)

/-- A map preserving finite products preserves final objects, the products of the empty
family. -/
theorem PreservesFiniteProductDiagrams.isFinal_image {C D : SSet.{u}} {f : C ⟶ D}
    (hf : PreservesFiniteProductDiagrams f) {x : C _⦋0⦌} (hx : IsFinal C x) :
    IsFinal D (f.app (op ⦋0⦌) x) := by
  rw [isFinal_iff_isProductDiagram_emptyProductCone] at hx ⊢
  rw [← emptyProductCone_comp]
  exact hf PEmpty _ hx

/-- A simplicial set `C` admits finite products if every diagram indexed by a finite set has a
product. -/
@[expose] def AdmitsFiniteProducts (C : SSet.{u}) : Prop :=
  ∀ (A : Type u) [Finite A] (p : nerve (Discrete A) ⟶ C),
    ∃ g : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C,
      simplicialJoinInr _ _ ≫ g = p ∧ IsProductDiagram g

/-! ### Limits in full subcategories -/

/-- Postcomposition sends the vertex of `Y_{/p}` classified by a cone to the vertex classified by
the composite cone. -/
private theorem simplicialOvercategoryVertexEquiv_postcomp {K Y C : SSet.{u}} (p : K ⟶ Y)
    (F : Y ⟶ C) (c : (simplicialOvercategory p) _⦋0⦌) :
    (simplicialOvercategoryVertexEquiv (p ≫ F)
      ((simplicialOvercategoryPostcomp p F).app (op ⦋0⦌) c)).val =
        (simplicialOvercategoryVertexEquiv p c).val ≫ F := by
  rw [simplicialOvercategoryVertexEquiv_apply, simplicialOvercategoryVertexEquiv_apply]
  have h : SSet.yonedaEquiv.symm ((simplicialOvercategoryPostcomp p F).app (op ⦋0⦌) c) =
      SSet.yonedaEquiv.symm c ≫ simplicialOvercategoryPostcomp p F := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [h, simplicialOvercategoryHomEquiv_postcomp]

/-- A cone on `p` is a limit diagram exactly when the vertex of `C_{/p}` it classifies is
final. -/
private theorem isLimitDiagram_iff_isFinal_vertex {K C : SSet.{u}} (p : K ⟶ C)
    (g : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (hg : simplicialJoinInr _ _ ≫ g = p) :
    IsLimitDiagram g ↔
      IsFinal (simplicialOvercategory p) ((simplicialOvercategoryVertexEquiv p).symm ⟨g, hg⟩) := by
  have h :=
    isInfinityLimit_iff_isLimitDiagram p ((simplicialOvercategoryVertexEquiv p).symm ⟨g, hg⟩)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- **Dual of HTT Remark 1.2.13.7 for cones.** A cone in a full subcategory which is a limit
diagram in the ambient simplicial set is a limit diagram in the full subcategory. -/
theorem isLimitDiagram_of_fullSubcategory {K C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (g : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ fullSubcategory C P)
    (hg : IsLimitDiagram (g ≫ (fullSubcategory C P).ι)) : IsLimitDiagram g := by
  let D := fullSubcategory C P
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ g
  let Φ := simplicialOvercategoryPostcomp p D.ι
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨g, rfl⟩
  have hc : IsFinal (simplicialOvercategory (p ≫ D.ι)) (Φ.app (op ⦋0⦌) c) := by
    have h := isInfinityLimit_iff_isLimitDiagram (p ≫ D.ι) (Φ.app (op ⦋0⦌) c)
    rw [simplicialOvercategoryVertexEquiv_postcomp, Equiv.apply_symm_apply] at h
    exact h.2 hg
  have w : Φ ≫ simplicialOvercategoryProjection (p ≫ D.ι) =
      simplicialOvercategoryProjection p ≫ D.ι :=
    simplicialOvercategoryChange_projection p (𝟙 K) D.ι (Category.id_comp _)
  refine (isLimitDiagram_iff_isFinal_vertex p g rfl).2 ?_
  intro n f hf
  obtain ⟨G, hG⟩ := hc n (f ≫ Φ) (by
    change Φ.app (op ⦋0⦌) (f.app (op ⦋0⦌) _) = _
    rw [hf])
  let E := (simplicialOvercategoryHomEquiv (p ≫ D.ι) Δ[n + 1] G).val
  have hE : SSet.Subcomplex.range E ≤ D := by
    refine simplicialJoin_range_le_fullSubcategory P E ?_ ?_
    · dsimp only [E]
      rw [← simplicialOvercategoryProjection_homEquiv]
      refine range_le_fullSubcategory_of_boundary P _ fun t ↦ ?_
      have ht := ConcreteCategory.congr_hom (congr_app (congrArg
        (· ≫ simplicialOvercategoryProjection (p ≫ D.ι)) hG) (op ⦋0⦌)) t
      simp only [Category.assoc] at ht
      rw [w] at ht
      change (G ≫ simplicialOvercategoryProjection (p ≫ D.ι)).app (op ⦋0⦌) t.val = _ at ht
      rw [ht]
      exact (mem_fullSubcategory_obj_zero P _).1
        ((f ≫ simplicialOvercategoryProjection p).app (op ⦋0⦌) t).property
    · dsimp only [E]
      rw [(simplicialOvercategoryHomEquiv (p ≫ D.ι) Δ[n + 1] G).property]
      rintro k _ ⟨x, rfl⟩
      exact (p.app k x).property
  let E' := SSet.Subcomplex.lift E hE
  have hE' : E' ≫ D.ι = E := SSet.Subcomplex.lift_ι _ _
  have hE'r : simplicialJoinInr _ _ ≫ E' = p := by
    apply (cancel_mono D.ι).1
    rw [Category.assoc, hE']
    exact (simplicialOvercategoryHomEquiv (p ≫ D.ι) Δ[n + 1] G).property
  refine ⟨(simplicialOvercategoryHomEquiv p Δ[n + 1]).symm ⟨E', hE'r⟩, ?_⟩
  apply (simplicialOvercategoryHomEquiv p _).injective
  apply Subtype.ext
  apply (cancel_mono D.ι).1
  rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, Category.assoc, hE',
    ← simplicialOvercategoryHomEquiv_postcomp, ← hG, simplicialOvercategoryHomEquiv_naturality]

/-- Let `g` and `d` be limit cones in `Y` over the same diagram. If a map `F : Y ⟶ C` to an
∞-category carries `d` to a limit cone, it carries `g` to a limit cone. -/
theorem isLimitDiagram_comp_of_isLimitDiagram_comp {K Y C : SSet.{u}} [C.Quasicategory]
    (F : Y ⟶ C) {g d : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ Y}
    (hgd : simplicialJoinInr _ _ ≫ g = simplicialJoinInr _ _ ≫ d)
    (hg : IsLimitDiagram g) (hd : IsLimitDiagram d) (hdF : IsLimitDiagram (d ≫ F)) :
    IsLimitDiagram (g ≫ F) := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ d
  let Φ := simplicialOvercategoryPostcomp p F
  let cg := (simplicialOvercategoryVertexEquiv p).symm ⟨g, hgd⟩
  let cd := (simplicialOvercategoryVertexEquiv p).symm ⟨d, rfl⟩
  have key (c : (simplicialOvercategory p) _⦋0⦌) :
      IsFinal (simplicialOvercategory (p ≫ F)) (Φ.app (op ⦋0⦌) c) ↔
        IsLimitDiagram ((simplicialOvercategoryVertexEquiv p c).val ≫ F) := by
    rw [← simplicialOvercategoryVertexEquiv_postcomp]
    exact isInfinityLimit_iff_isLimitDiagram _ _
  have hcg : IsFinal (simplicialOvercategory p) cg :=
    (isLimitDiagram_iff_isFinal_vertex p g hgd).1 hg
  have hcd : IsFinal (simplicialOvercategory p) cd :=
    (isLimitDiagram_iff_isFinal_vertex p d rfl).1 hd
  obtain ⟨tg⟩ := (SimplicialMap.isHFinal_of_isFinal hcg).isTerminal_homotopyCategory
  obtain ⟨td⟩ := (SimplicialMap.isHFinal_of_isFinal hcd).isTerminal_homotopyCategory
  let e : SSet.HomotopyCategory.mk (Φ.app (op ⦋0⦌) cg) ≅
      SSet.HomotopyCategory.mk (Φ.app (op ⦋0⦌) cd) :=
    eqToIso (SSet.mapHomotopyCategory_obj_mk Φ cg).symm ≪≫
      (SSet.mapHomotopyCategory Φ).mapIso (tg.uniqueUpToIso td) ≪≫
        eqToIso (SSet.mapHomotopyCategory_obj_mk Φ cd)
  have : (simplicialOvercategory (p ≫ F)).Quasicategory := quasicategory_simplicialOvercategory _
  have hFd : IsFinal _ (Φ.app (op ⦋0⦌) cd) :=
    (key cd).2 (by rw [Equiv.apply_symm_apply]; exact hdF)
  have hFg := (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e).2
    ((SimplicialMap.isHFinal_iff_isFinal _).2 hFd)
  have h := (key cg).1 ((SimplicialMap.isHFinal_iff_isFinal _).1 hFg)
  rwa [Equiv.apply_symm_apply] at h

/-- The full subcategory of `C` spanned by `P` is stable under finite products: every finite family
of its objects has a product in `C` whose cone point lies in the full subcategory. -/
@[expose] def IsStableUnderFiniteProductDiagrams {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) : Prop :=
  ∀ (A : Type u) [Finite A] (p : nerve (Discrete A) ⟶ C),
    SSet.Subcomplex.range p ≤ fullSubcategory C P →
      ∃ g : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C,
        simplicialJoinInr _ _ ≫ g = p ∧ IsProductDiagram g ∧
          P (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ g)))

/-- If `C` admits finite products and every product diagram in `C` of a finite family of objects
of the full subcategory has its cone point there, then the full subcategory is stable under finite
products. -/
theorem isStableUnderFiniteProductDiagrams_of_admitsFiniteProducts {C : SSet.{u}}
    (hC : AdmitsFiniteProducts C) {P : ObjectProperty C.HomotopyCategory}
    (hP : ∀ (A : Type u) [Finite A]
      (g : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C), IsProductDiagram g →
        SSet.Subcomplex.range (simplicialJoinInr _ _ ≫ g) ≤ fullSubcategory C P →
          P (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ g)))) :
    IsStableUnderFiniteProductDiagrams P := by
  intro A _ p hp
  obtain ⟨g, hg, hgl⟩ := hC A p
  exact ⟨g, hg, hgl, hP A g hgl (by rw [hg]; exact hp)⟩

/-- The inclusion of a full subcategory stable under finite products into an ∞-category preserves
finite products. -/
theorem preservesFiniteProductDiagrams_fullSubcategory_ι {C : SSet.{u}} [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory} (hP : IsStableUnderFiniteProductDiagrams P) :
    PreservesFiniteProductDiagrams (fullSubcategory C P).ι := by
  intro A _ g hg
  let D := fullSubcategory C P
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete A)) ≫ g
  have hpD : SSet.Subcomplex.range (p ≫ D.ι) ≤ D := by
    rintro k _ ⟨x, rfl⟩
    exact (p.app k x).property
  obtain ⟨d, hd, hdl, hapex⟩ := hP A (p ≫ D.ι) hpD
  have hr : SSet.Subcomplex.range d ≤ D := by
    refine simplicialJoin_range_le_fullSubcategory P d ?_ (by rw [hd]; exact hpD)
    refine range_le_fullSubcategory_of_vertices P _ fun x ↦ ?_
    have hx : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
      apply stdSimplex.ext
      intro t
      exact Subsingleton.elim (α := Fin 1) _ _
    rw [hx, ← SSet.yonedaEquiv_comp, Category.id_comp]
    exact hapex
  let d' := SSet.Subcomplex.lift d hr
  have hd' : d' ≫ D.ι = d := SSet.Subcomplex.lift_ι _ _
  have hd'l : IsLimitDiagram d' := isLimitDiagram_of_fullSubcategory P d' (by rw [hd']; exact hdl)
  have hgd : simplicialJoinInr _ _ ≫ g = simplicialJoinInr _ _ ≫ d' := by
    apply (cancel_mono D.ι).1
    rw [Category.assoc, Category.assoc, hd', hd]
    rfl
  exact isLimitDiagram_comp_of_isLimitDiagram_comp D.ι hgd hg hd'l (by rw [hd']; exact hdl)

end

end HigherToposTheory
