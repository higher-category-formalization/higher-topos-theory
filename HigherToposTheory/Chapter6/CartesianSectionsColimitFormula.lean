module

public import HigherToposTheory.Chapter6.ToposFibrations

import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionUnitInitial
import HigherToposTheory.Chapter5.FixedSourceColimits
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.RelativeUndercategorySections
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Every Cartesian section is a colimit of induced sections

Let `p : X ⟶ S` be a Cartesian fibration, `C` the ∞-category of Cartesian sections of `p`, and
suppose that for every vertex `s` of `S` the evaluation `ev_s : C ⟶ X_s` has a left adjoint `L s`.
We prove HTT Lemma 6.3.3.7: the identity functor of `C` is the colimit in `Fun(C, C)` of a diagram
`S ⟶ Fun(C, C)` with values `L s ∘ ev_s`. The lemma is stated there for a presentable fibration;
only the Cartesian fibration and the left adjoints are used.

## Main declarations

- `exists_isColimitDiagram_id_cartesianSections`: HTT Lemma 6.3.3.7.
- `exists_isColimitDiagram_family_cartesianSections`: more generally, every map `w : W ⟶ C` is the
  colimit in `Fun(W, C)` of a diagram with values `L s ∘ ev_s ∘ w`.
- `exists_isColimitDiagram_vertex_cartesianSections`: every Cartesian section `x` is the colimit of
  a diagram `S ⟶ C` with values equivalent to `L s (x(s))`.

## Proof

The proof in HTT extends `p` to a fibration over the cone of `S` by Theorem 5.5.3.18. We argue
without the extension. Over `B = S × W` consider the fibration `E` whose fibre over `(s, k)` is the
∞-category of Cartesian sections `y` with a morphism `w(k)(s) ⟶ y(s)`. It is a Cartesian fibration,
and the unit of `L s ⊣ ev_s` gives an initial object `L s (w(k)(s))` of each fibre. So there is a
section of `E` with initial values, which is an initial object of the ∞-category of sections. Its
component `θ : S × W ⟶ C` is the diagram of the theorem: that the sections have the universal
property of an initial object means that maps from `θ` to a functor `S × W ⟶ C` are families of
maps from `w(k)(s)`, and for a constant family `W ⟶ C` the latter are the maps from `w`, since
Cartesian sections form a full subcategory of the ∞-category of sections.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories (IsInitial sectionSpace sectionSpaceHomEquiv
  sectionSpaceHomEquiv_comp_parameter)
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {X S : SSet.{u}} (p : X ⟶ S)

/-! ### The universal Cartesian section -/

private def universalSection : S ⊗ (cartesianSections p : SSet.{u}) ⟶ X :=
  (sectionSpaceHomEquiv p (𝟙 S) _ (cartesianSections p).ι).val

private theorem universalSection_over : universalSection p ≫ p = fst _ _ :=
  (sectionSpaceHomEquiv p (𝟙 S) _ (cartesianSections p).ι).property.trans (Category.comp_id _)

private theorem whiskerLeft_universalSection {K : SSet.{u}}
    (t : K ⟶ (cartesianSections p : SSet.{u})) :
    S ◁ t ≫ universalSection p =
      (sectionSpaceHomEquiv p (𝟙 S) K (t ≫ (cartesianSections p).ι)).val :=
  (sectionSpaceHomEquiv_comp_parameter _ _ _ _).symm

private theorem hom_ext_universalSection {K : SSet.{u}}
    {t t' : K ⟶ (cartesianSections p : SSet.{u})}
    (h : S ◁ t ≫ universalSection p = S ◁ t' ≫ universalSection p) : t = t' := by
  rw [whiskerLeft_universalSection, whiskerLeft_universalSection] at h
  exact (cancel_mono (cartesianSections p).ι).1
    ((sectionSpaceHomEquiv p (𝟙 S) K).injective (Subtype.ext h))

private theorem evaluation_fst (s : S _⦋0⦌) :
    cartesianSectionsEvaluation p s ≫ pullback.fst _ _ =
      lift (SSet.const s) (𝟙 _) ≫ universalSection p := by
  rw [cartesianSectionsEvaluation, Category.assoc]
  exact comp_strictFiberSectionEvaluation_fst p s _

private theorem vertex_section {K : SSet.{u}} (f : K ⟶ sectionSpace p (𝟙 S)) (v : K _⦋0⦌)
    (ε : (Δ[1] : SSet.{u}) ⟶ S) :
    ε ≫ (strictSectionVertexEquiv p (𝟙 S) (f.app (op ⦋0⦌) v)).val =
      lift ε (SSet.const v) ≫ (sectionSpaceHomEquiv p (𝟙 S) K f).val := by
  rw [strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq, ← Category.assoc,
    ← Category.assoc]
  congr 1

private theorem isCartesianEdge_universalSection (ε : (Δ[1] : SSet.{u}) ⟶ S)
    (c : (cartesianSections p : SSet.{u}) _⦋0⦌) :
    IsCartesianEdge p (lift ε (SSet.const c) ≫ universalSection p) := by
  rw [universalSection, ← vertex_section]
  exact (mem_cartesianSections_vertex p _).1 c.property ε

private theorem exists_classifying {K : SSet.{u}} (f : S ⊗ K ⟶ X) (hf : f ≫ p = fst _ _)
    (h : ∀ (v : K _⦋0⦌) (ε : (Δ[1] : SSet.{u}) ⟶ S),
      IsCartesianEdge p (lift ε (SSet.const v) ≫ f)) :
    ∃ t : K ⟶ (cartesianSections p : SSet.{u}), S ◁ t ≫ universalSection p = f := by
  let f' := (sectionSpaceHomEquiv p (𝟙 S) K).symm ⟨f, hf.trans (Category.comp_id _).symm⟩
  have hf' : (sectionSpaceHomEquiv p (𝟙 S) K f').val = f :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hr : SSet.Subcomplex.range f' ≤ cartesianSections p := by
    rw [range_le_cartesianSections_iff]
    intro v ε
    rw [vertex_section, hf']
    exact h v ε
  refine ⟨SSet.Subcomplex.lift f' hr, ?_⟩
  rw [whiskerLeft_universalSection, SSet.Subcomplex.lift_ι, hf']

/-! ### The families attached to a map to the Cartesian sections -/

variable {W : SSet.{u}} (w : W ⟶ (cartesianSections p : SSet.{u}))

private abbrev firstFamily : S ⊗ W ⟶ X := S ◁ w ≫ universalSection p

private theorem firstFamily_over : firstFamily p w ≫ p = fst _ _ := by
  rw [Category.assoc, universalSection_over, CartesianMonoidalCategory.whiskerLeft_fst]

private theorem lift_firstFamily {K : SSet.{u}} (x : K ⟶ S) (k : K ⟶ W) :
    lift x k ≫ firstFamily p w = lift x (k ≫ w) ≫ universalSection p :=
  CartesianMonoidalCategory.lift_whiskerLeft_assoc _ _ _ _

variable (W) in
private abbrev secondFamily : (S ⊗ W) ⊗ (cartesianSections p : SSet.{u}) ⟶ X :=
  fst _ _ ▷ _ ≫ universalSection p

private theorem secondFamily_over : secondFamily p W ≫ p = fst _ _ ≫ fst _ _ := by
  rw [Category.assoc, universalSection_over, CartesianMonoidalCategory.whiskerRight_fst]

private theorem lift_secondFamily {K : SSet.{u}} (x : K ⟶ S ⊗ W)
    (t : K ⟶ (cartesianSections p : SSet.{u})) :
    lift x t ≫ secondFamily p W = lift (x ≫ fst _ _) t ≫ universalSection p := by
  rw [← Category.assoc]
  congr 1

/-- The relative undercategory attached to `w`. Its fibre over `(s, k)` is the ∞-category of
Cartesian sections `y` with a morphism `w(k)(s) ⟶ y(s)`. -/
private abbrev Undercategory : SSet.{u} :=
  relativeUndercategory p (fst _ _) (firstFamily p w) (secondFamily p W)

private abbrev projection : Undercategory p w ⟶ S ⊗ W :=
  relativeUndercategoryProjection p (fst _ _) (firstFamily p w) (secondFamily p W)

/-- The Cartesian section underlying a map to the relative undercategory. -/
private abbrev target {K : SSet.{u}} (f : K ⟶ Undercategory p w) :
    K ⟶ (cartesianSections p : SSet.{u}) :=
  (relativeUndercategoryEquiv _ _ _ _ _ f).target

private theorem isCartesianFibration_projection [(cartesianSections p : SSet.{u}).Quasicategory]
    (hp : IsCartesianFibration p) : IsCartesianFibration (projection p w) := by
  refine isCartesianFibration_relativeUndercategoryProjection hp (firstFamily_over p w)
    (secondFamily_over p) fun ε t ↦ ?_
  rw [lift_secondFamily]
  exact isCartesianEdge_universalSection p _ t

/-- The section of the relative undercategory over `{s} × W` given by the unit of the adjunction
`L ⊣ ev_s`; its values are initial in the fibres. -/
private theorem exists_unitSection [(cartesianSections p : SSet.{u}).Quasicategory]
    (hp : IsCartesianFibration p) (s : S _⦋0⦌)
    {L : pullback p (SSet.const (X := (Δ[0] : SSet.{u})) s) ⟶ (cartesianSections p : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (cartesianSectionsEvaluation p s)) :
    ∃ τ : W ⟶ Undercategory p w, τ ≫ projection p w = lift (SSet.const s) (𝟙 _) ∧
      target p w τ = w ≫ cartesianSectionsEvaluation p s ≫ L ∧
      ∀ k, IsFiberInitial (projection p w) (τ.app (op ⦋0⦌) k) := by
  have : InnerFibration p := hp.innerFibration
  have : (pullback p (SSet.const (X := (Δ[0] : SSet.{u})) s)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p (SSet.const (X := (Δ[0] : SSet.{u})) s))
  let ev := cartesianSectionsEvaluation p s
  obtain ⟨η, h₀, h₁, hη⟩ := hL.exists_unit_isInitial
  have hev {K : SSet.{u}} (t : K ⟶ (cartesianSections p : SSet.{u})) :
      t ≫ ev ≫ pullback.fst _ _ = lift (SSet.const s) t ≫ universalSection p := by
    rw [evaluation_fst, CartesianMonoidalCategory.comp_lift_assoc, SSet.comp_const,
      Category.comp_id]
  let D : RelativeUndercategoryData p (fst _ _) (firstFamily p w) (secondFamily p W) W :=
    { base := lift (SSet.const s) (𝟙 _)
      target := w ≫ ev ≫ L
      hom := (w ≫ ev) ▷ Δ[1] ≫ η ≫ pullback.fst _ _
      over := by
        rw [Category.assoc, Category.assoc, pullback.condition,
          CartesianMonoidalCategory.lift_fst, SSet.comp_const]
        rw [← Category.assoc, SSet.comp_const, SSet.comp_const]
      zero := by
        rw [SSet.ι₀_comp_assoc, ← Category.assoc SSet.ι₀, h₀, Category.id_comp, Category.assoc, hev,
          lift_firstFamily, Category.id_comp]
      one := by
        rw [SSet.ι₁_comp_assoc, ← Category.assoc SSet.ι₁, h₁, lift_secondFamily,
          CartesianMonoidalCategory.lift_fst, ← hev]
        simp only [Category.assoc]
        rfl }
  let τ : W ⟶ Undercategory p w := (relativeUndercategoryEquiv _ _ _ _ _).symm D
  have hτ : relativeUndercategoryEquiv _ _ _ _ _ τ = D := Equiv.apply_symm_apply _ _
  have hτ' : τ ≫ projection p w = lift (SSet.const s) (𝟙 _) :=
    relativeUndercategoryEquiv_symm_projection _ _ _ _ _
  refine ⟨τ, hτ', by rw [target, hτ], fun k ↦ ?_⟩
  let k' : (Δ[0] : SSet.{u}) ⟶ W := SSet.const k
  have hk : τ.app (op ⦋0⦌) k = SSet.yonedaEquiv (k' ≫ τ) := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  let β : (S ⊗ W) _⦋0⦌ := (s, k)
  have hβ : (SSet.const β : (Δ[0] : SSet.{u}) ⟶ _) = lift (SSet.const s) k' := rfl
  rw [hk]
  refine isFiberInitial_relativeUndercategoryProjection (β := β) (s := s) rfl (k' ≫ w ≫ ev) ?_ ev ?_
    _ (hη (k' ≫ w ≫ ev)) _ ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, ← Category.assoc, hev, hβ, lift_firstFamily]
  · rw [evaluation_fst, lift_secondFamily, SSet.const_comp]
    rfl
  · rw [Category.assoc, hτ', hβ, CartesianMonoidalCategory.comp_lift, SSet.comp_const,
      Category.comp_id]
  · rw [relativeUndercategoryEquiv_precomp, hτ, fixedSourceCommaEquiv_lift]
    change k' ≫ w ≫ ev ≫ L = (k' ≫ w ≫ ev) ≫ L
    simp only [Category.assoc]
  · rw [relativeUndercategoryEquiv_precomp, hτ, fixedSourceCommaEquiv_lift]
    change k' ▷ Δ[1] ≫ (w ≫ ev) ▷ Δ[1] ≫ η ≫ _ = ((k' ≫ w ≫ ev) ▷ Δ[1] ≫ η) ≫ _
    rw [comp_whiskerRight k' (w ≫ ev), Category.assoc, Category.assoc]

private theorem rlp_ihom_map (A : SSet.{u}) {Y Z : SSet.{u}} {f : Y ⟶ Z}
    (hf : (monomorphisms SSet.{u}).rlp f) : (monomorphisms SSet.{u}).rlp ((ihom A).map f) := by
  intro K L i hi
  have : Mono i := hi
  apply ((ihom.adjunction A).hasLiftingProperty_iff i f).1
  exact hf _ ((tensorLeft A).map_mono i)

private theorem areHomotopic_of_comp_trivialFibration {K Y Z : SSet.{u}} {r : Y ⟶ Z}
    (hr : trivialKanFibrations r) {f g : K ⟶ Y} (h : f ≫ r = g ≫ r) : AreHomotopic f g := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr
  rw [areHomotopic_iff_functionSpaceIsoClass_eq]
  refine (SSet.bijective_hoIsoClasses_of_rlp_monomorphisms
    (rlp_ihom_map K hr)).1 ?_
  rw [SSet.post_functionSpaceIsoClass, SSet.post_functionSpaceIsoClass, h]

private theorem exists_factor_fiberInitial {Y B K : SSet.{u}} (q : Y ⟶ B) (f : K ⟶ Y)
    (h : ∀ k : K _⦋0⦌, IsFiberInitial q (f.app (op ⦋0⦌) k)) :
    ∃ f' : K ⟶ (fiberInitialSubcomplex q : SSet.{u}), f' ≫ (fiberInitialSubcomplex q).ι = f :=
  ⟨SSet.Subcomplex.lift f (range_le_fullSubcategory_of_vertices _ f h), SSet.Subcomplex.lift_ι _ _⟩

/-- There is a section of the relative undercategory whose values are initial in the fibres, and
its target component over `{s} × W` is homotopic to `w ≫ ev_s ≫ L s`. -/
private theorem exists_fiberInitialSection [(cartesianSections p : SSet.{u}).Quasicategory]
    (hp : IsCartesianFibration p)
    (L : ∀ s : S _⦋0⦌,
      pullback p (SSet.const (X := (Δ[0] : SSet.{u})) s) ⟶ (cartesianSections p : SSet.{u}))
    (hL : ∀ s, IsQuasicategoryLeftAdjoint (L s) (cartesianSectionsEvaluation p s)) :
    ∃ q : S ⊗ W ⟶ Undercategory p w, q ≫ projection p w = 𝟙 _ ∧
      (∀ β, IsFiberInitial (projection p w) (q.app (op ⦋0⦌) β)) ∧
      ∀ s, AreHomotopic (lift (SSet.const s) (𝟙 _) ≫ target p w q)
        (w ≫ cartesianSectionsEvaluation p s ≫ L s) := by
  let π := projection p w
  let Z := fiberInitialSubcomplex π
  have hπ : IsCartesianFibration π := isCartesianFibration_projection p w hp
  choose τ hτ hτL hτi using fun s ↦ exists_unitSection p w hp s (hL s)
  have hZ : trivialKanFibrations (fiberInitialProjection π) := by
    refine hπ.trivialKanFibrations_fiberInitialProjection ?_
    rintro ⟨s, k⟩
    have h := hτi s k
    have hb : π.app (op ⦋0⦌) ((τ s).app (op ⦋0⦌) k) = (s, k) := by
      rw [← NatTrans.comp_app_apply, hτ s]
      refine Prod.ext ?_ rfl
      change (SSet.const s : W ⟶ S).app (op ⦋0⦌) k = s
      simp
    rw [isFiberInitial_iff _ hb] at h
    have : InnerFibration π := hπ.innerFibration
    have : (pullback π (SSet.const (X := (Δ[0] : SSet.{u})) (s, k))).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd π (SSet.const (X := (Δ[0] : SSet.{u})) (s, k)))
    exact ⟨_, (SimplicialMap.isHInitial_iff_isInitial _).2 h⟩
  obtain ⟨q₀, hq₀⟩ := exists_section_of_trivialKanFibrations hZ
  refine ⟨q₀ ≫ Z.ι, (Category.assoc _ _ _).trans hq₀,
    fun β ↦ (mem_fiberInitialSubcomplex_zero π _).1 (q₀.app (op ⦋0⦌) β).property, fun s ↦ ?_⟩
  obtain ⟨τ', hτ'⟩ := exists_factor_fiberInitial π (τ s) (hτi s)
  have h : AreHomotopic (lift (SSet.const s) (𝟙 _) ≫ q₀) τ' := by
    apply areHomotopic_of_comp_trivialFibration hZ
    rw [Category.assoc, hq₀, Category.comp_id, fiberInitialProjection, ← Category.assoc, hτ']
    exact (hτ s).symm
  have ht {K : SSet.{u}} (f : K ⟶ Undercategory p w) : target p w f = f ≫ target p w (𝟙 _) := by
    conv_lhs => rw [target, ← Category.comp_id f, relativeUndercategoryEquiv_precomp]
    rfl
  have h' := h.comp_right (Z.ι ≫ target p w (𝟙 _))
  rw [ht, ← hτL, ht (τ s), ← hτ']
  simpa only [Category.assoc] using h'

/-! ### The inclusion of the constant families -/

private abbrev diagonal (S W C : SSet.{u}) : (ihom W).obj C ⟶ (ihom (S ⊗ W)).obj C :=
  (pre (snd S W)).app C

variable (W) in
/-- The map from `Fun(W, C)` to the sections of `p` over `S × W`. -/
private abbrev familyMap : (ihom W).obj (cartesianSections p : SSet.{u}) ⟶
    sectionSpace p (fst S W) :=
  diagonal S W _ ≫ sectionSpaceFamily p (fst _ _) (secondFamily p W) (secondFamily_over p)

private theorem comp_familyMap {K : SSet.{u}}
    (t : K ⟶ (ihom W).obj (cartesianSections p : SSet.{u})) :
    (sectionSpaceHomEquiv p (fst _ _) K (t ≫ familyMap p W)).val =
      (α_ _ _ _).hom ≫ S ◁ uncurry t ≫ universalSection p := by
  rw [← Category.assoc, sectionSpaceHomEquiv_comp_sectionSpaceFamily, lift_secondFamily,
    ← Category.assoc]
  congr 1

private theorem mono_familyMap : Mono (familyMap p W) := by
  refine ⟨fun {K} t t' h ↦ uncurry_injective (hom_ext_universalSection p ?_)⟩
  apply (cancel_epi (α_ _ _ _).hom).1
  rw [← comp_familyMap, ← comp_familyMap, h]

private theorem full_familyMap {K : SSet.{u}}
    (a b : K ⟶ (ihom W).obj (cartesianSections p : SSet.{u}))
    (h : K ⊗ (Δ[1] : SSet.{u}) ⟶ sectionSpace p (fst S W))
    (h₀ : SSet.ι₀ ≫ h = a ≫ familyMap p W) (h₁ : SSet.ι₁ ≫ h = b ≫ familyMap p W) :
    ∃ H : K ⊗ Δ[1] ⟶ (ihom W).obj (cartesianSections p : SSet.{u}), H ≫ familyMap p W = h := by
  let f := (α_ _ _ _).inv ≫ (sectionSpaceHomEquiv p (fst _ _) _ h).val
  have hf : f ≫ p = fst _ _ := by
    rw [Category.assoc, (sectionSpaceHomEquiv p (fst _ _) _ h).property,
      CartesianMonoidalCategory.associator_inv_fst_fst]
  have key {t : K ⟶ (ihom W).obj (cartesianSections p : SSet.{u})}
      {j : K ⟶ K ⊗ (Δ[1] : SSet.{u})} (hj : j ≫ h = t ≫ familyMap p W) :
      S ◁ (_ ◁ j) ≫ f = S ◁ uncurry t ≫ universalSection p := by
    apply (cancel_epi (α_ _ _ _).hom).1
    rw [← comp_familyMap, ← hj, sectionSpaceHomEquiv_comp_parameter, ← Category.assoc,
      ← Category.assoc]
    congr 1
  have hcart {t : K ⟶ (ihom W).obj (cartesianSections p : SSet.{u})}
      {j : K ⟶ K ⊗ (Δ[1] : SSet.{u})} (hj : j ≫ h = t ≫ familyMap p W)
      (v : (W ⊗ K) _⦋0⦌) (ε : (Δ[1] : SSet.{u}) ⟶ S) :
      IsCartesianEdge p (lift ε (SSet.const ((_ ◁ j).app (op ⦋0⦌) v)) ≫ f) := by
    have h₁ : lift ε (SSet.const ((_ ◁ j).app (op ⦋0⦌) v)) ≫ f =
        lift ε (SSet.const ((uncurry t).app (op ⦋0⦌) v)) ≫ universalSection p := by
      rw [← SSet.const_comp, ← SSet.const_comp, ← CartesianMonoidalCategory.lift_whiskerLeft_assoc,
        key hj, CartesianMonoidalCategory.lift_whiskerLeft_assoc]
    rw [h₁]
    exact isCartesianEdge_universalSection p ε _
  obtain ⟨H, hH⟩ := exists_classifying p f hf (by
    rintro ⟨c, k, i⟩ ε
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · exact hcart h₀ (c, k) ε
    · exact hcart h₁ (c, k) ε)
  refine ⟨curry H, ?_⟩
  apply sectionSpace_hom_ext
  rw [comp_familyMap, uncurry_curry, hH, Iso.hom_inv_id_assoc]

/-! ### The colimit formula -/

private theorem functionSpaceVertexEquiv_eq_curry {A D : SSet.{u}} (f : A ⟶ D) :
    functionSpaceVertexEquiv A D f = SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u}) ≫ f)) := by
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id, curry', ← curry_natural_left,
    CartesianMonoidalCategory.rightUnitor_hom, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

private theorem parametrizedDiagram_vertex {K W D : SSet.{u}} (θ : K ⊗ W ⟶ D) (k : K _⦋0⦌) :
    (functionSpaceVertexEquiv W D).symm ((parametrizedDiagram θ).app (op ⦋0⦌) k) =
      lift (SSet.const k) (𝟙 W) ≫ θ := by
  rw [Equiv.symm_apply_eq, functionSpaceVertexEquiv_eq_curry]
  have h : (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ≫ parametrizedDiagram θ =
      curry (fst W Δ[0] ≫ lift (SSet.const k) (𝟙 W) ≫ θ) := by
    rw [parametrizedDiagram, ← curry_natural_left, ← Category.assoc, ← Category.assoc]
    congr 1
  rw [← h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

/-- **The colimit formula for families of Cartesian sections.** Let `p : X ⟶ S` be a Cartesian
fibration, `C` the ∞-category of Cartesian sections of `p`, and suppose that for every vertex `s` of
`S` the evaluation `ev_s : C ⟶ X_s` has a left adjoint `L s`. Then every map `w : W ⟶ C` is the
colimit, in `Fun(W, C)`, of a diagram `S ⟶ Fun(W, C)` with values `L s ∘ ev_s ∘ w`. -/
theorem exists_isColimitDiagram_family_cartesianSections (hp : IsCartesianFibration p)
    (L : ∀ s : S _⦋0⦌,
      pullback p (SSet.const (X := (Δ[0] : SSet.{u})) s) ⟶ (cartesianSections p : SSet.{u}))
    (hL : ∀ s, IsQuasicategoryLeftAdjoint (L s) (cartesianSectionsEvaluation p s))
    {W : SSet.{u}} (w : W ⟶ (cartesianSections p : SSet.{u})) :
    ∃ c : simplicialJoin S (Δ[0] : SSet.{u}) ⟶ (ihom W).obj (cartesianSections p : SSet.{u}),
      IsColimitDiagram c ∧
      SSet.yonedaEquiv (simplicialJoinInr S Δ[0] ≫ c) = functionSpaceVertexEquiv _ _ w ∧
      ∀ s : S _⦋0⦌, AreHomotopic
        ((functionSpaceVertexEquiv _ _).symm ((simplicialJoinInl S Δ[0] ≫ c).app (op ⦋0⦌) s))
        (w ≫ cartesianSectionsEvaluation p s ≫ L s) := by
  have : InnerFibration p := hp.innerFibration
  have : (sectionSpace p (𝟙 S)).Quasicategory := quasicategory_sectionSpace_of_innerFibration p _
  have : (sectionSpace p (fst S W)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration p _
  let C := (cartesianSections p : SSet.{u})
  obtain ⟨q, hq, hqi, hqL⟩ := exists_fiberInitialSection p w hp L hL
  obtain ⟨σ, hσ, hσθ⟩ := exists_isInitial_fixedSourceComma_sectionSpace (firstFamily_over p w)
    (secondFamily_over p) (isCartesianFibration_projection p w hp) q hq hqi
  let y : (Δ[0] : SSet.{u}) ⟶ (ihom W).obj C := curry (fst _ _ ≫ w)
  have hx : SSet.const (sectionSpacePoint p (fst S W) (firstFamily p w) (firstFamily_over p w)) =
      y ≫ familyMap p W := by
    apply sectionSpace_hom_ext
    rw [sectionSpaceHomEquiv_const_sectionSpacePoint, comp_familyMap, uncurry_curry,
      ← Category.assoc, ← Category.assoc]
    congr 1
  obtain ⟨z, hz, hzy⟩ := exists_isInitial_fixedSourceComma_of_factorization (diagonal S W C)
    (sectionSpaceFamily p (fst _ _) (secondFamily p W) (secondFamily_over p)) (mono_familyMap p)
    (full_familyMap p) y hx σ hσ
  obtain ⟨c, hc, hcl, hcr⟩ : ∃ c : simplicialJoin S (Δ[0] : SSet.{u}) ⟶ (ihom W).obj C,
      IsColimitDiagram c ∧ simplicialJoinInl S Δ[0] ≫ c = parametrizedDiagram (target p w q) ∧
        simplicialJoinInr S Δ[0] ≫ c = y := by
    revert z
    rw [hσθ]
    intro z hz hzy
    rw [← hzy]
    exact exists_isColimitDiagram_parametrizedDiagram _ z hz
  refine ⟨c, hc, by rw [hcr, functionSpaceVertexEquiv_eq_curry], fun s ↦ ?_⟩
  rw [hcl, parametrizedDiagram_vertex]
  exact hqL s

/-- **HTT, Lemma 6.3.3.7.** Let `p : X ⟶ S` be a Cartesian fibration, `C` the ∞-category of
Cartesian sections of `p`, and suppose that for every vertex `s` of `S` the evaluation
`ev_s : C ⟶ X_s` has a left adjoint `L s`. Then there is a diagram `S ⟶ Fun(C, C)` with values
`L s ∘ ev_s` whose colimit is the identity functor of `C`. -/
theorem exists_isColimitDiagram_id_cartesianSections (hp : IsCartesianFibration p)
    (L : ∀ s : S _⦋0⦌,
      pullback p (SSet.const (X := (Δ[0] : SSet.{u})) s) ⟶ (cartesianSections p : SSet.{u}))
    (hL : ∀ s, IsQuasicategoryLeftAdjoint (L s) (cartesianSectionsEvaluation p s)) :
    ∃ c : simplicialJoin S (Δ[0] : SSet.{u}) ⟶
        (ihom (cartesianSections p : SSet.{u})).obj (cartesianSections p : SSet.{u}),
      IsColimitDiagram c ∧
      SSet.yonedaEquiv (simplicialJoinInr S Δ[0] ≫ c) = functionSpaceVertexEquiv _ _ (𝟙 _) ∧
      ∀ s : S _⦋0⦌, AreHomotopic
        ((functionSpaceVertexEquiv _ _).symm ((simplicialJoinInl S Δ[0] ≫ c).app (op ⦋0⦌) s))
        (cartesianSectionsEvaluation p s ≫ L s) := by
  simpa only [Category.id_comp] using
    exists_isColimitDiagram_family_cartesianSections p hp L hL (𝟙 _)

/-- The evaluation `Fun(Δ⁰, D) ⟶ D` is an isomorphism. -/
private theorem isIso_pointEvaluation (D : SSet.{u}) :
    IsIso (evalAtVertex (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) D) := by
  have h {K : SSet.{u}} (t : K ⟶ (ihom Δ[0]).obj D) :
      snd _ _ ≫ t ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D = uncurry t := by
    rw [comp_evalAtVertex, ← Category.assoc]
    refine Eq.trans (congrArg (· ≫ uncurry t) ?_) (Category.id_comp _)
    exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  refine ⟨curry (snd _ _), uncurry_injective ?_, ?_⟩
  · rw [uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
      ← h, Category.id_comp]
  · rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd]

/-- **The pointwise colimit formula.** In the situation of
`exists_isColimitDiagram_id_cartesianSections`, every Cartesian section `x` of `p` is the colimit of
a diagram `S ⟶ C` whose value at `s` is equivalent to `L s (x(s))`. -/
theorem exists_isColimitDiagram_vertex_cartesianSections (hp : IsCartesianFibration p)
    (L : ∀ s : S _⦋0⦌,
      pullback p (SSet.const (X := (Δ[0] : SSet.{u})) s) ⟶ (cartesianSections p : SSet.{u}))
    (hL : ∀ s, IsQuasicategoryLeftAdjoint (L s) (cartesianSectionsEvaluation p s))
    (x : (cartesianSections p : SSet.{u}) _⦋0⦌) :
    ∃ c : simplicialJoin S (Δ[0] : SSet.{u}) ⟶ (cartesianSections p : SSet.{u}),
      IsColimitDiagram c ∧ SSet.yonedaEquiv (simplicialJoinInr S Δ[0] ≫ c) = x ∧
      ∀ s : S _⦋0⦌, Nonempty
        (HomotopyCategory.mk ((simplicialJoinInl S Δ[0] ≫ c).app (op ⦋0⦌) s) ≅
          HomotopyCategory.mk ((L s).app (op ⦋0⦌)
            ((cartesianSectionsEvaluation p s).app (op ⦋0⦌) x))) := by
  have : InnerFibration p := hp.innerFibration
  have : (sectionSpace p (𝟙 S)).Quasicategory := quasicategory_sectionSpace_of_innerFibration p _
  obtain ⟨c, hc, hcr, hcl⟩ := exists_isColimitDiagram_family_cartesianSections p hp L hL
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _)
  let e := evalAtVertex (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)
    (cartesianSections p : SSet.{u})
  have : IsIso e := isIso_pointEvaluation _
  have hx : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ (cartesianSections p : SSet.{u})).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = x := by simp
  refine ⟨c ≫ e, (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso e) c).2 hc, ?_, fun s ↦ ?_⟩
  · rw [← Category.assoc, SSet.yonedaEquiv_comp, hcr, evalAtVertex_app_functionSpaceVertexEquiv, hx]
  · obtain ⟨i⟩ := (hcl s).nonempty_iso_app (stdSimplex.obj₀Equiv.symm 0)
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply] at i
    refine ⟨i ≪≫ eqToIso ?_⟩
    exact congrArg (fun y ↦ HomotopyCategory.mk ((L s).app (op ⦋0⦌)
      ((cartesianSectionsEvaluation p s).app (op ⦋0⦌) y))) hx

end

end HigherToposTheory
