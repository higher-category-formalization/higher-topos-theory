module

import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout
import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexUnions
import LeanFormalizations.Quasicategories.JoinInnerAnodyneExtensions
import HigherToposTheory.Chapter1.SimplicialJoin

/-!
Subcomplexes of a join specified independently in both blocks. All constraints
are vacuous on an empty block. The lemmas here support the finite filtration
by physical tails in the relative-cylinder construction.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

namespace JoinRangeCells

universe u

noncomputable section

def range {X Y : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex) :
    (simplicialJoin X Y).Subcomplex :=
  Subcomplex.range (simplicialJoinBifunctor.map (A.ι ×ₘ B.ι))

private def augMem {X : SSet.{u}} (A : X.Subcomplex) {K : AugmentedSimplexCategoryᵒᵖ}
    (x : (terminalAugmentation.obj X).obj K) : Prop :=
  x ∈ Set.range ((terminalAugmentation.map A.ι).app K)

private theorem augMem_of {X : SSet.{u}} (A : X.Subcomplex) (d : SimplexCategory)
    (x : X.obj (op d)) : augMem A (K := op (WithInitial.of d)) x ↔ x ∈ A.obj (op d) := by
  change x ∈ Set.range (Subtype.val : A.obj (op d) → X.obj (op d)) ↔ _
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.prop, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩

private theorem augMem_empty {X : SSet.{u}} (A : X.Subcomplex)
    (x : (terminalAugmentation.obj X).obj (op WithInitial.star)) : augMem A x :=
  by
    change x ∈ Set.range (id : PUnit → PUnit)
    exact ⟨x, rfl⟩

private theorem augMem_top {X : SSet.{u}} {K : AugmentedSimplexCategoryᵒᵖ}
    (x : (terminalAugmentation.obj X).obj K) : augMem ⊤ x := by
  obtain ⟨K⟩ := K
  cases K with
  | star => exact augMem_empty _ _
  | of d => exact (augMem_of _ d x).2 (Set.mem_univ _)

private theorem augMem_mono {X : SSet.{u}} {A B : X.Subcomplex} (h : A ≤ B)
    {K : AugmentedSimplexCategoryᵒᵖ} {x : (terminalAugmentation.obj X).obj K} :
    augMem A x → augMem B x := by
  obtain ⟨K⟩ := K
  cases K with
  | star => exact fun _ ↦ augMem_empty _ _
  | of d =>
    exact fun hx ↦ (augMem_of B d x).2 (h (op d) ((augMem_of A d x).1 hx))

private theorem augMem_inf {X : SSet.{u}} (A B : X.Subcomplex)
    {K : AugmentedSimplexCategoryᵒᵖ} (x : (terminalAugmentation.obj X).obj K) :
    augMem (A ⊓ B) x ↔ augMem A x ∧ augMem B x := by
  obtain ⟨K⟩ := K
  cases K with
  | star =>
    exact ⟨fun _ ↦ ⟨augMem_empty _ _, augMem_empty _ _⟩, fun _ ↦ augMem_empty _ _⟩
  | of d => exact (augMem_of _ d x).trans ((augMem_of A d x).and (augMem_of B d x)).symm

private theorem augMem_sup {X : SSet.{u}} (A B : X.Subcomplex)
    {K : AugmentedSimplexCategoryᵒᵖ} (x : (terminalAugmentation.obj X).obj K) :
    augMem (A ⊔ B) x ↔ augMem A x ∨ augMem B x := by
  obtain ⟨K⟩ := K
  cases K with
  | star =>
    exact ⟨fun _ ↦ Or.inl (augMem_empty _ _), fun _ ↦ augMem_empty _ _⟩
  | of d => exact (augMem_of _ d x).trans ((augMem_of A d x).or (augMem_of B d x)).symm

local notation "ord" d => (WithInitial.of (Opposite.unop d) : AugmentedSimplexCategory)

theorem mem_range_iff {X Y : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex)
    (d : SimplexCategoryᵒᵖ) (c : Fin (d.unop.len + 2)) (p : simplicialJoinCutTerms X Y d c) :
    simplicialJoinDegreeEquiv X Y d ⟨c, p⟩ ∈ (range A B).obj d ↔
      augMem A (K := (joinCutObject (ord d) c).left.1) p.1 ∧
      augMem B (K := (joinCutObject (ord d) c).left.2) p.2 :=
  simplicialJoin_map_mem_range_iff _ _ _ _ _

theorem range_mono {X Y : SSet.{u}} {A A' : X.Subcomplex} {B B' : Y.Subcomplex} (ha : A ≤ A')
    (hb : B ≤ B') : range A B ≤ range A' B' := by
  intro d z hz
  obtain ⟨⟨c, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv X Y d).surjective z
  rw [mem_range_iff] at hz ⊢
  exact ⟨augMem_mono ha hz.1, augMem_mono hb hz.2⟩

theorem range_inf {X Y : SSet.{u}} (A A' : X.Subcomplex) (B B' : Y.Subcomplex) :
    range A B ⊓ range A' B' = range (A ⊓ A') (B ⊓ B') := by
  ext d z
  obtain ⟨⟨c, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv X Y d).surjective z
  simp only [Subfunctor.min_obj, Set.mem_inter_iff, mem_range_iff, augMem_inf]
  tauto

theorem range_sup_left {X Y : SSet.{u}} (A A' : X.Subcomplex) (B : Y.Subcomplex) :
    range A B ⊔ range A' B = range (A ⊔ A') B := by
  ext d z
  obtain ⟨⟨c, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv X Y d).surjective z
  simp only [Subfunctor.max_obj, Set.mem_union, mem_range_iff, augMem_sup]
  tauto

private theorem range_factor_left {X Y : SSet.{u}} (A : X.Subcomplex) :
    range A (⊤ : Y.Subcomplex) = Subcomplex.range (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 Y)) := by
  let e := (Iso.refl (A : SSet.{u})).prod (Subcomplex.topIso Y)
  have h : e.hom ≫ (A.ι ×ₘ 𝟙 Y) = A.ι ×ₘ (⊤ : Y.Subcomplex).ι :=
    Prod.ext (Category.id_comp _) (Category.comp_id _)
  rw [range, ← h, CategoryTheory.Functor.map_comp, Subcomplex.range_comp,
    Subcomplex.range_eq_top (simplicialJoinBifunctor.map e.hom), Subcomplex.image_top]

private theorem range_factor_right {X Y : SSet.{u}} (B : Y.Subcomplex) :
    range (⊤ : X.Subcomplex) B = Subcomplex.range (simplicialJoinBifunctor.map (𝟙 X ×ₘ B.ι)) := by
  let e := (Subcomplex.topIso X).prod (Iso.refl (B : SSet.{u}))
  have h : e.hom ≫ (𝟙 X ×ₘ B.ι) = (⊤ : X.Subcomplex).ι ×ₘ B.ι :=
    Prod.ext (Category.comp_id _) (Category.id_comp _)
  rw [range, ← h, CategoryTheory.Functor.map_comp, Subcomplex.range_comp,
    Subcomplex.range_eq_top (simplicialJoinBifunctor.map e.hom), Subcomplex.image_top]

/-- If the first source is right anodyne, the joined cell is inner anodyne. -/
theorem innerAnodyne_cell {X Y : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex)
    (hA : rightAnodyneExtensions A.ι) :
    innerAnodyneExtensions (range A (⊤ : Y.Subcomplex) ⊔ range (⊤ : X.Subcomplex) B).ι := by
  let t := simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 Y)
  let s := simplicialJoinBifunctor.map (𝟙 X ×ₘ B.ι)
  let Q := range A (⊤ : Y.Subcomplex) ⊔ range (⊤ : X.Subcomplex) B
  have hQ : Subcomplex.range t ⊔ Subcomplex.range s = Q := by
    dsimp only [Q]
    rw [range_factor_left, range_factor_right]
  have hp := simplicialJoin_subcomplex_isPushout A B hQ
  exact innerAnodyneExtensions_of_isPushout_of_rightAnodyne_join A.ι hA B.ι hp
    (Subcomplex.lift_ι _ _) (Subcomplex.lift_ι _ _)


private def inclusion {X Y : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex) :
    simplicialJoin A B ⟶ simplicialJoin X Y :=
  simplicialJoinBifunctor.map (A.ι ×ₘ B.ι)

private instance mono_inclusion {X Y : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex) :
    Mono (inclusion A B) := simplicialJoin_map_mono _ _

/-- The joined inclusion is an isomorphism onto its range. -/
def rangeIso {X Y : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex) :
    simplicialJoin A B ≅ (range A B : SSet) := by
  change simplicialJoin A B ≅ (Subcomplex.range (inclusion A B) : SSet)
  let f := Subcomplex.toRange (inclusion A B)
  haveI : Mono f := mono_of_mono_fac (Subcomplex.toRange_ι (inclusion A B))
  haveI : Epi f := inferInstanceAs (Epi (Subcomplex.toRange (inclusion A B)))
  haveI : IsIso f := isIso_of_mono_of_epi _
  exact asIso f

@[reassoc]
theorem rangeIso_hom_ι {X Y : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex) :
    (rangeIso A B).hom ≫ (range A B).ι = inclusion A B := by
  change Subcomplex.toRange (inclusion A B) ≫ (Subcomplex.range (inclusion A B)).ι = _
  exact Subcomplex.toRange_ι _

private theorem inclusion_comp {X Y Z W : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex)
    (f : X ⟶ Z) (g : Y ⟶ W) :
    inclusion A B ≫ simplicialJoinBifunctor.map (f ×ₘ g) =
      simplicialJoinBifunctor.map ((A.ι ≫ f) ×ₘ (B.ι ≫ g)) := by
  rw [inclusion, ← CategoryTheory.Functor.map_comp, prod_comp]

/-- If a smaller box sits in a larger join piece, its image is the
corresponding joined subcomplex of the ambient join. -/
theorem range_preimage_preimage_image {X Y : SSet.{u}} {A C : X.Subcomplex} {B D : Y.Subcomplex}
    (hA : A ≤ C) (hB : B ≤ D) :
    (range (A.preimage C.ι) (B.preimage D.ι)).image (inclusion C D) = range A B := by
  have ea : A.fromPreimage C.ι ≫ A.ι = (A.preimage C.ι).ι ≫ C.ι :=
    Subcomplex.fromPreimage_ι ..
  have eb : B.fromPreimage D.ι ≫ B.ι = (B.preimage D.ι).ι ≫ D.ι :=
    Subcomplex.fromPreimage_ι ..
  have isoPre {Z : SSet.{u}} {M N : Z.Subcomplex} (h : M ≤ N) :
      IsIso (M.fromPreimage N.ι) := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro d
    apply (isIso_iff_bijective _).2
    refine ⟨fun x y hxy ↦ Subtype.ext (Subtype.ext
      (congrArg (fun z : (M : SSet).obj d ↦ z.val) hxy)), ?_⟩
    rintro ⟨x, hx⟩
    exact ⟨⟨⟨x, h d hx⟩, hx⟩, rfl⟩
  let := isoPre hA
  let := isoPre hB
  have : IsIso (A.fromPreimage C.ι ×ₘ B.fromPreimage D.ι) :=
    ((asIso (A.fromPreimage C.ι)).prod (asIso (B.fromPreimage D.ι))).isIso_hom
  change (Subcomplex.range (inclusion _ _)).image _ = _
  rw [← Subcomplex.range_comp]
  change Subcomplex.range (inclusion _ _ ≫ simplicialJoinBifunctor.map (C.ι ×ₘ D.ι)) = _
  rw [inclusion_comp, ← ea, ← eb]
  have hpair : ((A.fromPreimage C.ι ≫ A.ι) ×ₘ (B.fromPreimage D.ι ≫ B.ι)) =
      (A.fromPreimage C.ι ×ₘ B.fromPreimage D.ι) ≫ (A.ι ×ₘ B.ι) := rfl
  rw [hpair, CategoryTheory.Functor.map_comp, Subcomplex.range_comp, Subcomplex.range_eq_top,
    Subcomplex.image_top]
  rfl

/-- The joined cell criterion over the ambient join. -/
theorem innerAnodyne_range_cell {X Y : SSet.{u}} {A C : X.Subcomplex} {B D : Y.Subcomplex}
    (hA : A ≤ C) (hB : B ≤ D)
    (han : rightAnodyneExtensions (Subcomplex.homOfLE hA)) :
    innerAnodyneExtensions (Subcomplex.homOfLE
      (sup_le (range_mono hA le_rfl) (range_mono le_rfl hB) :
        range A D ⊔ range C B ≤ range C D)) := by
  let Q := range A D ⊔ range C B
  let j : (Q : SSet) ⟶ range C D := Subcomplex.homOfLE
    (sup_le (range_mono hA le_rfl) (range_mono le_rfl hB))
  let P := range (A.preimage C.ι) (⊤ : (D : SSet).Subcomplex) ⊔
      range (⊤ : (C : SSet).Subcomplex) (B.preimage D.ι)
  have hpre : A.preimage C.ι = Subcomplex.range (Subcomplex.homOfLE hA) := by
    ext d t
    exact ⟨fun ht ↦ ⟨⟨t.val, ht⟩, Subtype.ext rfl⟩,
      by rintro ⟨⟨a, ha⟩, rfl⟩; exact ha⟩
  have han' : rightAnodyneExtensions (A.preimage C.ι).ι := by
    let e := asIso (Subcomplex.toRange (Subcomplex.homOfLE hA)) ≪≫ (Subcomplex.eqToIso hpre).symm
    have h : e.hom ≫ (A.preimage C.ι).ι = Subcomplex.homOfLE hA := by
      dsimp only [e, Iso.trans_hom, Iso.symm_hom, Subcomplex.eqToIso_inv]
      change Subcomplex.toRange (Subcomplex.homOfLE hA) ≫
        Subcomplex.homOfLE hpre.symm.le ≫ (A.preimage C.ι).ι = _
      rw [Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]
    rw [← h] at han
    exact ((rightFibrations.llp).cancel_left_of_respectsIso e.hom _).1 han
  have hP : P.image (inclusion C D) = Q := by
    dsimp only [P]
    have image_sup (M N : (simplicialJoin C D).Subcomplex) :
      (M ⊔ N).image (inclusion C D) = M.image (inclusion C D) ⊔ N.image (inclusion C D) := by
      ext d x
      change x ∈ _ '' (M.obj d ∪ N.obj d) ↔ x ∈ _ '' M.obj d ∪ _ '' N.obj d
      rw [Set.image_union]
    rw [image_sup, ← Subcomplex.preimage_ι D,
      range_preimage_preimage_image hA le_rfl,
      show (⊤ : (C : SSet).Subcomplex) = C.preimage C.ι from (Subcomplex.preimage_ι C).symm,
      range_preimage_preimage_image le_rfl hB]
  let e := (rangeIso C D).symm
  have hRange : Subcomplex.range (P.ι ≫ inclusion C D) = Q := by
    have hp : Subcomplex.range P.ι = P := Subfunctor.range_ι _
    rw [Subcomplex.range_comp, hp, hP]
  let f : (P : SSet) ⟶ Q := Subcomplex.toRange (P.ι ≫ inclusion C D) ≫
    (Subcomplex.eqToIso hRange).hom
  have : IsIso f := inferInstance
  have he : f ≫ j = P.ι ≫ e.inv := by
    apply (cancel_mono (range C D).ι).1
    rw [Category.assoc, show j ≫ (range C D).ι = Q.ι from Subcomplex.homOfLE_ι _]
    dsimp only [f]
    rw [Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι, Subcomplex.toRange_ι,
      Category.assoc]
    change _ = P.ι ≫ (rangeIso C D).hom ≫ (range C D).ι
    rw [rangeIso_hom_ι]
  have main := innerAnodyne_cell (A.preimage C.ι) (B.preimage D.ι) han'
  have he' : inv f ≫ P.ι ≫ e.inv = j := by
    rw [← he, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  change innerAnodyneExtensions j
  rw [← he']
  exact innerAnodyneExtensions.comp_mem _ _ (innerAnodyneExtensions.of_isIso _)
    (innerAnodyneExtensions.comp_mem _ _ main (innerAnodyneExtensions.of_isIso _))


theorem range_iSup_left {X Y : SSet.{u}} {J : Type*} [Nonempty J] (F : J → X.Subcomplex)
    (B : Y.Subcomplex) : range (⨆ j, F j) B = ⨆ j, range (F j) B := by
  let e := simplicialJoinBifunctor.map (𝟙 X ×ₘ B.ι)
  have h (A : X.Subcomplex) : range A B =
      (Subcomplex.range (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 (B : SSet.{u})))).image e := by
    rw [← Subcomplex.range_comp, ← CategoryTheory.Functor.map_comp, prod_comp, Category.comp_id,
      Category.id_comp]
    rfl
  simp only [h, simplicialJoin_range_iSup_left, Subcomplex.image_iSup]

/-- The pure virtual block of a joined subcomplex. -/
theorem range_bot_right {X Y : SSet.{u}} (A : X.Subcomplex) :
    range A (⊥ : Y.Subcomplex) = Subcomplex.range (A.ι ≫ simplicialJoinInl X Y) := by
  let E : (A : SSet) ≅ simplicialJoin A ((⊥ : Y.Subcomplex) : SSet) :=
    HigherToposTheory.simplicialJoinRightUnitIso (Subcomplex.isInitialBot (X := Y)) (A : SSet)
  have h : E.hom ≫ inclusion A (⊥ : Y.Subcomplex) = A.ι ≫ simplicialJoinInl X Y :=
    simplicialJoinInl_naturality A.ι (⊥ : Y.Subcomplex).ι
  rw [← h, Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top]
  rfl

end

end JoinRangeCells
