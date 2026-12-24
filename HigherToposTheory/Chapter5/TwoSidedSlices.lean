module

public import HigherToposTheory.Chapter4.DiagramExtensions
public import HigherToposTheory.Chapter5.ProductJoinPushout
public import HigherToposTheory.Chapter1.SimplicialOvercategories
import all HigherToposTheory.Chapter5.ProductJoinPushout
import all HigherToposTheory.Chapter5.SquareExtensionSpace
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.FatJoinFibres
import HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Two-sided slices and extensions across one object

Let `Y : A ⋆ B ⟶ C` be a diagram. The two-sided slice `twoSidedSlice Y`, written
`C_{Y|A / / Y|B}` in [HTT Remark A.2.9.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=856)
(April 9, 2017, printed p. 838), is the simplicial set whose maps from `T` are the diagrams
`(A ⋆ T) ⋆ B ⟶ C` that extend `Y`. It is constructed as an undercategory of the overcategory
`C_{/(Y|B)}`. For `A = B = Δ⁰` the diagram `Y` is an edge `L ⟶ M` of `C`, and the vertices of
the two-sided slice are the factorizations `L ⟶ X ⟶ M` of this edge.

For an ∞-category `C` the comparison `twoSidedSliceToExtensions Y`, from the two-sided slice to
the ∞-category of extensions of `Y` along `A ⋆ B ⟶ (A ⋆ Δ⁰) ⋆ B`, is a categorical
equivalence (`categoricalEquivalences_twoSidedSliceToExtensions`). It preserves the value at the
new object (`twoSidedSliceToExtensions_eval`).

The comparison is precomposition with the collapse `T × ((A ⋆ Δ⁰) ⋆ B) ⟶ (A ⋆ T) ⋆ B`. The proof
handles the two sides one after the other. On each side the corresponding collapse of fat joins
is a pushout, so the corresponding comparison of fat slices is an isomorphism, and
Propositions 4.2.1.2 and 4.2.1.5 of HTT pass from the fat joins and slices to the ordinary ones.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private abbrev jmap' {A B A' B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    simplicialJoin A B ⟶ simplicialJoin A' B' :=
  simplicialJoinBifunctor.map (f ×ₘ g)

@[reassoc]
private theorem jmap'_comp {A B A' B' A'' B'' : SSet.{u}}
    (f : A ⟶ A') (g : B ⟶ B') (h : A' ⟶ A'') (i : B' ⟶ B'') :
    jmap' f g ≫ jmap' h i = jmap' (f ≫ h) (g ≫ i) :=
  (Functor.map_comp simplicialJoinBifunctor _ _).symm

section Definition

variable {A B C : SSet.{u}}

/-- The diagram `A ⟶ C_{/(Y|B)}` that classifies `Y : A ⋆ B ⟶ C`. -/
def twoSidedSliceDiagram (Y : simplicialJoin A B ⟶ C) :
    A ⟶ simplicialOvercategory (simplicialJoinInr A B ≫ Y) :=
  (simplicialOvercategoryHomEquiv (simplicialJoinInr A B ≫ Y) A).symm ⟨Y, rfl⟩

private theorem twoSidedSliceDiagram_homEquiv (Y : simplicialJoin A B ⟶ C) :
    (simplicialOvercategoryHomEquiv _ A (twoSidedSliceDiagram Y)).val = Y :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

/-- The two-sided slice `C_{Y|A / / Y|B}` of a diagram `Y : A ⋆ B ⟶ C`. -/
def twoSidedSlice (Y : simplicialJoin A B ⟶ C) : SSet.{u} :=
  simplicialUndercategory (twoSidedSliceDiagram Y)

private theorem overHomEquiv_inl {q : B ⟶ C} {A' : SSet.{u}} (i : A ⟶ A')
    (f : A' ⟶ simplicialOvercategory q) :
    (simplicialOvercategoryHomEquiv q A (i ≫ f)).val =
      jmap' i (𝟙 B) ≫ (simplicialOvercategoryHomEquiv q A' f).val :=
  simplicialOvercategoryHomEquiv_naturality q i f

/-- A map from `T` to the two-sided slice of `Y` is a diagram `(A ⋆ T) ⋆ B ⟶ C` extending `Y`. -/
def twoSidedSliceHomEquiv (Y : simplicialJoin A B ⟶ C) (T : SSet.{u}) :
    (T ⟶ twoSidedSlice Y) ≃ { d : simplicialJoin (simplicialJoin A T) B ⟶ C //
      simplicialJoinBifunctor.map (simplicialJoinInl A T ×ₘ 𝟙 B) ≫ d = Y } where
  toFun x := ⟨(simplicialOvercategoryHomEquiv _ _
      (simplicialUndercategoryHomEquiv (twoSidedSliceDiagram Y) T x).val).val, by
    rw [← simplicialOvercategoryHomEquiv_naturality,
      (simplicialUndercategoryHomEquiv (twoSidedSliceDiagram Y) T x).property,
      twoSidedSliceDiagram_homEquiv]⟩
  invFun d := (simplicialUndercategoryHomEquiv (twoSidedSliceDiagram Y) T).symm
    ⟨(simplicialOvercategoryHomEquiv (simplicialJoinInr A B ≫ Y) _).symm ⟨d.val, by
      conv_rhs => rw [← d.property]
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]⟩, by
      apply (simplicialOvercategoryHomEquiv _ A).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply,
        twoSidedSliceDiagram_homEquiv]
      exact d.property⟩
  left_inv x := by
    apply (simplicialUndercategoryHomEquiv (twoSidedSliceDiagram Y) T).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact Equiv.symm_apply_apply _ _
  right_inv d := by
    apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply]
    exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)

/-- The universal property of the two-sided slice is natural in the test object. -/
theorem twoSidedSliceHomEquiv_naturality (Y : simplicialJoin A B ⟶ C) {S T : SSet.{u}}
    (t : S ⟶ T) (x : T ⟶ twoSidedSlice Y) :
    (twoSidedSliceHomEquiv Y S (t ≫ x)).val =
      simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (𝟙 A ×ₘ t) ×ₘ 𝟙 B) ≫
        (twoSidedSliceHomEquiv Y T x).val := by
  let x' : T ⟶ simplicialUndercategory (twoSidedSliceDiagram Y) := x
  change (simplicialOvercategoryHomEquiv _ _
    (simplicialUndercategoryHomEquiv (twoSidedSliceDiagram Y) S (t ≫ x')).val).val =
      _ ≫ (simplicialOvercategoryHomEquiv _ _
        (simplicialUndercategoryHomEquiv (twoSidedSliceDiagram Y) T x').val).val
  rw [simplicialUndercategoryHomEquiv_naturality, simplicialOvercategoryHomEquiv_naturality]

/-- The projection of the two-sided slice to `C`. -/
def twoSidedSliceProjection (Y : simplicialJoin A B ⟶ C) : twoSidedSlice Y ⟶ C :=
  simplicialUndercategoryProjection (twoSidedSliceDiagram Y) ≫ simplicialOvercategoryProjection _

/-- The projection restricts a diagram `(A ⋆ T) ⋆ B ⟶ C` to `T`. -/
theorem comp_twoSidedSliceProjection (Y : simplicialJoin A B ⟶ C) {T : SSet.{u}}
    (x : T ⟶ twoSidedSlice Y) :
    x ≫ twoSidedSliceProjection Y = simplicialJoinInr A T ≫
      simplicialJoinInl (simplicialJoin A T) B ≫ (twoSidedSliceHomEquiv Y T x).val := by
  let x' : T ⟶ simplicialUndercategory (twoSidedSliceDiagram Y) := x
  change x' ≫ simplicialUndercategoryProjection _ ≫ simplicialOvercategoryProjection _ =
    _ ≫ _ ≫ (simplicialOvercategoryHomEquiv _ _
      (simplicialUndercategoryHomEquiv (twoSidedSliceDiagram Y) T x').val).val
  rw [← Category.assoc, simplicialUndercategoryProjection_homEquiv, Category.assoc,
    simplicialOvercategoryProjection_homEquiv]

/-- The two-sided slices of an ∞-category are ∞-categories. -/
theorem quasicategory_twoSidedSlice [C.Quasicategory] (Y : simplicialJoin A B ⟶ C) :
    (twoSidedSlice Y).Quasicategory := by
  have := quasicategory_simplicialOvercategory (simplicialJoinInr A B ≫ Y)
  exact quasicategory_simplicialUndercategory (twoSidedSliceDiagram Y)

end Definition

section OppositeCollapse

set_option backward.isDefEq.respectTransparency false

-- Opposite commutes definitionally with the degreewise tensor.
set_option allowUnsafeReducibility true in
attribute [local reducible] SSet.opFunctor

private local instance opFunctor_isEquivalence : SSet.opFunctor.{u}.IsEquivalence :=
  inferInstanceAs SSet.opEquivalence.{u}.functor.IsEquivalence

private theorem joinOp_inr (A B : SSet.{u}) :
    SSet.opFunctor.map (simplicialJoinInr A B) ≫ (joinOp A B).hom =
      simplicialJoinInl B.op A.op :=
  LeanFormalizations.Quasicategories.simplicialJoinOpIso_inr A B

private theorem prefixCollapse_inr (K A B : SSet.{u}) :
    (K ◁ simplicialJoinInr A B) ≫ prefixCollapse K A B = simplicialJoinInr A (K ⊗ B) := by
  apply SSet.opFunctor.map_injective
  apply (cancel_mono (joinOp A (K ⊗ B)).hom).1
  rw [Functor.map_comp, Category.assoc, op_prefixCollapse, joinOp_inr]
  change (K.op ◁ SSet.opFunctor.map (simplicialJoinInr A B)) ≫
      (K.op ◁ (joinOp A B).hom) ≫ productJoinCollapse K.op B.op A.op =
    simplicialJoinInl (K.op ⊗ B.op) A.op
  rw [← whiskerLeft_comp_assoc, joinOp_inr, productJoinCollapse_inl]

private theorem productFatJoin_hom_ext {K X Y Z : SSet.{u}} {φ ψ : K ⊗ fatJoin X Y ⟶ Z}
    (hl : (K ◁ fatJoinInl X Y) ≫ φ = (K ◁ fatJoinInl X Y) ≫ ψ)
    (hc : (K ◁ fatJoinCylinder X Y) ≫ φ = (K ◁ fatJoinCylinder X Y) ≫ ψ)
    (hr : (K ◁ fatJoinInr X Y) ≫ φ = (K ◁ fatJoinInr X Y) ≫ ψ) : φ = ψ := by
  apply curry_injective
  apply fatJoin.hom_ext <;> rw [← curry_natural_left, ← curry_natural_left]
  exacts [congrArg curry hl, congrArg curry hc, congrArg curry hr]

private theorem productFatJoinCollapse_cylinder (K A B : SSet.{u}) :
    (K ◁ fatJoinCylinder A B) ≫ productFatJoinCollapse K A B =
      (cylinderAssoc K A B).hom ≫ fatJoinCylinder (K ⊗ A) B := by
  rw [fatJoinCylinder, whiskerLeft_comp, Category.assoc, pushoutInl_productFatJoinCollapse,
    lowerIso_inl_assoc, fatJoinCylinder]

private theorem productFatJoinCollapse_parameter {K L : SSet.{u}} (k : K ⟶ L) (A B : SSet.{u}) :
    (k ▷ fatJoin A B) ≫ productFatJoinCollapse L A B =
      productFatJoinCollapse K A B ≫ fatJoin.map (k ▷ A) (𝟙 B) := by
  apply productFatJoin_hom_ext
  · rw [whisker_exchange_assoc, productFatJoinCollapse_inl, productFatJoinCollapse_inl_assoc,
      fatJoin.inl_map]
  · rw [whisker_exchange_assoc, productFatJoinCollapse_cylinder, ← Category.assoc (K ◁ _),
      productFatJoinCollapse_cylinder, Category.assoc, fatJoin.cylinder_map, ← Category.assoc,
      ← Category.assoc]
    congr 1
  · rw [whisker_exchange_assoc, productFatJoinCollapse_inr, productFatJoinCollapse_inr_assoc,
      fatJoin.inr_map, Category.id_comp, whiskerRight_snd_assoc]

private def fatPrefixCollapse (T A X : SSet.{u}) : T ⊗ fatJoin A X ⟶ fatJoin A (T ⊗ X) :=
  SSet.opFunctor.preimage ((T.op ◁ (fatJoinOpIso A X).hom) ≫
    productFatJoinCollapse T.op X.op A.op ≫ (fatJoinOpIso A (T ⊗ X)).inv)

@[reassoc]
private theorem op_fatPrefixCollapse (T A X : SSet.{u}) :
    SSet.opFunctor.map (fatPrefixCollapse T A X) ≫ (fatJoinOpIso A (T ⊗ X)).hom =
      (T.op ◁ (fatJoinOpIso A X).hom) ≫ productFatJoinCollapse T.op X.op A.op := by
  rw [fatPrefixCollapse, Functor.map_preimage]
  change (((T.op ◁ (fatJoinOpIso A X).hom) ≫
    productFatJoinCollapse T.op X.op A.op ≫ (fatJoinOpIso A (T ⊗ X)).inv) ≫
      (fatJoinOpIso A (T ⊗ X)).hom) = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc]
private theorem fatPrefixCollapse_inl (T A X : SSet.{u}) :
    (T ◁ fatJoinInl A X) ≫ fatPrefixCollapse T A X = snd T A ≫ fatJoinInl A (T ⊗ X) := by
  apply SSet.opFunctor.map_injective
  apply (cancel_mono (fatJoinOpIso A (T ⊗ X)).hom).1
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, op_fatPrefixCollapse,
    fatJoinOpIso_inl]
  change (T.op ◁ SSet.opFunctor.map (fatJoinInl A X)) ≫ (T.op ◁ (fatJoinOpIso A X).hom) ≫
    productFatJoinCollapse T.op X.op A.op = snd T.op A.op ≫ fatJoinInr (T.op ⊗ X.op) A.op
  rw [← whiskerLeft_comp_assoc, fatJoinOpIso_inl]
  exact productFatJoinCollapse_inr _ _ _

@[reassoc]
private theorem fatPrefixCollapse_inr (T A X : SSet.{u}) :
    (T ◁ fatJoinInr A X) ≫ fatPrefixCollapse T A X = fatJoinInr A (T ⊗ X) := by
  apply SSet.opFunctor.map_injective
  apply (cancel_mono (fatJoinOpIso A (T ⊗ X)).hom).1
  rw [Functor.map_comp, Category.assoc, op_fatPrefixCollapse, fatJoinOpIso_inr]
  change (T.op ◁ SSet.opFunctor.map (fatJoinInr A X)) ≫ (T.op ◁ (fatJoinOpIso A X).hom) ≫
    productFatJoinCollapse T.op X.op A.op = fatJoinInl (T.op ⊗ X.op) A.op
  rw [← whiskerLeft_comp_assoc, fatJoinOpIso_inr]
  exact productFatJoinCollapse_inl _ _ _

private theorem fatPrefixCollapse_parameter {S T : SSet.{u}} (t : S ⟶ T) (A X : SSet.{u}) :
    (t ▷ fatJoin A X) ≫ fatPrefixCollapse T A X =
      fatPrefixCollapse S A X ≫ fatJoin.map (𝟙 A) (t ▷ X) := by
  apply SSet.opFunctor.map_injective
  apply (cancel_mono (fatJoinOpIso A (T ⊗ X)).hom).1
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, op_fatPrefixCollapse,
    fatJoinOpIso_naturality, op_fatPrefixCollapse_assoc]
  change (SSet.opFunctor.map t ▷ (fatJoin A X).op) ≫ (T.op ◁ (fatJoinOpIso A X).hom) ≫
      productFatJoinCollapse T.op X.op A.op =
    (S.op ◁ (fatJoinOpIso A X).hom) ≫ productFatJoinCollapse S.op X.op A.op ≫
      fatJoin.map (SSet.opFunctor.map t ▷ X.op) (𝟙 A.op)
  rw [← productFatJoinCollapse_parameter, whisker_exchange_assoc]

private theorem isPushout_fatPrefixCollapse (T A X : SSet.{u}) :
    IsPushout (T ◁ fatJoinInl A X) (snd T A) (fatPrefixCollapse T A X)
      (fatJoinInl A (T ⊗ X)) := by
  apply IsPushout.of_map SSet.opFunctor (fatPrefixCollapse_inl T A X)
  refine (isPushout_productFatJoinCollapse T.op X.op A.op).of_iso (Iso.refl _)
    ((tensorLeft T.op).mapIso (fatJoinOpIso A X).symm) (Iso.refl _)
    (fatJoinOpIso A (T ⊗ X)).symm ?_ ?_ ?_ ?_
  · change (T.op ◁ fatJoinInr X.op A.op) ≫ (T.op ◁ (fatJoinOpIso A X).inv) =
      𝟙 _ ≫ (T.op ◁ SSet.opFunctor.map (fatJoinInl A X))
    rw [Category.id_comp, ← whiskerLeft_comp, ← fatJoinOpIso_inl, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  · change snd T.op A.op ≫ 𝟙 _ = 𝟙 _ ≫ snd T.op A.op
    rw [Category.id_comp, Category.comp_id]
  · change productFatJoinCollapse T.op X.op A.op ≫ (fatJoinOpIso A (T ⊗ X)).inv =
      (T.op ◁ (fatJoinOpIso A X).inv) ≫ SSet.opFunctor.map (fatPrefixCollapse T A X)
    rw [Iso.comp_inv_eq, Category.assoc, op_fatPrefixCollapse, ← whiskerLeft_comp_assoc,
      Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  · change fatJoinInr (T.op ⊗ X.op) A.op ≫ (fatJoinOpIso A (T ⊗ X)).inv =
      𝟙 _ ≫ SSet.opFunctor.map (fatJoinInl A (T ⊗ X))
    rw [Category.id_comp, Iso.comp_inv_eq]
    exact (fatJoinOpIso_inl A (T ⊗ X)).symm

/-- The two collapses agree along the comparison of the fat join with the join. -/
@[reassoc]
private theorem fatPrefixCollapse_comparison (T A X : SSet.{u}) :
    fatPrefixCollapse T A X ≫ fatJoinComparison A (T ⊗ X) =
      (T ◁ fatJoinComparison A X) ≫ prefixCollapse T A X := by
  let q := isPushout_fatPrefixCollapse T A X
  have hw : (T ◁ fatJoinInl A X) ≫ (T ◁ fatJoinComparison A X) ≫ prefixCollapse T A X =
      snd T A ≫ simplicialJoinInl A (T ⊗ X) := by
    rw [← whiskerLeft_comp_assoc, fatJoinInl_comparison, prefixCollapse_inl]
  have hd : q.desc _ _ hw = fatJoinComparison A (T ⊗ X) := by
    apply eq_fatJoinComparison_of_inl_inr
    · exact q.inr_desc _ _ _
    · rw [← fatPrefixCollapse_inr T A X, Category.assoc, q.inl_desc, ← whiskerLeft_comp_assoc,
        fatJoinInr_comparison, prefixCollapse_inr]
  rw [← hd]
  exact q.inl_desc _ _ _

end OppositeCollapse

section Collapse

/-- The collapse `T × ((A ⋆ Δ⁰) ⋆ B) ⟶ (A ⋆ T) ⋆ B`. It is the projection on `T × A` and
`T × B`, and it identifies `T × Δ⁰` with `T`. -/
def middlePointCollapse (T A B : SSet.{u}) :
    T ⊗ simplicialJoin (simplicialJoin A (Δ[0] : SSet.{u})) B ⟶
      simplicialJoin (simplicialJoin A T) B :=
  productJoinCollapse T (simplicialJoin A Δ[0]) B ≫
    jmap' (prefixCollapse T A Δ[0] ≫ jmap' (𝟙 A) (fst T Δ[0])) (𝟙 B)

private theorem prefixPoint_inl (T A : SSet.{u}) :
    (T ◁ simplicialJoinInl A Δ[0]) ≫ prefixCollapse T A Δ[0] ≫ jmap' (𝟙 A) (fst T Δ[0]) =
      snd T A ≫ simplicialJoinInl A T := by
  rw [← Category.assoc, prefixCollapse_inl, Category.assoc, simplicialJoinInl_naturality,
    Category.id_comp]

private theorem prefixPoint_inr (T A : SSet.{u}) :
    (T ◁ simplicialJoinInr A Δ[0]) ≫ prefixCollapse T A Δ[0] ≫ jmap' (𝟙 A) (fst T Δ[0]) =
      fst T Δ[0] ≫ simplicialJoinInr A T := by
  rw [← Category.assoc, prefixCollapse_inr, simplicialJoinInr_naturality]

/-- On `T × (A ⋆ B)` the collapse is the projection to `A ⋆ B`. -/
@[reassoc]
theorem whiskerLeft_middlePointCollapse (T A B : SSet.{u}) :
    (T ◁ simplicialJoinBifunctor.map (simplicialJoinInl A (Δ[0] : SSet.{u}) ×ₘ 𝟙 B)) ≫
        middlePointCollapse T A B =
      snd T (simplicialJoin A B) ≫
        simplicialJoinBifunctor.map (simplicialJoinInl A T ×ₘ 𝟙 B) := by
  rw [middlePointCollapse, ← Category.assoc, productJoinCollapse_left, Category.assoc]
  change _ ≫ jmap' (T ◁ simplicialJoinInl A Δ[0]) (𝟙 B) ≫ jmap' _ _ = _ ≫ jmap' _ _
  rw [jmap'_comp, prefixPoint_inl, ← jmap'_comp (snd T A) (𝟙 B), ← Category.assoc]
  exact congrArg (· ≫ _) (productJoinCollapse_projection T A B)

/-- On `T × Δ⁰` the collapse is the projection to `T`. -/
@[reassoc]
theorem whiskerLeft_point_middlePointCollapse (T A B : SSet.{u}) :
    (T ◁ (simplicialJoinInr A (Δ[0] : SSet.{u}) ≫ simplicialJoinInl (simplicialJoin A Δ[0]) B)) ≫
        middlePointCollapse T A B =
      fst T Δ[0] ≫ simplicialJoinInr A T ≫ simplicialJoinInl (simplicialJoin A T) B := by
  rw [middlePointCollapse, whiskerLeft_comp, Category.assoc, productJoinCollapse_inl_assoc,
    simplicialJoinInl_naturality, ← Category.assoc, prefixPoint_inr, Category.assoc]

/-- The collapse is natural in the parameter `T`. -/
@[reassoc]
theorem middlePointCollapse_naturality {S T : SSet.{u}} (t : S ⟶ T) (A B : SSet.{u}) :
    (t ▷ simplicialJoin (simplicialJoin A (Δ[0] : SSet.{u})) B) ≫ middlePointCollapse T A B =
      middlePointCollapse S A B ≫
        simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (𝟙 A ×ₘ t) ×ₘ 𝟙 B) := by
  rw [middlePointCollapse, middlePointCollapse, ← Category.assoc, productJoinCollapse_parameter,
    Category.assoc, Category.assoc]
  change _ ≫ jmap' _ _ ≫ jmap' _ _ = _ ≫ jmap' _ _ ≫ jmap' _ _
  rw [jmap'_comp, jmap'_comp, ← Category.assoc, prefixCollapse_parameter, Category.assoc,
    Category.assoc]
  change _ ≫ jmap' (_ ≫ jmap' _ _ ≫ jmap' _ _) _ = _ ≫ jmap' (_ ≫ jmap' _ _ ≫ jmap' _ _) _
  rw [jmap'_comp, jmap'_comp, whiskerRight_fst]

end Collapse

section Comparison

variable {A B C : SSet.{u}}

/-- The map from the two-sided slice of `Y : A ⋆ B ⟶ C` to the simplicial set of extensions of
`Y` along `A ⋆ B ⟶ (A ⋆ Δ⁰) ⋆ B`, given by precomposition with the collapse. -/
def twoSidedSliceToExtensions (Y : simplicialJoin A B ⟶ C) :
    twoSidedSlice Y ⟶ diagramExtensions
      (simplicialJoinBifunctor.map (simplicialJoinInl A (Δ[0] : SSet.{u}) ×ₘ 𝟙 B)) Y :=
  (diagramExtensionsHomEquiv _ Y _).symm
    ⟨middlePointCollapse _ A B ≫ (twoSidedSliceHomEquiv Y _ (𝟙 _)).val, by
      rw [whiskerLeft_middlePointCollapse_assoc, (twoSidedSliceHomEquiv Y _ (𝟙 _)).property]⟩

/-- On maps from `T`, the comparison precomposes with the collapse. -/
theorem diagramExtensionsHomEquiv_twoSidedSliceToExtensions (Y : simplicialJoin A B ⟶ C)
    {T : SSet.{u}} (x : T ⟶ twoSidedSlice Y) :
    (diagramExtensionsHomEquiv _ Y T (x ≫ twoSidedSliceToExtensions Y)).val =
      middlePointCollapse T A B ≫ (twoSidedSliceHomEquiv Y T x).val := by
  have hx := twoSidedSliceHomEquiv_naturality Y x (𝟙 _)
  rw [Category.comp_id] at hx
  rw [diagramExtensionsHomEquiv_naturality, twoSidedSliceToExtensions, Equiv.apply_symm_apply, hx,
    middlePointCollapse_naturality_assoc]

/-- The comparison preserves the value at the new object. -/
theorem twoSidedSliceToExtensions_eval (Y : simplicialJoin A B ⟶ C) :
    twoSidedSliceToExtensions Y ≫ diagramExtensionsEval _ Y
        (simplicialJoinInr A Δ[0] ≫ simplicialJoinInl (simplicialJoin A Δ[0]) B) =
      twoSidedSliceProjection Y := by
  have h₁ := comp_diagramExtensionsEval _ Y
    (simplicialJoinInr A Δ[0] ≫ simplicialJoinInl (simplicialJoin A Δ[0]) B)
    (𝟙 _ ≫ twoSidedSliceToExtensions Y)
  have h₂ := comp_twoSidedSliceProjection Y (𝟙 _)
  rw [diagramExtensionsHomEquiv_twoSidedSliceToExtensions, Category.id_comp] at h₁
  rw [Category.id_comp] at h₂
  have e : lift (𝟙 (twoSidedSlice Y)) (stdSimplex.isTerminalObj₀.from _ ≫
      simplicialJoinInr A Δ[0] ≫ simplicialJoinInl (simplicialJoin A Δ[0]) B) =
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
        (_ ◁ (simplicialJoinInr A Δ[0] ≫ simplicialJoinInl (simplicialJoin A Δ[0]) B)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h₁, h₂, e, Category.assoc, whiskerLeft_point_middlePointCollapse_assoc, lift_fst_assoc,
    Category.id_comp]

end Comparison

private local instance mono_joinInl (X Y : SSet.{u}) : Mono (simplicialJoinInl X Y) :=
  LeanFormalizations.Quasicategories.mono_inl X Y

private local instance mono_joinInr (X Y : SSet.{u}) : Mono (simplicialJoinInr X Y) :=
  LeanFormalizations.Quasicategories.mono_inr X Y

section Families

variable {X D : SSet.{u}}

/-- A map from `T` to `Fun(X, D)` as a family `T × X ⟶ D`. -/
private def familyEquiv (X D T : SSet.{u}) : (T ⟶ (ihom X).obj D) ≃ (T ⊗ X ⟶ D) where
  toFun x := (β_ T X).hom ≫ uncurry x
  invFun f := curry ((β_ X T).hom ≫ f)
  left_inv x := by
    dsimp only
    rw [SymmetricCategory.symmetry_assoc, curry_uncurry]
  right_inv f := by
    dsimp only
    rw [uncurry_curry, SymmetricCategory.symmetry_assoc]

private theorem familyEquiv_naturality {S T : SSet.{u}} (t : S ⟶ T) (x : T ⟶ (ihom X).obj D) :
    familyEquiv X D S (t ≫ x) = (t ▷ X) ≫ familyEquiv X D T x := by
  change _ ≫ uncurry (t ≫ x) = _ ≫ _ ≫ uncurry x
  rw [uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]

private theorem familyEquiv_map {D' T : SSet.{u}} (g : D ⟶ D') (x : T ⟶ (ihom X).obj D) :
    familyEquiv X D' T (x ≫ (ihom X).map g) = familyEquiv X D T x ≫ g := by
  change _ ≫ uncurry (x ≫ (ihom X).map g) = (_ ≫ uncurry x) ≫ g
  rw [uncurry_natural_right, Category.assoc]

private theorem familyEquiv_pre {X' T : SSet.{u}} (i : X' ⟶ X) (x : T ⟶ (ihom X).obj D) :
    familyEquiv X' D T (x ≫ (pre i).app D) = (T ◁ i) ≫ familyEquiv X D T x := by
  change _ ≫ uncurry (x ≫ (pre i).app D) = _ ≫ _ ≫ uncurry x
  rw [uncurry_pre_app, BraidedCategory.braiding_naturality_right_assoc]

private theorem familyEquiv_fst {K : SSet.{u}} (i : K ⟶ X) (Y : K ⟶ D) {T : SSet.{u}}
    (x : T ⟶ diagramExtensions i Y) :
    familyEquiv X D T (x ≫ pullback.fst _ _) = (diagramExtensionsHomEquiv i Y T x).val :=
  (diagramExtensionsHomEquiv_apply i Y x).symm

end Families

section RightFactor

variable {B C : SSet.{u}}

/-- `Fun(X, C_{/q})` as extensions of `q` along `B ⟶ X ⋆ B`. -/
private def overExtensions (q : B ⟶ C) (X : SSet.{u}) :
    (ihom X).obj (simplicialOvercategory q) ⟶ diagramExtensions (simplicialJoinInr X B) q :=
  (diagramExtensionsHomEquiv _ q _).symm
    ⟨productJoinCollapse _ X B ≫
      (simplicialOvercategoryHomEquiv q _ (familyEquiv X _ _ (𝟙 _))).val, by
      rw [productJoinCollapse_inr_assoc, (simplicialOvercategoryHomEquiv q _ _).property]⟩

private theorem overExtensions_homEquiv (q : B ⟶ C) (X : SSet.{u}) {T : SSet.{u}}
    (x : T ⟶ (ihom X).obj (simplicialOvercategory q)) :
    (diagramExtensionsHomEquiv _ q T (x ≫ overExtensions q X)).val =
      productJoinCollapse T X B ≫
        (simplicialOvercategoryHomEquiv q _ (familyEquiv X _ T x)).val := by
  have hx := familyEquiv_naturality x (𝟙 ((ihom X).obj (simplicialOvercategory q)))
  rw [Category.comp_id] at hx
  rw [diagramExtensionsHomEquiv_naturality, overExtensions, Equiv.apply_symm_apply, hx,
    simplicialOvercategoryHomEquiv_naturality, ← Category.assoc, productJoinCollapse_parameter,
    Category.assoc]

/-- `Fun(X, C^{/q})` as extensions of `q` along `B ⟶ X ⋄ B`. -/
private def fatOverExtensions (q : B ⟶ C) (X : SSet.{u}) :
    (ihom X).obj (fatOvercategory q) ⟶ diagramExtensions (fatJoinInr X B) q :=
  (diagramExtensionsHomEquiv _ q _).symm
    ⟨productFatJoinCollapse _ X B ≫
      (fatOvercategoryHomEquiv q _ (familyEquiv X _ _ (𝟙 _))).val, by
      rw [productFatJoinCollapse_inr_assoc, (fatOvercategoryHomEquiv q _ _).property]⟩

private theorem fatOverExtensions_homEquiv (q : B ⟶ C) (X : SSet.{u}) {T : SSet.{u}}
    (x : T ⟶ (ihom X).obj (fatOvercategory q)) :
    (diagramExtensionsHomEquiv _ q T (x ≫ fatOverExtensions q X)).val =
      productFatJoinCollapse T X B ≫
        (fatOvercategoryHomEquiv q _ (familyEquiv X _ T x)).val := by
  have hx := familyEquiv_naturality x (𝟙 ((ihom X).obj (fatOvercategory q)))
  rw [Category.comp_id] at hx
  rw [diagramExtensionsHomEquiv_naturality, fatOverExtensions, Equiv.apply_symm_apply, hx,
    fatOvercategoryHomEquiv_naturality, ← Category.assoc, productFatJoinCollapse_parameter,
    Category.assoc]

private theorem isIso_fatOverExtensions (q : B ⟶ C) (X : SSet.{u}) :
    IsIso (fatOverExtensions q X) := by
  refine isIso_of_yoneda_map_bijective _ fun T ↦ ?_
  have po := isPushout_productFatJoinCollapse T X B
  constructor
  · intro x y hxy
    have h := congrArg (fun z ↦ (diagramExtensionsHomEquiv _ q T z).val) hxy
    dsimp only at h
    rw [fatOverExtensions_homEquiv, fatOverExtensions_homEquiv] at h
    apply (familyEquiv X _ T).injective
    apply (fatOvercategoryHomEquiv q _).injective
    apply Subtype.ext
    apply po.hom_ext h
    rw [(fatOvercategoryHomEquiv q _ _).property, (fatOvercategoryHomEquiv q _ _).property]
  · intro y
    let y' := diagramExtensionsHomEquiv _ q T y
    refine ⟨(familyEquiv X _ T).symm ((fatOvercategoryHomEquiv q _).symm
      ⟨po.desc y'.val q y'.property, po.inr_desc _ _ _⟩), ?_⟩
    apply (diagramExtensionsHomEquiv _ q T).injective
    apply Subtype.ext
    dsimp only
    rw [fatOverExtensions_homEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact po.inl_desc _ _ _

/-- A square with vertical categorical equivalences and one isomorphism. -/
private theorem categoricalEquivalences_of_square {P Q R S : SSet.{u}} {a : P ⟶ Q} {b : Q ⟶ S}
    {c : P ⟶ R} {d : R ⟶ S} (h : a ≫ b = c ≫ d) (hb : categoricalEquivalences b)
    (hc : categoricalEquivalences c) (hd : categoricalEquivalences d) :
    categoricalEquivalences a :=
  categoricalEquivalences.of_postcomp a b hb
    (h ▸ categoricalEquivalences.comp_mem _ _ hc hd)

private theorem categoricalEquivalences_restrict_comparison [C.Quasicategory] {K L₁ L₂ : SSet.{u}}
    (i : K ⟶ L₁) (j : K ⟶ L₂) [Mono i] [Mono j] (g : L₁ ⟶ L₂) (hg : i ≫ g = j)
    (h : categoricalEquivalences g) (Y : K ⟶ C) :
    categoricalEquivalences (diagramExtensionsRestrict (i := i) (j := j) (f := 𝟙 K) (g := g)
      (by rw [hg, Category.id_comp]) Y (Category.id_comp Y)) := by
  refine categoricalEquivalences_diagramExtensionsRestrict _ ?_ Y _
  have e : pushout.inl i (𝟙 K) ≫ pushout.desc g j (by rw [hg, Category.id_comp]) = g :=
    pushout.inl_desc _ _ _
  exact categoricalEquivalences.of_precomp _ _ (categoricalEquivalences.of_isIso _) (e ▸ h)

private theorem categoricalEquivalences_overExtensions [C.Quasicategory] (q : B ⟶ C)
    (X : SSet.{u}) : categoricalEquivalences (overExtensions q X) := by
  have := quasicategory_simplicialOvercategory q
  have := quasicategory_fatOvercategory q
  have := isIso_fatOverExtensions q X
  refine categoricalEquivalences_of_square (b := diagramExtensionsRestrict (f := 𝟙 B)
      (g := fatJoinComparison X B) (by rw [fatJoinInr_comparison, Category.id_comp]) q
      (Category.id_comp q))
    (c := (ihom X).map (fatOvercategoryComparison q)) (d := fatOverExtensions q X) ?_
    (categoricalEquivalences_restrict_comparison _ _ _ (fatJoinInr_comparison X B)
      (categoricalEquivalences_fatJoinComparison X B) q)
    ((categoricalEquivalences_fatOvercategoryComparison q).ihom_map X)
    (categoricalEquivalences.of_isIso _)
  apply (diagramExtensionsHomEquiv _ q _).injective
  apply Subtype.ext
  rw [diagramExtensionsHomEquiv_restrict, fatOverExtensions_homEquiv,
    ← Category.id_comp (overExtensions q X), overExtensions_homEquiv,
    ← Category.id_comp ((ihom X).map _), familyEquiv_map, fatOvercategoryHomEquiv_comparison,
    ← Category.assoc, ← Category.assoc, productFatJoinCollapse_comparison]

end RightFactor

section LeftFactor

variable {A D : SSet.{u}}

private def leftPointCollapse (T A : SSet.{u}) :
    T ⊗ simplicialJoin A (Δ[0] : SSet.{u}) ⟶ simplicialJoin A T :=
  prefixCollapse T A Δ[0] ≫ jmap' (𝟙 A) (fst T Δ[0])

private theorem leftPointCollapse_parameter {S T : SSet.{u}} (t : S ⟶ T) (A : SSet.{u}) :
    (t ▷ _) ≫ leftPointCollapse T A = leftPointCollapse S A ≫ jmap' (𝟙 A) t := by
  rw [leftPointCollapse, leftPointCollapse, ← Category.assoc, prefixCollapse_parameter,
    Category.assoc, Category.assoc]
  change _ ≫ jmap' _ _ ≫ jmap' _ _ = _ ≫ jmap' _ _ ≫ jmap' _ _
  rw [jmap'_comp, jmap'_comp, whiskerRight_fst]

private def fatLeftPointCollapse (T A : SSet.{u}) :
    T ⊗ fatJoin A (Δ[0] : SSet.{u}) ⟶ fatJoin A T :=
  fatPrefixCollapse T A Δ[0] ≫ fatJoin.map (𝟙 A) (fst T Δ[0])

private theorem fatLeftPointCollapse_parameter {S T : SSet.{u}} (t : S ⟶ T) (A : SSet.{u}) :
    (t ▷ _) ≫ fatLeftPointCollapse T A = fatLeftPointCollapse S A ≫ fatJoin.map (𝟙 A) t := by
  rw [fatLeftPointCollapse, fatLeftPointCollapse, ← Category.assoc, fatPrefixCollapse_parameter,
    Category.assoc, Category.assoc, ← fatJoin.map_comp, ← fatJoin.map_comp, whiskerRight_fst]

private theorem isPushout_fatLeftPointCollapse (T A : SSet.{u}) :
    IsPushout (T ◁ fatJoinInl A Δ[0]) (snd T A) (fatLeftPointCollapse T A) (fatJoinInl A T) := by
  let e : T ⊗ (Δ[0] : SSet.{u}) ≅ T :=
    { hom := fst T Δ[0]
      inv := lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := lift_fst _ _ }
  have : IsIso (fatJoin.map (𝟙 A) e.hom) :=
    ⟨fatJoin.map (𝟙 A) e.inv, by
      rw [← fatJoin.map_comp, e.hom_inv_id, Category.id_comp, fatJoin.map_id], by
      rw [← fatJoin.map_comp, e.inv_hom_id, Category.id_comp, fatJoin.map_id]⟩
  refine (isPushout_fatPrefixCollapse T A Δ[0]).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (asIso (fatJoin.map (𝟙 A) e.hom)) ?_ ?_ ?_ ?_
  · simp
  · simp
  · exact (Category.id_comp _).symm
  · change _ ≫ fatJoin.map (𝟙 A) e.hom = 𝟙 _ ≫ _
    rw [fatJoin.inl_map]

private theorem fatLeftPointCollapse_comparison (T A : SSet.{u}) :
    fatLeftPointCollapse T A ≫ fatJoinComparison A T =
      (T ◁ fatJoinComparison A Δ[0]) ≫ leftPointCollapse T A := by
  rw [fatLeftPointCollapse, Category.assoc, fatJoinComparison_naturality,
    fatPrefixCollapse_comparison_assoc]
  rfl

/-- `D_{p/}` as extensions of `p` along `A ⟶ A ⋆ Δ⁰`. -/
private def underExtensions (p : A ⟶ D) :
    simplicialUndercategory p ⟶ diagramExtensions (simplicialJoinInl A (Δ[0] : SSet.{u})) p :=
  (diagramExtensionsHomEquiv _ p _).symm
    ⟨leftPointCollapse _ A ≫ (simplicialUndercategoryHomEquiv p _ (𝟙 _)).val, by
      rw [← Category.assoc, leftPointCollapse, prefixPoint_inl, Category.assoc,
        (simplicialUndercategoryHomEquiv p _ _).property]⟩

private theorem underExtensions_homEquiv (p : A ⟶ D) {T : SSet.{u}}
    (x : T ⟶ simplicialUndercategory p) :
    (diagramExtensionsHomEquiv _ p T (x ≫ underExtensions p)).val =
      leftPointCollapse T A ≫ (simplicialUndercategoryHomEquiv p T x).val := by
  have hx := simplicialUndercategoryHomEquiv_naturality p x (𝟙 _)
  rw [Category.comp_id] at hx
  rw [diagramExtensionsHomEquiv_naturality, underExtensions, Equiv.apply_symm_apply, hx,
    ← Category.assoc, leftPointCollapse_parameter, Category.assoc]

private def fatUnderExtensions (p : A ⟶ D) :
    fatUndercategory p ⟶ diagramExtensions (fatJoinInl A (Δ[0] : SSet.{u})) p :=
  (diagramExtensionsHomEquiv _ p _).symm
    ⟨fatLeftPointCollapse _ A ≫ (fatUndercategoryHomEquiv p _ (𝟙 _)).val, by
      rw [← Category.assoc, (isPushout_fatLeftPointCollapse _ A).w, Category.assoc,
        (fatUndercategoryHomEquiv p _ _).property]⟩

private theorem fatUnderExtensions_homEquiv (p : A ⟶ D) {T : SSet.{u}}
    (x : T ⟶ fatUndercategory p) :
    (diagramExtensionsHomEquiv _ p T (x ≫ fatUnderExtensions p)).val =
      fatLeftPointCollapse T A ≫ (fatUndercategoryHomEquiv p T x).val := by
  have hx := fatUndercategoryHomEquiv_naturality p x (𝟙 _)
  rw [Category.comp_id] at hx
  rw [diagramExtensionsHomEquiv_naturality, fatUnderExtensions, Equiv.apply_symm_apply, hx,
    ← Category.assoc, fatLeftPointCollapse_parameter, Category.assoc]

private theorem isIso_fatUnderExtensions (p : A ⟶ D) : IsIso (fatUnderExtensions p) := by
  refine isIso_of_yoneda_map_bijective _ fun T ↦ ?_
  have po := isPushout_fatLeftPointCollapse T A
  constructor
  · intro x y hxy
    have h := congrArg (fun z ↦ (diagramExtensionsHomEquiv _ p T z).val) hxy
    dsimp only at h
    rw [fatUnderExtensions_homEquiv, fatUnderExtensions_homEquiv] at h
    apply (fatUndercategoryHomEquiv p _).injective
    apply Subtype.ext
    apply po.hom_ext h
    rw [(fatUndercategoryHomEquiv p _ _).property, (fatUndercategoryHomEquiv p _ _).property]
  · intro y
    let y' := diagramExtensionsHomEquiv _ p T y
    refine ⟨(fatUndercategoryHomEquiv p _).symm
      ⟨po.desc y'.val p y'.property, po.inr_desc _ _ _⟩, ?_⟩
    apply (diagramExtensionsHomEquiv _ p T).injective
    apply Subtype.ext
    dsimp only
    rw [fatUnderExtensions_homEquiv, Equiv.apply_symm_apply]
    exact po.inl_desc _ _ _

private theorem categoricalEquivalences_underExtensions [D.Quasicategory] (p : A ⟶ D) :
    categoricalEquivalences (underExtensions p) := by
  have := isIso_fatUnderExtensions p
  refine categoricalEquivalences_of_square (b := diagramExtensionsRestrict (f := 𝟙 A)
      (g := fatJoinComparison A Δ[0]) (by rw [fatJoinInl_comparison, Category.id_comp]) p
      (Category.id_comp p))
    (c := fatUndercategoryComparison p) (d := fatUnderExtensions p) ?_
    (categoricalEquivalences_restrict_comparison _ _ _ (fatJoinInl_comparison A Δ[0])
      (categoricalEquivalences_fatJoinComparison A Δ[0]) p)
    (categoricalEquivalences_fatUndercategoryComparison p) (categoricalEquivalences.of_isIso _)
  apply (diagramExtensionsHomEquiv _ p _).injective
  apply Subtype.ext
  rw [diagramExtensionsHomEquiv_restrict, fatUnderExtensions_homEquiv,
    ← Category.id_comp (underExtensions p), underExtensions_homEquiv,
    ← Category.id_comp (fatUndercategoryComparison p), fatUndercategoryHomEquiv_comparison,
    ← Category.assoc, ← Category.assoc, fatLeftPointCollapse_comparison]

end LeftFactor

section Equivalence

variable {A B C : SSet.{u}}

private abbrev middleInclusion (A B : SSet.{u}) :
    simplicialJoin A B ⟶ simplicialJoin (simplicialJoin A (Δ[0] : SSet.{u})) B :=
  jmap' (simplicialJoinInl A Δ[0]) (𝟙 B)

private theorem simplicialJoinInr_middleInclusion (A B : SSet.{u}) :
    simplicialJoinInr A B ≫ middleInclusion A B = simplicialJoinInr _ B := by
  rw [simplicialJoinInr_naturality, Category.id_comp]

/-- Extensions in the overcategory give extensions in `C`. -/
private def sliceExtensions (Y : simplicialJoin A B ⟶ C) :
    diagramExtensions (simplicialJoinInl A (Δ[0] : SSet.{u})) (twoSidedSliceDiagram Y) ⟶
      diagramExtensions (middleInclusion A B) Y :=
  (diagramExtensionsHomEquiv _ Y _).symm
    ⟨productJoinCollapse _ _ B ≫ (simplicialOvercategoryHomEquiv _ _
      (diagramExtensionsHomEquiv _ (twoSidedSliceDiagram Y) _ (𝟙 _)).val).val, by
      rw [← Category.assoc, productJoinCollapse_left, Category.assoc]
      change _ ≫ jmap' _ _ ≫ _ = _
      rw [← simplicialOvercategoryHomEquiv_naturality,
        (diagramExtensionsHomEquiv _ (twoSidedSliceDiagram Y) _ (𝟙 _)).property,
        simplicialOvercategoryHomEquiv_naturality, twoSidedSliceDiagram_homEquiv,
        ← Category.assoc]
      exact congrArg (· ≫ Y) (productJoinCollapse_projection _ A B)⟩

private theorem sliceExtensions_homEquiv (Y : simplicialJoin A B ⟶ C) {T : SSet.{u}}
    (x : T ⟶ diagramExtensions (simplicialJoinInl A (Δ[0] : SSet.{u})) (twoSidedSliceDiagram Y)) :
    (diagramExtensionsHomEquiv _ Y T (x ≫ sliceExtensions Y)).val =
      productJoinCollapse T _ B ≫ (simplicialOvercategoryHomEquiv _ _
        (diagramExtensionsHomEquiv _ (twoSidedSliceDiagram Y) T x).val).val := by
  have hx := diagramExtensionsHomEquiv_naturality _ (twoSidedSliceDiagram Y) x (𝟙 _)
  rw [Category.comp_id] at hx
  rw [diagramExtensionsHomEquiv_naturality, sliceExtensions, Equiv.apply_symm_apply, hx,
    simplicialOvercategoryHomEquiv_naturality, ← Category.assoc, productJoinCollapse_parameter,
    Category.assoc]

private theorem twoSidedSliceToExtensions_eq (Y : simplicialJoin A B ⟶ C) :
    twoSidedSliceToExtensions Y =
      (underExtensions (twoSidedSliceDiagram Y) ≫ sliceExtensions Y :) := by
  apply (diagramExtensionsHomEquiv _ Y _).injective
  apply Subtype.ext
  let ι : simplicialUndercategory (twoSidedSliceDiagram Y) ⟶
    simplicialUndercategory (twoSidedSliceDiagram Y) := 𝟙 _
  have h₁ := diagramExtensionsHomEquiv_twoSidedSliceToExtensions Y (𝟙 _)
  have h₂ := sliceExtensions_homEquiv Y (underExtensions (twoSidedSliceDiagram Y))
  have h₃ := underExtensions_homEquiv (twoSidedSliceDiagram Y) ι
  rw [Category.id_comp] at h₁
  have h₃' : (diagramExtensionsHomEquiv _ _ _ (underExtensions (twoSidedSliceDiagram Y))).val =
      leftPointCollapse _ A ≫ (simplicialUndercategoryHomEquiv _ _ ι).val := by
    rw [← h₃, Category.id_comp]
  rw [h₃', simplicialOvercategoryHomEquiv_naturality] at h₂
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  exact Category.assoc _ _ _

private theorem mono_jmap' {A' B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') [Mono f] [Mono g] :
    Mono (jmap' f g) :=
  LeanFormalizations.Quasicategories.simplicialJoin_map_mono f g

private theorem categoricalEquivalences_sliceExtensions [C.Quasicategory]
    (Y : simplicialJoin A B ⟶ C) : categoricalEquivalences (sliceExtensions Y) := by
  let q := simplicialJoinInr A B ≫ Y
  let i := simplicialJoinInl A (Δ[0] : SSet.{u})
  have := quasicategory_simplicialOvercategory q
  have : Mono (middleInclusion A B) := mono_jmap' _ _
  have := quasicategory_diagramExtensions (simplicialJoinInr A B) q
  have : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  refine categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback ((pre i).app (simplicialOvercategory q))
      (constantDiagramPoint (twoSidedSliceDiagram Y))).flip
    (isPullback_diagramExtensionsIntermediate (simplicialJoinInr_middleInclusion A B) Y rfl).flip
    (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_pre_of_mono i _)
    (quasicategoryIsofibrations_diagramExtensionsIntermediate _ _)
    (r := 𝟙 _) (p := overExtensions q A) (q := overExtensions q (simplicialJoin A Δ[0]))
    ?_ ?_ (categoricalEquivalences.id_mem _) (categoricalEquivalences_overExtensions q _)
    (categoricalEquivalences_overExtensions q _) (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · apply (diagramExtensionsHomEquiv _ q _).injective
    apply Subtype.ext
    rw [overExtensions_homEquiv, Category.id_comp, diagramExtensionsHomEquiv_point]
    have e : familyEquiv A _ _ (constantDiagramPoint (twoSidedSliceDiagram Y)) =
        snd _ A ≫ twoSidedSliceDiagram Y := by
      change (β_ (Δ[0] : SSet.{u}) A).hom ≫ uncurry (curry _) = _
      rw [uncurry_curry, braiding_hom_fst_assoc]
    rw [e, simplicialOvercategoryHomEquiv_naturality, twoSidedSliceDiagram_homEquiv,
      ← Category.assoc]
    exact congrArg (· ≫ Y) (productJoinCollapse_projection _ A B)
  · apply (diagramExtensionsHomEquiv _ q _).injective
    apply Subtype.ext
    rw [overExtensions_homEquiv, diagramExtensionsHomEquiv_restrict,
      ← Category.id_comp ((pre i).app _), familyEquiv_pre,
      ← Category.id_comp (overExtensions q (simplicialJoin A Δ[0])), overExtensions_homEquiv,
      simplicialOvercategoryHomEquiv_naturality, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (productJoinCollapse_left i).symm
  · apply (diagramExtensionsHomEquiv _ q _).injective
    apply Subtype.ext
    rw [diagramExtensionsHomEquiv_restrict, whiskerLeft_id, Category.id_comp,
      overExtensions_homEquiv, ← Category.id_comp (sliceExtensions Y), sliceExtensions_homEquiv,
      ← Category.id_comp (pullback.fst _ _), familyEquiv_fst]

/-- For a diagram `Y : A ⋆ B ⟶ C` in an ∞-category, the comparison from the two-sided slice of
`Y` to the ∞-category of extensions of `Y` along `A ⋆ B ⟶ (A ⋆ Δ⁰) ⋆ B` is a categorical
equivalence. -/
theorem categoricalEquivalences_twoSidedSliceToExtensions [C.Quasicategory]
    (Y : simplicialJoin A B ⟶ C) : categoricalEquivalences (twoSidedSliceToExtensions Y) := by
  have := quasicategory_simplicialOvercategory (simplicialJoinInr A B ≫ Y)
  rw [twoSidedSliceToExtensions_eq]
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_underExtensions (twoSidedSliceDiagram Y))
    (categoricalEquivalences_sliceExtensions Y)

end Equivalence

end

end HigherToposTheory
