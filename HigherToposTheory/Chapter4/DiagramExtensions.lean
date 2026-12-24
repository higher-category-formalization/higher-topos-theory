module

public import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import LeanFormalizations.Quasicategories.InternalHomPushout
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# The simplicial set of extensions of a diagram

For a map `i : K ⟶ L` and a diagram `Y : K ⟶ C`, the strict fibre over `Y` of the restriction
`Fun(L, C) ⟶ Fun(K, C)` is written `diagramExtensions i Y`. Its vertices are the diagrams
`L ⟶ C` that restrict to `Y` along `i`. If `C` is an ∞-category and `i` is a monomorphism, the
restriction is an isofibration, so this fibre is the ∞-category of extensions of `Y`.

The main result compares the extensions along two maps `i : K ⟶ L` and `j : K' ⟶ L'` in a
commutative square. If the map from the pushout of `L ⟵ K ⟶ K'` to `L'` is a categorical
equivalence, then restriction from the extensions along `j` to the extensions along `i` is a
categorical equivalence (`categoricalEquivalences_diagramExtensionsRestrict`). It is a trivial Kan
fibration if that map is also a monomorphism (`trivialKanFibrations_diagramExtensionsRestrict`).
This is the form in which
[HTT Proposition A.2.9.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=855) is used in
Corollary A.2.9.15 and Remark A.2.9.16 (April 9, 2017, printed pp. 837–838).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open LeanFormalizations.Quasicategories SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {K L K' L' C : SSet.{u}}

/-- A diagram `Y : K ⟶ C` as a map from the point to `Fun(K, C)`. -/
abbrev constantDiagramPoint (Y : K ⟶ C) : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj C :=
  curry (fst K Δ[0] ≫ Y)

/-- The strict fibre over `Y` of the restriction `Fun(L, C) ⟶ Fun(K, C)` along `i`. -/
abbrev diagramExtensions (i : K ⟶ L) (Y : K ⟶ C) : SSet.{u} :=
  pullback ((pre i).app C) (constantDiagramPoint Y)

private theorem comp_constantDiagramPoint (Y : K ⟶ C) {T : SSet.{u}} (t : T ⟶ Δ[0]) :
    t ≫ constantDiagramPoint Y = curry (fst K T ≫ Y) := by
  rw [constantDiagramPoint, ← curry_natural_left, whiskerLeft_fst_assoc]

/-- A map from `T` to the simplicial set of extensions of `Y` along `i` is a family
`T ⊗ L ⟶ C` that restricts on `T ⊗ K` to `Y` composed with the projection. -/
def diagramExtensionsHomEquiv (i : K ⟶ L) (Y : K ⟶ C) (T : SSet.{u}) :
    (T ⟶ diagramExtensions i Y) ≃ { f : T ⊗ L ⟶ C // (T ◁ i) ≫ f = snd T K ≫ Y } where
  toFun x := ⟨(β_ T L).hom ≫ uncurry (x ≫ pullback.fst _ _), by
    rw [BraidedCategory.braiding_naturality_right_assoc, ← uncurry_pre_app, Category.assoc,
      pullback.condition, ← Category.assoc, comp_constantDiagramPoint, uncurry_curry,
      braiding_hom_fst_assoc]⟩
  invFun f := pullback.lift (curry ((β_ L T).hom ≫ f.val)) (stdSimplex.isTerminalObj₀.from T) (by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, comp_constantDiagramPoint, uncurry_curry,
      BraidedCategory.braiding_naturality_left_assoc, f.property, braiding_hom_snd_assoc])
  left_inv x := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, SymmetricCategory.symmetry_assoc, curry_uncurry]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv f := by
    apply Subtype.ext
    dsimp only
    rw [pullback.lift_fst, uncurry_curry, SymmetricCategory.symmetry_assoc]

/-- The family of a map `T ⟶ diagramExtensions i Y` is the transpose of the composite with the
projection to `Fun(L, C)`. -/
theorem diagramExtensionsHomEquiv_apply (i : K ⟶ L) (Y : K ⟶ C) {T : SSet.{u}}
    (x : T ⟶ diagramExtensions i Y) :
    (diagramExtensionsHomEquiv i Y T x).val = (β_ T L).hom ≫ uncurry (x ≫ pullback.fst _ _) := by
  rfl

/-- The universal property of the extensions is natural in the test object. -/
theorem diagramExtensionsHomEquiv_naturality (i : K ⟶ L) (Y : K ⟶ C) {S T : SSet.{u}}
    (t : S ⟶ T) (x : T ⟶ diagramExtensions i Y) :
    (diagramExtensionsHomEquiv i Y S (t ≫ x)).val =
      (t ▷ L) ≫ (diagramExtensionsHomEquiv i Y T x).val := by
  change (β_ S L).hom ≫ uncurry ((t ≫ x) ≫ pullback.fst _ _) =
    (t ▷ L) ≫ (β_ T L).hom ≫ uncurry (x ≫ pullback.fst _ _)
  rw [Category.assoc, uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]

/-- The vertices of `diagramExtensions i Y` are the diagrams on `L` that restrict to `Y`. -/
def diagramExtensionsVertexEquiv (i : K ⟶ L) (Y : K ⟶ C) :
    (diagramExtensions i Y) _⦋0⦌ ≃ { f : L ⟶ C // i ≫ f = Y } where
  toFun x := ⟨lift (stdSimplex.isTerminalObj₀.from L) (𝟙 L) ≫
      (diagramExtensionsHomEquiv i Y Δ[0] (yonedaEquiv.symm x)).val, by
    have h : i ≫ lift (stdSimplex.isTerminalObj₀.from L) (𝟙 L) =
        lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫ (Δ[0] ◁ i) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [← Category.assoc, h, Category.assoc,
      (diagramExtensionsHomEquiv i Y Δ[0] (yonedaEquiv.symm x)).property, lift_snd_assoc,
      Category.id_comp]⟩
  invFun f := yonedaEquiv ((diagramExtensionsHomEquiv i Y Δ[0]).symm
    ⟨snd _ L ≫ f.val, by rw [whiskerLeft_snd_assoc, f.property]⟩)
  left_inv x := by
    apply yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply (diagramExtensionsHomEquiv i Y Δ[0]).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    dsimp only
    rw [← Category.assoc]
    have h : snd (Δ[0] : SSet.{u}) L ≫ lift (stdSimplex.isTerminalObj₀.from L) (𝟙 L) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [h, Category.id_comp]
  right_inv f := by
    apply Subtype.ext
    dsimp only
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, lift_snd_assoc, Category.id_comp]

/-- The family over the point that classifies a vertex of `diagramExtensions i Y` is constant with
value the corresponding diagram on `L`. -/
theorem diagramExtensionsHomEquiv_vertex (i : K ⟶ L) (Y : K ⟶ C)
    (x : (diagramExtensions i Y) _⦋0⦌) :
    (diagramExtensionsHomEquiv i Y Δ[0] (yonedaEquiv.symm x)).val =
      snd _ L ≫ (diagramExtensionsVertexEquiv i Y x).val := by
  have h : snd (Δ[0] : SSet.{u}) L ≫ lift (stdSimplex.isTerminalObj₀.from L) (𝟙 L) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  change _ = snd _ L ≫ lift _ _ ≫ _
  rw [← Category.assoc, h, Category.id_comp]

/-- For a monomorphism `i` and an ∞-category `C`, the extensions of `Y` along `i` form an
∞-category. -/
theorem quasicategory_diagramExtensions [C.Quasicategory] (i : K ⟶ L) [Mono i] (Y : K ⟶ C) :
    (diagramExtensions i Y).Quasicategory := by
  exact (quasicategory_and_isofibration_of_isPullback
    (IsPullback.of_hasPullback ((pre i).app C) (constantDiagramPoint Y))
    (quasicategoryIsofibrations_pre_of_mono i C)).1

section Evaluation

/-- Evaluation of the extensions of `Y` at a vertex of `L`. -/
def diagramExtensionsEval (i : K ⟶ L) (Y : K ⟶ C) (v : (Δ[0] : SSet.{u}) ⟶ L) :
    diagramExtensions i Y ⟶ C :=
  lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ v) ≫ (diagramExtensionsHomEquiv i Y _ (𝟙 _)).val

/-- On a family of extensions, evaluation at `v` restricts the family to `v`. -/
theorem comp_diagramExtensionsEval (i : K ⟶ L) (Y : K ⟶ C) (v : (Δ[0] : SSet.{u}) ⟶ L)
    {T : SSet.{u}} (x : T ⟶ diagramExtensions i Y) :
    x ≫ diagramExtensionsEval i Y v =
      lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T ≫ v) ≫
        (diagramExtensionsHomEquiv i Y T x).val := by
  have hx := diagramExtensionsHomEquiv_naturality i Y x (𝟙 _)
  rw [Category.comp_id] at hx
  have e : x ≫ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ v) =
      lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T ≫ v) ≫ (x ▷ L) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, Category.assoc, whiskerRight_snd, lift_snd,
        ← Category.assoc x]
      exact congrArg (· ≫ v) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [hx, diagramExtensionsEval, ← Category.assoc, e, Category.assoc]

/-- The value at `v` of a vertex of `diagramExtensions i Y` is the value at `v` of the
corresponding diagram on `L`. -/
theorem diagramExtensionsEval_vertex (i : K ⟶ L) (Y : K ⟶ C) (v : (Δ[0] : SSet.{u}) ⟶ L)
    (x : (diagramExtensions i Y) _⦋0⦌) :
    yonedaEquiv.symm x ≫ diagramExtensionsEval i Y v =
      v ≫ (diagramExtensionsVertexEquiv i Y x).val := by
  have e : lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ v) =
      v ≫ lift (stdSimplex.isTerminalObj₀.from L) (𝟙 L) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [lift_snd, Category.assoc, lift_snd, Category.comp_id,
        stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
        Category.id_comp]
  rw [comp_diagramExtensionsEval, e, Category.assoc]
  rfl

end Evaluation

section Restriction

variable {i : K ⟶ L} {j : K' ⟶ L'} {f : K ⟶ K'} {g : L ⟶ L'}

/-- In a commutative square `i ≫ g = f ≫ j`, an extension along `j` restricts to an extension
along `i`. -/
def diagramExtensionsRestrict (w : i ≫ g = f ≫ j) (X : K' ⟶ C) {Y : K ⟶ C} (h : f ≫ X = Y) :
    diagramExtensions j X ⟶ diagramExtensions i Y :=
  pullback.lift (pullback.fst _ _ ≫ (pre g).app C) (pullback.snd _ _) (by
    have hw : (pre g).app C ≫ (pre i).app C = (pre j).app C ≫ (pre f).app C := by
      change (pre g ≫ pre i).app C = (pre j ≫ pre f).app C
      rw [← pre_map, ← pre_map, w]
    rw [Category.assoc, hw, pullback.condition_assoc]
    congr 1
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, uncurry_curry, whiskerRight_fst_assoc, h])

/-- On a family of extensions, the restriction precomposes with `g`. -/
theorem diagramExtensionsHomEquiv_restrict (w : i ≫ g = f ≫ j) (X : K' ⟶ C) {Y : K ⟶ C}
    (h : f ≫ X = Y) {T : SSet.{u}} (x : T ⟶ diagramExtensions j X) :
    (diagramExtensionsHomEquiv i Y T (x ≫ diagramExtensionsRestrict w X h)).val =
      (T ◁ g) ≫ (diagramExtensionsHomEquiv j X T x).val := by
  change (β_ T L).hom ≫ uncurry ((x ≫ diagramExtensionsRestrict w X h) ≫ pullback.fst _ _) =
    (T ◁ g) ≫ (β_ T L').hom ≫ uncurry (x ≫ pullback.fst _ _)
  rw [Category.assoc, diagramExtensionsRestrict, pullback.lift_fst, ← Category.assoc,
    uncurry_pre_app, BraidedCategory.braiding_naturality_right_assoc]

/-- On vertices, the restriction precomposes a diagram on `L'` with `g`. -/
theorem diagramExtensionsVertexEquiv_restrict (w : i ≫ g = f ≫ j) (X : K' ⟶ C) {Y : K ⟶ C}
    (h : f ≫ X = Y) (x : (diagramExtensions j X) _⦋0⦌) :
    (diagramExtensionsVertexEquiv i Y ((diagramExtensionsRestrict w X h).app _ x)).val =
      g ≫ (diagramExtensionsVertexEquiv j X x).val := by
  change lift _ _ ≫ (diagramExtensionsHomEquiv i Y Δ[0] (yonedaEquiv.symm
    ((diagramExtensionsRestrict w X h).app _ x))).val =
      g ≫ lift _ _ ≫ (diagramExtensionsHomEquiv j X Δ[0] (yonedaEquiv.symm x)).val
  rw [← yonedaEquiv_symm_comp, diagramExtensionsHomEquiv_restrict, ← Category.assoc,
    ← Category.assoc]
  congr 1

/-- Restriction of extensions is compatible with evaluation at a vertex of `L`. -/
theorem diagramExtensionsRestrict_eval (w : i ≫ g = f ≫ j) (X : K' ⟶ C) {Y : K ⟶ C}
    (h : f ≫ X = Y) (v : (Δ[0] : SSet.{u}) ⟶ L) :
    diagramExtensionsRestrict w X h ≫ diagramExtensionsEval i Y v =
      diagramExtensionsEval j X (v ≫ g) := by
  have h₁ := comp_diagramExtensionsEval i Y v (𝟙 _ ≫ diagramExtensionsRestrict w X h)
  have h₂ := comp_diagramExtensionsEval j X (v ≫ g) (𝟙 _)
  rw [diagramExtensionsHomEquiv_restrict, Category.id_comp] at h₁
  rw [Category.id_comp] at h₂
  have e : lift (𝟙 (diagramExtensions j X)) (stdSimplex.isTerminalObj₀.from _ ≫ v) ≫ (_ ◁ g) =
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ v ≫ g) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h₁, h₂, ← Category.assoc, e]

private theorem categoricalEquivalences_restrict_same [C.Quasicategory] {L₁ L₂ : SSet.{u}}
    (a : K ⟶ L₁) (b : K ⟶ L₂) [Mono a] [Mono b] (c : L₁ ⟶ L₂) (hc : a ≫ c = b)
    (h : categoricalEquivalences c) (X : K ⟶ C) :
    categoricalEquivalences (diagramExtensionsRestrict (i := a) (j := b) (f := 𝟙 K) (g := c)
      (by rw [hc, Category.id_comp]) X (Category.id_comp X)) := by
  have hpre : (pre b).app C ≫ 𝟙 _ = (pre c).app C ≫ (pre a).app C := by
    change _ = (pre c ≫ pre a).app C
    rw [← pre_map, hc, Category.comp_id]
  refine categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback ((pre b).app C) (constantDiagramPoint X)).flip
    (IsPullback.of_hasPullback ((pre a).app C) (constantDiagramPoint X)).flip
    (quasicategoryIsofibrations_pre_of_mono b C) (quasicategoryIsofibrations_pre_of_mono a C)
    (r := 𝟙 _) (p := 𝟙 _) (q := (pre c).app C) (by rw [Category.comp_id, Category.id_comp]) hpre
    (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)
    ((categoricalEquivalences_iff_pre c).1 h C) ?_ ?_
  · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm
  · exact pullback.lift_fst _ _ _

private theorem isIso_restrict_of_isPushout (po : IsPushout i f g j) (X : K' ⟶ C) {Y : K ⟶ C}
    (h : f ≫ X = Y) : IsIso (diagramExtensionsRestrict po.w X h) := by
  refine isIso_of_yoneda_map_bijective _ fun T ↦ ?_
  have pT : IsPushout (T ◁ i) (T ◁ f) (T ◁ g) (T ◁ j) := po.map (tensorLeft T)
  constructor
  · intro x y hxy
    apply (diagramExtensionsHomEquiv j X T).injective
    apply Subtype.ext
    apply pT.hom_ext
    · rw [← diagramExtensionsHomEquiv_restrict po.w X h,
        ← diagramExtensionsHomEquiv_restrict po.w X h]
      exact congrArg (fun z ↦ (diagramExtensionsHomEquiv i Y T z).val) hxy
    · rw [(diagramExtensionsHomEquiv j X T x).property,
        (diagramExtensionsHomEquiv j X T y).property]
  · intro y
    let y' := diagramExtensionsHomEquiv i Y T y
    have hy : (T ◁ i) ≫ y'.val = (T ◁ f) ≫ snd T K' ≫ X := by
      rw [y'.property, whiskerLeft_snd_assoc, h]
    refine ⟨(diagramExtensionsHomEquiv j X T).symm ⟨pT.desc y'.val (snd T K' ≫ X) hy,
      pT.inr_desc _ _ _⟩, ?_⟩
    apply (diagramExtensionsHomEquiv i Y T).injective
    apply Subtype.ext
    dsimp only
    rw [diagramExtensionsHomEquiv_restrict, Equiv.apply_symm_apply]
    exact pT.inl_desc _ _ _

private theorem restrict_eq_comp (w : i ≫ g = f ≫ j) (X : K' ⟶ C) {Y : K ⟶ C} (h : f ≫ X = Y) :
    diagramExtensionsRestrict w X h =
      diagramExtensionsRestrict (i := pushout.inr i f) (j := j) (f := 𝟙 K')
          (g := pushout.desc g j w) (by rw [pushout.inr_desc, Category.id_comp]) X
          (Category.id_comp X) ≫
        diagramExtensionsRestrict (IsPushout.of_hasPushout i f).w X h := by
  let r := diagramExtensionsRestrict (i := pushout.inr i f) (j := j) (f := 𝟙 K')
    (g := pushout.desc g j w) (by rw [pushout.inr_desc, Category.id_comp]) X (Category.id_comp X)
  apply (diagramExtensionsHomEquiv i Y _).injective
  apply Subtype.ext
  rw [← Category.id_comp (diagramExtensionsRestrict w X h),
    ← Category.id_comp (r ≫ diagramExtensionsRestrict (IsPushout.of_hasPushout i f).w X h),
    ← Category.assoc,
    diagramExtensionsHomEquiv_restrict, diagramExtensionsHomEquiv_restrict,
    diagramExtensionsHomEquiv_restrict, ← whiskerLeft_comp_assoc, pushout.inl_desc]

/-- Let `i : K ⟶ L` and `j : K' ⟶ L'` be monomorphisms in a commutative square, and suppose that
the map from the pushout of `L ⟵ K ⟶ K'` to `L'` is a categorical equivalence. For every
∞-category `C` and every diagram `X : K' ⟶ C`, restriction from the extensions of `X` along `j`
to the extensions of `X|_K` along `i` is a categorical equivalence. -/
theorem categoricalEquivalences_diagramExtensionsRestrict [C.Quasicategory] [Mono i] [Mono j]
    (w : i ≫ g = f ≫ j) (hw : categoricalEquivalences (pushout.desc g j w))
    (X : K' ⟶ C) {Y : K ⟶ C} (h : f ≫ X = Y) :
    categoricalEquivalences (diagramExtensionsRestrict w X h) := by
  let po := IsPushout.of_hasPushout i f
  have : Mono (pushout.inr i f) :=
    (MorphismProperty.monomorphisms SSet.{u}).of_isPushout po.flip (inferInstance : Mono i)
  let r := diagramExtensionsRestrict (i := pushout.inr i f) (j := j) (f := 𝟙 K')
    (g := pushout.desc g j w) (by rw [pushout.inr_desc, Category.id_comp]) X (Category.id_comp X)
  have hr : categoricalEquivalences r :=
    categoricalEquivalences_restrict_same (pushout.inr i f) j _ (pushout.inr_desc _ _ _) hw X
  have := isIso_restrict_of_isPushout po X h
  rw [restrict_eq_comp w X h]
  exact categoricalEquivalences.comp_mem _ _ hr (categoricalEquivalences.of_isIso _)

end Restriction

section Composition

variable {K₀ : SSet.{u}} {i : K₀ ⟶ K} {j : K ⟶ L} {k : K₀ ⟶ L}

/-- Restriction from the extensions of `Y₀ : K₀ ⟶ C` to `L` to those to an intermediate `K`. -/
abbrev diagramExtensionsIntermediate (hk : i ≫ j = k) (Y₀ : K₀ ⟶ C) :
    diagramExtensions k Y₀ ⟶ diagramExtensions i Y₀ :=
  diagramExtensionsRestrict (i := i) (j := k) (f := 𝟙 K₀) (g := j)
    (by rw [hk, Category.id_comp]) Y₀ (Category.id_comp Y₀)

private theorem isPullback_fst_intermediate (hk : i ≫ j = k) (Y₀ : K₀ ⟶ C) :
    IsPullback (pullback.fst _ _) (diagramExtensionsIntermediate hk Y₀) ((pre j).app C)
      (pullback.fst ((pre i).app C) (constantDiagramPoint Y₀)) := by
  refine IsPullback.of_bot (h₃₁ := constantDiagramPoint Y₀) (v₂₁ := pullback.snd _ _)
    (v₂₂ := (pre i).app C) ?_ (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback ((pre i).app C) (constantDiagramPoint Y₀)).flip.flip
  have hpre : (pre j).app C ≫ (pre i).app C = (pre k).app C := by
    change (pre j ≫ pre i).app C = _
    rw [← pre_map, hk]
  rw [hpre, diagramExtensionsIntermediate, diagramExtensionsRestrict, pullback.lift_snd]
  exact IsPullback.of_hasPullback ((pre k).app C) (constantDiagramPoint Y₀)

/-- Restriction to an intermediate simplicial set is an isofibration. -/
theorem quasicategoryIsofibrations_diagramExtensionsIntermediate [C.Quasicategory] [Mono j]
    (hk : i ≫ j = k) (Y₀ : K₀ ⟶ C) :
    quasicategoryIsofibrations (diagramExtensionsIntermediate hk Y₀) :=
  quasicategoryIsofibrations.of_isPullback (isPullback_fst_intermediate hk Y₀)
    (quasicategoryIsofibrations_pre_of_mono j C)

private theorem trivialKanFibrations_of_isofibration {X S : SSet.{u}} [S.Quasicategory] {p : X ⟶ S}
    (hp : quasicategoryIsofibrations p) (h : categoricalEquivalences p) :
    trivialKanFibrations p := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨categoricalFibrations_of_quasicategoryIsofibrations hp, h⟩

/-- Let `i : K ⟶ L` and `j : K' ⟶ L'` be monomorphisms in a commutative square, and suppose that
the map from the pushout of `L ⟵ K ⟶ K'` to `L'` is a monomorphism. Then restriction from the
extensions of `X` along `j` to the extensions of `X|_K` along `i` is an isofibration. -/
theorem quasicategoryIsofibrations_diagramExtensionsRestrict {K L K' L' : SSet.{u}}
    [C.Quasicategory] {i : K ⟶ L} {j : K' ⟶ L'} {f : K ⟶ K'} {g : L ⟶ L'}
    (w : i ≫ g = f ≫ j) (hm : Mono (pushout.desc g j w)) (X : K' ⟶ C) {Y : K ⟶ C}
    (h : f ≫ X = Y) : quasicategoryIsofibrations (diagramExtensionsRestrict w X h) := by
  have := isIso_restrict_of_isPushout (IsPushout.of_hasPushout i f) X h
  rw [restrict_eq_comp w X h]
  exact MorphismProperty.comp_mem _ _ _
    (quasicategoryIsofibrations_diagramExtensionsIntermediate (pushout.inr_desc _ _ _) X)
    (MorphismProperty.of_isIso _ _)

/-- In the situation of `categoricalEquivalences_diagramExtensionsRestrict`, suppose also that the
map from the pushout to `L'` is a monomorphism. Then restriction of extensions is a trivial Kan
fibration. -/
theorem trivialKanFibrations_diagramExtensionsRestrict {K L K' L' : SSet.{u}} [C.Quasicategory]
    {i : K ⟶ L} {j : K' ⟶ L'} {f : K ⟶ K'} {g : L ⟶ L'} [Mono i] [Mono j]
    (w : i ≫ g = f ≫ j) (hw : categoricalEquivalences (pushout.desc g j w))
    (hm : Mono (pushout.desc g j w)) (X : K' ⟶ C) {Y : K ⟶ C} (h : f ≫ X = Y) :
    trivialKanFibrations (diagramExtensionsRestrict w X h) := by
  let po := IsPushout.of_hasPushout i f
  have : Mono (pushout.inr i f) :=
    (MorphismProperty.monomorphisms SSet.{u}).of_isPushout po.flip (inferInstance : Mono i)
  have := quasicategory_diagramExtensions i Y
  have := quasicategory_diagramExtensions (pushout.inr i f) X
  let r := diagramExtensionsIntermediate (i := pushout.inr i f) (j := pushout.desc g j w)
    (pushout.inr_desc _ _ _) X
  have hr : trivialKanFibrations r := trivialKanFibrations_of_isofibration
    (quasicategoryIsofibrations_diagramExtensionsIntermediate _ X)
    (categoricalEquivalences_restrict_same (pushout.inr i f) j _ (pushout.inr_desc _ _ _) hw X)
  have := isIso_restrict_of_isPushout po X h
  rw [restrict_eq_comp w X h, trivialKanFibrations_eq_rlp_monomorphisms]
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr
  exact MorphismProperty.comp_mem _ _ _ hr (MorphismProperty.of_isIso _ _)

/-- An extension `Y` of `Y₀` as a map from the point to the extensions of `Y₀`. -/
def diagramExtensionsPoint (i : K₀ ⟶ K) {Y₀ : K₀ ⟶ C} (Y : K ⟶ C) (h : i ≫ Y = Y₀) :
    (Δ[0] : SSet.{u}) ⟶ diagramExtensions i Y₀ :=
  (diagramExtensionsHomEquiv i Y₀ Δ[0]).symm
    ⟨snd _ K ≫ Y, by rw [whiskerLeft_snd_assoc, h]⟩

/-- The point of an extension `Y` is the constant family on `Y`. -/
theorem diagramExtensionsHomEquiv_point (i : K₀ ⟶ K) {Y₀ : K₀ ⟶ C} (Y : K ⟶ C)
    (h : i ≫ Y = Y₀) :
    (diagramExtensionsHomEquiv i Y₀ Δ[0] (diagramExtensionsPoint i Y h)).val = snd _ K ≫ Y :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

private theorem diagramExtensionsPoint_fst (i : K₀ ⟶ K) {Y₀ : K₀ ⟶ C} (Y : K ⟶ C)
    (h : i ≫ Y = Y₀) :
    diagramExtensionsPoint i Y h ≫ pullback.fst _ _ = constantDiagramPoint Y := by
  change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
  rw [pullback.lift_fst, braiding_hom_snd_assoc]

/-- The extensions of `Y : K ⟶ C` along `j` are the fibre over `Y` of the restriction from the
extensions of `Y|_{K₀}` to `L` to the extensions of `Y|_{K₀}` to `K`. -/
theorem isPullback_diagramExtensionsIntermediate (hk : i ≫ j = k) {Y₀ : K₀ ⟶ C} (Y : K ⟶ C)
    (h : i ≫ Y = Y₀) :
    IsPullback (diagramExtensionsRestrict (i := k) (j := j) (f := i) (g := 𝟙 L)
        (by rw [hk, Category.comp_id]) Y h) (pullback.snd _ _)
      (diagramExtensionsIntermediate hk Y₀) (diagramExtensionsPoint i Y h) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := pullback.fst _ _)
    (v₁₃ := (pre j).app C) ?_ ?_ (isPullback_fst_intermediate hk Y₀)
  · have e : diagramExtensionsRestrict (i := k) (j := j) (f := i) (g := 𝟙 L)
        (by rw [hk, Category.comp_id]) Y h ≫ pullback.fst _ _ = pullback.fst _ _ := by
      rw [diagramExtensionsRestrict, pullback.lift_fst, pre_id]
      exact Category.comp_id _
    rw [e, diagramExtensionsPoint_fst]
    exact IsPullback.of_hasPullback ((pre j).app C) (constantDiagramPoint Y)
  · apply (diagramExtensionsHomEquiv i Y₀ _).injective
    apply Subtype.ext
    rw [← Category.id_comp (diagramExtensionsRestrict _ _ _), Category.assoc, ← Category.assoc,
      diagramExtensionsHomEquiv_restrict, diagramExtensionsHomEquiv_restrict, whiskerLeft_id,
      Category.id_comp, (diagramExtensionsHomEquiv j Y _ (𝟙 _)).property,
      diagramExtensionsHomEquiv_naturality, diagramExtensionsPoint, Equiv.apply_symm_apply,
      whiskerRight_snd_assoc]

end Composition

end

end HigherToposTheory
