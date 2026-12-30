module

public import HigherToposTheory.Chapter6.SpacesSliceMapping
public import HigherToposTheory.Chapter6.KanSliceNerveAdjoints
public import HigherToposTheory.Chapter6.RealizationConnectivityCriterion
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter6.SpacesSliceMapping
import all HigherToposTheory.Chapter6.KanSliceNerveAdjoints
import all HigherToposTheory.Chapter6.RealizationConnectivityCriterion
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter2.CoherentNerveRightMapping
import HigherToposTheory.Chapter2.RightMappingGeometricCounit
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# The Kan model of the 6.5.1.14 test in spaces (HTT Proposition 6.5.3.10, Hub #3459)

[HTT Proposition 6.5.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678),
[HTT Corollary 6.5.1.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679),
[HTT Proposition 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=696).

In the coherent nerve of Kan fibrations over a Kan complex `Y`, the object of a fibration
`p : A → Y` is `k`-truncated iff its fibers are, the identity of `Y` is final, and the
strict relative mapping objects `Map_{/Y}(Z, A)` are the enriched slice mapping objects.
Hence, for `f = j ≫ q` with `j` a weak equivalence and `q` a Kan fibration, the Brown-type
test "precomposition with `f` on `Map_{/Y}(-, A)` is an equivalence for every Kan fibration
with `k`-truncated fibers" makes `q → id_Y` a `k`-truncation localization in that nerve.
Transported along any categorical equivalence with the slice `S_{/Y}` identifying `q` with
`f`, this is the final relative truncation of `spacesEdge f` required by HTT 6.5.1.14.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift toUnit)
open HigherToposTheory HigherToposTheory.RealizationConnectivity HigherToposTheory.SplitUniverseQuillen
open HigherToposTheory.KanSliceBaseChange
open LeanFormalizations.Quasicategories
open scoped Simplicial SimplicialUnstraightening

universe u

public section
noncomputable section
namespace HigherToposTheory.SpacesSliceMapping

theorem ulift_lift_point {X Y : SSet.{u}} (u₀ : 𝟙_ SSet.{u} ⟶ X) :
    lift (toUnit ((SSet.uliftFunctor.{u + 1, u}).obj Y) ≫
        Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫ (SSet.uliftFunctor.{u + 1, u}).map u₀)
        (𝟙 _) ≫ Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} X Y =
      (SSet.uliftFunctor.{u + 1, u}).map (lift (toUnit Y ≫ u₀) (𝟙 Y)) := by
  rw [← Category.assoc, Functor.Monoidal.toUnit_ε, ← Functor.map_comp,
    ← (SSet.uliftFunctor.{u + 1, u}).map_id, Functor.Monoidal.lift_μ]

/-- Precomposition with a lifted point is the lift of precomposition with the point. -/
theorem lift_liftPoint_eComp {C : Type (u + 1)} [EnrichedCategory SSet.{u} C] {b c z : C}
    (u₀ : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    lift (toUnit _ ≫ liftPointEquiv.{u, u + 1} _ u₀) (𝟙 _) ≫
        eComp SSet.{u + 1} (C := lifted.{u, u + 1} C) b c z =
      (SSet.uliftFunctor.{u + 1, u}).map (lift (toUnit _ ≫ u₀) (𝟙 _) ≫ eComp SSet.{u} b c z) := by
  rw [liftPointEquiv_apply]
  change lift _ _ ≫ Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} _ _ ≫
    (SSet.uliftFunctor.{u + 1, u}).map (eComp SSet.{u} b c z) = _
  rw [Functor.map_comp, ← Category.assoc]
  exact congrArg (· ≫ _) (ulift_lift_point (Y := c ⟶[SSet.{u}] z) u₀)


/-- The first projection of the strict relative mapping object, into the internal hom. -/
def sliceFst {A B : SSet.{u}} (p : A ⟶ B) {X : SSet.{u}} (b : X ⟶ B) :
    sliceHom p b ⟶ (ihom X).obj A :=
  pullback.fst _ _

theorem sliceFst_condition {A B : SSet.{u}} (p : A ⟶ B) {X : SSet.{u}} (b : X ⟶ B) :
    sliceFst p b ≫ (ihom X).map p = toUnit _ ≫ curry ((ρ_ X).hom ≫ b) := by
  have h := pullback.condition (f := (homObj X).map p) (g := homPoint b)
  exact h.trans (congrArg (· ≫ homPoint b) (Subsingleton.elim _ _))

theorem uncurry_sliceFst {A B : SSet.{u}} (p : A ⟶ B) {X : SSet.{u}} (b : X ⟶ B) {K : SSet.{u}}
    (h : K ⟶ sliceHom p b) : uncurry (h ≫ sliceFst p b) ≫ p = fst X K ≫ b := by
  rw [← uncurry_natural_right, Category.assoc, sliceFst_condition, ← Category.assoc,
    Subsingleton.elim (h ≫ toUnit _) (toUnit K), uncurry_natural_left, uncurry_curry,
    ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_toUnit_comp_rightUnitor_hom]

/-- Lift a family of maps into the strict relative mapping object. -/
def sliceLift {A B : SSet.{u}} (p : A ⟶ B) {X : SSet.{u}} (b : X ⟶ B) {K : SSet.{u}}
    (m : K ⟶ (ihom X).obj A) (hm : m ≫ (ihom X).map p = toUnit K ≫ curry ((ρ_ X).hom ≫ b)) :
    K ⟶ sliceHom p b :=
  pullback.lift m (toUnit K) (by exact hm)

@[reassoc (attr := simp)]
theorem sliceLift_fst {A B : SSet.{u}} (p : A ⟶ B) {X : SSet.{u}} (b : X ⟶ B) {K : SSet.{u}}
    (m : K ⟶ (ihom X).obj A) (hm : m ≫ (ihom X).map p = toUnit K ≫ curry ((ρ_ X).hom ≫ b)) :
    sliceLift p b m hm ≫ sliceFst p b = m :=
  pullback.lift_fst _ _ _

theorem sliceHom_ext {A B : SSet.{u}} (p : A ⟶ B) {X : SSet.{u}} (b : X ⟶ B) {K : SSet.{u}}
    {h h' : K ⟶ sliceHom p b} (e : h ≫ sliceFst p b = h' ≫ sliceFst p b) : h = h' :=
  pullback.hom_ext e (Subsingleton.elim _ _)

/-- Simplicial families in the strict relative mapping object are parameterized slice maps. -/
def sliceHomEquiv {A B : SSet.{u}} (p : A ⟶ B) {X : SSet.{u}} (b : X ⟶ B) (K : SSet.{u}) :
    (K ⟶ sliceHom p b) ≃ SliceParameterizedMap (Over.mk b) (Over.mk p) K where
  toFun h := ⟨uncurry (h ≫ sliceFst p b), uncurry_sliceFst p b h⟩
  invFun f := sliceLift p b (curry f.val) (by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry,
      ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_toUnit_comp_rightUnitor_hom]
    exact f.property)
  left_inv h := by
    apply sliceHom_ext
    rw [sliceLift_fst, curry_uncurry]
  right_inv f := by
    apply Subtype.ext
    change uncurry (sliceLift _ _ _ _ ≫ sliceFst p b) = f.val
    rw [sliceLift_fst, uncurry_curry]

theorem sliceHomEquiv_naturality {A B : SSet.{u}} (p : A ⟶ B) {X : SSet.{u}} (b : X ⟶ B)
    {K L : SSet.{u}} (g : K ⟶ L) (h : L ⟶ sliceHom p b) :
    (sliceHomEquiv p b K (g ≫ h)).val = X ◁ g ≫ (sliceHomEquiv p b L h).val := by
  change uncurry ((g ≫ h) ≫ sliceFst p b) = _ ◁ g ≫ uncurry (h ≫ sliceFst p b)
  rw [Category.assoc, uncurry_natural_left]

/-- The strict relative mapping object is the slice mapping object. -/
def sliceHomIso {A B : SSet.{u}} (p : A ⟶ B) {X : SSet.{u}} (b : X ⟶ B) :
    sliceHom p b ≅ sliceEnrichedMapping (Over.mk b) (Over.mk p) :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    (SSet.yonedaEquiv.symm.trans (sliceHomEquiv p b (SSet.stdSimplex.obj d.unop)))) (by
      intro d e r
      apply ConcreteCategory.hom_ext
      intro x
      apply Subtype.ext
      change (sliceHomEquiv p b _ (SSet.yonedaEquiv.symm ((sliceHom p b).map r x))).val =
        X ◁ SSet.stdSimplex.map r.unop ≫ (sliceHomEquiv p b _ (SSet.yonedaEquiv.symm x)).val
      rw [← sliceHomEquiv_naturality]
      congr 2
      simpa only [Quiver.Hom.op_unop] using
        (SSet.yonedaEquiv_symm_naturality_left (X := sliceHom p b) r.unop x).symm)

private theorem sliceHomIso_hom_app_val {A B : SSet.{u}} (p : A ⟶ B) {X : SSet.{u}} (b : X ⟶ B)
    (d : SimplexCategoryᵒᵖ) (x : (sliceHom p b).obj d) :
    ((sliceHomIso p b).hom.app d x).val = uncurry (SSet.yonedaEquiv.symm x ≫ sliceFst p b) :=
  rfl

/-- The point of the slice mapping object given by a map over the base. -/
def slicePoint {S : SSet.{u}} {A B : Over S} (g : A ⟶ B) :
    𝟙_ SSet.{u} ⟶ sliceEnrichedMapping A B where
  app _ := ↾(fun _ ↦ ⟨fst _ _ ≫ g.left, by rw [Category.assoc, Over.w]⟩)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro _
    apply Subtype.ext
    change fst _ _ ≫ g.left = _ ◁ _ ≫ fst _ _ ≫ g.left
    rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]

theorem slicePrecomp_sliceFst {A B : SSet.{u}} (p : A ⟶ B) {X Y : SSet.{u}} (w : X ⟶ Y)
    (b : Y ⟶ B) (b' : X ⟶ B) (hb : w ≫ b = b') :
    slicePrecomp p w b b' hb ≫ sliceFst p b' = sliceFst p b ≫ (pre w).app A :=
  slicePrecomp_fst p w b b' hb

/-- Precomposition on strict relative mapping objects is enriched precomposition in the slice. -/
theorem slicePrecomp_sliceHomIso {A B : SSet.{u}} (p : A ⟶ B) {X Y : SSet.{u}} (w : X ⟶ Y)
    (b : Y ⟶ B) (b' : X ⟶ B) (hb : w ≫ b = b') :
    slicePrecomp p w b b' hb ≫ (sliceHomIso p b').hom =
      (sliceHomIso p b).hom ≫
        lift (toUnit _ ≫ slicePoint (Over.homMk w hb : Over.mk b' ⟶ Over.mk b)) (𝟙 _) ≫
          eComp SSet.{u} (Over.mk b') (Over.mk b) (Over.mk p) := by
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  change uncurry (SSet.yonedaEquiv.symm ((slicePrecomp p w b b' hb).app (op n) x) ≫
      sliceFst p b') =
    lift (fst _ _ ≫ w) (snd _ _) ≫ uncurry (SSet.yonedaEquiv.symm x ≫ sliceFst p b)
  rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, slicePrecomp_sliceFst, ← Category.assoc,
    uncurry_pre_app]
  congr 1

theorem uncurry_sliceFst_self {A B : SSet.{u}} (p : A ⟶ B) {X : SSet.{u}} (b : X ⟶ B) :
    uncurry (sliceFst p b) ≫ p = fst X _ ≫ b := by
  simpa only [Category.id_comp] using uncurry_sliceFst p b (𝟙 _)

private theorem point_ext {K : SSet.{u}} (f g : K ⟶ (Δ[0] : SSet.{u})) : f = g :=
  stdSimplex.isTerminalObj₀.hom_ext f g

/-- At a point, the strict relative mapping object is the fiber. -/
def sliceHomPointIso {A B : SSet.{u}} (p : A ⟶ B) (v : (Δ[0] : SSet.{u}) ⟶ B) :
    sliceHom p v ≅ pullback p v where
  hom := pullback.lift (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ uncurry (sliceFst p v))
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, uncurry_sliceFst_self, CartesianMonoidalCategory.lift_fst_assoc])
  inv := sliceLift p v (curry (snd _ _ ≫ pullback.fst p v)) (by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry,
      ← Category.assoc (_ ◁ toUnit _), CartesianMonoidalCategory.whiskerLeft_toUnit_comp_rightUnitor_hom,
      Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ v) (point_ext _ _))
  hom_inv_id := by
    apply sliceHom_ext
    rw [Category.assoc, sliceLift_fst, Category.id_comp, ← curry_natural_left]
    apply uncurry_injective
    rw [uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd_assoc, pullback.lift_fst,
      ← Category.assoc]
    convert Category.id_comp _
    apply CartesianMonoidalCategory.hom_ext
    · exact point_ext _ _
    · simp
  inv_hom_id := by
    apply pullback.hom_ext
    · have h : ∀ g : pullback p v ⟶ sliceHom p v,
          g ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
            lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ _ ◁ g := fun g ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · exact point_ext _ _
        · simp
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, h, Category.assoc,
        ← uncurry_natural_left, sliceLift_fst, uncurry_curry, Category.id_comp,
        CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
    · exact point_ext _ _

/-- Truncation of a right mapping space of the coherent nerve of a Kan-enriched simplicial
category is truncation of the mapping object. -/
theorem isHomotopyTruncated_rightMappingSpace_iff {D : SmallSimplicialCategory.{u}}
    [∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex] (x y : (simplicialNerveFunctor.obj D) _⦋0⦌)
    (k : ℤ) :
    IsHomotopyTruncated k (rightMappingSpace x y) ↔
      IsHomotopyTruncated k (coherentNerveVertexEquiv D x ⟶[SSet.{u}] coherentNerveVertexEquiv D y) :=
  (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (coherentRightMappingProjection_geometricWeakEquivalence _) k).symm.trans
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (coherentNerveRightMappingComposite_geometricWeakEquivalence x y) k)

instance kanSlice_hom_kanComplex {Y : SSet.{u}} (a b : lifted.{u, u + 1} (KanSlice Y)) :
    (a ⟶[SSet.{u + 1}] b).KanComplex :=
  liftedKan Y a b

/-- A Kan-fibred object over `Y` is `k`-truncated in the coherent nerve iff all its slice
mapping objects are `k`-truncated. -/
theorem isTruncatedObject_kanSlice_iff {Y : SSet.{u}} (k : ℤ) (z : KanSlice Y) :
    IsTruncatedObject k ((coherentNerveVertexEquiv (lifted.{u, u + 1} (KanSlice Y))).symm z) ↔
      ∀ d : KanSlice Y, IsHomotopyTruncated k (sliceEnrichedMapping d.val z.val) := by
  unfold IsTruncatedObject
  refine ((coherentNerveVertexEquiv (lifted.{u, u + 1} (KanSlice Y))).symm.forall_congr
    fun d ↦ ?_).symm
  rw [isHomotopyTruncated_rightMappingSpace_iff, Equiv.apply_symm_apply]
  have hz : coherentNerveVertexEquiv (lifted.{u, u + 1} (KanSlice Y))
      ((coherentNerveVertexEquiv (lifted.{u, u + 1} (KanSlice Y))).symm z) = z :=
    Equiv.apply_symm_apply _ _
  rw [hz]
  let d' : KanSlice Y := d
  let : (d'.val ⟶[SSet.{u}] z.val).KanComplex := kanSliceMappingKan Y d' z
  exact (isHomotopyTruncated_ulift_iff (d'.val ⟶[SSet.{u}] z.val) k).symm

attribute [local instance] kanQuillenModelCategory

/-- A Kan fibration whose object in the coherent nerve of `KanSlice Y` is `k`-truncated has
`k`-truncated fibers. -/
theorem isHomotopyTruncated_fiber_of_isTruncatedObject {Y A : SSet.{u}} (p : A ⟶ Y)
    [Fibration p] (k : ℤ)
    (h : IsTruncatedObject k ((coherentNerveVertexEquiv (lifted.{u, u + 1} (KanSlice Y))).symm
      ⟨Over.mk p, by exact ‹Fibration p›⟩))
    (v : (Δ[0] : SSet.{u}) ⟶ Y) : IsHomotopyTruncated k (pullback p v) := by
  let R := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) v
  have hi : simplicialGeometricWeakEquivalences R.i := R.hi.2
  have : Fibration R.p := (fibration_iff _).2 R.hp
  have h1 := (isTruncatedObject_kanSlice_iff k _).1 h ⟨Over.mk R.p, by exact ‹Fibration R.p›⟩
  have h2 : IsHomotopyTruncated k (sliceHom p R.p) :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (sliceHomIso p R.p).hom) k).2 h1
  have h3 := (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (slicePrecomp_weak p R.i hi R.p v R.fac) k).1 h2
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (sliceHomPointIso p v).hom) k).1 h3

/-- The identity of `Y` is final in `KanSlice Y`: its object in the coherent nerve is
`k`-truncated for every `k`. -/
theorem isTruncatedObject_kanSlice_id (Y : SSet.{u}) (k : ℤ) :
    IsTruncatedObject k ((coherentNerveVertexEquiv (lifted.{u, u + 1} (KanSlice Y))).symm
      ⟨Over.mk (𝟙 Y), by exact (inferInstance : Fibration (𝟙 Y))⟩) := by
  refine (isTruncatedObject_kanSlice_iff k _).2 fun d ↦ ?_
  have : IsIso ((homObj d.val.left).map (𝟙 Y)) := by
    rw [CategoryTheory.Functor.map_id]; infer_instance
  have h : IsTerminal (sliceHom (𝟙 Y) d.val.hom) :=
    CartesianMonoidalCategory.isTerminalTensorUnit.ofIso (asIso (pullback.snd _ _)).symm
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (sliceHomIso (𝟙 Y) d.val.hom).hom) k).1
    (isHomotopyTruncated_of_isTerminal h k)

local instance spacesSliceTwoOutOfThree :
    simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- Replacing `f = j ≫ q` with `j` a weak equivalence does not change the test of
precomposition by `f` on strict relative mapping objects into a Kan fibration. -/
theorem slicePrecomp_self_iff_of_fac {A Y X Z : SSet.{u}} (p : A ⟶ Y) [Fibration p]
    (j : X ⟶ Z) (q : Z ⟶ Y) (hj : simplicialGeometricWeakEquivalences j) :
    simplicialGeometricWeakEquivalences (slicePrecomp p q (𝟙 Y) q (Category.comp_id q)) ↔
      simplicialGeometricWeakEquivalences
        (slicePrecomp p (j ≫ q) (𝟙 Y) (j ≫ q) (Category.comp_id _)) := by
  have hc := slicePrecomp_comp p j q (𝟙 Y) q (j ≫ q) (Category.comp_id q) rfl
  have hw := slicePrecomp_weak p j hj q (j ≫ q) rfl
  rw [← hc]
  exact ⟨fun h ↦ MorphismProperty.comp_mem _ _ _ h hw,
    fun h ↦ MorphismProperty.of_postcomp _ _ _ hw h⟩

/-- The object of `KanSlice Y` given by a Kan fibration. -/
abbrev kanSliceObj {Y Z : SSet.{u}} (q : Z ⟶ Y) [Fibration q] : KanSlice Y :=
  ⟨Over.mk q, by exact ‹Fibration q›⟩

/-- The edge `q → id_Y` of the coherent nerve of `KanSlice Y` given by `q` itself. -/
def kanSliceUnit {Y Z : SSet.{u}} (q : Z ⟶ Y) [Fibration q] :
    CoherentNerveEdge (C := lifted.{u, u + 1} (KanSlice Y)) (kanSliceObj q) (kanSliceObj (𝟙 Y)) :=
  coherentNerveEdgeOfPoint (C := lifted.{u, u + 1} (KanSlice Y))
    (liftPointEquiv.{u, u + 1} _ (slicePoint (Over.homMk q : Over.mk q ⟶ Over.mk (𝟙 Y))))

/-- **HTT 6.5.1.14 test in the Kan model.** If precomposition with the fibration `q` is a weak
equivalence on strict relative mapping objects into every Kan fibration with `k`-truncated
fibers, then `q → id_Y` is a `k`-truncation localization in the coherent nerve of `KanSlice Y`. -/
theorem isLocalizationMorphism_kanSliceUnit {Y Z : SSet.{u}} (q : Z ⟶ Y) [Fibration q] (k : ℤ)
    (h : ∀ {A : SSet.{u}} (p : A ⟶ Y) [Fibration p],
        (∀ v : (Δ[0] : SSet.{u}) ⟶ Y, IsHomotopyTruncated k (pullback p v)) →
          simplicialGeometricWeakEquivalences (slicePrecomp p q (𝟙 Y) q (Category.comp_id q))) :
    IsLocalizationMorphism (truncatedObjectProperty k (nerve Y)) (kanSliceUnit q).val := by
  unfold kanSliceUnit
  refine (isLocalizationMorphism_coherentNerveEdgeOfPoint_iff
    (K := lifted.{u, u + 1} (KanSlice Y)) _ _).2 ⟨isTruncatedObject_kanSlice_id Y k, fun z hz ↦ ?_⟩
  let z' : KanSlice Y := z
  have : Fibration z'.val.hom := by exact z'.property
  have hz' : IsTruncatedObject k
      ((coherentNerveVertexEquiv (lifted.{u, u + 1} (KanSlice Y))).symm (kanSliceObj z'.val.hom)) :=
    hz
  have hw := h z'.val.hom (isHomotopyTruncated_fiber_of_isTruncatedObject _ k hz')
  have hsq := slicePrecomp_sliceHomIso z'.val.hom q (𝟙 Y) q (Category.comp_id q)
  have hw' := MorphismProperty.comp_mem _ _ _ hw
    (simplicialGeometricWeakEquivalences.of_isIso (sliceHomIso z'.val.hom q).hom)
  rw [hsq] at hw'
  have key := MorphismProperty.of_precomp _ _ _
    (simplicialGeometricWeakEquivalences.of_isIso (sliceHomIso z'.val.hom (𝟙 Y)).hom) hw'
  have key' := (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, u + 1} _).2 key
  have e := lift_liftPoint_eComp (C := KanSlice Y) (b := kanSliceObj q) (c := kanSliceObj (𝟙 Y))
    (z := z') (slicePoint (Over.homMk q : Over.mk q ⟶ Over.mk (𝟙 Y)))
  convert key' using 1
  all_goals first
    | rfl
    | (exact heq_of_eq e)


local notation "H" => SimplicialGeometricHomotopyCategory
local notation "preHom" => eHomWhiskerRight H
local notation "ho" => SSet.HomotopyCategory.homMk

/-- Localization morphisms may be precomposed with isomorphisms of the homotopy category. -/
theorem exists_isLocalizationMorphism_of_sourceIso {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {x x' y : C _⦋0⦌} (e : Edge x y)
    (he : IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge))
    (i : SSet.HomotopyCategory.mk x' ≅ SSet.HomotopyCategory.mk x) :
    ∃ e' : Edge x' y, IsLocalizationMorphism P (SSet.yonedaEquiv.symm e'.edge) := by
  obtain ⟨k, hk⟩ : ∃ k : Edge x' y, ho k = i.hom ≫ ho e :=
    exists_edge_of_homotopyCategory_hom (i.hom ≫ ho e)
  refine ⟨k, ?_⟩
  rw [isLocalizationMorphism_iff_isIso_precompose_edge] at he ⊢
  refine ⟨he.1, fun z hz ↦ ?_⟩
  have h1 : IsIso (preHom (eEdge e) (eVertex C z)) := he.2 z hz
  change IsIso (preHom (eEdge k) (eVertex C z))
  have hk' : eEdge k = (enrichedVertexIso i).hom ≫ eEdge e := by
    rw [eEdge_eq, eEdge_eq, hk]
    simp [enrichedVertexIso, Functor.map_comp]
  have := isIso_preHom (enrichedVertexIso i).hom (eVertex C z)
  rw [hk', eHomWhiskerRight_comp]
  infer_instance


/-- The test of HTT Proposition 6.5.1.12 / Corollary 6.5.1.14 for `f : a → b`:
the `k`-truncation of `f`, as an object of `C_{/b}`, is a final object
(`IsLocalizationMorphism` is the precomposition test with the final object). -/
def HasFinalRelativeTruncation {C : SSet.{u}} (k : ℤ) {a b : C _⦋0⦌} (f : Edge a b) : Prop :=
  ∃ t : (simplicialOvercategory (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌,
    IsTruncatedObject (-2) t ∧
      ∃ unit : Edge (overcategoryVertex f) t,
        IsLocalizationMorphism (truncatedObjectProperty k _) (SSet.yonedaEquiv.symm unit.edge)

/-- **Boundary (Kan model of `S_{/Y}` at `f`, HTT 6.1.3.13 / 2.2.1.2 for the Kan model).**
A factorization `f = j ≫ q` of `f` into a weak equivalence followed by a Kan fibration, and a
categorical equivalence from the coherent nerve of Kan fibrations over `Y` to the slice
`S_{/Y}` sending `q` to an object isomorphic to `spacesEdge f`. -/
def KanSliceChartAt {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) : Prop :=
  ∃ (Z : SSet.{u}) (j : X ⟶ Z) (q : Z ⟶ Y) (_ : Fibration q),
    simplicialGeometricWeakEquivalences j ∧ j ≫ q = f ∧
    ∃ a : nerve Y ⟶ simplicialOvercategory
        (SSet.const (spaces.ofKan (KanCat.of Y)) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}),
      categoricalEquivalences a ∧
      Nonempty (SSet.HomotopyCategory.mk (overcategoryVertex (spacesEdge f)) ≅
        SSet.HomotopyCategory.mk (a.app (op ⦋0⦌)
          ((coherentNerveVertexEquiv (lifted.{u, u + 1} (KanSlice Y))).symm (kanSliceObj q))))

/-- **HTT 6.5.1.14 test in spaces from the Kan model.** Given the Kan model chart at `f`,
the Brown-type test on strict relative mapping objects into Kan fibrations with
`k`-truncated fibers yields the final relative truncation of `spacesEdge f`. -/
theorem hasFinalRelativeTruncation_of_kanSliceChartAt {X Y : SSet.{u}} [X.KanComplex]
    [Y.KanComplex] (f : X ⟶ Y) (k : ℤ) (hC : KanSliceChartAt f)
    (h : ∀ {A : SSet.{u}} (p : A ⟶ Y) [Fibration p],
        (∀ v : (Δ[0] : SSet.{u}) ⟶ Y, IsHomotopyTruncated k (pullback p v)) →
          simplicialGeometricWeakEquivalences (slicePrecomp p f (𝟙 Y) f (Category.comp_id f))) :
    HasFinalRelativeTruncation k (spacesEdge f) := by
  obtain ⟨Z, j, q, hq, hj, hjq, a, ha, ⟨i⟩⟩ := hC
  subst hjq
  let : (simplicialOvercategory (SSet.const (spaces.ofKan (KanCat.of Y)) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hE := isLocalizationMorphism_kanSliceUnit q k
    (fun p _ hp ↦ (slicePrecomp_self_iff_of_fac p j q hj).2 (h p hp))
  let E := edgeOfSimplicialMap (kanSliceUnit q).val
  have hE' : IsLocalizationMorphism (truncatedObjectProperty k (nerve Y))
      (SSet.yonedaEquiv.symm E.edge) := by
    simpa only [E, edgeOfSimplicialMap, Edge.mk_edge, Equiv.symm_apply_apply] using hE
  have hF := truncationUnit_map ha k E hE'
  have h0 : (kanSliceUnit q).val.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (coherentNerveVertexEquiv (lifted.{u, u + 1} (KanSlice Y))).symm (kanSliceObj q) :=
    (edgeVertex_coherentNerveEdgeOfPoint _).1
  have h1 : (kanSliceUnit q).val.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (coherentNerveVertexEquiv (lifted.{u, u + 1} (KanSlice Y))).symm (kanSliceObj (𝟙 Y)) :=
    (edgeVertex_coherentNerveEdgeOfPoint _).2
  have i' : SSet.HomotopyCategory.mk (overcategoryVertex (spacesEdge (j ≫ q))) ≅
      SSet.HomotopyCategory.mk (a.app (op ⦋0⦌) ((kanSliceUnit q).val.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :=
    i ≪≫ eqToIso (by rw [h0])
  obtain ⟨e', he'⟩ := exists_isLocalizationMorphism_of_sourceIso _ (E.map a) hF i'
  refine ⟨_, ?_, e', he'⟩
  rw [isTruncatedObject_iff_of_categoricalEquivalence ha, h1]
  exact isTruncatedObject_kanSlice_id Y (-2)

end HigherToposTheory.SpacesSliceMapping
