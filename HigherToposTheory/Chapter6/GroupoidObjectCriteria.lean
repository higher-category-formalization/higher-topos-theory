module

public import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
public import HigherToposTheory.Chapter6.FaceWedgeHornCells
public import HigherToposTheory.Chapter4.CategoryOfSimplicesComma
public import HigherToposTheory.Chapter4.LastVertexMap
public import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
public import HigherToposTheory.Chapter2.CartesianFibrationEquivalence
public import HigherToposTheory.Chapter1.HigherHornTrivialKan
import all HigherToposTheory.Chapter1.HigherHornTrivialKan
import HigherToposTheory.Chapter1.KanComplexes
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.WeaklyContractibleRightAnodyneJoins
import HigherToposTheory.Chapter3.MarkedAnodyne
import HigherToposTheory.Chapter2.CartesianFiberSequences
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.MorphismProperty.RetractArgument
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.Tactic.TFAE

/-!
# Overcategories of restrictions of simplicial objects

HTT Notation 6.1.2.5 and Proposition 6.1.2.6 (April 9, 2017,
[PDF pp. 556–559](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=556)).
The indexing simplicial set is the opposite nerve of the category of
simplices. Restriction on overcategories precomposes by the actual functor
which postcomposes each simplex with the map of shapes.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.SimplicialObjectRestriction

noncomputable section

/-- The indexing simplicial set `N(Δ/K)ᵒᵖ`, functorial in the original shape. -/
abbrev index : SSet.{u} ⥤ SSet.{u} :=
  categoryOfSimplicesNerve ⋙ SSet.opFunctor

/-- The ordinary simplex projection, with the ordinal category raised to the
universe of the shape. -/
@[expose]
def ordinalProjection (K : SSet.{u}) :
    CategoryOfSimplices K ⥤ AsSmall.{u} SimplexCategory :=
  CategoryOfSimplices.toComma K ⋙ CostructuredArrow.proj SSet.stdSimplex K ⋙ AsSmall.up

theorem ordinalProjection_natural {K L : SSet.{u}} (f : K ⟶ L) :
    CategoryOfSimplices.map f ⋙ ordinalProjection L = ordinalProjection K := by
  unfold ordinalProjection
  rw [← Functor.assoc, ← CategoryOfSimplices.toComma_comp_costructuredArrowMap]
  rfl

/-- The actual opposite nerve of the projection `Δ/K ⥤ Δ`. -/
@[expose]
def projection (K : SSet.{u}) : index.obj K ⟶ (simplexCategoryNerve.{u}).op :=
  SSet.opFunctor.map (nerveMap (ordinalProjection K))

@[reassoc]
theorem projection_natural {K L : SSet.{u}} (f : K ⟶ L) :
    index.map f ≫ projection L = projection K := by
  change SSet.opFunctor.map (nerveMap (CategoryOfSimplices.map f)) ≫
      SSet.opFunctor.map (nerveMap (ordinalProjection L)) = _
  rw [← SSet.opFunctor.map_comp]
  congr 1

/-- HTT Notation 6.1.2.5. Restrict the simplicial object along the
projection of the category of simplices of the original shape. -/
@[expose]
def diagram {C : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C) (K : SSet.{u}) :
    index.obj K ⟶ C :=
  projection K ≫ U

@[reassoc]
theorem diagram_natural {K L C : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C)
    (f : K ⟶ L) : index.map f ≫ diagram U L = diagram U K :=
  projection_natural_assoc f U

/-- The map `C/U[L] ⟶ C/U[K]` is restriction along the actual map of simplex indices. -/
@[expose]
def restrict {K L C : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C) (f : K ⟶ L) :
    simplicialOvercategory (diagram U L) ⟶ simplicialOvercategory (diagram U K) :=
  simplicialOvercategoryRestrict (index.map f) (diagram_natural U f)

@[reassoc]
theorem restrict_projection {K L C : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C)
    (f : K ⟶ L) :
    restrict U f ≫ simplicialOvercategoryProjection (diagram U K) =
      simplicialOvercategoryProjection (diagram U L) :=
  simplicialOvercategoryRestrict_projection _ _

theorem isRightFibration_restrict {K L C : SSet.{u}} [C.Quasicategory]
    (U : (simplexCategoryNerve.{u}).op ⟶ C) (f : K ⟶ L) [Mono f] :
    IsRightFibration (restrict U f) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : Mono (index.map f) := inferInstance
  exact isRightFibration_simplicialOvercategoryRestrict _ _

/-- The two tests on the restriction of simplicial objects along a
monomorphism coincide, via the actual right fibration of overcategories. -/
theorem categoricalEquivalence_restrict_iff_trivialKanFibrations {K L C : SSet.{u}}
    [C.Quasicategory] (U : (simplexCategoryNerve.{u}).op ⟶ C) (f : K ⟶ L) [Mono f] :
    SimplicialMap.IsCategoricalEquivalence (restrict U f) ↔ trivialKanFibrations (restrict U f) := by
  let : (simplicialOvercategory (diagram U K)).Quasicategory :=
    quasicategory_simplicialOvercategory (diagram U K)
  exact isCategoricalEquivalence_iff_trivialKanFibrations_of_isCartesianFibration _
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
      (isRightFibration_restrict U f)).1

@[simp]
theorem restrict_id {K C : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C) :
    restrict U (𝟙 K) = 𝟙 (simplicialOvercategory (diagram U K)) := by
  let X := simplicialOvercategory (diagram U K)
  apply (simplicialOvercategoryHomEquiv (diagram U K) X).injective
  apply Subtype.ext
  have h := simplicialOvercategoryHomEquiv_restrict (index.map (𝟙 K))
    (diagram_natural U (𝟙 K)) (𝟙 X)
  change (simplicialOvercategoryHomEquiv (diagram U K) X (𝟙 X ≫ restrict U (𝟙 K))).val =
    (simplicialOvercategoryHomEquiv (diagram U K) X (𝟙 X)).val
  unfold restrict
  rw [h, index.map_id, ← prod_id, simplicialJoinBifunctor.map_id, Category.id_comp]

@[reassoc]
theorem restrict_comp {K L M C : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C)
    (f : K ⟶ L) (g : L ⟶ M) :
    restrict U (f ≫ g) = restrict U g ≫ restrict U f := by
  let X := simplicialOvercategory (diagram U M)
  apply (simplicialOvercategoryHomEquiv (diagram U K) X).injective
  apply Subtype.ext
  have h {V W : SSet.{u}} (f : V ⟶ W) (s : X ⟶ simplicialOvercategory (diagram U W)) :
      (simplicialOvercategoryHomEquiv (diagram U V) X (s ≫ restrict U f)).val =
        simplicialJoinBifunctor.map (𝟙 X ×ₘ index.map f) ≫
          (simplicialOvercategoryHomEquiv (diagram U W) X s).val :=
    simplicialOvercategoryHomEquiv_restrict _ _ _
  rw [h f, ← Category.id_comp (restrict U g), h g, ← Category.id_comp (restrict U (f ≫ g)), h]
  rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, ← Functor.map_comp]

theorem isPullback_restrict_of_isPushout {K L M P C : SSet.{u}}
    (U : (simplexCategoryNerve.{u}).op ⟶ C)
    {i : K ⟶ L} {j : K ⟶ M} {a : L ⟶ P} {b : M ⟶ P} (h : IsPushout i j a b) :
    IsPullback (restrict U a) (restrict U b) (restrict U i) (restrict U j) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  exact isPullback_simplicialOvercategoryRestrict_of_isPushout (h.map index)
    (diagram_natural U a) (diagram_natural U b) (diagram_natural U i) (diagram_natural U j)

private def restrictionFunctor {C : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C) :
    SSet.{u}ᵒᵖ ⥤ SSet.{u} where
  obj K := simplicialOvercategory (diagram U K.unop)
  map f := restrict U f.unop
  map_id _ := restrict_id U
  map_comp f g := restrict_comp U g.unop f.unop

private abbrev trivialRestrictions {C : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C) :
    MorphismProperty SSet.{u} :=
  (trivialKanFibrations.inverseImage (restrictionFunctor U)).unop

private instance trivialRestrictions_isStableUnderCobaseChange {C : SSet.{u}}
    (U : (simplexCategoryNerve.{u}).op ⟶ C) :
    (trivialRestrictions U).IsStableUnderCobaseChange where
  of_isPushout sq h :=
    trivialKanFibrations.of_isPullback (isPullback_restrict_of_isPushout U sq.flip) h

private def diagramOver {C : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C) :
    SSet.{u} ⥤ Over C :=
  Over.lift index ⟨diagram U, fun _ _ f ↦ (diagram_natural U f).trans (Category.comp_id _).symm⟩

private instance diagramOver_preservesColimits {C : SSet.{u}}
    (U : (simplexCategoryNerve.{u}).op ⟶ C) :
    PreservesColimitsOfSize.{u, u} (diagramOver U) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : PreservesColimitsOfSize.{u, u} (diagramOver U ⋙ Over.forget C) :=
    inferInstanceAs (PreservesColimitsOfSize.{u, u} index)
  exact preservesColimits_of_reflects_of_preserves (diagramOver U) (Over.forget C)

private def underRestrict {A B C : SSet.{u}} (j : A ⟶ B) (b : B ⟶ C) :
    Over.mk (simplicialUndercategoryProjection b) ⟶
      Over.mk (simplicialUndercategoryProjection (j ≫ b)) :=
  Over.homMk (simplicialUndercategoryChange b j (𝟙 C)
    (congrArg (j ≫ ·) (Category.comp_id b))) (by
    change _ ≫ simplicialUndercategoryProjection (j ≫ b) = simplicialUndercategoryProjection b
    rw [simplicialUndercategoryChange_projection, Category.comp_id])

private def underProbe {A K C : SSet.{u}} (a : A ⟶ C) (p : K ⟶ C)
    (v : simplicialJoin A K ⟶ C) (hv₀ : simplicialJoinInl A K ≫ v = a)
    (hv₁ : simplicialJoinInr A K ≫ v = p) :
    Over.mk p ⟶ Over.mk (simplicialUndercategoryProjection a) :=
  Over.homMk ((simplicialUndercategoryHomEquiv a K).symm ⟨v, hv₀⟩) (by
    change _ ≫ simplicialUndercategoryProjection a = p
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact hv₁)

private theorem underProbe_homEquiv {A K C : SSet.{u}} (a : A ⟶ C) (p : K ⟶ C)
    (v : simplicialJoin A K ⟶ C) (hv₀ : simplicialJoinInl A K ≫ v = a)
    (hv₁ : simplicialJoinInr A K ≫ v = p) :
    (simplicialUndercategoryHomEquiv a K (underProbe a p v hv₀ hv₁).left).val = v :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

private theorem underRestrict_homEquiv {A B K C : SSet.{u}} (j : A ⟶ B) (b : B ⟶ C)
    (v : K ⟶ simplicialUndercategory b) :
    (simplicialUndercategoryHomEquiv (j ≫ b) K (v ≫ (underRestrict j b).left)).val =
      simplicialJoinBifunctor.map (j ×ₘ 𝟙 K) ≫ (simplicialUndercategoryHomEquiv b K v).val := by
  change (simplicialUndercategoryHomEquiv (j ≫ b) K
    (v ≫ simplicialUndercategoryChange b j (𝟙 C) (congrArg (j ≫ ·) (Category.comp_id b)))).val = _
  rw [simplicialUndercategoryHomEquiv_change, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem restriction_lift_iff {A B K L C : SSet.{u}}
    (U : (simplexCategoryNerve.{u}).op ⟶ C) (f : K ⟶ L) (j : A ⟶ B) :
    HasLiftingProperty j (restrict U f) ↔
      ∀ b : B ⟶ C, HasLiftingProperty ((diagramOver U).map f) (underRestrict j b) := by
  constructor
  · intro hj b
    refine ⟨fun {a c} sq ↦ ?_⟩
    let ea := simplicialUndercategoryHomEquiv _ _ a.left
    let ec := simplicialUndercategoryHomEquiv _ _ c.left
    have ha : simplicialJoinInr B (index.obj K) ≫ ea.val = diagram U K :=
      (simplicialUndercategoryProjection_homEquiv _ _).symm.trans a.w
    have hc : simplicialJoinInr A (index.obj L) ≫ ec.val = diagram U L :=
      (simplicialUndercategoryProjection_homEquiv _ _).symm.trans c.w
    let x := (simplicialOvercategoryHomEquiv (diagram U L) A).symm ⟨ec.val, hc⟩
    let y := (simplicialOvercategoryHomEquiv (diagram U K) B).symm ⟨ea.val, ha⟩
    have w : x ≫ restrict U f = j ≫ y := by
      apply (simplicialOvercategoryHomEquiv (diagram U K) A).injective
      apply Subtype.ext
      rw [restrict, simplicialOvercategoryHomEquiv_restrict,
        simplicialOvercategoryHomEquiv_naturality]
      dsimp only [x, y]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have h := congrArg (fun z : Over.mk (diagram U K) ⟶
          Over.mk (simplicialUndercategoryProjection (j ≫ b)) ↦
        (simplicialUndercategoryHomEquiv (j ≫ b) (index.obj K) z.left).val) sq.w
      change (simplicialUndercategoryHomEquiv (j ≫ b) _ (a.left ≫ (underRestrict j b).left)).val =
        (simplicialUndercategoryHomEquiv (j ≫ b) _ (index.map f ≫ c.left)).val at h
      rw [underRestrict_homEquiv, simplicialUndercategoryHomEquiv_naturality] at h
      exact h.symm
    obtain ⟨l⟩ := (hj.sq_hasLift (show CommSq x j (restrict U f) y from ⟨w⟩)).exists_lift
    let v := simplicialOvercategoryHomEquiv (diagram U L) B l.l
    have hl₀ : simplicialJoinInl B (index.obj L) ≫ v.val = b := by
      have hyJoin : (simplicialOvercategoryHomEquiv (diagram U K) B y).val = ea.val :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      have hy : y ≫ simplicialOvercategoryProjection (diagram U K) = b := by
        rw [simplicialOvercategoryProjection_homEquiv, hyJoin]
        exact ea.property
      rw [← simplicialOvercategoryProjection_homEquiv]
      exact (congrArg (l.l ≫ ·) (restrict_projection U f).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg
          (· ≫ simplicialOvercategoryProjection (diagram U K)) l.fac_right).trans hy))
    let t := underProbe b (diagram U L) v.val hl₀ v.property
    refine CommSq.HasLift.mk' ⟨t, ?_, ?_⟩
    · apply Over.OverMorphism.ext
      apply (simplicialUndercategoryHomEquiv b (index.obj K)).injective
      apply Subtype.ext
      change (simplicialUndercategoryHomEquiv b _ (index.map f ≫ t.left)).val = ea.val
      rw [simplicialUndercategoryHomEquiv_naturality, underProbe_homEquiv]
      have h := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv (diagram U K) B z).val)
        l.fac_right
      have he : (simplicialOvercategoryHomEquiv (diagram U K) B y).val = ea.val :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      exact (simplicialOvercategoryHomEquiv_restrict (index.map f) (diagram_natural U f) l.l).symm.trans
        (h.trans he)
    · apply Over.OverMorphism.ext
      apply (simplicialUndercategoryHomEquiv (j ≫ b) (index.obj L)).injective
      apply Subtype.ext
      change (simplicialUndercategoryHomEquiv (j ≫ b) _ (t.left ≫ (underRestrict j b).left)).val =
        ec.val
      rw [underRestrict_homEquiv, underProbe_homEquiv]
      have h := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv (diagram U L) A z).val)
        l.fac_left
      rw [simplicialOvercategoryHomEquiv_naturality] at h
      exact h.trans (congrArg Subtype.val (Equiv.apply_symm_apply _ _))
  · intro h
    refine ⟨fun {x y} sq ↦ ?_⟩
    let ex := simplicialOvercategoryHomEquiv (diagram U L) A x
    let ey := simplicialOvercategoryHomEquiv (diagram U K) B y
    let b := y ≫ simplicialOvercategoryProjection (diagram U K)
    have hb : simplicialJoinInl B (index.obj K) ≫ ey.val = b :=
      (simplicialOvercategoryProjection_homEquiv _ _).symm
    have hx : simplicialJoinInl A (index.obj L) ≫ ex.val = j ≫ b := by
      rw [← simplicialOvercategoryProjection_homEquiv, ← restrict_projection U f,
        ← Category.assoc, sq.w, Category.assoc]
    let a := underProbe b (diagram U K) ey.val hb ey.property
    let c := underProbe (j ≫ b) (diagram U L) ex.val hx ex.property
    have w : a ≫ underRestrict j b = (diagramOver U).map f ≫ c := by
      apply Over.OverMorphism.ext
      apply (simplicialUndercategoryHomEquiv (j ≫ b) (index.obj K)).injective
      apply Subtype.ext
      change (simplicialUndercategoryHomEquiv (j ≫ b) _ (a.left ≫ (underRestrict j b).left)).val =
        (simplicialUndercategoryHomEquiv (j ≫ b) _ (index.map f ≫ c.left)).val
      rw [underRestrict_homEquiv, simplicialUndercategoryHomEquiv_naturality,
        underProbe_homEquiv, underProbe_homEquiv]
      have hh := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv (diagram U K) A z).val) sq.w
      rw [restrict, simplicialOvercategoryHomEquiv_restrict,
        simplicialOvercategoryHomEquiv_naturality] at hh
      exact hh.symm
    obtain ⟨l⟩ := ((h b).sq_hasLift (show CommSq a ((diagramOver U).map f) (underRestrict j b)
      c from ⟨w⟩)).exists_lift
    let el := simplicialUndercategoryHomEquiv b (index.obj L) l.l.left
    have hR : simplicialJoinInr B (index.obj L) ≫ el.val = diagram U L :=
      (simplicialUndercategoryProjection_homEquiv _ _).symm.trans l.l.w
    let z := (simplicialOvercategoryHomEquiv (diagram U L) B).symm ⟨el.val, hR⟩
    have hz : (simplicialOvercategoryHomEquiv (diagram U L) B z).val = el.val :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    refine CommSq.HasLift.mk' ⟨z, ?_, ?_⟩
    · apply (simplicialOvercategoryHomEquiv (diagram U L) A).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_naturality, hz]
      have hh := congrArg (fun v : Over.mk (diagram U L) ⟶
          Over.mk (simplicialUndercategoryProjection (j ≫ b)) ↦
        (simplicialUndercategoryHomEquiv (j ≫ b) (index.obj L) v.left).val) l.fac_right
      change (simplicialUndercategoryHomEquiv (j ≫ b) _ (l.l.left ≫ (underRestrict j b).left)).val =
        (simplicialUndercategoryHomEquiv (j ≫ b) _ c.left).val at hh
      rw [underRestrict_homEquiv, underProbe_homEquiv] at hh
      exact hh
    · apply (simplicialOvercategoryHomEquiv (diagram U K) B).injective
      apply Subtype.ext
      rw [restrict, simplicialOvercategoryHomEquiv_restrict, hz]
      have hh := congrArg (fun v : Over.mk (diagram U K) ⟶
          Over.mk (simplicialUndercategoryProjection b) ↦
        (simplicialUndercategoryHomEquiv b (index.obj K) v.left).val) l.fac_left
      change (simplicialUndercategoryHomEquiv b _ (index.map f ≫ l.l.left)).val =
        (simplicialUndercategoryHomEquiv b _ a.left).val at hh
      rw [simplicialUndercategoryHomEquiv_naturality, underProbe_homEquiv] at hh
      exact hh

end

end HigherToposTheory.SimplicialObjectRestriction

namespace HigherToposTheory

open HomotopicalAlgebra
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)

/-- The actual horn inclusions in dimensions at least two. -/
def higherHornInclusions : MorphismProperty SSet.{u} :=
  .ofHoms (fun i : Σ n : ℕ, Fin (n + 3) ↦ (horn (i.1 + 2) i.2).ι)

theorem higherHornInclusions_rlp_iff {K L : SSet.{u}} (f : K ⟶ L) :
    higherHornInclusions.rlp f ↔
      ∀ (n : ℕ) (i : Fin (n + 3)), HasLiftingProperty (horn (n + 2) i).ι f := by
  constructor
  · intro h n i
    apply h
    exact ⟨(⟨n, i⟩ : Σ m : ℕ, Fin (m + 3))⟩
  · intro h A B j hj
    obtain ⟨⟨n, i⟩⟩ := hj
    exact h n i

private instance higherHornInclusions_hasSmallObjectArgument :
    HasSmallObjectArgument.{u} higherHornInclusions.{u} := by
  let : IsSmall.{u} higherHornInclusions.{u} := isSmall_ofHoms _
  apply hasSmallObjectArgument_of_finite_domains
  rintro _ _ _ ⟨⟨n, i⟩⟩
  infer_instance

/-- The saturated class generated by the higher horn inclusions. -/
abbrev higherHornExtensions : MorphismProperty SSet.{u} := higherHornInclusions.rlp.llp

private theorem higherHornExtensions_eq_weakSaturation :
    higherHornExtensions.{u} = weakSaturation.{u} higherHornInclusions.{u} := by
  apply le_antisymm
  · rw [higherHornExtensions, llp_rlp_of_hasSmallObjectArgument]
    exact retracts_le_iff.mpr (transfiniteCompositions_le_iff.mpr (pushouts_le_iff.mpr
      (coproducts_le_iff.mpr (le_weakSaturation _))))
  · exact weakSaturation_le_llp_rlp _

instance higherHornExtensions_hasFunctorialFactorization :
    HasFunctorialFactorization higherHornExtensions.{u} higherHornInclusions.{u}.rlp :=
  inferInstanceAs (HasFunctorialFactorization higherHornInclusions.rlp.llp higherHornInclusions.rlp)

theorem higherHornExtensions_le_anodyneExtensions :
    higherHornExtensions.{u} ≤ SSet.anodyneExtensions.{u} := by
  rw [higherHornExtensions_eq_weakSaturation, SSet.anodyneExtensions_eq_llp_rlp]
  apply weakSaturation_le
  rintro _ _ _ ⟨⟨n, i⟩⟩
  exact le_llp_rlp _ _ (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 2) i)

theorem bijective_vertices_of_higherHornExtensions {K L : SSet.{u}} {f : K ⟶ L}
    (hf : higherHornExtensions f) : Function.Bijective (f.app (op ⦋0⦌)) := by
  let V : SSet.{u} ⥤ Type u := (evaluation _ _).obj (op ⦋0⦌)
  let W := (isomorphisms (Type u)).inverseImage V
  let : IsWeaklySaturated.{u} (isomorphisms (Type u)) := {}
  let : IsWeaklySaturated.{u} W :=
    isWeaklySaturated_inverseImage (evaluationAdjunctionLeft (Type u) (op ⦋0⦌)) _
  have h : higherHornExtensions.{u} ≤ W := by
    rw [higherHornExtensions_eq_weakSaturation]
    apply weakSaturation_le
    rintro _ _ _ ⟨⟨n, i⟩⟩
    apply (CategoryTheory.isIso_iff_bijective _).2
    refine ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
    rw [horn_obj_eq_univ i 0]
    exact Set.mem_univ _
  exact (CategoryTheory.isIso_iff_bijective _).1 (h _ hf)

private theorem isWeaklySaturated_inverseImage_of_preservesColimits {D : Type*} [Category D]
    (F : SSet.{u} ⥤ D) [PreservesColimitsOfSize.{u, u} F]
    (W : MorphismProperty D) [IsWeaklySaturated.{u} W] :
    IsWeaklySaturated.{u} (W.inverseImage F) := by
  let : PreservesColimitsOfSize.{0, 0} F := preservesSmallestColimits_of_preservesColimits F
  exact
    { of_isPushout := fun sq hf ↦ W.of_isPushout (sq.map F) hf
      isStableUnderTransfiniteCompositionOfShape := fun J _ _ _ _ ↦ by
        have : PreservesWellOrderContinuousOfShape J F := ⟨fun _ _ ↦ inferInstance⟩
        rw [isStableUnderTransfiniteCompositionOfShape_iff]
        intro _ _ f hf
        exact W.transfiniteCompositionsOfShape_le J _
          (transfiniteCompositionsOfShape_map_of_preserves J F f hf)
      of_retract := fun h hg ↦ W.of_retract (h.map F) hg
      isStableUnderCoproductsOfShape := fun J ↦ by
        constructor
        intro X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ
        exact IsStableUnderColimitsOfShape.condition (W := W) (X₁ ⋙ F) (X₂ ⋙ F)
          (F.mapCocone c₁) (F.mapCocone c₂) (isColimitOfPreserves F h₁)
          (isColimitOfPreserves F h₂) (Functor.whiskerRight f F) (fun j ↦ hf j) (F.map φ)
          (fun j ↦ by
            simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← F.map_comp, hφ]) }

private theorem hasLiftingProperty_map_of_higherHornExtensions {D : Type*} [Category D]
    (F : SSet.{u} ⥤ D) [PreservesColimitsOfSize.{u, u} F]
    {X Y : D} (q : X ⟶ Y)
    (h : ∀ n (i : Fin (n + 3)), HasLiftingProperty (F.map (horn (n + 2) i).ι) q)
    {K L : SSet.{u}} {f : K ⟶ L} (hf : higherHornExtensions f) :
    HasLiftingProperty (F.map f) q := by
  let Q : MorphismProperty D := .ofHoms (fun _ : Unit ↦ q)
  let : IsWeaklySaturated.{u} (Q.llp.inverseImage F) :=
    isWeaklySaturated_inverseImage_of_preservesColimits F Q.llp
  have hW : higherHornExtensions.{u} ≤ Q.llp.inverseImage F := by
    rw [higherHornExtensions_eq_weakSaturation]
    apply weakSaturation_le
    rintro _ _ _ ⟨⟨n, i⟩⟩ _ _ _ ⟨⟨⟩⟩
    exact h n i
  exact hW _ hf q ⟨()⟩

/-- Higher horn tests for the actual diagram restrictions extend to the
saturated class. The lifting problem transposes to an undercategory
comparison in the fixed slice over the original ambient simplicial set. -/
theorem SimplicialObjectRestriction.trivialKanFibrations_restrict_of_higherHornExtensions
    {C : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C)
    (h : ∀ n (i : Fin (n + 3)), trivialKanFibrations
      (SimplicialObjectRestriction.restrict U (horn (n + 2) i).ι))
    {K L : SSet.{u}} (f : K ⟶ L) (hf : higherHornExtensions f) :
    trivialKanFibrations (SimplicialObjectRestriction.restrict U f) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B j hj
  apply (SimplicialObjectRestriction.restriction_lift_iff U f j).2
  intro b
  apply hasLiftingProperty_map_of_higherHornExtensions (SimplicialObjectRestriction.diagramOver U)
    (SimplicialObjectRestriction.underRestrict j b) _ hf
  intro n i
  have ht := h n i
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  exact (SimplicialObjectRestriction.restriction_lift_iff U (horn (n + 2) i).ι j).1 (ht j hj) b

private theorem geometricWeakEquivalence_of_higherHornExtensions {K L : SSet.{u}} {f : K ⟶ L}
    (hf : higherHornExtensions f) : simplicialGeometricWeakEquivalences f :=
  simplicialGeometricWeakEquivalences_of_anodyneExtensions (higherHornExtensions_le_anodyneExtensions _ hf)

private theorem trivialKanFibrations_factor_of_higherHorns {K L : SSet.{u}} [L.KanComplex]
    {f : K ⟶ L} (hf : simplicialGeometricWeakEquivalences f)
    (hv : Function.Bijective (f.app (op ⦋0⦌)))
    (F : MapFactorizationData higherHornExtensions higherHornInclusions.rlp f) :
    trivialKanFibrations F.p := by
  have hi := bijective_vertices_of_higherHornExtensions F.hi
  have hv' : Function.Bijective (F.p.app (op ⦋0⦌) ∘ F.i.app (op ⦋0⦌)) := by
    rw [← types_comp, ← NatTrans.comp_app, F.fac]
    exact hv
  have hp : simplicialGeometricWeakEquivalences F.p := by
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hf ⊢
    let : IsIso (toKanHomotopyCategory.map F.i) :=
      isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
        (geometricWeakEquivalence_of_higherHornExtensions F.hi)
    rw [← F.fac, Functor.map_comp] at hf
    exact (isomorphisms _).of_precomp _ _
      (show IsIso (toKanHomotopyCategory.map F.i) from inferInstance) hf
  exact trivialKanFibrations_of_bijective_vertices_of_higher_horn_lifts F.p
    ((Function.Bijective.of_comp_iff _ hi).1 hv') ((higherHornInclusions_rlp_iff _).1 F.hp) hp

/-- A monomorphic weak equivalence bijective on vertices and with Kan target
belongs to the saturated class of the actual higher horn inclusions. -/
theorem higherHornExtensions_of_mono_to_kan {K L : SSet.{u}} [L.KanComplex]
    (f : K ⟶ L) [Mono f] (hf : simplicialGeometricWeakEquivalences f)
    (hv : Function.Bijective (f.app (op ⦋0⦌))) : higherHornExtensions f := by
  let F := factorizationData higherHornExtensions higherHornInclusions.rlp f
  have hF := trivialKanFibrations_factor_of_higherHorns hf hv F
  have hLift : HasLiftingProperty f F.p :=
    (show (monomorphisms SSet.{u}).rlp F.p by rwa [SSet.rlp_monomorphisms]) _ inferInstance
  exact higherHornExtensions.of_retract (RetractArrow.ofLeftLiftingProperty F.fac) F.hi

/-- To invert all geometric weak equivalences bijective on vertices in a
contravariant overcategory diagram, it suffices to invert the saturated
higher horn class. The original map is allowed to identify simplices. -/
theorem SimplicialObjectRestriction.categoricalEquivalence_restrict_of_higherHornExtensions
    {C : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C)
    (hU : ∀ {K L : SSet.{u}} (f : K ⟶ L), higherHornExtensions f →
      SimplicialMap.IsCategoricalEquivalence (SimplicialObjectRestriction.restrict U f))
    {K L : SSet.{u}} (f : K ⟶ L) (hf : simplicialGeometricWeakEquivalences f)
    (hv : Function.Bijective (f.app (op ⦋0⦌))) :
    SimplicialMap.IsCategoricalEquivalence (SimplicialObjectRestriction.restrict U f) := by
  let H := factorizationData higherHornExtensions higherHornInclusions.rlp (terminal.from L)
  let : (⊤_ SSet.{u}).KanComplex := (kanComplex_iff_hornFilling _).2
    (fun _ _ f ↦ ⟨terminal.from _, terminalIsTerminal.hom_ext _ _⟩)
  let : H.Z.KanComplex :=
    kanComplexOfHigherHornLifts H.p ((higherHornInclusions_rlp_iff _).1 H.hp)
  let F := factorizationData higherHornExtensions higherHornInclusions.rlp (f ≫ H.i)
  have hi := bijective_vertices_of_higherHornExtensions H.hi
  have hfi : simplicialGeometricWeakEquivalences (f ≫ H.i) := by
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map, Functor.map_comp]
    let : IsIso (toKanHomotopyCategory.map f) :=
      isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ hf
    let : IsIso (toKanHomotopyCategory.map H.i) :=
      isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
        (geometricWeakEquivalence_of_higherHornExtensions H.hi)
    infer_instance
  have ht : trivialKanFibrations F.p := trivialKanFibrations_factor_of_higherHorns hfi
    (by rw [NatTrans.comp_app]; exact hi.comp hv) F
  let : F.Z.KanComplex := kanComplexOfHigherHornLifts F.p ((higherHornInclusions_rlp_iff _).1 F.hp)
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations ht
  have hFp : Function.Bijective (F.p.app (op ⦋0⦌)) := by
    have hv' : Function.Bijective ((f ≫ H.i).app (op ⦋0⦌)) := by
      rw [NatTrans.comp_app]
      exact hi.comp hv
    rw [← F.fac, NatTrans.comp_app] at hv'
    exact (Function.Bijective.of_comp_iff _ (bijective_vertices_of_higherHornExtensions F.hi)).1 hv'
  let : IsSplitMono s := IsSplitMono.mk' ⟨F.p, hs⟩
  let : Mono s := inferInstance
  have hsec : higherHornExtensions s := by
    apply higherHornExtensions_of_mono_to_kan s
    · rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
      let : IsIso (toKanHomotopyCategory.map F.p) :=
        isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
          (simplicialGeometricWeakEquivalences_of_trivialKanFibrations ht)
      have h : IsIso (toKanHomotopyCategory.map s ≫ toKanHomotopyCategory.map F.p) := by
        rw [← Functor.map_comp, hs]
        infer_instance
      exact (isomorphisms _).of_postcomp _ _
        (show IsIso (toKanHomotopyCategory.map F.p) from inferInstance) h
    · have e : Function.Bijective ((s ≫ F.p).app (op ⦋0⦌)) := by
        rw [hs]
        exact Function.bijective_id
      rw [NatTrans.comp_app] at e
      exact (hFp.of_comp_iff' _).1 e
  let R {K L : SSet.{u}} (f : K ⟶ L) := SimplicialObjectRestriction.restrict U f
  have hsR : SimplicialMap.IsCategoricalEquivalence (R s) := hU s hsec
  have hpR : SimplicialMap.IsCategoricalEquivalence (R F.p) := by
    apply hsR.of_postcomp
    rw [← SimplicialObjectRestriction.restrict_comp, hs, SimplicialObjectRestriction.restrict_id]
    exact SimplicialMap.IsCategoricalEquivalence.id _
  have hF := hpR.comp (hU F.i F.hi)
  change SimplicialMap.IsCategoricalEquivalence (R F.p ≫ R F.i) at hF
  rw [← SimplicialObjectRestriction.restrict_comp, F.fac, SimplicialObjectRestriction.restrict_comp] at hF
  exact (hU H.i H.hi).of_precomp hF

open SimplicialObjectRestriction in
/-- Conditions (1), (2), (2′), (3), and (3′) of HTT Proposition 6.1.2.6.
The first condition includes maps which are not monomorphisms. -/
theorem simplicialObjectRestriction_hornCriteria {C : SSet.{u}} [C.Quasicategory]
    (U : (simplexCategoryNerve.{u}).op ⟶ C) : List.TFAE
      [(∀ {K L : SSet.{u}} (f : K ⟶ L), simplicialGeometricWeakEquivalences f →
          Function.Bijective (f.app (op ⦋0⦌)) → SimplicialMap.IsCategoricalEquivalence (restrict U f)),
       (∀ {K L : SSet.{u}} (f : K ⟶ L), Mono f → simplicialGeometricWeakEquivalences f →
          Function.Bijective (f.app (op ⦋0⦌)) → SimplicialMap.IsCategoricalEquivalence (restrict U f)),
       (∀ {K L : SSet.{u}} (f : K ⟶ L), Mono f → simplicialGeometricWeakEquivalences f →
          Function.Bijective (f.app (op ⦋0⦌)) → trivialKanFibrations (restrict U f)),
       (∀ n (i : Fin (n + 3)), SimplicialMap.IsCategoricalEquivalence (restrict U (horn (n + 2) i).ι)),
       (∀ n (i : Fin (n + 3)), trivialKanFibrations (restrict U (horn (n + 2) i).ι))] := by
  tfae_have 1 → 2 := by
    intro h K L f _ hw hv
    exact h f hw hv
  tfae_have 2 ↔ 3 := by
    constructor
    · intro h K L f hm hw hv
      let := hm
      exact (categoricalEquivalence_restrict_iff_trivialKanFibrations U f).1 (h f hm hw hv)
    · intro h K L f hm hw hv
      let := hm
      exact (categoricalEquivalence_restrict_iff_trivialKanFibrations U f).2 (h f hm hw hv)
  tfae_have 2 → 4 := by
    intro h n i
    have hi : higherHornExtensions ((horn (n + 2) i : (Δ[n + 2] : SSet.{u}).Subcomplex).ι) := by
      apply le_llp_rlp higherHornInclusions
      exact ⟨(⟨n, i⟩ : Σ m : ℕ, Fin (m + 3))⟩
    exact h _ inferInstance (geometricWeakEquivalence_of_higherHornExtensions hi)
      (bijective_vertices_of_higherHornExtensions hi)
  tfae_have 4 ↔ 5 := forall_congr' fun n ↦
    forall_congr' fun i ↦ categoricalEquivalence_restrict_iff_trivialKanFibrations U (horn (n + 2) i).ι
  tfae_have 5 → 1 := by
    intro h K L f hf hv
    apply categoricalEquivalence_restrict_of_higherHornExtensions U _ f hf hv
    intro A B g hg
    apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
    apply categoricalEquivalence_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact trivialKanFibrations_restrict_of_higherHornExtensions U h g hg
  tfae_finish

namespace SimplicialObjectRestriction

/-- The two actual faces joined along their common face in a standard simplex. -/
abbrev faceWedge {n : ℕ} (S T : Finset (Fin (n + 1))) : (Δ[n] : SSet.{u}).Subcomplex :=
  stdSimplex.face S ⊔ stdSimplex.face T

private theorem faceWeaklyContractible {n : ℕ} (S : Finset (Fin (n + 1))) (hS : S.Nonempty) :
    IsWeaklyContractible ((stdSimplex.face.{u} S : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hS)
  exact (isWeaklyContractible_iff_of_iso
    (stdSimplex.isoOfRepresentableBy (stdSimplex.faceRepresentableBy S m
      (monoEquivOfFin S (by simpa using hm))))).1
      (isWeaklyContractible_stdSimplex ⦋m⦌)

theorem faceWedge_isWeaklyContractible {n : ℕ} (S T : Finset (Fin (n + 1)))
    (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    IsWeaklyContractible (faceWedge.{u} S T : SSet.{u}) := by
  have hs : s ∈ S ∩ T := h.symm ▸ Finset.mem_singleton_self s
  obtain ⟨hS, hT⟩ := Finset.mem_inter.1 hs
  have W : SSet.Subcomplex.BicartSq (stdSimplex.face.{u} {s}) (stdSimplex.face S)
      (stdSimplex.face T) (faceWedge S T) :=
    ⟨rfl, by rw [stdSimplex.face_inter_face]; exact congrArg stdSimplex.face h⟩
  let v := (stdSimplex.faceSingletonIso.{u} s).hom
  have a₀ : SSet.anodyneExtensions (v ≫ SSet.Subcomplex.homOfLE W.le₁₂) :=
    anodyneExtensions_vertex_of_isWeaklyContractible _ (faceWeaklyContractible S ⟨s, hS⟩)
  have a₁ : SSet.anodyneExtensions (v ≫ SSet.Subcomplex.homOfLE W.le₁₃) :=
    anodyneExtensions_vertex_of_isWeaklyContractible _ (faceWeaklyContractible T ⟨s, hT⟩)
  have a₂ : SSet.anodyneExtensions (SSet.Subcomplex.homOfLE W.le₁₂) :=
    (SSet.anodyneExtensions.cancel_left_of_respectsIso v _).1 a₀
  have a₃ := SSet.anodyneExtensions.of_isPushout W.isPushout.flip a₂
  exact isWeaklyContractible_of_anodyne_vertex _ (SSet.anodyneExtensions.comp_mem _ _ a₁ a₃)

theorem faceWedge_bijective_vertices {n : ℕ} (S T : Finset (Fin (n + 1)))
    (h : S ∪ T = Finset.univ) :
    Function.Bijective ((faceWedge.{u} S T).ι.app (op ⦋0⦌)) := by
  refine ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  have hi : i ∈ S ∪ T := h.symm ▸ Finset.mem_univ i
  change _ ∈ (stdSimplex.face S).obj _ ∪ (stdSimplex.face T).obj _
  rw [Set.mem_union, stdSimplex.obj₀Equiv_symm_mem_face_iff, stdSimplex.obj₀Equiv_symm_mem_face_iff]
  exact Finset.mem_union.1 hi

/-- The face opposite `r` and the edge on `i,r` lie together in the horn
opposite `i`. The choice `r ≠ i` can be made at any position. -/
theorem faceWedge_compl_edge_le_horn {n : ℕ} (i r : Fin (n + 3)) (h : r ≠ i) :
    faceWedge.{u} ({r}ᶜ : Finset _) {i, r} ≤ horn (n + 2) i := by
  apply sup_le (face_le_horn r i h)
  obtain ⟨j, hji, hjr⟩ := Fin.exists_ne_and_ne_of_two_lt i r (by omega)
  have he : ({i, r} : Finset _) ⊆ {j}ᶜ := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simpa using hji.symm
    · simpa using hjr.symm
  exact ((stdSimplex.face_le_face_iff _ _).2 he).trans (face_le_horn j i hji)

/-- In degree two the face and edge wedge is exactly the horn. -/
theorem faceWedge_compl_edge_eq_horn_two (i r : Fin 3) (h : r ≠ i) :
    faceWedge.{u} ({r}ᶜ : Finset _) {i, r} = horn 2 i := by
  apply le_antisymm (faceWedge_compl_edge_le_horn i r h)
  rw [horn_eq_iSup]
  apply iSup_le
  intro j
  have hji : j.val ≠ i := j.property
  by_cases hjr : j.val = r
  · simpa only [hjr] using
      (le_sup_left : stdSimplex.face.{u} {r}ᶜ ≤ faceWedge {r}ᶜ {i, r})
  · have he : ({i, r} : Finset (Fin 3)) ⊆ {j.val}ᶜ := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · simpa using hji.symm
      · simpa using Ne.symm hjr
    have he' : ({i, r} : Finset (Fin 3)) = {j.val}ᶜ :=
      Finset.eq_of_subset_of_card_le he (by simp [h.symm, Finset.card_compl])
    rw [← he']
    exact le_sup_right

/-- Conditions (4) and (4′) use the same actual wedge inclusion. -/
theorem categoricalEquivalence_restrict_faceWedge_iff {C : SSet.{u}} [C.Quasicategory]
    (U : (simplexCategoryNerve.{u}).op ⟶ C) {n : ℕ} (S T : Finset (Fin (n + 1))) :
    SimplicialMap.IsCategoricalEquivalence (restrict U (faceWedge S T).ι) ↔
      trivialKanFibrations (restrict U (faceWedge S T).ι) :=
  categoricalEquivalence_restrict_iff_trivialKanFibrations U _

/-- Condition (1) implies the literal wedge test (4). Both faces can meet
in any position of the common vertex. -/
theorem categoricalEquivalence_restrict_faceWedge_of_weakEquivalence {C : SSet.{u}}
    (U : (simplexCategoryNerve.{u}).op ⟶ C)
    (hU : ∀ {K L : SSet.{u}} (f : K ⟶ L), simplicialGeometricWeakEquivalences f →
      Function.Bijective (f.app (op ⦋0⦌)) → SimplicialMap.IsCategoricalEquivalence (restrict U f))
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (cover : S ∪ T = Finset.univ) (inter : S ∩ T = {s}) :
    SimplicialMap.IsCategoricalEquivalence (restrict U (faceWedge S T).ι) :=
  hU _ (simplicialGeometricWeakEquivalences_of_isWeaklyContractible _
    (faceWedge_isWeaklyContractible S T s inter) (isWeaklyContractible_stdSimplex ⦋n⦌))
    (faceWedge_bijective_vertices S T cover)

/-- The arbitrary-position wedge test implies the higher horn test in its
initial dimension, including both outer two-horns. -/
theorem trivialKanFibrations_restrict_horn_two_of_faceWedge {C : SSet.{u}}
    (U : (simplexCategoryNerve.{u}).op ⟶ C)
    (h : ∀ n (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)), S ∪ T = Finset.univ →
      S ∩ T = {s} → trivialKanFibrations (restrict U (faceWedge S T).ι))
    (i : Fin 3) : trivialKanFibrations (restrict U (horn 2 i).ι) := by
  obtain ⟨r, hr⟩ := exists_ne i
  have hCover : ({r}ᶜ : Finset (Fin 3)) ∪ {i, r} = Finset.univ := by
    ext k
    by_cases hk : k = r <;> simp [hk]
  have hInter : ({r}ᶜ : Finset (Fin 3)) ∩ {i, r} = {i} := by
    ext k
    by_cases hk : k = r <;> simp [hk, hr]
  exact Eq.mp (congrArg (fun A : (Δ[2] : SSet.{u}).Subcomplex ↦
    trivialKanFibrations (restrict U A.ι)) (faceWedge_compl_edge_eq_horn_two i r hr))
    (h 2 {r}ᶜ {i, r} i hCover hInter)

/-- Condition (4′) implies condition (3′) for every higher horn. The
face–edge wedge inside each horn differs from it by lower-dimensional
horn attachments, so the other factor follows by induction. -/
theorem trivialKanFibrations_restrict_horn_of_faceWedge {C : SSet.{u}} [C.Quasicategory]
    (U : (simplexCategoryNerve.{u}).op ⟶ C)
    (h : ∀ n (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)), S ∪ T = Finset.univ →
      S ∩ T = {s} → trivialKanFibrations (restrict U (faceWedge S T).ι))
    (n : ℕ) (i : Fin (n + 3)) : trivialKanFibrations (restrict U (horn (n + 2) i).ι) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨r, hr⟩ := exists_ne i
    have hCover : ({r}ᶜ : Finset (Fin (n + 3))) ∪ {i, r} = Finset.univ := by
      ext k
      by_cases hk : k = r <;> simp [hk]
    have hInter : ({r}ᶜ : Finset (Fin (n + 3))) ∩ {i, r} = {i} := by
      ext k
      by_cases hk : k = r <;> simp [hk, hr]
    let j := Subcomplex.homOfLE (faceWedge_compl_edge_le_horn.{u} i r hr)
    have hj : trivialRestrictions U j := by
      apply faceWedge_compl_edge_to_horn_mem i r hr.symm
      intro m hm hmn k
      obtain ⟨p, rfl⟩ : ∃ p, m = p + 2 := ⟨m - 2, by omega⟩
      exact ih p (by omega) k
    have hj' := (categoricalEquivalence_restrict_iff_trivialKanFibrations U j).2 hj
    have hW := (categoricalEquivalence_restrict_iff_trivialKanFibrations U
      (faceWedge.{u} {r}ᶜ {i, r}).ι).2 (h (n + 2) {r}ᶜ {i, r} i hCover hInter)
    change SimplicialMap.IsCategoricalEquivalence (restrict U (j ≫ (horn (n + 2) i).ι)) at hW
    rw [restrict_comp] at hW
    exact (categoricalEquivalence_restrict_iff_trivialKanFibrations U _).1 (hj'.of_postcomp hW)

end SimplicialObjectRestriction

end HigherToposTheory
