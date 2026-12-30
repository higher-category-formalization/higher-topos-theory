module

public import HigherToposTheory.Chapter1.CGGeometricRealization
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.RealizationProductProbes
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
public import HigherToposTheory.Chapter1.SingularOrdinaryComparison
public import HigherToposTheory.Chapter1.TopologicalMonoidComponents
public import HigherToposTheory.Chapter2.QuasicategoryKanCriterion
public import HigherToposTheory.Chapter2.TopologicalNerveCounit
public import HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
public import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
public import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
public import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
public import Mathlib.Topology.CompactOpen
import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import all HigherToposTheory.Chapter1.TopologicalCategories
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory

/-!
# Grouplike topological monoids and classifying spaces (HTT Remark 1.2.5.2)

[HTT Remark 1.2.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=53)
(printed p. 35) applies Proposition 1.2.5.1 to a topological category `C` having
a single object `X` with endomorphism topological monoid `M = Map_C(X, X)`:

1. Any CGWH topological monoid `M` determines a single-object topological category
   `deloopingTopologicalCategory M`, whose homotopy category is equivalent to
   `SingleObj (Components M.obj)` (`deloopingHomotopyCategoryEquiv`).
2. For any `C : TopologicalCategory.{u, u}`, the homotopy category of the
   topological nerve `N(C)` is equivalent to `TopologicalCategory.HomotopyCategory C`
   (`topologicalNerveHomotopyComparison`), so by HTT Proposition 1.2.5.1
   (`kanComplex_iff_quasicategory_and_homotopyGroupoid`), `topologicalNerve C` is
   a Kan complex if and only if `TopologicalCategory.HomotopyCategory C` is a
   groupoid (`topologicalNerve_kanComplex_iff_isGroupoid`). For a single-object
   `C` (in particular `deloopingTopologicalCategory M`), this holds if and only if
   `π₀(M)` is a group (`deloopingTopologicalNerve_kanComplex_iff_grouplike`).
3. Define the classifying space `BM := cgGeometricRealization.obj (topologicalNerve C)`
   (`classifyingSpace C`) with canonical basepoint `b₀` (`classifyingBasepoint C`).
   It is always path-connected (`classifyingSpace_pathConnected`).
4. When `π₀(M)` is a group (so `topologicalNerve C` is a Kan complex), the
   canonical simplicial map
   `deloopingSingularUnit C : TopCat.toSSet.obj (TopCat.of M) ⟶ TopCat.toSSet.obj (TopCat.of (Path b₀ b₀))`
   is a geometric weak equivalence (`deloopingSingularUnit_geometricWeakEquivalence`).
   Consequently `M` is weakly homotopy equivalent to the loop space `Ω_{b₀} BM`
   via the canonical span `M ⟵ |Sing(M)| ⟶ Path b₀ b₀`
   (`deloopingRealizedUnit_isWeakHomotopyEquivalence`,
   `deloopingTopologicalMonoid_weakEquivalence`), and the topological nerve
   counit on `C` is a weak homotopy equivalence on the endomorphism space
   (`deloopingCounit_weakEquivalence`).
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory
  CartesianMonoidalCategory Convexity Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial unitInterval Topology SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Delooping a CGWH topological monoid as a single-object topological category -/

section DeloopingCategory

/-- The single-object topological category associated to a compactly generated weakly
Hausdorff topological monoid `M` (HTT Remark 1.2.5.2). -/
def deloopingTopologicalCategory (M : CompactlyGeneratedWeakHausdorff.{u})
    [Monoid M.obj] [ContinuousMul M.obj] : TopologicalCategory.{u, u} where
  Obj := PUnit.{u + 1}
  enrichment :=
    { Hom := fun _ _ ↦ M
      id := fun _ ↦ cgHom (ContinuousMap.const PUnit.{u + 1} (1 : M.obj))
      comp := fun _ _ _ ↦ cgHom
        ⟨fun p ↦ (cgContinuousMap (snd M M) p) * (cgContinuousMap (fst M M) p),
          (cgContinuousMap (snd M M)).continuous.mul (cgContinuousMap (fst M M)).continuous⟩
      id_comp := fun _ _ ↦ by
        let e : 𝟙_ CompactlyGeneratedWeakHausdorff.{u} ⟶ M :=
          cgHom (ContinuousMap.const PUnit.{u + 1} (1 : M.obj))
        have h1 : (λ_ M).inv ≫ (e ▷ M) ≫ fst M M = toUnit M ≫ e := by
          rw [whiskerRight_fst, ← Category.assoc]
          congr 1
        have h2 : (λ_ M).inv ≫ (e ▷ M) ≫ snd M M = 𝟙 M := by
          rw [whiskerRight_snd, leftUnitor_inv_snd]
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro x
        change cgContinuousMap (snd M M) (((λ_ M).inv ≫ (e ▷ M)).hom x) *
            cgContinuousMap (fst M M) (((λ_ M).inv ≫ (e ▷ M)).hom x) = x
        have hx1 : cgContinuousMap (fst M M) (((λ_ M).inv ≫ (e ▷ M)).hom x) = 1 := by
          change cgContinuousMap ((λ_ M).inv ≫ (e ▷ M) ≫ fst M M) x = 1
          rw [h1]; rfl
        have hx2 : cgContinuousMap (snd M M) (((λ_ M).inv ≫ (e ▷ M)).hom x) = x := by
          change cgContinuousMap ((λ_ M).inv ≫ (e ▷ M) ≫ snd M M) x = x
          rw [h2]; rfl
        rw [hx1, hx2, mul_one]
      comp_id := fun _ _ ↦ by
        let e : 𝟙_ CompactlyGeneratedWeakHausdorff.{u} ⟶ M :=
          cgHom (ContinuousMap.const PUnit.{u + 1} (1 : M.obj))
        have h1 : (ρ_ M).inv ≫ (M ◁ e) ≫ fst M M = 𝟙 M := by
          rw [whiskerLeft_fst, rightUnitor_inv_fst]
        have h2 : (ρ_ M).inv ≫ (M ◁ e) ≫ snd M M = toUnit M ≫ e := by
          rw [whiskerLeft_snd, ← Category.assoc]
          congr 1
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro x
        change cgContinuousMap (snd M M) (((ρ_ M).inv ≫ (M ◁ e)).hom x) *
            cgContinuousMap (fst M M) (((ρ_ M).inv ≫ (M ◁ e)).hom x) = x
        have hx1 : cgContinuousMap (fst M M) (((ρ_ M).inv ≫ (M ◁ e)).hom x) = x := by
          change cgContinuousMap ((ρ_ M).inv ≫ (M ◁ e) ≫ fst M M) x = x
          rw [h1]; rfl
        have hx2 : cgContinuousMap (snd M M) (((ρ_ M).inv ≫ (M ◁ e)).hom x) = 1 := by
          change cgContinuousMap ((ρ_ M).inv ≫ (M ◁ e) ≫ snd M M) x = 1
          rw [h2]; rfl
        rw [hx1, hx2, one_mul]
      assoc := fun _ _ _ _ ↦ by
        let m : M ⊗ M ⟶ M := cgHom
          ⟨fun p ↦ (cgContinuousMap (snd M M) p) * (cgContinuousMap (fst M M) p),
            (cgContinuousMap (snd M M)).continuous.mul (cgContinuousMap (fst M M)).continuous⟩
        have hl1 : (α_ M M M).inv ≫ (m ▷ M) ≫ fst M M =
            lift (fst M (M ⊗ M)) (snd M (M ⊗ M) ≫ fst M M) ≫ m := by
          rw [whiskerRight_fst, ← Category.assoc]
          congr 1
        have hl2 : (α_ M M M).inv ≫ (m ▷ M) ≫ snd M M = snd M (M ⊗ M) ≫ snd M M := by
          rw [whiskerRight_snd, associator_inv_snd]
        have hr1 : (M ◁ m) ≫ fst M M = fst M (M ⊗ M) := whiskerLeft_fst _ _
        have hr2 : (M ◁ m) ≫ snd M M = snd M (M ⊗ M) ≫ m := whiskerLeft_snd _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro x
        let a := cgContinuousMap (fst M (M ⊗ M)) x
        let b := cgContinuousMap (snd M (M ⊗ M) ≫ fst M M) x
        let c := cgContinuousMap (snd M (M ⊗ M) ≫ snd M M) x
        change cgContinuousMap ((α_ M M M).inv ≫ (m ▷ M) ≫ snd M M) x *
            cgContinuousMap ((α_ M M M).inv ≫ (m ▷ M) ≫ fst M M) x =
          cgContinuousMap ((M ◁ m) ≫ snd M M) x *
            cgContinuousMap ((M ◁ m) ≫ fst M M) x
        rw [hl1, hl2, hr1, hr2]
        have hlift1 : cgContinuousMap (lift (fst M (M ⊗ M)) (snd M (M ⊗ M) ≫ fst M M) ≫ fst M M) x = a := by
          rw [lift_fst]
        have hlift2 : cgContinuousMap (lift (fst M (M ⊗ M)) (snd M (M ⊗ M) ≫ fst M M) ≫ snd M M) x = b := by
          rw [lift_snd]
        change c * (cgContinuousMap (lift (fst M (M ⊗ M)) (snd M (M ⊗ M) ≫ fst M M) ≫ snd M M) x *
            cgContinuousMap (lift (fst M (M ⊗ M)) (snd M (M ⊗ M) ≫ fst M M) ≫ fst M M) x) =
          (c * b) * a
        rw [hlift1, hlift2, mul_assoc] }

instance (M : CompactlyGeneratedWeakHausdorff.{u}) [Monoid M.obj] [ContinuousMul M.obj] :
    Unique (deloopingTopologicalCategory M) :=
  inferInstanceAs (Unique PUnit.{u + 1})

/-- The homotopy category of `deloopingTopologicalCategory M` is equivalent to
`SingleObj (Components M.obj)` (HTT Remark 1.2.5.2). -/
def deloopingHomotopyCategoryEquiv (M : CompactlyGeneratedWeakHausdorff.{u})
    [Monoid M.obj] [ContinuousMul M.obj] :
    TopologicalCategory.HomotopyCategory (deloopingTopologicalCategory M) ≌
      SingleObj (TopologicalMonoidComponents.Components M.obj) where
  functor :=
    { obj := fun _ ↦ SingleObj.star _
      map := fun {x y} f ↦ f
      map_id := fun _ ↦ rfl
      map_comp := fun {x y z} f g ↦ by
        change ZerothHomotopy M.obj at f g
        induction f with | mk a =>
        induction g with | mk b =>
        change ZerothHomotopy.mk (TopologicalCategory.composePoints
          (C := deloopingTopologicalCategory M) (x := x) (y := y) (z := z) a b) =
          ZerothHomotopy.mk (b * a)
        rfl }
  inverse :=
    { obj := fun _ ↦ TopologicalCategory.toHo PUnit.unit
      map := fun {x y} f ↦ f
      map_id := fun _ ↦ rfl
      map_comp := fun {x y z} f g ↦ by
        change ZerothHomotopy M.obj at f g
        induction f with | mk a =>
        induction g with | mk b =>
        change ZerothHomotopy.mk (b * a) = ZerothHomotopy.mk (TopologicalCategory.composePoints
          (C := deloopingTopologicalCategory M) (x := PUnit.unit) (y := PUnit.unit)
          (z := PUnit.unit) a b)
        rfl }
  unitIso := NatIso.ofComponents (fun x ↦ eqToIso (by cases x; rfl)) (by
    intro x y f; cases x; cases y; exact (Category.comp_id f).trans (Category.id_comp f).symm)
  counitIso := NatIso.ofComponents (fun x ↦ eqToIso (by cases x; rfl)) (by
    intro x y f; cases x; cases y; exact (Category.comp_id f).trans (Category.id_comp f).symm)
  functor_unitIso_comp := fun x ↦ by cases x; exact Category.id_comp _

/-- The homotopy category of `deloopingTopologicalCategory M` is a groupoid if and only if
`π₀(M)` is a group (every path component has a two-sided inverse). -/
theorem isGroupoid_deloopingHomotopyCategory_iff (M : CompactlyGeneratedWeakHausdorff.{u})
    [Monoid M.obj] [ContinuousMul M.obj] :
    IsGroupoid (TopologicalCategory.HomotopyCategory (deloopingTopologicalCategory M)) ↔
      ∀ a : M.obj, IsUnit (TopologicalMonoidComponents.cls a) := by
  rw [← TopologicalMonoidComponents.component_category_isGroupoid_iff]
  let E := deloopingHomotopyCategoryEquiv M
  constructor
  · intro h
    refine ⟨fun {x y} f ↦ ?_⟩
    have : IsIso (E.inverse.map f) := h.all_isIso _
    exact isIso_of_reflects_iso f E.inverse
  · intro h
    refine ⟨fun {x y} f ↦ ?_⟩
    have : IsIso (E.functor.map f) := h.all_isIso _
    exact isIso_of_reflects_iso f E.functor

end DeloopingCategory

/-! ### Homotopy category comparison and Proposition 1.2.5.1 for topological nerves -/

section TopologicalNerveKanCriterion

/-- The canonical comparison functor from the homotopy category of `topologicalNerve C` to
`TopologicalCategory.HomotopyCategory C`. -/
def topologicalNerveHomotopyComparison (C : TopologicalCategory.{u, u}) :
    (topologicalNerve C).HomotopyCategory ⥤ TopologicalCategory.HomotopyCategory C :=
  nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u} (singularEnrichment C)) ⋙
    TopologicalCategory.singularComponentComparison C

instance (C : TopologicalCategory.{u, u}) :
    (TopologicalCategory.singularComponentComparison C).Faithful where
  map_injective {x y} _ _ h :=
    (TopologicalCategory.singularHomEquiv (show C from x) (show C from y)).injective h

instance (C : TopologicalCategory.{u, u}) :
    (TopologicalCategory.singularComponentComparison C).Full where
  map_surjective {x y} f :=
    ⟨(TopologicalCategory.singularHomEquiv (show C from x) (show C from y)).symm f,
      (TopologicalCategory.singularHomEquiv (show C from x) (show C from y)).apply_symm_apply f⟩

instance (C : TopologicalCategory.{u, u}) :
    (TopologicalCategory.singularComponentComparison C).EssSurj where
  mem_essImage x := ⟨LeanFormalizations.Quasicategories.SimplicialComponents.of.{u}
    (show singularEnrichment C from x), ⟨Iso.refl _⟩⟩

instance (C : TopologicalCategory.{u, u}) :
    (nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u} (singularEnrichment C))).EssSurj where
  mem_essImage x := by
    obtain ⟨y, hy⟩ := (nerveHomotopyCategoryToComponents_obj_bijective
      (ForgetEnrichment SSet.{u} (singularEnrichment C))).2 x
    exact ⟨y, ⟨eqToIso hy⟩⟩

instance (C : TopologicalCategory.{u, u}) :
    (topologicalNerveHomotopyComparison C).IsEquivalence := by
  dsimp only [topologicalNerveHomotopyComparison]
  have h1 : (nerveHomotopyCategoryToComponents
      (ForgetEnrichment SSet.{u} (singularEnrichment C))).IsEquivalence :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  have h2 : (TopologicalCategory.singularComponentComparison C).IsEquivalence :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h1 h2

/-- For any topological category `C`, the homotopy category of `topologicalNerve C` is a
groupoid if and only if `TopologicalCategory.HomotopyCategory C` is a groupoid. -/
theorem isGroupoid_topologicalNerve_homotopyCategory_iff (C : TopologicalCategory.{u, u}) :
    IsGroupoid (topologicalNerve C).HomotopyCategory ↔
      IsGroupoid (TopologicalCategory.HomotopyCategory C) := by
  let E := (topologicalNerveHomotopyComparison C).asEquivalence
  constructor
  · intro h
    refine ⟨fun {x y} f ↦ ?_⟩
    have : IsIso (E.inverse.map f) := h.all_isIso _
    exact isIso_of_reflects_iso f E.inverse
  · intro h
    refine ⟨fun {x y} f ↦ ?_⟩
    have : IsIso (E.functor.map f) := h.all_isIso _
    exact isIso_of_reflects_iso f E.functor

/-- **HTT Proposition 1.2.5.1 for topological nerves**: `topologicalNerve C` is a Kan complex
if and only if `TopologicalCategory.HomotopyCategory C` is a groupoid. -/
theorem topologicalNerve_kanComplex_iff_isGroupoid (C : TopologicalCategory.{u, u}) :
    (topologicalNerve C).KanComplex ↔ IsGroupoid (TopologicalCategory.HomotopyCategory C) := by
  rw [kanComplex_iff_quasicategory_and_homotopyGroupoid,
    isGroupoid_topologicalNerve_homotopyCategory_iff]
  exact and_iff_right (topologicalNerve_quasicategory C)

/-- **HTT Remark 1.2.5.2 (Kan criterion)**: for a CGWH topological monoid `M`, the topological
nerve of `deloopingTopologicalCategory M` is a Kan complex if and only if `π₀(M)` is a group. -/
theorem deloopingTopologicalNerve_kanComplex_iff_grouplike
    (M : CompactlyGeneratedWeakHausdorff.{u}) [Monoid M.obj] [ContinuousMul M.obj] :
    (topologicalNerve (deloopingTopologicalCategory M)).KanComplex ↔
      ∀ a : M.obj, IsUnit (TopologicalMonoidComponents.cls a) :=
  (topologicalNerve_kanComplex_iff_isGroupoid _).trans
    (isGroupoid_deloopingHomotopyCategory_iff M)

end TopologicalNerveKanCriterion

/-! ### Singular loop space isomorphism `Hom_{Sing(Y)}(y₀, y₁) ≅ Sing(Path y₀ y₁)` -/

section SingularLoopSpaceIso

private def realizationCylinderStdSimplexIso (n : SimplexCategory) :
    |(Δ[1] : SSet.{u}) ⊗ stdSimplex.{u}.obj n| ≅
      TopCat.of (TopCat.I.{u} × ULift.{u} (StdSimplex ℝ (Fin (n.len + 1)))) := by
  let T : TopCat.{u} := TopCat.of (TopCat.I.{u} × ULift.{u} (StdSimplex ℝ (Fin (n.len + 1))))
  let eB : |stdSimplex.{u}.obj n| ≅ TopCat.of (ULift.{u} (StdSimplex ℝ (Fin (n.len + 1)))) :=
    TopCat.isoOfHomeo ((SimplexCategory.toTopHomeo.{u} n).trans Homeomorph.ulift.symm)
  let prodMap : |(Δ[1] : SSet.{u}) ⊗ stdSimplex.{u}.obj n| ⟶ T :=
    TopCat.ofHom
      ⟨fun z ↦ (stdSimplex.toTopObjIsoI.{u}.hom (toTop.map (fst _ _) z),
          eB.hom (toTop.map (snd _ _) z)),
        (stdSimplex.toTopObjIsoI.{u}.hom.hom.continuous.comp
          (toTop.map (fst _ _)).hom.continuous).prodMk
        (eB.hom.hom.continuous.comp (toTop.map (snd _ _)).hom.continuous)⟩
  have hI : CompactSpace TopCat.I.{u} :=
    inferInstanceAs (CompactSpace (ULift.{u} unitInterval))
  have hI2 : T2Space TopCat.I.{u} :=
    inferInstanceAs (T2Space (ULift.{u} unitInterval))
  have hS : CompactSpace (ULift.{u} (StdSimplex ℝ (Fin (n.len + 1)))) :=
    inferInstance
  have hS2 : T2Space (ULift.{u} (StdSimplex ℝ (Fin (n.len + 1)))) := by
    have : T2Space (StdSimplex ℝ (Fin (n.len + 1))) :=
      (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
    exact inferInstance
  have : LocallyCompactSpace T := inferInstanceAs
    (LocallyCompactSpace (TopCat.I.{u} × ULift.{u} (StdSimplex ℝ (Fin (n.len + 1)))))
  let targetPair : T ⟶ |(Δ[1] : SSet.{u})| ⊗ |stdSimplex.{u}.obj n| :=
    lift (TopCat.ofHom ⟨fun p ↦ stdSimplex.toTopObjIsoI.{u}.inv p.1,
        stdSimplex.toTopObjIsoI.{u}.inv.hom.continuous.comp continuous_fst⟩)
      (TopCat.ofHom ⟨fun p ↦ eB.inv p.2,
        eB.inv.hom.continuous.comp continuous_snd⟩)
  have hex : ∃ invMap : T ⟶ |(Δ[1] : SSet.{u}) ⊗ stdSimplex.{u}.obj n|,
      invMap ≫ CartesianMonoidalCategory.prodComparison toTop (Δ[1] : SSet.{u})
        (stdSimplex.{u}.obj n) = targetPair :=
    (bijective_prodComparison_probe (Δ[1] : SSet.{u}) (stdSimplex.{u}.obj n) T).2 targetPair
  let invMap := Classical.choose hex
  have hinv : invMap ≫ CartesianMonoidalCategory.prodComparison toTop (Δ[1] : SSet.{u})
      (stdSimplex.{u}.obj n) = targetPair :=
    Classical.choose_spec hex
  have hinv_fst (p : T) : toTop.map (fst _ _) (invMap p) = stdSimplex.toTopObjIsoI.{u}.inv p.1 := by
    have h := ConcreteCategory.congr_hom (congrArg (· ≫ fst _ _) hinv) p
    simpa [targetPair] using h
  have hinv_snd (p : T) : toTop.map (snd _ _) (invMap p) = eB.inv p.2 := by
    have h := ConcreteCategory.congr_hom (congrArg (· ≫ snd _ _) hinv) p
    simpa [targetPair] using h
  have hright : invMap ≫ prodMap = 𝟙 T := by
    apply TopCat.ext
    intro p
    apply Prod.ext
    · change stdSimplex.toTopObjIsoI.{u}.hom (toTop.map (fst _ _) (invMap p)) = p.1
      rw [hinv_fst]
      exact ConcreteCategory.congr_hom stdSimplex.toTopObjIsoI.{u}.inv_hom_id p.1
    · change eB.hom (toTop.map (snd _ _) (invMap p)) = p.2
      rw [hinv_snd]
      exact ConcreteCategory.congr_hom eB.inv_hom_id p.2
  have hleft : prodMap ≫ invMap = 𝟙 _ := by
    have hbij := bijective_prodComparison_toTop (Δ[1] : SSet.{u}) (stdSimplex.{u}.obj n)
    apply TopCat.ext
    intro z
    apply hbij.1
    apply Prod.ext
    · change toTop.map (fst _ _) (invMap (prodMap z)) = toTop.map (fst _ _) z
      rw [hinv_fst]
      exact ConcreteCategory.congr_hom stdSimplex.toTopObjIsoI.{u}.hom_inv_id _
    · change toTop.map (snd _ _) (invMap (prodMap z)) = toTop.map (snd _ _) z
      rw [hinv_snd]
      exact ConcreteCategory.congr_hom eB.hom_inv_id _
  exact ⟨prodMap, invMap, hleft, hright⟩

private theorem realizationCylinderStdSimplexIso_hom_apply (n : SimplexCategory)
    (z : |(Δ[1] : SSet.{u}) ⊗ stdSimplex.{u}.obj n|) :
    (realizationCylinderStdSimplexIso.{u} n).hom z =
      (stdSimplex.toTopObjIsoI.{u}.hom (toTop.map (fst _ _) z),
        ULift.up (SimplexCategory.toTopHomeo.{u} n (toTop.map (snd _ _) z))) :=
  rfl

private theorem realizationCylinderStdSimplexIso_naturality {n m : SimplexCategory} (f : n ⟶ m) :
    toTop.map ((Δ[1] : SSet.{u}) ◁ stdSimplex.{u}.map f) ≫
        (realizationCylinderStdSimplexIso.{u} m).hom =
      (realizationCylinderStdSimplexIso.{u} n).hom ≫
        TopCat.ofHom ⟨fun p ↦ (p.1, ULift.up (StdSimplex.map f p.2.down)),
          continuous_fst.prodMk
            ((continuous_uliftUp.comp ((StdSimplex.continuous_map ℝ f).comp
              continuous_uliftDown)).comp continuous_snd)⟩ := by
  apply TopCat.ext
  intro z
  change (realizationCylinderStdSimplexIso.{u} m).hom
      (toTop.map ((Δ[1] : SSet.{u}) ◁ stdSimplex.{u}.map f) z) = _
  rw [realizationCylinderStdSimplexIso_hom_apply]
  apply Prod.ext
  · change stdSimplex.toTopObjIsoI.{u}.hom
        ((toTop.map ((Δ[1] : SSet.{u}) ◁ stdSimplex.{u}.map f) ≫ toTop.map (fst _ _)) z) =
      stdSimplex.toTopObjIsoI.{u}.hom (toTop.map (fst _ _) z)
    rw [← Functor.map_comp, whiskerLeft_fst]
  · change ULift.up (SimplexCategory.toTopHomeo.{u} m
        ((toTop.map ((Δ[1] : SSet.{u}) ◁ stdSimplex.{u}.map f) ≫ toTop.map (snd _ _)) z)) =
      ULift.up (StdSimplex.map f (SimplexCategory.toTopHomeo.{u} n (toTop.map (snd _ _) z)))
    rw [← Functor.map_comp, whiskerLeft_snd, Functor.map_comp]
    exact congrArg ULift.up (SimplexCategory.toTopHomeo_naturality_apply f _)

private theorem leftCylinderEndpoint_realization_zero (n : SimplexCategory)
    (s : StdSimplex ℝ (Fin (n.len + 1))) :
    (realizationCylinderStdSimplexIso.{u} n).hom
      (toTop.map (leftCylinderEndpoint 0 (stdSimplex.{u}.obj n))
        ((SimplexCategory.toTopHomeo.{u} n).symm s)) =
      ((0 : TopCat.I.{u}), ULift.up s) := by
  rw [realizationCylinderStdSimplexIso_hom_apply]
  apply Prod.ext
  · change stdSimplex.toTopObjIsoI.{u}.hom
        ((toTop.map (leftCylinderEndpoint 0 (stdSimplex.{u}.obj n)) ≫ toTop.map (fst _ _))
          ((SimplexCategory.toTopHomeo.{u} n).symm s)) = 0
    rw [← Functor.map_comp]
    have hfst : leftCylinderEndpoint 0 (stdSimplex.{u}.obj n) ≫ fst _ _ =
        stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
      simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const]
    rw [hfst, Functor.map_comp]
    have hpt : toTop.map (stdSimplex.isTerminalObj₀.from (stdSimplex.{u}.obj n))
        ((SimplexCategory.toTopHomeo.{u} n).symm s) = default := Subsingleton.elim _ _
    change stdSimplex.toTopObjIsoI.{u}.hom (toTop.map (stdSimplex.δ (1 : Fin 2))
      (toTop.map (stdSimplex.isTerminalObj₀.from _) _)) = 0
    rw [hpt]
    have h1 : toTop.map (stdSimplex.δ (1 : Fin 2)) ≫ stdSimplex.toTopObjIsoI.{u}.hom =
        TopCat.const (X := |(Δ[0] : SSet.{u})|) (0 : TopCat.I.{u}) := by
      apply (sSetTopAdj.homEquiv (Δ[0] : SSet.{u}) TopCat.I.{u}).injective
      rw [Adjunction.homEquiv_naturality_left]
      exact stdSimplex.δ_one_toSSetObjI.{u}
    exact ConcreteCategory.congr_hom h1 default
  · change ULift.up (SimplexCategory.toTopHomeo.{u} n
        ((toTop.map (leftCylinderEndpoint 0 (stdSimplex.{u}.obj n)) ≫ toTop.map (snd _ _))
          ((SimplexCategory.toTopHomeo.{u} n).symm s))) = ULift.up s
    rw [← CategoryTheory.Functor.map_comp,
      show leftCylinderEndpoint 0 (stdSimplex.{u}.obj n) ≫ snd _ _ = 𝟙 _ by
        simp [leftCylinderEndpoint], CategoryTheory.Functor.map_id]
    exact congrArg ULift.up ((SimplexCategory.toTopHomeo.{u} n).apply_symm_apply s)

private theorem leftCylinderEndpoint_realization_one (n : SimplexCategory)
    (s : StdSimplex ℝ (Fin (n.len + 1))) :
    (realizationCylinderStdSimplexIso.{u} n).hom
      (toTop.map (leftCylinderEndpoint 1 (stdSimplex.{u}.obj n))
        ((SimplexCategory.toTopHomeo.{u} n).symm s)) =
      ((1 : TopCat.I.{u}), ULift.up s) := by
  rw [realizationCylinderStdSimplexIso_hom_apply]
  apply Prod.ext
  · change stdSimplex.toTopObjIsoI.{u}.hom
        ((toTop.map (leftCylinderEndpoint 1 (stdSimplex.{u}.obj n)) ≫ toTop.map (fst _ _))
          ((SimplexCategory.toTopHomeo.{u} n).symm s)) = 1
    rw [← Functor.map_comp]
    have hfst : leftCylinderEndpoint 1 (stdSimplex.{u}.obj n) ≫ fst _ _ =
        stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
      simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const]
    rw [hfst, Functor.map_comp]
    have hpt : toTop.map (stdSimplex.isTerminalObj₀.from (stdSimplex.{u}.obj n))
        ((SimplexCategory.toTopHomeo.{u} n).symm s) = default := Subsingleton.elim _ _
    change stdSimplex.toTopObjIsoI.{u}.hom (toTop.map (stdSimplex.δ (0 : Fin 2))
      (toTop.map (stdSimplex.isTerminalObj₀.from _) _)) = 1
    rw [hpt]
    have h1 : toTop.map (stdSimplex.δ (0 : Fin 2)) ≫ stdSimplex.toTopObjIsoI.{u}.hom =
        TopCat.const (X := |(Δ[0] : SSet.{u})|) (1 : TopCat.I.{u}) := by
      apply (sSetTopAdj.homEquiv (Δ[0] : SSet.{u}) TopCat.I.{u}).injective
      rw [Adjunction.homEquiv_naturality_left]
      exact stdSimplex.δ_zero_toSSetObjI.{u}
    exact ConcreteCategory.congr_hom h1 default
  · change ULift.up (SimplexCategory.toTopHomeo.{u} n
        ((toTop.map (leftCylinderEndpoint 1 (stdSimplex.{u}.obj n)) ≫ toTop.map (snd _ _))
          ((SimplexCategory.toTopHomeo.{u} n).symm s))) = ULift.up s
    rw [← CategoryTheory.Functor.map_comp,
      show leftCylinderEndpoint 1 (stdSimplex.{u}.obj n) ≫ snd _ _ = 𝟙 _ by
        simp [leftCylinderEndpoint], CategoryTheory.Functor.map_id]
    exact congrArg ULift.up ((SimplexCategory.toTopHomeo.{u} n).apply_symm_apply s)

/-- For any topological space `Y` and points `y₀, y₁ : Y`, the cylinder mapping fiber
`Hom_{Sing(Y)}(y₀, y₁)` is naturally isomorphic to the singular simplicial set of the
path space `Path y₀ y₁`. -/
def cylinderMappingFiberToTopSingularIso (Y : TopCat.{u}) (y₀ y₁ : Y) :
    cylinderMappingFiber (X := TopCat.toSSet.obj Y)
        (TopCat.toSSetObj₀Equiv.symm y₀) (TopCat.toSSetObj₀Equiv.symm y₁) ≅
      TopCat.toSSet.obj (TopCat.of (Path y₀ y₁)) := by
  let v₀ := TopCat.toSSetObj₀Equiv.symm y₀
  let v₁ := TopCat.toSSetObj₀Equiv.symm y₁
  let eLevel (n : SimplexCategory) :
      (cylinderMappingFiber (X := TopCat.toSSet.obj Y) v₀ v₁).obj (op n) ≃
        (TopCat.toSSet.obj (TopCat.of (Path y₀ y₁))).obj (op n) :=
    { toFun := fun smp ↦
        let f := (cylinderMappingFiberHomEquiv v₀ v₁ (SSet.yonedaEquiv.symm smp)).val
        let g : TopCat.of (TopCat.I.{u} × ULift.{u} (StdSimplex ℝ (Fin (n.len + 1)))) ⟶ Y :=
          (realizationCylinderStdSimplexIso.{u} n).inv ≫ (sSetTopAdj.homEquiv _ _).symm f
        let h0 := (cylinderMappingFiberHomEquiv v₀ v₁ (SSet.yonedaEquiv.symm smp)).property.1
        let h1 := (cylinderMappingFiberHomEquiv v₀ v₁ (SSet.yonedaEquiv.symm smp)).property.2
        have hg0 : ∀ s : StdSimplex ℝ (Fin (n.len + 1)), g ((0 : TopCat.I.{u}), ULift.up s) = y₀ := by
          intro s
          rw [← leftCylinderEndpoint_realization_zero n s]
          have hinv : (realizationCylinderStdSimplexIso.{u} n).inv
              ((realizationCylinderStdSimplexIso.{u} n).hom
                (toTop.map (leftCylinderEndpoint 0 (stdSimplex.{u}.obj n))
                  ((SimplexCategory.toTopHomeo.{u} n).symm s))) =
              toTop.map (leftCylinderEndpoint 0 (stdSimplex.{u}.obj n))
                ((SimplexCategory.toTopHomeo.{u} n).symm s) :=
            ConcreteCategory.congr_hom (realizationCylinderStdSimplexIso.{u} n).hom_inv_id _
          change ((sSetTopAdj.homEquiv _ _).symm f)
            ((realizationCylinderStdSimplexIso.{u} n).inv
              ((realizationCylinderStdSimplexIso.{u} n).hom _)) = y₀
          rw [hinv]
          have hnat : toTop.map (leftCylinderEndpoint 0 (stdSimplex.{u}.obj n)) ≫
              (sSetTopAdj.homEquiv _ _).symm f = TopCat.const y₀ := by
            apply (sSetTopAdj.homEquiv _ _).injective
            rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply, h0]
            rfl
          exact ConcreteCategory.congr_hom hnat _
        have hg1 : ∀ s : StdSimplex ℝ (Fin (n.len + 1)), g ((1 : TopCat.I.{u}), ULift.up s) = y₁ := by
          intro s
          rw [← leftCylinderEndpoint_realization_one n s]
          have hinv : (realizationCylinderStdSimplexIso.{u} n).inv
              ((realizationCylinderStdSimplexIso.{u} n).hom
                (toTop.map (leftCylinderEndpoint 1 (stdSimplex.{u}.obj n))
                  ((SimplexCategory.toTopHomeo.{u} n).symm s))) =
              toTop.map (leftCylinderEndpoint 1 (stdSimplex.{u}.obj n))
                ((SimplexCategory.toTopHomeo.{u} n).symm s) :=
            ConcreteCategory.congr_hom (realizationCylinderStdSimplexIso.{u} n).hom_inv_id _
          change ((sSetTopAdj.homEquiv _ _).symm f)
            ((realizationCylinderStdSimplexIso.{u} n).inv
              ((realizationCylinderStdSimplexIso.{u} n).hom _)) = y₁
          rw [hinv]
          have hnat : toTop.map (leftCylinderEndpoint 1 (stdSimplex.{u}.obj n)) ≫
              (sSetTopAdj.homEquiv _ _).symm f = TopCat.const y₁ := by
            apply (sSetTopAdj.homEquiv _ _).injective
            rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply, h1]
            rfl
          exact ConcreteCategory.congr_hom hnat _
        let cur : C(StdSimplex ℝ (Fin (n.len + 1)), C(unitInterval, Y)) :=
          ContinuousMap.curry
            ⟨fun p : StdSimplex ℝ (Fin (n.len + 1)) × unitInterval ↦ g (ULift.up p.2, ULift.up p.1),
              g.hom.continuous.comp ((continuous_uliftUp.comp continuous_snd).prodMk
                (continuous_uliftUp.comp continuous_fst))⟩
        (TopCat.toSSetObjEquiv (TopCat.of (Path y₀ y₁)) (op n)).symm
          ⟨fun s ↦ ⟨cur s, hg0 s, hg1 s⟩,
            continuous_induced_rng.2 cur.continuous⟩
      invFun := fun τ ↦
        let F : C(StdSimplex ℝ (Fin (n.len + 1)), Path y₀ y₁) :=
          TopCat.toSSetObjEquiv (TopCat.of (Path y₀ y₁)) (op n) τ
        let F_cont : C(StdSimplex ℝ (Fin (n.len + 1)), C(unitInterval, Y)) :=
          ⟨fun s ↦ (F s).toContinuousMap, continuous_induced_dom.comp F.continuous⟩
        let G_unc : C(StdSimplex ℝ (Fin (n.len + 1)) × unitInterval, Y) :=
          ContinuousMap.uncurry F_cont
        let g : TopCat.of (TopCat.I.{u} × ULift.{u} (StdSimplex ℝ (Fin (n.len + 1)))) ⟶ Y :=
          TopCat.ofHom ⟨fun p ↦ G_unc (p.2.down, p.1.down),
            G_unc.continuous.comp ((continuous_uliftDown.comp continuous_snd).prodMk
              (continuous_uliftDown.comp continuous_fst))⟩
        let f : (Δ[1] : SSet.{u}) ⊗ stdSimplex.{u}.obj n ⟶ TopCat.toSSet.obj Y :=
          sSetTopAdj.homEquiv _ _ ((realizationCylinderStdSimplexIso.{u} n).hom ≫ g)
        have hf0 : leftCylinderEndpoint 0 (stdSimplex.{u}.obj n) ≫ f = SSet.const v₀ := by
          dsimp only [f]
          rw [← Adjunction.homEquiv_naturality_left]
          have htop : toTop.map (leftCylinderEndpoint 0 (stdSimplex.{u}.obj n)) ≫
              (realizationCylinderStdSimplexIso.{u} n).hom ≫ g = TopCat.const y₀ := by
            apply TopCat.ext
            intro x
            obtain ⟨s, rfl⟩ := (SimplexCategory.toTopHomeo.{u} n).symm.surjective x
            change g ((realizationCylinderStdSimplexIso.{u} n).hom
              (toTop.map (leftCylinderEndpoint 0 (stdSimplex.{u}.obj n)) _)) = y₀
            rw [leftCylinderEndpoint_realization_zero]
            exact (F s).source
          rw [htop]
          rfl
        have hf1 : leftCylinderEndpoint 1 (stdSimplex.{u}.obj n) ≫ f = SSet.const v₁ := by
          dsimp only [f]
          rw [← Adjunction.homEquiv_naturality_left]
          have htop : toTop.map (leftCylinderEndpoint 1 (stdSimplex.{u}.obj n)) ≫
              (realizationCylinderStdSimplexIso.{u} n).hom ≫ g = TopCat.const y₁ := by
            apply TopCat.ext
            intro x
            obtain ⟨s, rfl⟩ := (SimplexCategory.toTopHomeo.{u} n).symm.surjective x
            change g ((realizationCylinderStdSimplexIso.{u} n).hom
              (toTop.map (leftCylinderEndpoint 1 (stdSimplex.{u}.obj n)) _)) = y₁
            rw [leftCylinderEndpoint_realization_one]
            exact (F s).target
          rw [htop]
          rfl
        SSet.yonedaEquiv ((cylinderMappingFiberHomEquiv v₀ v₁).symm ⟨f, hf0, hf1⟩)
      left_inv := fun smp ↦ by
        apply SSet.yonedaEquiv.symm.injective
        apply (cylinderMappingFiberHomEquiv v₀ v₁).injective
        apply Subtype.ext
        rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        apply (sSetTopAdj.homEquiv _ _).symm.injective
        rw [Equiv.symm_apply_apply]
        apply (cancel_epi (realizationCylinderStdSimplexIso.{u} n).inv).1
        rw [Iso.inv_hom_id_assoc]
        apply TopCat.ext
        rintro ⟨⟨t⟩, ⟨s⟩⟩
        change _ = ((realizationCylinderStdSimplexIso.{u} n).inv ≫
          (sSetTopAdj.homEquiv _ _).symm _) (ULift.up t, ULift.up s)
        simp [Equiv.apply_symm_apply]
      right_inv := fun τ ↦ by
        apply (TopCat.toSSetObjEquiv (TopCat.of (Path y₀ y₁)) (op n)).injective
        rw [Equiv.apply_symm_apply]
        ext s t
        change (((realizationCylinderStdSimplexIso.{u} n).inv ≫
          (sSetTopAdj.homEquiv _ _).symm _) (ULift.up t, ULift.up s)) =
          ((TopCat.toSSetObjEquiv (TopCat.of (Path y₀ y₁)) (op n)) τ s) t
        rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
          Iso.inv_hom_id_assoc]
        rfl }
  refine NatIso.ofComponents (fun n ↦ (eLevel n.unop).toIso) ?_
  rintro ⟨m⟩ ⟨n⟩ ⟨k⟩
  apply ConcreteCategory.hom_ext
  intro smp
  apply (TopCat.toSSetObjEquiv (TopCat.of (Path y₀ y₁)) (op n)).injective
  ext s t
  change ((TopCat.toSSetObjEquiv (TopCat.of (Path y₀ y₁)) (op n))
      (eLevel n ((cylinderMappingFiber v₀ v₁).map k.op smp)) s) t =
    ((TopCat.toSSetObjEquiv (TopCat.of (Path y₀ y₁)) (op n))
      ((TopCat.toSSet.obj (TopCat.of (Path y₀ y₁))).map k.op (eLevel m smp)) s) t
  rw [TopCat.toSSetObjEquiv_naturality_apply]
  change ((realizationCylinderStdSimplexIso.{u} n).inv ≫
      (sSetTopAdj.homEquiv _ _).symm
        ((cylinderMappingFiberHomEquiv v₀ v₁
          (SSet.yonedaEquiv.symm ((cylinderMappingFiber v₀ v₁).map k.op smp))).val))
      (ULift.up t, ULift.up s) =
    ((realizationCylinderStdSimplexIso.{u} m).inv ≫
      (sSetTopAdj.homEquiv _ _).symm
        ((cylinderMappingFiberHomEquiv v₀ v₁ (SSet.yonedaEquiv.symm smp)).val))
      (ULift.up t, ULift.up (StdSimplex.map k s))
  rw [show SSet.yonedaEquiv.symm ((cylinderMappingFiber v₀ v₁).map k.op smp) =
        stdSimplex.{u}.map k ≫ SSet.yonedaEquiv.symm smp by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      have hnat := ConcreteCategory.congr_hom ((SSet.yonedaEquiv.symm smp).naturality k.op)
        (SSet.stdSimplex.objEquiv.symm (𝟙 m))
      change (cylinderMappingFiber v₀ v₁).map k.op smp =
        (SSet.yonedaEquiv.symm smp).app (op n) ((stdSimplex.{u}.map k).app (op n)
          (SSet.stdSimplex.objEquiv.symm (𝟙 n)))
      have hk : (stdSimplex.{u}.map k).app (op n) (SSet.stdSimplex.objEquiv.symm (𝟙 n)) =
          (stdSimplex.{u}.obj m).map k.op (SSet.stdSimplex.objEquiv.symm (𝟙 m)) := by
        apply SSet.stdSimplex.objEquiv.injective
        change 𝟙 n ≫ k = k ≫ 𝟙 m
        exact (Category.id_comp k).trans (Category.comp_id k).symm
      rw [hk]
      exact (congrArg ((cylinderMappingFiber v₀ v₁).map k.op)
        ((Equiv.apply_symm_apply SSet.yonedaEquiv smp).symm)).trans hnat.symm,
    cylinderMappingFiberHomEquiv_naturality, Adjunction.homEquiv_naturality_left_symm]
  have hnat : (realizationCylinderStdSimplexIso.{u} n).inv ≫
      toTop.map ((Δ[1] : SSet.{u}) ◁ stdSimplex.{u}.map k) =
      TopCat.ofHom ⟨fun p ↦ (p.1, ULift.up (StdSimplex.map k p.2.down)),
          continuous_fst.prodMk
            ((continuous_uliftUp.comp ((StdSimplex.continuous_map ℝ k).comp
              continuous_uliftDown)).comp continuous_snd)⟩ ≫
        (realizationCylinderStdSimplexIso.{u} m).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← realizationCylinderStdSimplexIso_naturality,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, hnat, Category.assoc]
  rfl

end SingularLoopSpaceIso

/-! ### Classifying space `BM` and the delooping equivalence `M ≃ Ω BM` (HTT Remark 1.2.5.2) -/

section ClassifyingSpaceAndDelooping

variable (C : TopologicalCategory.{u, u}) [Unique C]

/-- The classifying space `BM := |N(C)|` of a single-object topological category `C`
(HTT Remark 1.2.5.2). -/
def classifyingSpace : CompactlyGeneratedWeakHausdorff.{u} :=
  cgGeometricRealization.obj (topologicalNerve C)

/-- The unique vertex of `topologicalNerve C` corresponding to the unique object `default : C`. -/
def classifyingVertex : (topologicalNerve C) _⦋0⦌ :=
  (topologicalNerveVertexEquiv C).symm default

/-- The canonical basepoint `b₀ : BM` corresponding to the unique vertex of `N(C)`. -/
def classifyingBasepoint : (classifyingSpace C).obj :=
  TopCat.toSSetObj₀Equiv
    ((cgSingularIso.hom.app (classifyingSpace C)).app (op ⦋0⦌)
      ((cgGeometricRealizationAdjunction.unit.app (topologicalNerve C)).app (op ⦋0⦌)
        (classifyingVertex C)))

/-- The classifying space `BM = |N(C)|` of any single-object topological category is
path-connected. -/
theorem classifyingSpace_pathConnected : PathConnectedSpace (classifyingSpace C).obj := by
  let K : SSet.{u} := topologicalNerve C
  let η : K ⟶ cgSingular.obj (classifyingSpace C) :=
    cgGeometricRealizationAdjunction.unit.app K
  have hη : simplicialGeometricWeakEquivalences η :=
    cgGeometricRealization_unit_weakEquivalence K
  have hcomp : simplicialGeometricWeakEquivalences
      (η ≫ (cgSingularIso.app (classifyingSpace C)).hom) := by
    have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      infer_instance
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hη
      (simplicialGeometricWeakEquivalences.of_isIso _)
  have hIso : IsIso (toKanHomotopyCategory.map
      (η ≫ (cgSingularIso.app (classifyingSpace C)).hom)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hcomp
  have hbij : Function.Bijective
      (SSet.mapπ₀ (η ≫ (cgSingularIso.app (classifyingSpace C)).hom)) :=
    bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory _ hIso
  have hsubN : Subsingleton K.π₀ := by
    constructor
    intro a b
    induction a using SSet.π₀.rec with | mk x =>
    induction b using SSet.π₀.rec with | mk y =>
    have hxy : x = y := (topologicalNerveVertexEquiv C).injective (Subsingleton.elim _ _)
    rw [hxy]
  have hsubS : Subsingleton (TopCat.toSSet.obj (cgForgetToTop.obj (classifyingSpace C))).π₀ := by
    constructor
    intro a b
    obtain ⟨a', rfl⟩ := hbij.2 a
    obtain ⟨b', rfl⟩ := hbij.2 b
    exact congrArg _ (hsubN.elim a' b')
  refine ⟨⟨classifyingBasepoint C⟩, fun x y ↦ ?_⟩
  have hq : ZerothHomotopy.mk x = ZerothHomotopy.mk y :=
    TopCat.zerothHomotopyEquiv.injective (hsubS.elim _ _)
  exact Quotient.exact hq

/-- The canonical simplicial unit map
`Sing(Map_C(X, X)) ⟶ Sing(Ω_{b₀} BM)` comparing the endomorphism monoid of a single-object
topological category `C` to the loop space of its classifying space `BM = |N(C)|`
(HTT Remark 1.2.5.2). -/
def deloopingSingularUnit :
    TopCat.toSSet.obj (cgForgetToTop.obj
        ((default : C) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (default : C))) ⟶
      TopCat.toSSet.obj (TopCat.of (Path (classifyingBasepoint C) (classifyingBasepoint C))) :=
  let D := cgSingularEnrichmentFunctor.obj C
  let d₀ : D := (default : C)
  let K : SSet.{u} := topologicalNerve C
  let x₀ : K _⦋0⦌ := classifyingVertex C
  let η : K ⟶ cgSingular.obj (classifyingSpace C) := cgGeometricRealizationAdjunction.unit.app K
  have hx₀ : (coherentNerveVertexEquiv D).symm d₀ = x₀ :=
    (topologicalNerveVertexEquiv C).injective (Subsingleton.elim _ _)
  let u₁ : TopCat.toSSet.obj (cgForgetToTop.obj
        ((default : C) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (default : C))) ⟶
      rightMappingSpace (C := K) x₀ x₀ :=
    (singularEnrichmentHomIso C d₀ d₀).inv ≫ coherentHomToRightMapping (C := D) d₀ d₀ ≫
      eqToHom (congrArg₂ (rightMappingSpace (C := K)) hx₀ hx₀)
  let u₂ := rightMappingSpaceCylinderInclusion (C := K) x₀ x₀
  let u₃ := cylinderMappingFiberMap η x₀ x₀
  let eSing := cylinderMappingFiberMap (cgSingularIso.hom.app (classifyingSpace C))
    (η.app (op ⦋0⦌) x₀) (η.app (op ⦋0⦌) x₀)
  have hpt : (cgSingularIso.hom.app (classifyingSpace C)).app (op ⦋0⦌) (η.app (op ⦋0⦌) x₀) =
      TopCat.toSSetObj₀Equiv.symm (classifyingBasepoint C) :=
    (TopCat.toSSetObj₀Equiv.symm_apply_apply _).symm
  let u₄ := eSing ≫
    eqToHom (congrArg₂ cylinderMappingFiber hpt hpt) ≫
    (cylinderMappingFiberToTopSingularIso (cgForgetToTop.obj (classifyingSpace C))
      (classifyingBasepoint C) (classifyingBasepoint C)).hom
  u₁ ≫ u₂ ≫ u₃ ≫ u₄

private theorem kanComplex_of_iso {A B : SSet.{u}} [A.KanComplex] (e : A ≅ B) : B.KanComplex := by
  change HomotopicalAlgebra.Fibration (terminal.from B)
  rw [SSet.modelCategoryQuillen.fibration_iff]
  have he : terminal.from B = e.inv ≫ terminal.from A := terminalIsTerminal.hom_ext _ _
  rw [he]
  exact MorphismProperty.comp_mem _ _ _
    (MorphismProperty.of_isIso _ _)
    ((SSet.modelCategoryQuillen.fibration_iff (terminal.from A)).1 inferInstance)

/-- **HTT Remark 1.2.5.2 (main equivalence on singular complexes)**: if `hC` is a groupoid
(equivalently `π₀(Map_C(X, X))` is a group), then `deloopingSingularUnit C` is a simplicial
geometric weak equivalence `Sing(Map_C(X, X)) ⟶ Sing(Ω_{b₀} BM)`. -/
theorem deloopingSingularUnit_geometricWeakEquivalence
    (hG : IsGroupoid (TopologicalCategory.HomotopyCategory C)) :
    simplicialGeometricWeakEquivalences (deloopingSingularUnit C) := by
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let D := cgSingularEnrichmentFunctor.obj C
  let d₀ : D := (default : C)
  let K : SSet.{u} := topologicalNerve C
  let x₀ : K _⦋0⦌ := classifyingVertex C
  let η : K ⟶ cgSingular.obj (classifyingSpace C) := cgGeometricRealizationAdjunction.unit.app K
  have : K.Quasicategory := topologicalNerve_quasicategory C
  have hKKan : K.KanComplex := (topologicalNerve_kanComplex_iff_isGroupoid C).2 hG
  have hBMKan : (cgSingular.obj (classifyingSpace C)).KanComplex := by
    have : ((cgForgetToTop ⋙ TopCat.toSSet).obj (classifyingSpace C)).KanComplex :=
      singularSet_kanComplex _
    exact kanComplex_of_iso (cgSingularIso.app (classifyingSpace C)).symm
  have hx₀ : (coherentNerveVertexEquiv D).symm d₀ = x₀ :=
    (topologicalNerveVertexEquiv C).injective (Subsingleton.elim _ _)
  -- Factor 1: `u₁` is a geometric weak equivalence by Proposition 2.2.2.13 (`projectionMate`).
  have hu₁ : simplicialGeometricWeakEquivalences
      ((singularEnrichmentHomIso C d₀ d₀).inv ≫ coherentHomToRightMapping (C := D) d₀ d₀ ≫
        eqToHom (congrArg₂ (rightMappingSpace (C := K)) hx₀ hx₀)) := by
    apply simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
    apply simplicialGeometricWeakEquivalences.comp_mem _ _ _
      (simplicialGeometricWeakEquivalences.of_isIso
        (eqToHom (congrArg₂ (rightMappingSpace (C := K)) hx₀ hx₀)))
    have : (d₀ ⟶[SSet.{u}] d₀).KanComplex := singularEnrichmentHom_kanComplex C d₀ d₀
    have hq : IsIso (toKanHomotopyCategory.map
        ((projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app
          (d₀ ⟶[SSet.{u}] d₀))) :=
      isIso_map_projectionMate coherentRightMappingAdjunction coherentRightMappingProjection
        isIso_map_coherentRightMappingProjection (d₀ ⟶[SSet.{u}] d₀)
    change simplicialGeometricWeakEquivalences
      ((projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app _ ≫
        (coherentNerveRightMappingIsoOfObjects (C := D) d₀ d₀).inv)
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 hq)
      (simplicialGeometricWeakEquivalences.of_isIso _)
  -- Factor 2: `u₂` is a simplicial homotopy equivalence by Corollary 4.2.1.8.
  have hu₂ : simplicialGeometricWeakEquivalences
      (rightMappingSpaceCylinderInclusion (C := K) x₀ x₀) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion x₀ x₀)
  -- Factor 3: `η` is a geometric weak equivalence between Kan complexes, hence a categorical
  -- equivalence, so `u₃ = cylinderMappingFiberMap η x₀ x₀` has a simplicial homotopy inverse.
  have hηCat : categoricalEquivalences η :=
    (categoricalEquivalences_iff_kanComplex_and_isIso η).2
      ⟨hKKan, (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map η).1
        (cgGeometricRealization_unit_weakEquivalence K)⟩
  have hu₃ : simplicialGeometricWeakEquivalences (cylinderMappingFiberMap η x₀ x₀) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_cylinderMappingFiberMap η hηCat x₀ x₀)
  -- Factor 4: `u₄` is an isomorphism of simplicial sets.
  have hpt : (cgSingularIso.hom.app (classifyingSpace C)).app (op ⦋0⦌) (η.app (op ⦋0⦌) x₀) =
      TopCat.toSSetObj₀Equiv.symm (classifyingBasepoint C) :=
    (TopCat.toSSetObj₀Equiv.symm_apply_apply _).symm
  have hIsoSing : IsIso (cylinderMappingFiberMap (cgSingularIso.hom.app (classifyingSpace C))
      (η.app (op ⦋0⦌) x₀) (η.app (op ⦋0⦌) x₀)) := by
    let e := cgSingularIso.app (classifyingSpace C)
    let a := η.app (op ⦋0⦌) x₀
    let b := e.hom.app (op ⦋0⦌) a
    have hab : e.inv.app (op ⦋0⦌) b = a :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) a
    have hEq : ∀ {Z : SSet.{u}} {p q p' q' : Z _⦋0⦌} (hp : p = p') (hq : q = q')
        (T : SSet.{u}) (g : T ⟶ cylinderMappingFiber p q),
        (cylinderMappingFiberHomEquiv p' q' (g ≫ eqToHom (by rw [hp, hq]))).val =
          (cylinderMappingFiberHomEquiv p q g).val := by
      intro Z p q p' q' hp hq T g; subst hp; subst hq; simp
    refine ⟨⟨cylinderMappingFiberMap e.inv b b ≫ eqToHom (by rw [hab]), ?_, ?_⟩⟩
    · apply (cylinderMappingFiberHomEquiv a a).injective
      apply Subtype.ext
      rw [← Category.assoc, hEq hab hab, cylinderMappingFiberMap_homEquiv]
      change (cylinderMappingFiberHomEquiv (e.hom.app (op ⦋0⦌) a) (e.hom.app (op ⦋0⦌) a)
          (𝟙 _ ≫ cylinderMappingFiberMap e.hom a a)).val ≫ e.inv =
        (cylinderMappingFiberHomEquiv a a (𝟙 _)).val
      rw [cylinderMappingFiberMap_homEquiv, Category.assoc, e.hom_inv_id, Category.comp_id]
    · apply (cylinderMappingFiberHomEquiv b b).injective
      apply Subtype.ext
      change (cylinderMappingFiberHomEquiv (e.hom.app (op ⦋0⦌) a) (e.hom.app (op ⦋0⦌) a)
          ((cylinderMappingFiberMap e.inv b b ≫ eqToHom (by rw [hab])) ≫
            cylinderMappingFiberMap e.hom a a)).val =
        (cylinderMappingFiberHomEquiv b b (𝟙 _)).val
      rw [cylinderMappingFiberMap_homEquiv, hEq hab hab,
        ← Category.id_comp (cylinderMappingFiberMap e.inv b b),
        cylinderMappingFiberMap_homEquiv, Category.assoc, e.inv_hom_id, Category.comp_id]
  have hu₄ : simplicialGeometricWeakEquivalences
      (cylinderMappingFiberMap (cgSingularIso.hom.app (classifyingSpace C))
        (η.app (op ⦋0⦌) x₀) (η.app (op ⦋0⦌) x₀) ≫
        eqToHom (congrArg₂ cylinderMappingFiber hpt hpt) ≫
        (cylinderMappingFiberToTopSingularIso (cgForgetToTop.obj (classifyingSpace C))
          (classifyingBasepoint C) (classifyingBasepoint C)).hom) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso
        (cylinderMappingFiberMap (cgSingularIso.hom.app (classifyingSpace C))
          (η.app (op ⦋0⦌) x₀) (η.app (op ⦋0⦌) x₀)))
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso
          (eqToHom (congrArg₂ cylinderMappingFiber hpt hpt)))
        (simplicialGeometricWeakEquivalences.of_isIso
          (cylinderMappingFiberToTopSingularIso (cgForgetToTop.obj (classifyingSpace C))
            (classifyingBasepoint C) (classifyingBasepoint C)).hom))
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hu₁
    (simplicialGeometricWeakEquivalences.comp_mem _ _ hu₂
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hu₃ hu₄))

/-- **HTT Remark 1.2.5.2 (topological weak equivalence `M ≃ Ω BM`)**: when `hC` is a groupoid,
the adjoint map `|Sing(M)| ⟶ Ω_{b₀} BM` is a weak homotopy equivalence, giving a canonical span
`M ⟵ |Sing(M)| ⟶ Path b₀ b₀` of weak homotopy equivalences. -/
theorem deloopingRealizedUnit_isWeakHomotopyEquivalence
    (hG : IsGroupoid (TopologicalCategory.HomotopyCategory C)) :
    IsWeakHomotopyEquivalence
      (sSetTopAdj.counit.app (cgForgetToTop.obj
        ((default : C) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (default : C)))).hom ∧
    IsWeakHomotopyEquivalence
      ((sSetTopAdj.homEquiv _ _).symm (deloopingSingularUnit C)).hom := by
  refine ⟨singularEvaluationCounit_isWeakHomotopyEquivalence _, ?_⟩
  have hW : IsWeakHomotopyEquivalence (toTop.map (deloopingSingularUnit C)).hom :=
    deloopingSingularUnit_geometricWeakEquivalence C hG
  have hfac : (sSetTopAdj.homEquiv _ _).symm (deloopingSingularUnit C) =
      toTop.map (deloopingSingularUnit C) ≫
        sSetTopAdj.counit.app (TopCat.of (Path (classifyingBasepoint C) (classifyingBasepoint C))) :=
    sSetTopAdj.homEquiv_symm_apply _ _ (deloopingSingularUnit C)
  rw [hfac, TopCat.hom_comp]
  exact (singularEvaluationCounit_isWeakHomotopyEquivalence _).comp hW

/-- **HTT Remark 1.2.5.2 (for a grouplike CGWH topological monoid `M`)**: if `π₀(M)` is a group,
then `BM := classifyingSpace (deloopingTopologicalCategory M)` is path-connected and `M` is
weakly homotopy equivalent to the loop space `Ω_{b₀} BM`. -/
theorem deloopingTopologicalMonoid_weakEquivalence
    (M : CompactlyGeneratedWeakHausdorff.{u}) [Monoid M.obj] [ContinuousMul M.obj]
    (hGrp : ∀ a : M.obj, IsUnit (TopologicalMonoidComponents.cls a)) :
    let C := deloopingTopologicalCategory M
    PathConnectedSpace (classifyingSpace C).obj ∧
    simplicialGeometricWeakEquivalences (deloopingSingularUnit C) ∧
    IsWeakHomotopyEquivalence (sSetTopAdj.counit.app (cgForgetToTop.obj M)).hom ∧
    IsWeakHomotopyEquivalence ((sSetTopAdj.homEquiv _ _).symm (deloopingSingularUnit C)).hom := by
  have hG : IsGroupoid (TopologicalCategory.HomotopyCategory (deloopingTopologicalCategory M)) :=
    (isGroupoid_deloopingHomotopyCategory_iff M).2 hGrp
  have hreal := deloopingRealizedUnit_isWeakHomotopyEquivalence (deloopingTopologicalCategory M) hG
  exact ⟨classifyingSpace_pathConnected _,
    deloopingSingularUnit_geometricWeakEquivalence _ hG,
    hreal.1, hreal.2⟩

/-- The topological nerve counit on `C` induces a weak homotopy equivalence on the endomorphism
space (HTT Theorem 1.1.5.13 applied to the delooping category of Remark 1.2.5.2). -/
theorem deloopingCounit_weakEquivalence :
    let x₀ := classifyingVertex C
    let vtx := LeanFormalizations.Quasicategories.RightMappingComparison.vertex
      coherentRealization coherentRealizationObjectsIso x₀
    cgWeakEquivalences ((topologicalCoherentRealizationAdjunction.counit.app C).map vtx vtx) := by
  have : (topologicalNerve C).Quasicategory := topologicalNerve_quasicategory C
  exact (topologicalCoherentRealizationCounit_weakEquivalence_iff_rightMappingComparison
    C default default).2 (forall_simplicialGeometricWeakEquivalences_rightMappingComparison
      (topologicalNerve C) (classifyingVertex C) (classifyingVertex C))

end ClassifyingSpaceAndDelooping

end

end HigherToposTheory
