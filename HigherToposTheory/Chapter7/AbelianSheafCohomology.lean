module

public import HigherToposTheory.Chapter7.CohomologicalDimension
public import HigherToposTheory.Chapter7.CohomologyProductFunctoriality
public import HigherToposTheory.Chapter7.EilenbergMacLaneClassification
public import HigherToposTheory.Chapter7.HomotopyGroupBasePoint
public import HigherToposTheory.Chapter7.HomotopyGroupCommGrpNatural
public import HigherToposTheory.Chapter7.HomotopyGroupGrpNatural
public import HigherToposTheory.Chapter7.ToposCohomologyGroups
public import HigherToposTheory.Chapter7.GrothendieckVanishing

import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.CechNerveFunctor
import HigherToposTheory.Chapter6.GroupoidResolutionReflectivity
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter7.CechNerveEilenbergMacLane
import HigherToposTheory.Chapter7.EckmannHiltonGroupObjects
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.NervePointedObjects
import all HigherToposTheory.Chapter7.EilenbergMacLaneClassification

/-!
# Abelian sheaf cohomology `H^n(X; A)` and cohomological dimension

This module completes the formalization of
[HTT Remark 7.2.2.13, Definition 7.2.2.14, Remark 7.2.2.15, Remark 7.2.2.16, and
Definition 7.2.2.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=747)
(Jacob Lurie, *Higher Topos Theory*, April 9, 2017 PDF, §7.2.2, printed pp. 729–730,
PDF pp. 747–748) unconditionally for every `∞`-topos `X`, building on the mounted
classification of Eilenberg–MacLane objects (HTT Proposition 7.2.2.12 in
`HigherToposTheory.Chapter7.EilenbergMacLaneClassification`, `HomotopyGroupBasePoint`,
`HomotopyGroupGrpNatural`, and `HomotopyGroupCommGrpNatural`).

## Main constructions and results

1. **Classifying functors `K(-, n)` and HTT Remark 7.2.2.13**:
   - `eilenbergMacLaneZeroInverse`, `eilenbergMacLaneOneInverse`,
     `eilenbergMacLaneCommGrpInverse`: chosen homotopy inverses to the Proposition 7.2.2.12
     equivalences `EM_0(X) ≃ N(Disc(X)_*)`, `EM_1(X) ≃ N(Grp(Disc X))`, and
     `EM_{m+2}(X) ≃ N(CommGrp(Disc X))`, also certified as homotopy inverses to the literal
     homotopy-group functors `π_n` (`areHomotopic_homotopyGroupZero_comp_inverse`,
     `areHomotopic_homotopyGroupOne_comp_inverse`,
     `areHomotopic_homotopyGroupCommGrp_comp_inverse`).
   - `isProductDiagram_eilenbergMacLaneZeroInverse`,
     `isProductDiagram_eilenbergMacLaneOneInverse`,
     `isProductDiagram_eilenbergMacLaneCommGrpInverse` (and homotopy-category companions
     `preservesFiniteProducts_eilenbergMacLaneZeroTargetFunctor`,
     `preservesFiniteProducts_eilenbergMacLaneOneTargetFunctor`,
     `preservesFiniteProducts_eilenbergMacLaneCommGrpTargetFunctor`): full finite-product
     preservation of `A ↦ K(A, n)` in every degree `n ≥ 0` (**HTT Remark 7.2.2.13**).
   - `areHomotopic_of_isHomotopyInverse`: uniqueness of `K(-, n)` up to homotopy.

2. **Abelian sheaf cohomology `H^n(X; A)` (HTT Definition 7.2.2.14 & Remark 7.2.2.16)**:
   - `abelianClassifyingMap hX n : N(CommGrp(Disc X)) ⟶ EM_n(X)`,
     `abelianEMObject hX n A`, and `abelianEMTarget hX n A` (representing `1_X ⟶ K(A, n)`
     and `K(A, n) ∈ X` for every `n : ℕ` and `A : CommGrp (Disc X)`).
   - `abelianCohomologySet hX t n A := π₀ (rightMappingSpace t (abelianEMTarget hX n A))`,
     `abelianCohomologySetFunctor hX t n : CommGrp (Disc X) ⥤ Type (u + 1)`,
     `preservesFiniteProducts_abelianCohomologySetFunctor`,
     `abelianCohomologyCommGroup`, `abelianCohomologyAddCommGroup`,
     `abelianCohomologyCommGroup_mul`, and
     `abelianCohomologyCommGrpFunctor hX t n : CommGrp (Disc X) ⥤ CommGrpCat.{u + 1}`:
     the full printed **Definition 7.2.2.14** and **Remark 7.2.2.16**, together with
     final-object invariance (`abelianCohomologySetFunctorChangeFinalIso`,
     `abelianCohomologyCommGrpFunctorChangeFinalIso`), independence of the choice of
     homotopy inverse (`nonempty_abelianCohomologySetFunctor_iso_of_homotopyInverse_commGrp`,
     `nonempty_abelianCohomologySetFunctor_iso_of_homotopyInverse_one`), and degree-0
     identification (`nonempty_abelianEMTargetFunctor_zero_iso`,
     `nonempty_abelianCohomologySetFunctor_zero_iso`).

3. **Low-degree (pointed-)set and nonabelian group cohomology (HTT Remark 7.2.2.15)**:
   - `pointedSetCohomologyZeroFunctor hX t : PointedObjectCategory (Disc X) ⥤ Pointed` and
     `nonabelianCohomologyOneFunctor hX t : Grp (Disc X) ⥤ Pointed`, instantiated at the
     specific Proposition 7.2.2.12 homotopy inverses `K_0` and `K_1`, with distinguished
     basepoints matching the Eilenberg–MacLane pointings
     (`pointedSetCohomologyZeroFunctor_point_eq_basepoint`,
     `nonabelianCohomologyOneFunctor_point_eq_basepoint`).

4. **Cohomological dimension `≤ n` and full comparison bridge (HTT Definition 7.2.2.18)**:
   - `HasAbelianCohomologicalDimensionLE X hX t n`: literal printed Definition 7.2.2.18
     (`∀ k > n, ∀ A : CommGrp (Disc X), Subsingleton (H^k(X; A))`), with characterizations
     via `Unique` and triviality `x = 1` in the `CommGroup`, monotonicity, and final-object
     invariance.
   - `hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimensionLE`: unconditional
     equivalence with `HigherToposTheory.HasCohomologicalDimensionLE`
     (`Chapter7/CohomologicalDimension.lean`).
   - `hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimLE`: unconditional
     equivalence with `HigherToposTheory.ToposCohomologyGroups.HasCohomologicalDimLE`
     (`Chapter7/ToposCohomologyGroups.lean`).
   - Immediate corollaries transferring homotopy dimension bounds (`7.2.2.30` first sentence),
     exact cohomological dimension `0` of `spaces`, and Grothendieck vanishing for Noetherian
     and Heyting spaces (`7.2.4.20`) directly to the literal printed Definition 7.2.2.18.

## Attribution

The target-level essential-image strategy comparing `HasAbelianCohomologicalDimensionLE`,
`HasCohomologicalDimensionLE`, and `ToposCohomologyGroups.HasCohomologicalDimLE` across
degrees `k = 0, 1, ≥ 2` follows the mathematical outline posted by Keima Akasaka (`@Yonoha`)
in Hub `#3877`
(https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3877#issuecomment-8019504242).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed MonObj
  Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowVertexOfEdge
  exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.CohomologyProductFunctoriality
open scoped Simplicial

universe u

namespace HigherToposTheory.AbelianSheafCohomology

noncomputable section

/-! ### Section 1: Homotopy inverse utilities and classifying functors `K(-, n)` (HTT 7.2.2.12–7.2.2.13) -/

section HomotopyInverseUtilities

/-- If `f` and `f'` are homotopic morphisms of quasicategories and `g` is a homotopy inverse to
`f`, then `g` is also a homotopy inverse to `f'`. -/
theorem isHomotopyInverse_of_areHomotopic {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f f' : C ⟶ D} {g : D ⟶ C} (hff' : AreHomotopic f f')
    (hfg : AreHomotopic (f ≫ g) (𝟙 C)) (hgf : AreHomotopic (g ≫ f) (𝟙 D)) :
    AreHomotopic (f' ≫ g) (𝟙 C) ∧ AreHomotopic (g ≫ f') (𝟙 D) :=
  ⟨(hff'.symm.comp_right g).trans hfg, (hff'.symm.comp_left g).trans hgf⟩

/-- Any two homotopy inverses `g, g'` to the same morphism `f : C ⟶ D` are homotopic. -/
theorem areHomotopic_of_isHomotopyInverse {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g g' : D ⟶ C}
    (hfg : AreHomotopic (f ≫ g) (𝟙 C)) (hg'f : AreHomotopic (g' ≫ f) (𝟙 D)) :
    AreHomotopic g g' := by
  have h1 : AreHomotopic g (g' ≫ f ≫ g) := by
    have := (hg'f.symm.comp_right g)
    simpa only [Category.id_comp, Category.assoc] using this
  have h2 : AreHomotopic (g' ≫ f ≫ g) g' := by
    have := hfg.comp_left g'
    simpa only [Category.comp_id] using this
  exact h1.trans h2

/-- Homotopic maps out of a nerve induce naturally isomorphic functors on homotopy categories. -/
theorem nonempty_homotopyCategoryFunctor_iso {𝒜 : Type u} [SmallCategory 𝒜]
    {C : SSet.{u}} [C.Quasicategory] {f g : nerve 𝒜 ⟶ C} (h : AreHomotopic f g) :
    Nonempty (homotopyCategoryFunctor f ≅ homotopyCategoryFunctor g) := by
  obtain ⟨e⟩ := h.nonempty_mapHomotopyCategory_iso
  exact ⟨Functor.isoWhiskerLeft (toNerveHomotopyCategory 𝒜) e⟩

private def nerveHomEdge {𝒜 : Type u} [SmallCategory 𝒜] {a b : 𝒜} (f : a ⟶ b) :
    Edge (nerveVertex a) (nerveVertex b) :=
  Edge.mk (ComposableArrows.mk₁ f) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

private theorem preservesFiniteProducts_of_iso {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]
    {F G : 𝒞 ⥤ 𝒟} [PreservesFiniteProducts F] (e : F ≅ G) : PreservesFiniteProducts G :=
  ⟨fun _ ↦ preservesLimitsOfShape_of_natIso e⟩

private theorem homMk_eq_of_edge_eq {C : SSet.{u}} {x y x' y' : C _⦋0⦌}
    (e : Edge x y) (e' : Edge x' y') (hx : x = x') (hy : y = y') (he : e.edge = e'.edge) :
    homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hy) =
      eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e' := by
  subst hx hy
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact congrArg homMk (Edge.ext he)

/-- Precomposing a simplicial map out of a nerve with `nerveMap F` corresponds on homotopy
categories to precomposing `homotopyCategoryFunctor` with `F`. -/
def homotopyCategoryFunctorNerveMapIso {𝒜 ℬ : Type u} [SmallCategory 𝒜] [SmallCategory ℬ]
    {C : SSet.{u}} [C.Quasicategory] (F : 𝒜 ⥤ ℬ) (g : nerve ℬ ⟶ C) :
    homotopyCategoryFunctor (nerveMap F ≫ g) ≅ F ⋙ homotopyCategoryFunctor g := by
  have hobj (a : 𝒜) : (homotopyCategoryFunctor (nerveMap F ≫ g)).obj a =
      (F ⋙ homotopyCategoryFunctor g).obj a := by
    rw [homotopyCategoryFunctor_obj, Functor.comp_obj, homotopyCategoryFunctor_obj]
    change HomotopyCategory.mk
        (g.app (op ⦋0⦌) ((nerveMap F).app (op ⦋0⦌) (CohomologyProductFunctoriality.nerveVertex a))) =
      HomotopyCategory.mk (g.app (op ⦋0⦌) (CohomologyProductFunctoriality.nerveVertex (F.obj a)))
    congr 2
    exact ComposableArrows.ext₀ rfl
  refine NatIso.ofComponents (fun a ↦ eqToIso (hobj a)) (fun {a b} f ↦ ?_)
  change (homotopyCategoryFunctor (nerveMap F ≫ g)).map f ≫ eqToHom (hobj b) =
    eqToHom (hobj a) ≫ (F ⋙ homotopyCategoryFunctor g).map f
  rw [homotopyCategoryFunctor_map, Functor.comp_map, homotopyCategoryFunctor_map]
  have hEdge : ((CohomologyProductFunctoriality.nerveEdge f).map (nerveMap F ≫ g)).edge =
      ((CohomologyProductFunctoriality.nerveEdge (F.map f)).map g).edge := by
    change g.app (op ⦋1⦌) ((nerveMap F).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      g.app (op ⦋1⦌) (ComposableArrows.mk₁ (F.map f))
    rw [nerveMap_app_mk₁]
  have hSrc : ((nerveMap F ≫ g).app (op ⦋0⦌) (CohomologyProductFunctoriality.nerveVertex a)) =
      (g.app (op ⦋0⦌) (CohomologyProductFunctoriality.nerveVertex (F.obj a))) := by
    change g.app (op ⦋0⦌) ((nerveMap F).app (op ⦋0⦌) (CohomologyProductFunctoriality.nerveVertex a)) = _
    congr 1
    exact ComposableArrows.ext₀ rfl
  have hTgt : ((nerveMap F ≫ g).app (op ⦋0⦌) (CohomologyProductFunctoriality.nerveVertex b)) =
      (g.app (op ⦋0⦌) (CohomologyProductFunctoriality.nerveVertex (F.obj b))) := by
    change g.app (op ⦋0⦌) ((nerveMap F).app (op ⦋0⦌) (CohomologyProductFunctoriality.nerveVertex b)) = _
    congr 1
    exact ComposableArrows.ext₀ rfl
  have hHomEq := homMk_eq_of_edge_eq
    ((CohomologyProductFunctoriality.nerveEdge f).map (nerveMap F ≫ g))
    ((CohomologyProductFunctoriality.nerveEdge (F.map f)).map g) hSrc hTgt hEdge
  have hL : eqToHom (homotopyCategoryFunctor_obj (nerveMap F ≫ g) b).symm ≫ eqToHom (hobj b) =
      eqToHom (congrArg HomotopyCategory.mk hTgt) ≫
        eqToHom (homotopyCategoryFunctor_obj g (F.obj b)).symm := by
    exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
  have hR : eqToHom (homotopyCategoryFunctor_obj (nerveMap F ≫ g) a) ≫
        eqToHom (congrArg HomotopyCategory.mk hSrc) =
      eqToHom (hobj a) ≫ eqToHom (homotopyCategoryFunctor_obj g (F.obj a)) := by
    exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
  rw [Category.assoc, Category.assoc, hL, ← Category.assoc (homMk _), hHomEq,
    ← Category.assoc (eqToHom _), ← Category.assoc (eqToHom _), hR, Category.assoc,
    Category.assoc]

/-- The composite `nerveMap F` evaluates on `nerveVertex a` to `nerveVertex (F.obj a)`. -/
theorem nerveMap_app_nerveVertex {𝒜 ℬ : Type u} [SmallCategory 𝒜] [SmallCategory ℬ]
    (F : 𝒜 ⥤ ℬ) (a : 𝒜) :
    (nerveMap F).app (op ⦋0⦌) (nerveVertex a) = nerveVertex (F.obj a) :=
  ComposableArrows.ext₀ rfl

private theorem counit_obj_nerveVertex {𝒜 : Type u} [SmallCategory 𝒜] (a : 𝒜) :
    (nerveAdjunction.counit.app (Cat.of 𝒜)).toFunctor.obj
      (HomotopyCategory.mk (nerveVertex a)) = a := by
  have h := congrArg nerveEquiv (ConcreteCategory.congr_hom
    (congr_app (nerveAdjunction.right_triangle_components (Cat.of 𝒜)) (op ⦋0⦌))
    (nerveVertex a))
  exact (congrArg (nerveAdjunction.counit.app (Cat.of 𝒜)).toFunctor.obj
    (nerveAdjunction_unit_vertex (C := nerve 𝒜) (nerveVertex a))).symm.trans h

private theorem nerveAdjunction_unit_obj' {S : SSet.{u}} {d : ℕ} (x : S _⦋d⦌) (i : Fin (d + 1)) :
    ((nerveAdjunction.unit.app S).app (op ⦋d⦌) x).obj i =
      SSet.HomotopyCategory.mk (S.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x) := by
  have h := congrArg nerveEquiv
    ((nerveAdjunction.unit.app S).naturality_apply (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x)
  exact h.symm.trans (nerveAdjunction_unit_vertex _)

private theorem subsingleton_hom_stdSimplex_one (a b : (Δ[1] : SSet.{u}).HomotopyCategory) :
    Subsingleton (a ⟶ b) := by
  refine ⟨fun f g ↦ ?_⟩
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  obtain ⟨e', rfl⟩ := exists_edge_of_homotopyCategory_hom g
  congr 1
  apply Edge.ext
  refine SSet.stdSimplex.ext _ _ fun j ↦ ?_
  match j with
  | 0 => exact congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ v 0) (e.src_eq.trans e'.src_eq.symm)
  | 1 => exact congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ v 0) (e.tgt_eq.trans e'.tgt_eq.symm)

private theorem nerveAdjunction_unit_edge' {S : SSet.{u}} (s : S _⦋1⦌) :
    (nerveAdjunction.unit.app S).app (op ⦋1⦌) s =
      ComposableArrows.mk₁ (SSet.HomotopyCategory.homMk (Edge.mk' s)) := by
  let id1 : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  let p : (Δ[1] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm s
  have hp : p.app _ id1 = s := SSet.yonedaEquiv_symm_app_id s
  have hΔ : (nerveAdjunction.unit.app (Δ[1] : SSet.{u})).app (op ⦋1⦌) id1 =
      ComposableArrows.mk₁ (SSet.HomotopyCategory.homMk (Edge.mk' id1)) := by
    have := subsingleton_hom_stdSimplex_one.{u}
    refine ComposableArrows.ext₁ ?_ ?_ (Subsingleton.elim _ _)
    · refine (nerveAdjunction_unit_obj' id1 0).trans ?_
      rw [← SimplexCategory.δ_one_eq_const]
      rfl
    · refine (nerveAdjunction_unit_obj' id1 1).trans ?_
      rw [← SimplexCategory.δ_zero_eq_const]
      rfl
  have nat : (nerveAdjunction.unit.app S).app (op ⦋1⦌) (p.app _ id1) =
      (nerveMap (SSet.mapHomotopyCategory p)).app (op ⦋1⦌)
        ((nerveAdjunction.unit.app (Δ[1] : SSet.{u})).app (op ⦋1⦌) id1) :=
    ConcreteCategory.congr_hom (congr_app (nerveAdjunction.unit.naturality p) (op ⦋1⦌)) id1
  rw [hp, hΔ, nerveMap_app_mk₁, SSet.mapHomotopyCategory_map_homMk] at nat
  rw [nat]
  apply ComposableArrows.arrowEquiv.injective
  exact Truncated.HomotopyCategory.congr_arrowMk_homMk ((Edge.mk' id1).map p).toTruncated
    (Edge.mk' s).toTruncated hp

private theorem composableArrows_hom_eq_of_eq {𝒜 : Type u} [SmallCategory 𝒜]
    {x y : ComposableArrows 𝒜 1} (h : x = y) :
    eqToHom (congrArg (fun z : ComposableArrows 𝒜 1 ↦ z.left) h).symm ≫ x.hom ≫
      eqToHom (congrArg (fun z : ComposableArrows 𝒜 1 ↦ z.right) h) = y.hom := by
  subst h
  simp

/-- Helper: `toNerveHomotopyCategory 𝒜` followed by the counit `(nerveAdjunction.counit.app (Cat.of 𝒜)).toFunctor`
is naturally isomorphic to `𝟭 𝒜`. -/
private def toNerveCompCounitIso (𝒜 : Type u) [SmallCategory 𝒜] :
    toNerveHomotopyCategory 𝒜 ⋙ (nerveAdjunction.counit.app (Cat.of 𝒜)).toFunctor ≅ 𝟭 𝒜 := by
  refine NatIso.ofComponents (fun a ↦ eqToIso (counit_obj_nerveVertex a)) (fun {a b} f ↦ ?_)
  change (nerveAdjunction.counit.app (Cat.of 𝒜)).toFunctor.map (homMk (nerveHomEdge f)) ≫
      eqToHom (counit_obj_nerveVertex b) =
    eqToHom (counit_obj_nerveVertex a) ≫ f
  let E : (nerve 𝒜).HomotopyCategory ⥤ 𝒜 := (nerveAdjunction.counit.app (Cat.of 𝒜)).toFunctor
  have h2 := ConcreteCategory.congr_hom
    (congr_app (nerveAdjunction.right_triangle_components (Cat.of 𝒜)) (op ⦋1⦌))
    (ComposableArrows.mk₁ f : (nerve 𝒜) _⦋1⦌)
  have h2' : (nerveMap E).app (op ⦋1⦌)
      ((nerveAdjunction.unit.app (nerve 𝒜)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ f := h2
  have hunit : (nerveAdjunction.unit.app (nerve 𝒜)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ (homMk (nerveHomEdge f)) := by
    refine (nerveAdjunction_unit_edge' (S := nerve 𝒜) (ComposableArrows.mk₁ f)).trans ?_
    apply ComposableArrows.arrowEquiv.injective
    exact Truncated.HomotopyCategory.congr_arrowMk_homMk
      (Edge.mk' (X := nerve 𝒜) (ComposableArrows.mk₁ f)).toTruncated
      (nerveHomEdge f).toTruncated rfl
  rw [hunit] at h2'
  have hmap : (nerveMap E).app (op ⦋1⦌) (ComposableArrows.mk₁ (homMk (nerveHomEdge f))) =
      ComposableArrows.mk₁ (E.map (homMk (nerveHomEdge f))) :=
    nerveMap_app_mk₁ E (homMk (nerveHomEdge f))
  rw [hmap] at h2'
  have h3 : eqToHom (counit_obj_nerveVertex a).symm ≫ E.map (homMk (nerveHomEdge f)) ≫
      eqToHom (counit_obj_nerveVertex b) = f :=
    composableArrows_hom_eq_of_eq h2'
  have h4 := congrArg (eqToHom (counit_obj_nerveVertex a) ≫ ·) h3
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at h4
  exact h4

/-- Helper: two simplicial maps `f, g : nerve 𝒜 ⟶ X` with `AreHomotopic f g` induce naturally
isomorphic cohomology set functors `cohomologySetFunctor f t ≅ cohomologySetFunctor g t`. -/
theorem nonempty_cohomologySetFunctor_iso_of_areHomotopic {𝒜 : Type (u + 1)} [SmallCategory 𝒜]
    {X : SSet.{u + 1}} [X.Quasicategory] {n : ℕ}
    {K₁ K₂ : nerve 𝒜 ⟶ (eilenbergMacLaneObjects X n : SSet.{u + 1})}
    (hK : AreHomotopic K₁ K₂) (t : X _⦋0⦌) :
    Nonempty (CohomologyProductFunctoriality.cohomologySetFunctor K₁ t ≅
      CohomologyProductFunctoriality.cohomologySetFunctor K₂ t) := by
  obtain ⟨e⟩ := nonempty_homotopyCategoryFunctor_iso
    (hK.comp_right (eilenbergMacLaneObjectsTarget X n))
  refine ⟨piZeroMappingFunctorIso t _ _ _ ≪≫
    Functor.isoWhiskerRight e (coyoneda.obj (op (HomotopyCategory.mk t))) ≪≫
    (piZeroMappingFunctorIso t _ _ _).symm⟩

end HomotopyInverseUtilities

section ClassifyingFunctors

variable {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)

/-! #### Degree `0`: `K(-, 0) : N(PointedObjectCategory (Disc X)) ⟶ EM_0(X)` -/

private theorem exists_eilenbergMacLaneZeroInverse :
    ∃ K : nerve (PointedObjectCategory (discreteObjectsCategory X)) ⟶
        (eilenbergMacLaneObjects X 0 : SSet.{u + 1}),
      AreHomotopic (eilenbergMacLaneZeroToNerve hX.connectivityAmbient ≫ K) (𝟙 _) ∧
      AreHomotopic (K ≫ eilenbergMacLaneZeroToNerve hX.connectivityAmbient) (𝟙 _) := by
  let := hX.connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects X 0 : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X 0
  obtain ⟨K, h1, h2⟩ := (categoricalEquivalences_iff_exists_inverse
    (eilenbergMacLaneZeroToNerve hX.connectivityAmbient)).1
    hX.isCategoricalEquivalence_eilenbergMacLaneZeroToNerve.categoricalEquivalences
  exact ⟨K, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h1,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h2⟩

/-- **HTT Proposition 7.2.2.12 (degree `0` inverse).** Chosen homotopy inverse
`K(-, 0) : N(Disc(X)_*) ⟶ EM_0(X)` to `eilenbergMacLaneZeroToNerve`. -/
def eilenbergMacLaneZeroInverse :
    nerve (PointedObjectCategory (discreteObjectsCategory X)) ⟶
      (eilenbergMacLaneObjects X 0 : SSet.{u + 1}) :=
  (exists_eilenbergMacLaneZeroInverse hX).choose

/-- `eilenbergMacLaneZeroToNerve ≫ K(-, 0)` is homotopic to the identity on `EM_0(X)`. -/
theorem areHomotopic_comp_eilenbergMacLaneZeroInverse :
    AreHomotopic
      (eilenbergMacLaneZeroToNerve hX.connectivityAmbient ≫ eilenbergMacLaneZeroInverse hX)
      (𝟙 (eilenbergMacLaneObjects X 0 : SSet.{u + 1})) :=
  (exists_eilenbergMacLaneZeroInverse hX).choose_spec.1

/-- `K(-, 0) ≫ eilenbergMacLaneZeroToNerve` is homotopic to the identity on `N(Disc(X)_*)`. -/
theorem areHomotopic_eilenbergMacLaneZeroInverse_comp :
    AreHomotopic
      (eilenbergMacLaneZeroInverse hX ≫ eilenbergMacLaneZeroToNerve hX.connectivityAmbient)
      (𝟙 (nerve (PointedObjectCategory (discreteObjectsCategory X)))) :=
  (exists_eilenbergMacLaneZeroInverse hX).choose_spec.2

/-- `K(-, 0) : N(Disc(X)_*) ⟶ EM_0(X)` is a categorical equivalence. -/
theorem isCategoricalEquivalence_eilenbergMacLaneZeroInverse :
    SimplicialMap.IsCategoricalEquivalence (eilenbergMacLaneZeroInverse hX) := by
  let := hX.connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects X 0 : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X 0
  exact .of_categoricalEquivalences _
    ((categoricalEquivalences_iff_exists_inverse _).2
      ⟨eilenbergMacLaneZeroToNerve hX.connectivityAmbient,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
          (areHomotopic_eilenbergMacLaneZeroInverse_comp hX),
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
          (areHomotopic_comp_eilenbergMacLaneZeroInverse hX)⟩)

/-- `eilenbergMacLaneZeroInverse` is a homotopy inverse to any literal `π_0` homotopy-group
functor of `IsInfinityTopos.isCategoricalEquivalence_homotopyGroupZero`. -/
theorem areHomotopic_homotopyGroupZero_comp_inverse
    {k : (∂Δ[1] : SSet.{u + 1}) _⦋0⦌}
    {L : (eilenbergMacLaneObjects X 0 : SSet.{u + 1}) ⟶
      (eilenbergMacLaneObjects X 0 : SSet.{u + 1})}
    (hL : letI := hX.connectivityAmbient.quasicategory
      IsPointedHomotopyGroupFunctor 0 k
        (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects 0))
        (L ≫ Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) 0))) :
    AreHomotopic ((L ≫ eilenbergMacLaneZeroToNerve hX.connectivityAmbient) ≫
        eilenbergMacLaneZeroInverse hX) (𝟙 _) ∧
    AreHomotopic (eilenbergMacLaneZeroInverse hX ≫
        (L ≫ eilenbergMacLaneZeroToNerve hX.connectivityAmbient)) (𝟙 _) := by
  let := hX.connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects X 0 : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X 0
  exact isHomotopyInverse_of_areHomotopic
    (hX.isCategoricalEquivalence_homotopyGroupZero hL).1.symm
    (areHomotopic_comp_eilenbergMacLaneZeroInverse hX)
    (areHomotopic_eilenbergMacLaneZeroInverse_comp hX)

/-- **HTT Remark 7.2.2.13 (degree `0`).** `K(-, 0) : N(Disc(X)_*) ⟶ EM_0(X)` preserves all finite
product diagrams, both into `EM_0(X)` and after composing with target evaluation `EM_0(X) ⟶ X`. -/
theorem isProductDiagram_eilenbergMacLaneZeroInverse
    {A : Type (u + 1)} [Finite A]
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶
      nerve (PointedObjectCategory (discreteObjectsCategory X))}
    (hq : IsProductDiagram q) :
    IsProductDiagram (q ≫ eilenbergMacLaneZeroInverse hX) ∧
      IsProductDiagram (q ≫ eilenbergMacLaneZeroInverse hX ≫
        eilenbergMacLaneObjectsTarget X 0) :=
  isProductDiagram_of_isCategoricalEquivalence_eilenbergMacLane hX 0
    (isCategoricalEquivalence_eilenbergMacLaneZeroInverse hX) hq

/-- **HTT Remark 7.2.2.13 (degree `0`, homotopy category).** The composite
`Disc(X)_* ⥤ X.HomotopyCategory` sending a pointed discrete object to `K(A, 0)` preserves finite
products. -/
theorem preservesFiniteProducts_eilenbergMacLaneZeroTargetFunctor :
    letI := hX.connectivityAmbient.quasicategory
    PreservesFiniteProducts (homotopyCategoryFunctor
      (eilenbergMacLaneZeroInverse hX ≫ eilenbergMacLaneObjectsTarget X 0)) :=
  preservesFiniteProducts_eilenbergMacLaneTargetFunctor hX 0
    (isCategoricalEquivalence_eilenbergMacLaneZeroInverse hX)

/-- In degree `0`, the target functor `K(-, 0) : Disc(X)_* ⥤ hX` is canonically naturally
isomorphic to forgetting the basepoint and including `Disc(X) ⥤ hX`. -/
theorem nonempty_eilenbergMacLaneZeroTargetFunctor_iso :
    letI := hX.connectivityAmbient.quasicategory
    Nonempty (homotopyCategoryFunctor
        (eilenbergMacLaneZeroInverse hX ≫ eilenbergMacLaneObjectsTarget X 0) ≅
      PointedObjectCategory.forget (discreteObjectsCategory X) ⋙ discreteObjectsInclusion X) := by
  let := hX.connectivityAmbient.quasicategory
  let : (truncatedObjects 0 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (eilenbergMacLaneObjects X 0 : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X 0
  have hforget := eilenbergMacLaneZeroToNerve_forget hX.connectivityAmbient
  have htarget := eilenbergMacLaneZeroToPointed_target_ι hX.connectivityAmbient
  have hStep2 :
      mapHomotopyCategory (eilenbergMacLaneZeroToNerve hX.connectivityAmbient) ⋙
          (nerveAdjunction.counit.app
            (Cat.of (PointedObjectCategory (discreteObjectsCategory X)))).toFunctor ⋙
          PointedObjectCategory.forget (discreteObjectsCategory X) ⋙
          discreteObjectsInclusion X =
        mapHomotopyCategory (eilenbergMacLaneObjectsTarget X 0) := by
    have hcat :
        hoFunctor.map (eilenbergMacLaneZeroToNerve hX.connectivityAmbient) ≫
          nerveAdjunction.counit.app
            (Cat.of (PointedObjectCategory (discreteObjectsCategory X))) ≫
          (PointedObjectCategory.forget (discreteObjectsCategory X)).toCatHom ≫
          hoFunctor.map (truncatedObjects 0 X).ι =
        hoFunctor.map (eilenbergMacLaneObjectsTarget X 0) := by
      let B : Cat := Cat.of (PointedObjectCategory (discreteObjectsCategory X))
      let D : Cat := hoFunctor.obj (truncatedObjects 0 X : SSet.{u + 1})
      let r : (eilenbergMacLaneObjects X 0 : SSet.{u + 1}) ⟶ nerveFunctor.obj B :=
        eilenbergMacLaneZeroToNerve hX.connectivityAmbient
      let f : B ⟶ D := (PointedObjectCategory.forget (discreteObjectsCategory X)).toCatHom
      have hr : r ≫ nerveFunctor.map f =
          eilenbergMacLaneLoopDiscrete hX.connectivityAmbient 0 ≫
            nerveAdjunction.unit.app (truncatedObjects 0 X : SSet.{u + 1}) := by
        have hcomp0 := eilenbergMacLaneLoopDiscrete_comp hX.connectivityAmbient 0
        have hu0 : eilenbergMacLaneLoopUnderlying hX.connectivityAmbient 0 =
            eilenbergMacLaneZeroUnderlying hX.connectivityAmbient := Category.id_comp _
        exact hforget.trans (hu0.symm.trans hcomp0.symm)
      have hnat' : hoFunctor.map (nerveFunctor.map f) ≫ nerveAdjunction.counit.app D =
          nerveAdjunction.counit.app B ≫ f :=
        nerveAdjunction.counit.naturality f
      have h1 : (hoFunctor.map r ≫ nerveAdjunction.counit.app B) ≫ f =
          hoFunctor.map (eilenbergMacLaneLoopDiscrete hX.connectivityAmbient 0) := by
        rw [Category.assoc, ← hnat', ← Category.assoc, ← hoFunctor.map_comp, hr,
          hoFunctor.map_comp, Category.assoc, nerveAdjunction.left_triangle_components,
          Category.comp_id]
      have hι0 : eilenbergMacLaneLoopDiscrete hX.connectivityAmbient 0 ≫ (truncatedObjects 0 X).ι =
          eilenbergMacLaneObjectsTarget X 0 := by
        rw [eilenbergMacLaneLoopDiscrete_ι hX.connectivityAmbient 0]
        change Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) 0) ≫
          𝟙 _ ≫ (pointedObjects X).ι ≫ arrowEndpoint X 1 = _
        rw [Category.id_comp, ← Category.assoc, Subcomplex.homOfLE_ι]
        rfl
      calc
        hoFunctor.map r ≫ nerveAdjunction.counit.app B ≫ f ≫ hoFunctor.map (truncatedObjects 0 X).ι
          = ((hoFunctor.map r ≫ nerveAdjunction.counit.app B) ≫ f) ≫
              hoFunctor.map (truncatedObjects 0 X).ι := by
            simp only [Category.assoc]
        _ = hoFunctor.map (eilenbergMacLaneLoopDiscrete hX.connectivityAmbient 0) ≫
              hoFunctor.map (truncatedObjects 0 X).ι := by
            rw [h1]
        _ = hoFunctor.map (eilenbergMacLaneObjectsTarget X 0) := by
            rw [← hoFunctor.map_comp, hι0]
    exact congrArg Cat.Hom.toFunctor hcat
  obtain ⟨eInv⟩ := (areHomotopic_eilenbergMacLaneZeroInverse_comp hX).nonempty_mapHomotopyCategory_iso
  have hMapComp :
      mapHomotopyCategory (eilenbergMacLaneZeroInverse hX ≫ eilenbergMacLaneObjectsTarget X 0) =
        mapHomotopyCategory (eilenbergMacLaneZeroInverse hX) ⋙
          mapHomotopyCategory (eilenbergMacLaneObjectsTarget X 0) :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  have hMapInv :
      mapHomotopyCategory (eilenbergMacLaneZeroInverse hX ≫
          eilenbergMacLaneZeroToNerve hX.connectivityAmbient) =
        mapHomotopyCategory (eilenbergMacLaneZeroInverse hX) ⋙
          mapHomotopyCategory (eilenbergMacLaneZeroToNerve hX.connectivityAmbient) :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  have hId : mapHomotopyCategory (𝟙 (nerve (PointedObjectCategory (discreteObjectsCategory X)))) =
      𝟭 _ := congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)
  refine ⟨?_⟩
  calc
    homotopyCategoryFunctor
        (eilenbergMacLaneZeroInverse hX ≫ eilenbergMacLaneObjectsTarget X 0)
      = toNerveHomotopyCategory _ ⋙
          mapHomotopyCategory (eilenbergMacLaneZeroInverse hX) ⋙
          mapHomotopyCategory (eilenbergMacLaneObjectsTarget X 0) := by
        rw [homotopyCategoryFunctor, hMapComp]
    _ = toNerveHomotopyCategory _ ⋙
          mapHomotopyCategory (eilenbergMacLaneZeroInverse hX) ⋙
          mapHomotopyCategory (eilenbergMacLaneZeroToNerve hX.connectivityAmbient) ⋙
          (nerveAdjunction.counit.app
            (Cat.of (PointedObjectCategory (discreteObjectsCategory X)))).toFunctor ⋙
          PointedObjectCategory.forget (discreteObjectsCategory X) ⋙
          discreteObjectsInclusion X := by
        rw [← hStep2]
    _ ≅ (toNerveHomotopyCategory _ ⋙
          mapHomotopyCategory (eilenbergMacLaneZeroInverse hX ≫
            eilenbergMacLaneZeroToNerve hX.connectivityAmbient)) ⋙
          (nerveAdjunction.counit.app
            (Cat.of (PointedObjectCategory (discreteObjectsCategory X)))).toFunctor ⋙
          PointedObjectCategory.forget (discreteObjectsCategory X) ⋙
          discreteObjectsInclusion X := by
        rw [hMapInv]
        exact Iso.refl _
    _ ≅ (toNerveHomotopyCategory _ ⋙ 𝟭 _) ⋙
          (nerveAdjunction.counit.app
            (Cat.of (PointedObjectCategory (discreteObjectsCategory X)))).toFunctor ⋙
          PointedObjectCategory.forget (discreteObjectsCategory X) ⋙
          discreteObjectsInclusion X := by
        exact Functor.isoWhiskerRight
          (Functor.isoWhiskerLeft (toNerveHomotopyCategory _) (eInv ≪≫ eqToIso hId)) _
    _ ≅ (toNerveHomotopyCategory _ ⋙
          (nerveAdjunction.counit.app
            (Cat.of (PointedObjectCategory (discreteObjectsCategory X)))).toFunctor) ⋙
          PointedObjectCategory.forget (discreteObjectsCategory X) ⋙
          discreteObjectsInclusion X :=
        Iso.refl _
    _ ≅ 𝟭 _ ⋙ PointedObjectCategory.forget (discreteObjectsCategory X) ⋙
          discreteObjectsInclusion X :=
        Functor.isoWhiskerRight (toNerveCompCounitIso _) _
    _ ≅ PointedObjectCategory.forget (discreteObjectsCategory X) ⋙
          discreteObjectsInclusion X :=
        Iso.refl _

/-! #### Degree `1`: `K(-, 1) : N(Grp(Disc X)) ⟶ EM_1(X)` -/

section DegreeOne

variable [CartesianMonoidalCategory (discreteObjectsCategory X)]

private theorem exists_eilenbergMacLaneOneInverse :
    ∃ K : nerve (Grp (discreteObjectsCategory X)) ⟶
        (eilenbergMacLaneObjects X 1 : SSet.{u + 1}),
      AreHomotopic (eilenbergMacLaneOneToGrp hX.connectivityAmbient ≫ K) (𝟙 _) ∧
      AreHomotopic (K ≫ eilenbergMacLaneOneToGrp hX.connectivityAmbient) (𝟙 _) := by
  let := hX.connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X 1
  obtain ⟨K, h1, h2⟩ := (categoricalEquivalences_iff_exists_inverse
    (eilenbergMacLaneOneToGrp hX.connectivityAmbient)).1
    hX.isCategoricalEquivalence_eilenbergMacLaneOneToGrp.categoricalEquivalences
  exact ⟨K, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h1,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h2⟩

/-- **HTT Proposition 7.2.2.12 (degree `1` inverse).** Chosen homotopy inverse
`K(-, 1) : N(Grp(Disc X)) ⟶ EM_1(X)` to `eilenbergMacLaneOneToGrp`. -/
def eilenbergMacLaneOneInverse :
    nerve (Grp (discreteObjectsCategory X)) ⟶
      (eilenbergMacLaneObjects X 1 : SSet.{u + 1}) :=
  (exists_eilenbergMacLaneOneInverse hX).choose

/-- `eilenbergMacLaneOneToGrp ≫ K(-, 1)` is homotopic to the identity on `EM_1(X)`. -/
theorem areHomotopic_comp_eilenbergMacLaneOneInverse :
    AreHomotopic
      (eilenbergMacLaneOneToGrp hX.connectivityAmbient ≫ eilenbergMacLaneOneInverse hX)
      (𝟙 (eilenbergMacLaneObjects X 1 : SSet.{u + 1})) :=
  (exists_eilenbergMacLaneOneInverse hX).choose_spec.1

/-- `K(-, 1) ≫ eilenbergMacLaneOneToGrp` is homotopic to the identity on `N(Grp(Disc X))`. -/
theorem areHomotopic_eilenbergMacLaneOneInverse_comp :
    AreHomotopic
      (eilenbergMacLaneOneInverse hX ≫ eilenbergMacLaneOneToGrp hX.connectivityAmbient)
      (𝟙 (nerve (Grp (discreteObjectsCategory X)))) :=
  (exists_eilenbergMacLaneOneInverse hX).choose_spec.2

/-- `K(-, 1) : N(Grp(Disc X)) ⟶ EM_1(X)` is a categorical equivalence. -/
theorem isCategoricalEquivalence_eilenbergMacLaneOneInverse :
    SimplicialMap.IsCategoricalEquivalence (eilenbergMacLaneOneInverse hX) := by
  let := hX.connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X 1
  exact .of_categoricalEquivalences _
    ((categoricalEquivalences_iff_exists_inverse _).2
      ⟨eilenbergMacLaneOneToGrp hX.connectivityAmbient,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
          (areHomotopic_eilenbergMacLaneOneInverse_comp hX),
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
          (areHomotopic_comp_eilenbergMacLaneOneInverse hX)⟩)

/-- `eilenbergMacLaneOneInverse` is a homotopy inverse to any functor `F` homotopic to
`eilenbergMacLaneOneToGrp`, in particular the literal sphere-homotopy-group functor `π_1` supplied
by `IsInfinityTopos.exists_homotopyGroupFunctor_grp_natural`. -/
theorem areHomotopic_homotopyGroupOne_comp_inverse
    {F : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}) ⟶
      nerve (Grp (discreteObjectsCategory X))}
    (hF : AreHomotopic F (eilenbergMacLaneOneToGrp hX.connectivityAmbient)) :
    AreHomotopic (F ≫ eilenbergMacLaneOneInverse hX) (𝟙 _) ∧
    AreHomotopic (eilenbergMacLaneOneInverse hX ≫ F) (𝟙 _) := by
  let := hX.connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X 1
  exact isHomotopyInverse_of_areHomotopic hF.symm
    (areHomotopic_comp_eilenbergMacLaneOneInverse hX)
    (areHomotopic_eilenbergMacLaneOneInverse_comp hX)

/-- **HTT Remark 7.2.2.13 (degree `1`).** `K(-, 1) : N(Grp(Disc X)) ⟶ EM_1(X)` preserves all
finite product diagrams, both into `EM_1(X)` and after composing with target evaluation
`EM_1(X) ⟶ X`. -/
theorem isProductDiagram_eilenbergMacLaneOneInverse
    {A : Type (u + 1)} [Finite A]
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶
      nerve (Grp (discreteObjectsCategory X))}
    (hq : IsProductDiagram q) :
    IsProductDiagram (q ≫ eilenbergMacLaneOneInverse hX) ∧
      IsProductDiagram (q ≫ eilenbergMacLaneOneInverse hX ≫
        eilenbergMacLaneObjectsTarget X 1) :=
  isProductDiagram_of_isCategoricalEquivalence_eilenbergMacLane hX 1
    (isCategoricalEquivalence_eilenbergMacLaneOneInverse hX) hq

/-- **HTT Remark 7.2.2.13 (degree `1`, homotopy category).** The composite
`Grp(Disc X) ⥤ X.HomotopyCategory` sending a group object `G` to `K(G, 1)` preserves finite
products. -/
theorem preservesFiniteProducts_eilenbergMacLaneOneTargetFunctor :
    letI := hX.connectivityAmbient.quasicategory
    PreservesFiniteProducts (homotopyCategoryFunctor
      (eilenbergMacLaneOneInverse hX ≫ eilenbergMacLaneObjectsTarget X 1)) :=
  preservesFiniteProducts_eilenbergMacLaneTargetFunctor hX 1
    (isCategoricalEquivalence_eilenbergMacLaneOneInverse hX)

end DegreeOne

/-! #### Degrees `m + 2`: `K(-, m + 2) : N(CommGrp(Disc X)) ⟶ EM_{m+2}(X)` -/

section DegreeTwoPlus

variable [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]

private theorem exists_eilenbergMacLaneCommGrpInverse (m : ℕ) :
    ∃ K : nerve (CommGrp (discreteObjectsCategory X)) ⟶
        (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}),
      AreHomotopic (eilenbergMacLaneToCommGrp hX.connectivityAmbient
        (SiteSheafUniversalProperty.giraud hX).2.2.2 m ≫ K) (𝟙 _) ∧
      AreHomotopic (K ≫ eilenbergMacLaneToCommGrp hX.connectivityAmbient
        (SiteSheafUniversalProperty.giraud hX).2.2.2 m) (𝟙 _) := by
  let := hX.connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X (m + 2)
  obtain ⟨K, h1, h2⟩ := (categoricalEquivalences_iff_exists_inverse
    (eilenbergMacLaneToCommGrp hX.connectivityAmbient
      (SiteSheafUniversalProperty.giraud hX).2.2.2 m)).1
    (hX.isCategoricalEquivalence_eilenbergMacLaneToCommGrp m).categoricalEquivalences
  exact ⟨K, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h1,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h2⟩

/-- **HTT Proposition 7.2.2.12 (degrees `m + 2` inverse).** Chosen homotopy inverse
`K(-, m + 2) : N(CommGrp(Disc X)) ⟶ EM_{m+2}(X)` to `eilenbergMacLaneToCommGrp`. -/
def eilenbergMacLaneCommGrpInverse (m : ℕ) :
    nerve (CommGrp (discreteObjectsCategory X)) ⟶
      (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}) :=
  (exists_eilenbergMacLaneCommGrpInverse hX m).choose

/-- `eilenbergMacLaneToCommGrp ≫ K(-, m + 2)` is homotopic to the identity on `EM_{m+2}(X)`. -/
theorem areHomotopic_comp_eilenbergMacLaneCommGrpInverse (m : ℕ) :
    AreHomotopic
      (eilenbergMacLaneToCommGrp hX.connectivityAmbient
        (SiteSheafUniversalProperty.giraud hX).2.2.2 m ≫ eilenbergMacLaneCommGrpInverse hX m)
      (𝟙 (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1})) :=
  (exists_eilenbergMacLaneCommGrpInverse hX m).choose_spec.1

/-- `K(-, m + 2) ≫ eilenbergMacLaneToCommGrp` is homotopic to the identity on
`N(CommGrp(Disc X))`. -/
theorem areHomotopic_eilenbergMacLaneCommGrpInverse_comp (m : ℕ) :
    AreHomotopic
      (eilenbergMacLaneCommGrpInverse hX m ≫ eilenbergMacLaneToCommGrp hX.connectivityAmbient
        (SiteSheafUniversalProperty.giraud hX).2.2.2 m)
      (𝟙 (nerve (CommGrp (discreteObjectsCategory X)))) :=
  (exists_eilenbergMacLaneCommGrpInverse hX m).choose_spec.2

/-- `K(-, m + 2) : N(CommGrp(Disc X)) ⟶ EM_{m+2}(X)` is a categorical equivalence. -/
theorem isCategoricalEquivalence_eilenbergMacLaneCommGrpInverse (m : ℕ) :
    SimplicialMap.IsCategoricalEquivalence (eilenbergMacLaneCommGrpInverse hX m) := by
  let := hX.connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X (m + 2)
  exact .of_categoricalEquivalences _
    ((categoricalEquivalences_iff_exists_inverse _).2
      ⟨eilenbergMacLaneToCommGrp hX.connectivityAmbient
        (SiteSheafUniversalProperty.giraud hX).2.2.2 m,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
          (areHomotopic_eilenbergMacLaneCommGrpInverse_comp hX m),
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
          (areHomotopic_comp_eilenbergMacLaneCommGrpInverse hX m)⟩)

/-- `eilenbergMacLaneCommGrpInverse` is a homotopy inverse to any functor `F` homotopic to
`eilenbergMacLaneToCommGrp`, in particular the literal sphere-homotopy-group functor `π_{m+2}`
supplied by `IsInfinityTopos.exists_homotopyGroupFunctor_commGrp_natural`. -/
theorem areHomotopic_homotopyGroupCommGrp_comp_inverse (m : ℕ)
    {F : (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}) ⟶
      nerve (CommGrp (discreteObjectsCategory X))}
    (hF : AreHomotopic F (eilenbergMacLaneToCommGrp hX.connectivityAmbient
      (SiteSheafUniversalProperty.giraud hX).2.2.2 m)) :
    AreHomotopic (F ≫ eilenbergMacLaneCommGrpInverse hX m) (𝟙 _) ∧
    AreHomotopic (eilenbergMacLaneCommGrpInverse hX m ≫ F) (𝟙 _) := by
  let := hX.connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X (m + 2)
  exact isHomotopyInverse_of_areHomotopic hF.symm
    (areHomotopic_comp_eilenbergMacLaneCommGrpInverse hX m)
    (areHomotopic_eilenbergMacLaneCommGrpInverse_comp hX m)

/-- **HTT Remark 7.2.2.13 (degrees `m + 2`).** `K(-, m + 2) : N(CommGrp(Disc X)) ⟶ EM_{m+2}(X)`
preserves all finite product diagrams, both into `EM_{m+2}(X)` and after composing with target
evaluation `EM_{m+2}(X) ⟶ X`. -/
theorem isProductDiagram_eilenbergMacLaneCommGrpInverse (m : ℕ)
    {A : Type (u + 1)} [Finite A]
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶
      nerve (CommGrp (discreteObjectsCategory X))}
    (hq : IsProductDiagram q) :
    IsProductDiagram (q ≫ eilenbergMacLaneCommGrpInverse hX m) ∧
      IsProductDiagram (q ≫ eilenbergMacLaneCommGrpInverse hX m ≫
        eilenbergMacLaneObjectsTarget X (m + 2)) :=
  isProductDiagram_of_isCategoricalEquivalence_eilenbergMacLane hX (m + 2)
    (isCategoricalEquivalence_eilenbergMacLaneCommGrpInverse hX m) hq

/-- **HTT Remark 7.2.2.13 (degrees `m + 2`, homotopy category).** The composite
`CommGrp(Disc X) ⥤ X.HomotopyCategory` sending an abelian group object `A` to `K(A, m + 2)`
preserves finite products. -/
theorem preservesFiniteProducts_eilenbergMacLaneCommGrpTargetFunctor (m : ℕ) :
    letI := hX.connectivityAmbient.quasicategory
    PreservesFiniteProducts (homotopyCategoryFunctor
      (eilenbergMacLaneCommGrpInverse hX m ≫ eilenbergMacLaneObjectsTarget X (m + 2))) :=
  preservesFiniteProducts_eilenbergMacLaneTargetFunctor hX (m + 2)
    (isCategoricalEquivalence_eilenbergMacLaneCommGrpInverse hX m)

end DegreeTwoPlus

end ClassifyingFunctors

/-! ### Section 2: Abelian sheaf cohomology `H^n(X; A)` (HTT Definition 7.2.2.14 & Remark 7.2.2.16) -/

section AbelianCohomology

variable {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]

/-- Forgetful functor regarding an abelian group object `A : CommGrp (Disc X)` as a pointed object
of `Disc X` via its unit `η[A.X] : 𝟙_ (Disc X) ⟶ A.X`. -/
@[expose] def commGrpToPointed :
    CommGrp (discreteObjectsCategory X) ⥤
      PointedObjectCategory (discreteObjectsCategory X) where
  obj A := ⟨Arrow.mk η[A.X], ⟨isTerminalTensorUnit⟩⟩
  map {A B} f := ObjectProperty.homMk
    (Arrow.homMk (𝟙 (𝟙_ (discreteObjectsCategory X))) f.hom.hom.hom (by
      change 𝟙 _ ≫ η[B.X] = η[A.X] ≫ f.hom.hom.hom
      rw [Category.id_comp, IsMonHom.one_hom f.hom.hom.hom]))
  map_id A := by
    apply ObjectProperty.hom_ext
    apply Arrow.hom_ext <;> rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply Arrow.hom_ext
    · exact (Category.id_comp _).symm
    · rfl

@[simp]
theorem commGrpToPointed_comp_forget :
    commGrpToPointed (X := X) ⋙ PointedObjectCategory.forget (discreteObjectsCategory X) =
      CommGrp.forget (discreteObjectsCategory X) :=
  rfl

/-- **Classifying map `K(-, n) : N(CommGrp(Disc X)) ⟶ EM_n(X)` in every degree `n : ℕ`.**
- For `n = 0`, `A` is regarded as a pointed discrete object via its unit `η[A.X]` and mapped by
  `eilenbergMacLaneZeroInverse hX`.
- For `n = 1`, `A` is regarded as a group object via `CommGrp.forget₂Grp` and mapped by
  `eilenbergMacLaneOneInverse hX`.
- For `n = m + 2`, `A` is mapped directly by `eilenbergMacLaneCommGrpInverse hX m`. -/
@[expose] def abelianClassifyingMap :
    (n : ℕ) → (nerve (CommGrp (discreteObjectsCategory X)) ⟶
      (eilenbergMacLaneObjects X n : SSet.{u + 1})) := fun n ↦
  match n with
  | 0 => nerveMap commGrpToPointed ≫ eilenbergMacLaneZeroInverse hX
  | 1 => nerveMap (CommGrp.forget₂Grp (discreteObjectsCategory X)) ≫
      eilenbergMacLaneOneInverse hX
  | m + 2 => eilenbergMacLaneCommGrpInverse hX m

/-- The pointed Eilenberg–MacLane object `1_X ⟶ K(A, n)` associated to an abelian group object
`A : CommGrp (Disc X)` in degree `n : ℕ`. -/
abbrev abelianEMObject (n : ℕ) (A : CommGrp (discreteObjectsCategory X)) :
    (eilenbergMacLaneObjects X n : SSet.{u + 1}) _⦋0⦌ :=
  (abelianClassifyingMap hX n).app (op ⦋0⦌) (nerveVertex A)

/-- The underlying object `K(A, n) ∈ X` of `abelianEMObject hX n A`. -/
abbrev abelianEMTarget (n : ℕ) (A : CommGrp (discreteObjectsCategory X)) : X _⦋0⦌ :=
  classifyingTargetObj (abelianClassifyingMap hX n) A

/-- `abelianEMObject hX n A` is an Eilenberg–MacLane object of degree `n`. -/
theorem isEilenbergMacLaneObject_abelianEMObject (n : ℕ)
    (A : CommGrp (discreteObjectsCategory X)) :
    IsEilenbergMacLaneObject n (abelianEMObject hX n A).val :=
  mem_eilenbergMacLaneObjects_iff.1 (abelianEMObject hX n A).2

/-- The target vertex `abelianEMTarget hX n A` coincides with `emTarget (abelianEMObject hX n A).val`. -/
theorem abelianEMTarget_eq_emTarget (n : ℕ) (A : CommGrp (discreteObjectsCategory X)) :
    abelianEMTarget hX n A = ToposCohomologyGroups.emTarget (abelianEMObject hX n A).val :=
  rfl

/-- **Target functor `A ↦ K(A, n)` in the homotopy category `hX`.** -/
@[expose] def abelianEMTargetFunctor (n : ℕ) :
    letI := hX.connectivityAmbient.quasicategory
    CommGrp (discreteObjectsCategory X) ⥤ X.HomotopyCategory :=
  letI := hX.connectivityAmbient.quasicategory
  homotopyCategoryFunctor (abelianClassifyingMap hX n ≫ eilenbergMacLaneObjectsTarget X n)

/-- In degree `0`, `A ↦ K(A, 0)` in `hX` is naturally isomorphic to the underlying discrete object
`CommGrp.forget ⋙ discreteObjectsInclusion X`. -/
theorem nonempty_abelianEMTargetFunctor_zero_iso :
    letI := hX.connectivityAmbient.quasicategory
    Nonempty (abelianEMTargetFunctor hX 0 ≅
      CommGrp.forget (discreteObjectsCategory X) ⋙ discreteObjectsInclusion X) := by
  let := hX.connectivityAmbient.quasicategory
  obtain ⟨e₀⟩ := nonempty_eilenbergMacLaneZeroTargetFunctor_iso hX
  refine ⟨?_⟩
  calc
    abelianEMTargetFunctor hX 0
      = homotopyCategoryFunctor (nerveMap commGrpToPointed ≫
          eilenbergMacLaneZeroInverse hX ≫ eilenbergMacLaneObjectsTarget X 0) := by
        simp only [abelianEMTargetFunctor, abelianClassifyingMap, Category.assoc]
    _ ≅ commGrpToPointed ⋙ homotopyCategoryFunctor
          (eilenbergMacLaneZeroInverse hX ≫ eilenbergMacLaneObjectsTarget X 0) :=
        homotopyCategoryFunctorNerveMapIso commGrpToPointed _
    _ ≅ commGrpToPointed ⋙ PointedObjectCategory.forget (discreteObjectsCategory X) ⋙
          discreteObjectsInclusion X :=
        Functor.isoWhiskerLeft commGrpToPointed e₀
    _ = CommGrp.forget (discreteObjectsCategory X) ⋙ discreteObjectsInclusion X :=
        rfl

/-- **HTT Remark 7.2.2.13 (all degrees on abelian coefficients).** For every `n : ℕ`, the target
functor `A ↦ K(A, n) : CommGrp(Disc X) ⥤ hX` preserves finite products. -/
theorem preservesFiniteProducts_abelianEMTargetFunctor (n : ℕ) :
    letI := hX.connectivityAmbient.quasicategory
    PreservesFiniteProducts (abelianEMTargetFunctor hX n) := by
  let := hX.connectivityAmbient.quasicategory
  match n with
  | 0 =>
    obtain ⟨e⟩ := nonempty_abelianEMTargetFunctor_zero_iso hX
    have hForget : PreservesFiniteProducts (CommGrp.forget (discreteObjectsCategory X)) := by
      have : PreservesLimit (Functor.empty.{0} (CommGrp (discreteObjectsCategory X)))
          (CommGrp.forget (discreteObjectsCategory X)) :=
        preservesLimit_of_preserves_limit_cone
          (CartesianMonoidalCategory.isTerminalTensorUnit (C := CommGrp (discreteObjectsCategory X)))
          ((Limits.isLimitMapConeEmptyConeEquiv _ _).symm
            (CartesianMonoidalCategory.isTerminalTensorUnit (C := discreteObjectsCategory X)))
      have : PreservesLimitsOfShape (Discrete PEmpty.{1})
          (CommGrp.forget (discreteObjectsCategory X)) :=
        ⟨fun {K} ↦ preservesLimit_of_iso_diagram (CommGrp.forget (discreteObjectsCategory X))
          (Functor.emptyExt (Functor.empty.{0} (CommGrp (discreteObjectsCategory X))) K)⟩
      have : PreservesLimitsOfShape (Discrete WalkingPair)
          (CommGrp.forget (discreteObjectsCategory X)) := by
        refine ⟨fun {K} ↦ ?_⟩
        let A := K.obj ⟨WalkingPair.left⟩
        let B := K.obj ⟨WalkingPair.right⟩
        let eK : pair A B ≅ K := Discrete.natIso fun ⟨j⟩ ↦ by cases j <;> exact Iso.refl _
        suffices PreservesLimit (pair A B) (CommGrp.forget (discreteObjectsCategory X)) from
          preservesLimit_of_iso_diagram _ eK
        refine preservesLimit_of_preserves_limit_cone
          (CartesianMonoidalCategory.tensorProductIsBinaryProduct A B) ?_
        exact (Limits.isLimitMapConeBinaryFanEquiv _ (fst A B) (snd A B)).symm
          (CartesianMonoidalCategory.tensorProductIsBinaryProduct A.X B.X)
      exact PreservesFiniteProducts.of_preserves_binary_and_terminal _
    have : PreservesFiniteProducts (discreteObjectsInclusion X) :=
      preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
    have : PreservesFiniteProducts
        (CommGrp.forget (discreteObjectsCategory X) ⋙ discreteObjectsInclusion X) :=
      ⟨fun _ ↦ inferInstance⟩
    exact preservesFiniteProducts_of_iso e.symm
  | 1 =>
    have hK₁ : PreservesFiniteProducts (homotopyCategoryFunctor
        (eilenbergMacLaneOneInverse hX ≫ eilenbergMacLaneObjectsTarget X 1)) :=
      preservesFiniteProducts_eilenbergMacLaneOneTargetFunctor hX
    have : PreservesFiniteProducts (CommGrp.forget₂Grp (discreteObjectsCategory X)) :=
      preservesFiniteProducts_commGrpForget₂Grp
    have : PreservesFiniteProducts (CommGrp.forget₂Grp (discreteObjectsCategory X) ⋙
        homotopyCategoryFunctor
          (eilenbergMacLaneOneInverse hX ≫ eilenbergMacLaneObjectsTarget X 1)) :=
      ⟨fun _ ↦ inferInstance⟩
    have e : abelianEMTargetFunctor hX 1 ≅ CommGrp.forget₂Grp (discreteObjectsCategory X) ⋙
        homotopyCategoryFunctor
          (eilenbergMacLaneOneInverse hX ≫ eilenbergMacLaneObjectsTarget X 1) := by
      simpa only [abelianEMTargetFunctor, abelianClassifyingMap, Category.assoc] using
        homotopyCategoryFunctorNerveMapIso (CommGrp.forget₂Grp (discreteObjectsCategory X))
          (eilenbergMacLaneOneInverse hX ≫ eilenbergMacLaneObjectsTarget X 1)
    exact preservesFiniteProducts_of_iso e.symm
  | m + 2 =>
    exact preservesFiniteProducts_eilenbergMacLaneCommGrpTargetFunctor hX m

/-- **Loop compatibility of `K(-, n)` for `n ≥ 1`:** `Ω K(A, n + 1)` is homotopic to `K(A, n)`
in `EM_n(X)`. -/
theorem areHomotopic_abelianClassifyingMap_loop_succ (n : ℕ) :
    AreHomotopic
      (abelianClassifyingMap hX (n + 2) ≫ eilenbergMacLaneLoop hX.connectivityAmbient (n + 1))
      (abelianClassifyingMap hX (n + 1)) := by
  let := hX.connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects X (n + 1) : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X (n + 1)
  let : (eilenbergMacLaneObjects X (n + 2) : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X (n + 2)
  match n with
  | 0 =>
    -- Compare via `eilenbergMacLaneOneToGrp`, which is a categorical equivalence with inverse `K_1`.
    have h1 := areHomotopic_eilenbergMacLaneToCommGrp_zero_forget₂Grp hX.connectivityAmbient
      (SiteSheafUniversalProperty.giraud hX).2.2.2
    have h2 : AreHomotopic
        (eilenbergMacLaneCommGrpInverse hX 0 ≫
          eilenbergMacLaneLoop hX.connectivityAmbient 1 ≫
          eilenbergMacLaneOneToGrp hX.connectivityAmbient)
        (nerveMap (CommGrp.forget₂Grp (discreteObjectsCategory X))) := by
      have h2a : AreHomotopic
          (eilenbergMacLaneCommGrpInverse hX 0 ≫
            eilenbergMacLaneLoop hX.connectivityAmbient 1 ≫
            eilenbergMacLaneOneToGrp hX.connectivityAmbient)
          (eilenbergMacLaneCommGrpInverse hX 0 ≫
            eilenbergMacLaneToCommGrp hX.connectivityAmbient
              (SiteSheafUniversalProperty.giraud hX).2.2.2 0 ≫
            nerveMap (CommGrp.forget₂Grp (discreteObjectsCategory X))) :=
        h1.symm.comp_left _
      have h2b : AreHomotopic
          (eilenbergMacLaneCommGrpInverse hX 0 ≫
            eilenbergMacLaneToCommGrp hX.connectivityAmbient
              (SiteSheafUniversalProperty.giraud hX).2.2.2 0 ≫
            nerveMap (CommGrp.forget₂Grp (discreteObjectsCategory X)))
          (nerveMap (CommGrp.forget₂Grp (discreteObjectsCategory X))) := by
        rw [← Category.assoc]
        simpa only [Category.id_comp] using
          (areHomotopic_eilenbergMacLaneCommGrpInverse_comp hX 0).comp_right
            (nerveMap (CommGrp.forget₂Grp (discreteObjectsCategory X)))
      exact h2a.trans h2b
    have h3 : AreHomotopic
        ((eilenbergMacLaneCommGrpInverse hX 0 ≫
          eilenbergMacLaneLoop hX.connectivityAmbient 1) ≫
          (eilenbergMacLaneOneToGrp hX.connectivityAmbient ≫ eilenbergMacLaneOneInverse hX))
        (nerveMap (CommGrp.forget₂Grp (discreteObjectsCategory X)) ≫
          eilenbergMacLaneOneInverse hX) := by
      simpa only [Category.assoc] using h2.comp_right (eilenbergMacLaneOneInverse hX)
    have h4 : AreHomotopic
        (eilenbergMacLaneCommGrpInverse hX 0 ≫ eilenbergMacLaneLoop hX.connectivityAmbient 1)
        ((eilenbergMacLaneCommGrpInverse hX 0 ≫ eilenbergMacLaneLoop hX.connectivityAmbient 1) ≫
          (eilenbergMacLaneOneToGrp hX.connectivityAmbient ≫ eilenbergMacLaneOneInverse hX)) := by
      simpa only [Category.comp_id] using
        (areHomotopic_comp_eilenbergMacLaneOneInverse hX).symm.comp_left _
    exact h4.trans h3
  | m + 1 =>
    have h1 : eilenbergMacLaneToCommGrp hX.connectivityAmbient
        (SiteSheafUniversalProperty.giraud hX).2.2.2 (m + 1) =
        eilenbergMacLaneLoop hX.connectivityAmbient (m + 2) ≫
          eilenbergMacLaneToCommGrp hX.connectivityAmbient
            (SiteSheafUniversalProperty.giraud hX).2.2.2 m :=
      eilenbergMacLaneToCommGrp_succ _ _ m
    have h2 : AreHomotopic
        (eilenbergMacLaneCommGrpInverse hX (m + 1) ≫
          eilenbergMacLaneLoop hX.connectivityAmbient (m + 2) ≫
          eilenbergMacLaneToCommGrp hX.connectivityAmbient
            (SiteSheafUniversalProperty.giraud hX).2.2.2 m)
        (𝟙 _) := by
      rw [← h1]
      exact areHomotopic_eilenbergMacLaneCommGrpInverse_comp hX (m + 1)
    have h3 : AreHomotopic
        ((eilenbergMacLaneCommGrpInverse hX (m + 1) ≫
          eilenbergMacLaneLoop hX.connectivityAmbient (m + 2)) ≫
          (eilenbergMacLaneToCommGrp hX.connectivityAmbient
            (SiteSheafUniversalProperty.giraud hX).2.2.2 m ≫
            eilenbergMacLaneCommGrpInverse hX m))
        (eilenbergMacLaneCommGrpInverse hX m) := by
      simpa only [Category.assoc, Category.id_comp] using
        h2.comp_right (eilenbergMacLaneCommGrpInverse hX m)
    have h4 : AreHomotopic
        (eilenbergMacLaneCommGrpInverse hX (m + 1) ≫
          eilenbergMacLaneLoop hX.connectivityAmbient (m + 2))
        ((eilenbergMacLaneCommGrpInverse hX (m + 1) ≫
          eilenbergMacLaneLoop hX.connectivityAmbient (m + 2)) ≫
          (eilenbergMacLaneToCommGrp hX.connectivityAmbient
            (SiteSheafUniversalProperty.giraud hX).2.2.2 m ≫
            eilenbergMacLaneCommGrpInverse hX m)) := by
      simpa only [Category.comp_id] using
        (areHomotopic_comp_eilenbergMacLaneCommGrpInverse hX m).symm.comp_left _
    exact h4.trans h3

/-- **HTT Definition 7.2.2.14 (abelian sheaf cohomology set `H^n(X; A)`).**
For an `∞`-topos `X`, a vertex `t : X _⦋0⦌` (taken final to represent `1_X`), a degree `n : ℕ`,
and an abelian group object `A : CommGrp (Disc X)`, the `n`-th cohomology of `X` with coefficients
in `A` is `H^n(X; A) = π₀ Map_X(t, K(A, n))`. -/
@[expose] def abelianCohomologySet (t : X _⦋0⦌) (n : ℕ)
    (A : CommGrp (discreteObjectsCategory X)) : Type (u + 1) :=
  π₀ (HigherToposTheory.rightMappingSpace t (abelianEMTarget hX n A))

/-- **HTT Definition 7.2.2.14 & Remark 7.2.2.16 (covariant functor `H^n(X; -) : CommGrp(Disc X) ⥤ Type`).** -/
@[expose] def abelianCohomologySetFunctor (t : X _⦋0⦌) (n : ℕ) :
    letI := hX.connectivityAmbient.quasicategory
    CommGrp (discreteObjectsCategory X) ⥤ Type (u + 1) :=
  letI := hX.connectivityAmbient.quasicategory
  CohomologyProductFunctoriality.cohomologySetFunctor (abelianClassifyingMap hX n) t

/-- On objects, `abelianCohomologySetFunctor hX t n` evaluates definitionally to
`abelianCohomologySet hX t n A`. -/
@[simp]
theorem abelianCohomologySetFunctor_obj (t : X _⦋0⦌) (n : ℕ)
    (A : CommGrp (discreteObjectsCategory X)) :
    letI := hX.connectivityAmbient.quasicategory
    (abelianCohomologySetFunctor hX t n).obj A = abelianCohomologySet hX t n A :=
  rfl

/-- **HTT Remark 7.2.2.16 (finite-product preservation of `H^n(X; -)` in every degree `n : ℕ`).** -/
theorem preservesFiniteProducts_abelianCohomologySetFunctor (t : X _⦋0⦌) (n : ℕ) :
    letI := hX.connectivityAmbient.quasicategory
    PreservesFiniteProducts (abelianCohomologySetFunctor hX t n) := by
  let := hX.connectivityAmbient.quasicategory
  have : PreservesFiniteProducts
      (homotopyCategoryFunctor (abelianClassifyingMap hX n ≫ eilenbergMacLaneObjectsTarget X n)) :=
    preservesFiniteProducts_abelianEMTargetFunctor hX n
  exact preservesFiniteProducts_piZeroMappingFunctor t _ _ _

/-- **HTT Remark 7.2.2.16 (canonical `CommGroup` structure on `H^n(X; A)`).**
Induced by the multiplication `A × A ⟶ A` of `A : CommGrp (Disc X)` and finite-product preservation
of `H^n(X; -)`. -/
@[expose, instance_reducible]
def abelianCohomologyCommGroup (t : X _⦋0⦌) (n : ℕ)
    (A : CommGrp (discreteObjectsCategory X)) :
    CommGroup (abelianCohomologySet hX t n A) :=
  letI := hX.connectivityAmbient.quasicategory
  haveI : PreservesFiniteProducts (abelianCohomologySetFunctor hX t n) :=
    preservesFiniteProducts_abelianCohomologySetFunctor hX t n
  commGroupOfCommGrpFunctor (abelianCohomologySetFunctor hX t n) A

/-- **HTT Remark 7.2.2.16 (canonical `AddCommGroup` structure on `Additive (H^n(X; A))`).** -/
@[expose, instance_reducible]
def abelianCohomologyAddCommGroup (t : X _⦋0⦌) (n : ℕ)
    (A : CommGrp (discreteObjectsCategory X)) :
    AddCommGroup (Additive (abelianCohomologySet hX t n A)) :=
  letI := abelianCohomologyCommGroup hX t n A
  inferInstance

/-- **HTT Remark 7.2.2.16 (explicit multiplication formula).** The commutative group operation on
`H^n(X; A)` is literally induced by `μ[A] : A × A ⟶ A` in `CommGrp (Disc X)`. -/
theorem abelianCohomologyCommGroup_mul (t : X _⦋0⦌) (n : ℕ)
    (A : CommGrp (discreteObjectsCategory X))
    (x y : abelianCohomologySet hX t n A) :
    letI := hX.connectivityAmbient.quasicategory
    haveI : PreservesFiniteProducts (abelianCohomologySetFunctor hX t n) :=
      preservesFiniteProducts_abelianCohomologySetFunctor hX t n
    letI : (abelianCohomologySetFunctor hX t n).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts (abelianCohomologySetFunctor hX t n)
    letI : CommGroup (abelianCohomologySet hX t n A) :=
      abelianCohomologyCommGroup hX t n A
    x * y = (abelianCohomologySetFunctor hX t n).map
      (@MonObj.mul _ _ _ A (commGrpGrpObj A).toMonObj)
      (Functor.LaxMonoidal.μ (abelianCohomologySetFunctor hX t n) A A (x, y)) :=
  rfl

/-- **HTT Definition 7.2.2.14 & Remark 7.2.2.16 (cohomology group functor
`H^n(X; -) : CommGrp(Disc X) ⥤ CommGrpCat`).** -/
@[expose] def abelianCohomologyCommGrpFunctor (t : X _⦋0⦌) (n : ℕ) :
    CommGrp (discreteObjectsCategory X) ⥤ CommGrpCat.{u + 1} :=
  letI := hX.connectivityAmbient.quasicategory
  haveI : PreservesFiniteProducts (abelianCohomologySetFunctor hX t n) :=
    preservesFiniteProducts_abelianCohomologySetFunctor hX t n
  commGrpFunctorOfCommGrpFunctor (abelianCohomologySetFunctor hX t n)

/-- The carrier of `(abelianCohomologyCommGrpFunctor hX t n).obj A` is definitionally
`abelianCohomologySet hX t n A`. -/
@[simp]
theorem abelianCohomologyCommGrpFunctor_obj_carrier (t : X _⦋0⦌) (n : ℕ)
    (A : CommGrp (discreteObjectsCategory X)) :
    ((abelianCohomologyCommGrpFunctor hX t n).obj A : Type (u + 1)) =
      abelianCohomologySet hX t n A :=
  rfl

/-- Canonical bijection `H^n(X; A) ≃ (HomotopyCategory.mk t ⟶ HomotopyCategory.mk (K(A, n)))`. -/
def abelianCohomologySetEquivHom (t : X _⦋0⦌) (n : ℕ)
    (A : CommGrp (discreteObjectsCategory X)) :
    letI := hX.connectivityAmbient.quasicategory
    abelianCohomologySet hX t n A ≃
      (HomotopyCategory.mk t ⟶ HomotopyCategory.mk (abelianEMTarget hX n A)) :=
  letI := hX.connectivityAmbient.quasicategory
  ToposCohomologyGroups.cohomologySetEquivHom t (abelianEMTarget hX n A)

/-- **Final-object invariance of `H^n(X; -)` as a set functor.** -/
def abelianCohomologySetFunctorChangeFinalIso {t t' : X _⦋0⦌}
    (ht : IsFinal X t) (ht' : IsFinal X t') (n : ℕ) :
    letI := hX.connectivityAmbient.quasicategory
    abelianCohomologySetFunctor hX t n ≅ abelianCohomologySetFunctor hX t' n :=
  letI := hX.connectivityAmbient.quasicategory
  piZeroMappingFunctorChangeFinalIso ht ht' _ _ _

/-- **Final-object invariance of `H^n(X; -)` as a `CommGrpCat`-valued functor.** -/
def abelianCohomologyCommGrpFunctorChangeFinalIso {t t' : X _⦋0⦌}
    (ht : IsFinal X t) (ht' : IsFinal X t') (n : ℕ) :
    abelianCohomologyCommGrpFunctor hX t n ≅ abelianCohomologyCommGrpFunctor hX t' n := by
  let := hX.connectivityAmbient.quasicategory
  haveI : PreservesFiniteProducts (abelianCohomologySetFunctor hX t n) :=
    preservesFiniteProducts_abelianCohomologySetFunctor hX t n
  haveI : PreservesFiniteProducts (abelianCohomologySetFunctor hX t' n) :=
    preservesFiniteProducts_abelianCohomologySetFunctor hX t' n
  let F := abelianCohomologySetFunctor hX t n
  let G := abelianCohomologySetFunctor hX t' n
  let e : F ≅ G := abelianCohomologySetFunctorChangeFinalIso hX ht ht' n
  letI : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  letI : G.Monoidal := Functor.Monoidal.ofChosenFiniteProducts G
  have hμ (A : CommGrp (discreteObjectsCategory X))
      (x y : abelianCohomologySet hX t n A) :
      e.hom.app (A ⊗ A) (Functor.LaxMonoidal.μ F A A (x, y)) =
        Functor.LaxMonoidal.μ G A A (e.hom.app A x, e.hom.app A y) := by
    let : PreservesLimit (pair A A) G := inferInstance
    let c : BinaryFan (G.obj A) (G.obj A) := BinaryFan.mk (G.map (fst A A)) (G.map (snd A A))
    have hc : IsLimit c :=
      (Limits.isLimitMapConeBinaryFanEquiv G (fst A A) (snd A A)).1
        (isLimitOfPreserves G (tensorProductIsBinaryProduct A A))
    have hEqFun :
        (TypeCat.ofHom (fun _ : PUnit.{u + 2} ↦
          e.hom.app (A ⊗ A) (Functor.LaxMonoidal.μ F A A (x, y))) :
            PUnit.{u + 2} ⟶ G.obj (A ⊗ A)) =
        (TypeCat.ofHom (fun _ : PUnit.{u + 2} ↦
          Functor.LaxMonoidal.μ G A A (e.hom.app A x, e.hom.app A y)) :
            PUnit.{u + 2} ⟶ G.obj (A ⊗ A)) := by
      refine BinaryFan.IsLimit.hom_ext hc ?_ ?_
      · ext _
        change G.map (fst A A) (e.hom.app (A ⊗ A) (Functor.LaxMonoidal.μ F A A (x, y))) =
          G.map (fst A A) (Functor.LaxMonoidal.μ G A A (e.hom.app A x, e.hom.app A y))
        have hnat := ConcreteCategory.congr_hom (e.hom.naturality (fst A A))
          (Functor.LaxMonoidal.μ F A A (x, y))
        dsimp only [types_comp_apply] at hnat
        rw [← hnat]
        have hF : F.map (fst A A) (Functor.LaxMonoidal.μ F A A (x, y)) = x := by
          have h := congrArg (fun u : F.obj A ⊗ F.obj A ⟶ F.obj A ↦ u (x, y))
            (Functor.Monoidal.μ_fst F A A)
          exact h
        have hG : G.map (fst A A) (Functor.LaxMonoidal.μ G A A (e.hom.app A x, e.hom.app A y)) =
            e.hom.app A x := by
          have h := congrArg (fun u : G.obj A ⊗ G.obj A ⟶ G.obj A ↦ u (e.hom.app A x, e.hom.app A y))
            (Functor.Monoidal.μ_fst G A A)
          exact h
        rw [hF, hG]
      · ext _
        change G.map (snd A A) (e.hom.app (A ⊗ A) (Functor.LaxMonoidal.μ F A A (x, y))) =
          G.map (snd A A) (Functor.LaxMonoidal.μ G A A (e.hom.app A x, e.hom.app A y))
        have hnat := ConcreteCategory.congr_hom (e.hom.naturality (snd A A))
          (Functor.LaxMonoidal.μ F A A (x, y))
        dsimp only [types_comp_apply] at hnat
        rw [← hnat]
        have hF : F.map (snd A A) (Functor.LaxMonoidal.μ F A A (x, y)) = y := by
          have h := congrArg (fun u : F.obj A ⊗ F.obj A ⟶ F.obj A ↦ u (x, y))
            (Functor.Monoidal.μ_snd F A A)
          exact h
        have hG : G.map (snd A A) (Functor.LaxMonoidal.μ G A A (e.hom.app A x, e.hom.app A y)) =
            e.hom.app A y := by
          have h := congrArg (fun u : G.obj A ⊗ G.obj A ⟶ G.obj A ↦ u (e.hom.app A x, e.hom.app A y))
            (Functor.Monoidal.μ_snd G A A)
          exact h
        rw [hF, hG]
    exact ConcreteCategory.congr_hom hEqFun PUnit.unit
  have hmul (A : CommGrp (discreteObjectsCategory X)) (x y : abelianCohomologySet hX t n A) :
      letI : CommGroup (abelianCohomologySet hX t n A) := abelianCohomologyCommGroup hX t n A
      letI : CommGroup (abelianCohomologySet hX t' n A) := abelianCohomologyCommGroup hX t' n A
      letI : CommGroup (F.obj A) := abelianCohomologyCommGroup hX t n A
      letI : CommGroup (G.obj A) := abelianCohomologyCommGroup hX t' n A
      e.hom.app A (x * y) = e.hom.app A x * e.hom.app A y := by
    change e.hom.app A (F.map (@MonObj.mul _ _ _ A (commGrpGrpObj A).toMonObj)
        (Functor.LaxMonoidal.μ F A A (x, y))) =
      G.map (@MonObj.mul _ _ _ A (commGrpGrpObj A).toMonObj)
        (Functor.LaxMonoidal.μ G A A (e.hom.app A x, e.hom.app A y))
    have hnat := ConcreteCategory.congr_hom
      (e.hom.naturality (@MonObj.mul _ _ _ A (commGrpGrpObj A).toMonObj))
      (Functor.LaxMonoidal.μ F A A (x, y))
    dsimp only [types_comp_apply] at hnat
    rw [hnat, hμ]
  refine NatIso.ofComponents (fun A ↦ ?_) (fun {A B} f ↦ ?_)
  · letI := abelianCohomologyCommGroup hX t n A
    letI := abelianCohomologyCommGroup hX t' n A
    let φ : abelianCohomologySet hX t n A ≃* abelianCohomologySet hX t' n A :=
      { toFun := e.hom.app A
        invFun := e.inv.app A
        left_inv := fun x ↦ congrFun (congrArg (fun τ ↦ τ.app A) e.hom_inv_id) x
        right_inv := fun y ↦ congrFun (congrArg (fun τ ↦ τ.app A) e.inv_hom_id) y
        map_mul' := hmul A }
    exact
      { hom := CommGrpCat.ofHom φ.toMonoidHom
        inv := CommGrpCat.ofHom φ.symm.toMonoidHom
        hom_inv_id := by ext x; exact φ.symm_apply_apply x
        inv_hom_id := by ext y; exact φ.apply_symm_apply y }
  · ext x
    exact ConcreteCategory.congr_hom (e.hom.naturality f) x

/-- **Degree-`0` comparison:** `abelianCohomologySetFunctor hX t 0` is naturally isomorphic to
`CommGrp.forget ⋙ CohomologyProductFunctoriality.cohomologyZeroFunctor t`. -/
theorem nonempty_abelianCohomologySetFunctor_zero_iso (t : X _⦋0⦌) :
    letI := hX.connectivityAmbient.quasicategory
    Nonempty (abelianCohomologySetFunctor hX t 0 ≅
      CommGrp.forget (discreteObjectsCategory X) ⋙
        CohomologyProductFunctoriality.cohomologyZeroFunctor t) := by
  let := hX.connectivityAmbient.quasicategory
  obtain ⟨e⟩ := nonempty_abelianEMTargetFunctor_zero_iso hX
  refine ⟨piZeroMappingFunctorIso t _ _ _ ≪≫
    Functor.isoWhiskerRight e (coyoneda.obj (op (HomotopyCategory.mk t))) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (CommGrp.forget (discreteObjectsCategory X))
      (piZeroMappingFunctorIso t _ _ _).symm⟩

/-- **Independence of the choice of homotopy inverse `K(-, n)` (degrees `m + 2`).**
Any homotopy inverse `K'` to `eilenbergMacLaneToCommGrp` yields a cohomology set functor naturally
isomorphic to `abelianCohomologySetFunctor hX t (m + 2)`. -/
theorem nonempty_abelianCohomologySetFunctor_iso_of_homotopyInverse_commGrp (t : X _⦋0⦌) (m : ℕ)
    {K' : nerve (CommGrp (discreteObjectsCategory X)) ⟶
      (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1})}
    (hK' : AreHomotopic (K' ≫ eilenbergMacLaneToCommGrp hX.connectivityAmbient
      (SiteSheafUniversalProperty.giraud hX).2.2.2 m) (𝟙 _)) :
    letI := hX.connectivityAmbient.quasicategory
    Nonempty (abelianCohomologySetFunctor hX t (m + 2) ≅
      CohomologyProductFunctoriality.cohomologySetFunctor K' t) := by
  let := hX.connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X (m + 2)
  have hhom : AreHomotopic (eilenbergMacLaneCommGrpInverse hX m) K' :=
    areHomotopic_of_isHomotopyInverse
      (areHomotopic_comp_eilenbergMacLaneCommGrpInverse hX m) hK'
  exact nonempty_cohomologySetFunctor_iso_of_areHomotopic hhom t

/-- **Independence of the choice of homotopy inverse `K(-, 1)` (degree `1`).**
Any homotopy inverse `K₁'` to `eilenbergMacLaneOneToGrp` yields a cohomology set functor on
`CommGrp(Disc X)` naturally isomorphic to `abelianCohomologySetFunctor hX t 1`. -/
theorem nonempty_abelianCohomologySetFunctor_iso_of_homotopyInverse_one (t : X _⦋0⦌)
    {K₁' : nerve (Grp (discreteObjectsCategory X)) ⟶
      (eilenbergMacLaneObjects X 1 : SSet.{u + 1})}
    (hK₁' : AreHomotopic (K₁' ≫ eilenbergMacLaneOneToGrp hX.connectivityAmbient) (𝟙 _)) :
    letI := hX.connectivityAmbient.quasicategory
    Nonempty (abelianCohomologySetFunctor hX t 1 ≅
      CohomologyProductFunctoriality.cohomologySetFunctor
        (nerveMap (CommGrp.forget₂Grp (discreteObjectsCategory X)) ≫ K₁') t) := by
  let := hX.connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X 1
  have hhom : AreHomotopic (eilenbergMacLaneOneInverse hX) K₁' :=
    areHomotopic_of_isHomotopyInverse
      (areHomotopic_comp_eilenbergMacLaneOneInverse hX) hK₁'
  exact nonempty_cohomologySetFunctor_iso_of_areHomotopic
    (hhom.comp_left (nerveMap (CommGrp.forget₂Grp (discreteObjectsCategory X)))) t

end AbelianCohomology

/-! ### Section 3: Low-degree (pointed-)set and nonabelian group cohomology (HTT Remark 7.2.2.15) -/

section LowDegreeNonabelian

variable {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark 7.2.2.15 (degree `0`, sheaves of pointed sets via `K(-, 0)`).**
Instantiates degree-`0` cohomology on `PointedObjectCategory (Disc X)` using the Proposition
7.2.2.12 homotopy inverse `eilenbergMacLaneZeroInverse hX`, with distinguished basepoint given by
the Eilenberg–MacLane pointing of `K(E, 0)`. -/
@[expose] def pointedSetCohomologyZeroFunctor (t : X _⦋0⦌) (ht : IsFinal X t) :
    PointedObjectCategory (discreteObjectsCategory X) ⥤ Pointed.{u + 1} :=
  letI := hX.connectivityAmbient.quasicategory
  let K₀ := eilenbergMacLaneZeroInverse hX
  let F := CohomologyProductFunctoriality.cohomologySetFunctor K₀ t
  { obj := fun E ↦
      let pE := (K₀ ≫ (eilenbergMacLaneObjects X 0).ι).app (op ⦋0⦌) (nerveVertex E)
      let sE := (arrowEndpoint X 0).app (op ⦋0⦌) pE
      have hsE : IsFinal X sE :=
        (isEilenbergMacLaneObject_iff.1
          (mem_eilenbergMacLaneObjects_iff.1 (K₀.app (op ⦋0⦌) (nerveVertex E)).2)).1
      let eFinal : HomotopyCategory.mk t ≅ HomotopyCategory.mk sE :=
        ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory.some.uniqueUpToIso
          ((SimplicialMap.isHFinal_iff_isFinal sE).2 hsE).isTerminal_homotopyCategory.some
      Pointed.of ((CohomologyProductFunctoriality.rightMappingComponentsEquiv t
          (CohomologyProductFunctoriality.classifyingTargetObj K₀ E)).symm
        (eFinal.hom ≫ homMk
          (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge pE)))
    map := fun {E₁ E₂} f ↦
      { toFun := F.map f
        map_point := by
          let p₁ := (K₀ ≫ (eilenbergMacLaneObjects X 0).ι).app (op ⦋0⦌) (nerveVertex E₁)
          let p₂ := (K₀ ≫ (eilenbergMacLaneObjects X 0).ι).app (op ⦋0⦌) (nerveVertex E₂)
          let s₁ := (arrowEndpoint X 0).app (op ⦋0⦌) p₁
          let s₂ := (arrowEndpoint X 0).app (op ⦋0⦌) p₂
          have hs₁ : IsFinal X s₁ :=
            (isEilenbergMacLaneObject_iff.1
              (mem_eilenbergMacLaneObjects_iff.1 (K₀.app (op ⦋0⦌) (nerveVertex E₁)).2)).1
          have hs₂ : IsFinal X s₂ :=
            (isEilenbergMacLaneObject_iff.1
              (mem_eilenbergMacLaneObjects_iff.1 (K₀.app (op ⦋0⦌) (nerveVertex E₂)).2)).1
          let e₁ : HomotopyCategory.mk t ≅ HomotopyCategory.mk s₁ :=
            ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory.some.uniqueUpToIso
              ((SimplicialMap.isHFinal_iff_isFinal s₁).2 hs₁).isTerminal_homotopyCategory.some
          let e₂ : HomotopyCategory.mk t ≅ HomotopyCategory.mk s₂ :=
            ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory.some.uniqueUpToIso
              ((SimplicialMap.isHFinal_iff_isFinal s₂).2 hs₂).isTerminal_homotopyCategory.some
          apply (CohomologyProductFunctoriality.rightMappingComponentsEquiv t
            (CohomologyProductFunctoriality.classifyingTargetObj K₀ E₂)).injective
          have hlhs :
              CohomologyProductFunctoriality.rightMappingComponentsEquiv t
                  (CohomologyProductFunctoriality.classifyingTargetObj K₀ E₂)
                  (F.map f ((CohomologyProductFunctoriality.rightMappingComponentsEquiv t
                      (CohomologyProductFunctoriality.classifyingTargetObj K₀ E₁)).symm
                    (e₁.hom ≫ homMk
                      (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge p₁)))) =
                (e₁.hom ≫ homMk
                  (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge p₁)) ≫
                  (homotopyCategoryFunctor (K₀ ≫ eilenbergMacLaneObjectsTarget X 0)).map f := by
            change CohomologyProductFunctoriality.rightMappingComponentsEquiv t
                (CohomologyProductFunctoriality.classifyingTargetObj K₀ E₂)
                ((CohomologyProductFunctoriality.rightMappingComponentsEquiv t
                  (CohomologyProductFunctoriality.classifyingTargetObj K₀ E₂)).symm _) = _
            rw [Equiv.apply_symm_apply]
            simp only [Equiv.apply_symm_apply]
            rfl
          have hrhs :
              CohomologyProductFunctoriality.rightMappingComponentsEquiv t
                  (CohomologyProductFunctoriality.classifyingTargetObj K₀ E₂)
                  ((CohomologyProductFunctoriality.rightMappingComponentsEquiv t
                      (CohomologyProductFunctoriality.classifyingTargetObj K₀ E₂)).symm
                    (e₂.hom ≫ homMk
                      (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge p₂))) =
                e₂.hom ≫ homMk
                  (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge p₂) :=
            Equiv.apply_symm_apply _ _
          change CohomologyProductFunctoriality.rightMappingComponentsEquiv t
              (CohomologyProductFunctoriality.classifyingTargetObj K₀ E₂)
              (F.map f ((CohomologyProductFunctoriality.rightMappingComponentsEquiv t
                  (CohomologyProductFunctoriality.classifyingTargetObj K₀ E₁)).symm
                (e₁.hom ≫ homMk
                  (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge p₁)))) =
            CohomologyProductFunctoriality.rightMappingComponentsEquiv t
              (CohomologyProductFunctoriality.classifyingTargetObj K₀ E₂)
              ((CohomologyProductFunctoriality.rightMappingComponentsEquiv t
                  (CohomologyProductFunctoriality.classifyingTargetObj K₀ E₂)).symm
                (e₂.hom ≫ homMk
                  (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge p₂)))
          rw [hlhs, hrhs, Category.assoc]
          let arrowEdge := (CohomologyProductFunctoriality.nerveEdge f).map
            (K₀ ≫ (eilenbergMacLaneObjects X 0).ι)
          have hsq := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_naturality
            (homMk arrowEdge)
          have htgt :
              (homotopyCategoryFunctor (K₀ ≫ eilenbergMacLaneObjectsTarget X 0)).map f =
              (mapHomotopyCategory (arrowEndpoint X 1)).map (homMk arrowEdge) := by
            rw [CohomologyProductFunctoriality.homotopyCategoryFunctor_map,
              mapHomotopyCategory_map_homMk]
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            rfl
          have hsq' : homMk (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge p₁) ≫
              (mapHomotopyCategory (arrowEndpoint X 1)).map (homMk arrowEdge) =
              (mapHomotopyCategory (arrowEndpoint X 0)).map (homMk arrowEdge) ≫
              homMk (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge p₂) :=
            hsq.symm
          rw [htgt, hsq', ← Category.assoc]
          congr 1
          exact ((SimplicialMap.isHFinal_iff_isFinal s₂).2 hs₂).isTerminal_homotopyCategory.some.hom_ext
            _ _ }
    map_id := fun E ↦ Pointed.Hom.ext (funext fun x ↦ by
      change (F.map (𝟙 E)) x = x
      rw [F.map_id]
      rfl)
    map_comp := fun f g ↦ Pointed.Hom.ext (funext fun x ↦ by
      change (F.map (f ≫ g)) x = (F.map g) ((F.map f) x)
      rw [Functor.map_comp_apply]) }

/-- The distinguished basepoint of `(pointedSetCohomologyZeroFunctor hX t ht).obj E` agrees with
the homotopy class of the Eilenberg–MacLane pointing `p_E : 1_X ⟶ K(E, 0)` (transported along
the unique isomorphism `t ≅ src(p_E)` of final vertices). -/
theorem pointedSetCohomologyZeroFunctor_point_eq_basepoint (t : X _⦋0⦌) (ht : IsFinal X t)
    (E : PointedObjectCategory (discreteObjectsCategory X)) :
    letI := hX.connectivityAmbient.quasicategory
    let K₀ := eilenbergMacLaneZeroInverse hX
    let pE := (K₀ ≫ (eilenbergMacLaneObjects X 0).ι).app (op ⦋0⦌) (nerveVertex E)
    let sE := (arrowEndpoint X 0).app (op ⦋0⦌) pE
    have hsE : IsFinal X sE :=
      (isEilenbergMacLaneObject_iff.1
        (mem_eilenbergMacLaneObjects_iff.1 (K₀.app (op ⦋0⦌) (nerveVertex E)).2)).1
    let eFinal : HomotopyCategory.mk t ≅ HomotopyCategory.mk sE :=
      ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory.some.uniqueUpToIso
        ((SimplicialMap.isHFinal_iff_isFinal sE).2 hsE).isTerminal_homotopyCategory.some
    CohomologyProductFunctoriality.rightMappingComponentsEquiv t
        (CohomologyProductFunctoriality.classifyingTargetObj K₀ E)
        ((pointedSetCohomologyZeroFunctor hX t ht).obj E).point =
      eFinal.hom ≫
        homMk (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge pE) :=
  Equiv.apply_symm_apply _ _

/-- **HTT Remark 7.2.2.15 (degree `1`, nonabelian group cohomology `H^1(X; G)`).**
Instantiates `CohomologyProductFunctoriality.cohomologyOneNonabelianFunctor` at the specific
Proposition 7.2.2.12 homotopy inverse `eilenbergMacLaneOneInverse hX : N(Grp(Disc X)) ⟶ EM_1(X)`. -/
@[expose] def nonabelianCohomologyOneFunctor
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)] (t : X _⦋0⦌) :
    Grp (discreteObjectsCategory X) ⥤ Pointed.{u + 1} :=
  CohomologyProductFunctoriality.cohomologyOneNonabelianFunctor hX
    (eilenbergMacLaneOneInverse hX) (isCategoricalEquivalence_eilenbergMacLaneOneInverse hX) t

/-- When `t` is final, the distinguished basepoint of `(nonabelianCohomologyOneFunctor hX t).obj G`
agrees with the canonical Eilenberg–MacLane basepoint of `1_X ⟶ K(G, 1)`. -/
theorem nonabelianCohomologyOneFunctor_point_eq_basepoint
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)] {t : X _⦋0⦌} (ht : IsFinal X t)
    (G : Grp (discreteObjectsCategory X)) :
    letI := hX.connectivityAmbient.quasicategory
    let pG := (eilenbergMacLaneOneInverse hX ≫ (eilenbergMacLaneObjects X 1).ι).app (op ⦋0⦌)
      (nerveVertex G)
    let sG := (arrowEndpoint X 0).app (op ⦋0⦌) pG
    have hsG : IsFinal X sG :=
      (isEilenbergMacLaneObject_iff.1
        (mem_eilenbergMacLaneObjects_iff.1
          ((eilenbergMacLaneOneInverse hX).app (op ⦋0⦌) (nerveVertex G)).2)).1
    let eFinal : HomotopyCategory.mk t ≅ HomotopyCategory.mk sG :=
      ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory.some.uniqueUpToIso
        ((SimplicialMap.isHFinal_iff_isFinal sG).2 hsG).isTerminal_homotopyCategory.some
    rightMappingComponentsEquiv t (classifyingTargetObj (eilenbergMacLaneOneInverse hX) G)
        ((nonabelianCohomologyOneFunctor hX t).obj G).point =
      eFinal.hom ≫ homMk (evaluatedEdge pG) :=
  cohomologyOneNonabelianFunctor_point_eq_basepoint hX (eilenbergMacLaneOneInverse hX)
    (isCategoricalEquivalence_eilenbergMacLaneOneInverse hX) ht G

end LowDegreeNonabelian

/-! ### Section 4: Cohomological dimension `≤ n` and full comparison bridge (HTT Definition 7.2.2.18) -/

section CohomologicalDimensionBridge

variable {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]

/-- **HTT Definition 7.2.2.18 (literal printed cohomological dimension `≤ n`).**
An `∞`-topos `X` has cohomological dimension `≤ n` (with `n : WithBot ℕ`, where `⊥` stands for
`-1`) if for every degree `k > n` and every sheaf of abelian groups `A : CommGrp (Disc X)`, the
cohomology group `H^k(X; A) = π₀ Map_X(t, K(A, k))` vanishes (`Subsingleton`). -/
@[expose] def HasAbelianCohomologicalDimensionLE (X : SSet.{u + 1})
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (t : X _⦋0⦌) (n : WithBot ℕ) : Prop :=
  ∀ (k : ℕ), n < (k : WithBot ℕ) →
    ∀ (A : CommGrp (discreteObjectsCategory X)),
      Subsingleton (abelianCohomologySet hX t k A)

/-- Defining unfolding of `HasAbelianCohomologicalDimensionLE`. -/
theorem hasAbelianCohomologicalDimensionLE_iff {t : X _⦋0⦌} {n : WithBot ℕ} :
    HasAbelianCohomologicalDimensionLE X hX t n ↔
      ∀ (k : ℕ), n < (k : WithBot ℕ) →
        ∀ (A : CommGrp (discreteObjectsCategory X)),
          Subsingleton (abelianCohomologySet hX t k A) :=
  Iff.rfl

/-- Characterization of `HasAbelianCohomologicalDimensionLE` via triviality (`x = 1`) in the
cohomology `CommGroup`. -/
theorem hasAbelianCohomologicalDimensionLE_iff_eq_one {t : X _⦋0⦌} {n : WithBot ℕ} :
    HasAbelianCohomologicalDimensionLE X hX t n ↔
      ∀ (k : ℕ), n < (k : WithBot ℕ) →
        ∀ (A : CommGrp (discreteObjectsCategory X)),
          letI := abelianCohomologyCommGroup hX t k A
          ∀ x : abelianCohomologySet hX t k A, x = 1 := by
  refine forall₂_congr fun k _ ↦ forall_congr' fun A ↦ ?_
  let := abelianCohomologyCommGroup hX t k A
  exact ⟨fun h x ↦ h.elim x 1, fun h ↦ ⟨fun x y ↦ (h x).trans (h y).symm⟩⟩

/-- Characterization of `HasAbelianCohomologicalDimensionLE` via `Unique (H^k(X; A))`. -/
theorem hasAbelianCohomologicalDimensionLE_iff_unique {t : X _⦋0⦌} {n : WithBot ℕ} :
    HasAbelianCohomologicalDimensionLE X hX t n ↔
      ∀ (k : ℕ), n < (k : WithBot ℕ) →
        ∀ (A : CommGrp (discreteObjectsCategory X)),
          Nonempty (Unique (abelianCohomologySet hX t k A)) := by
  refine forall₂_congr fun k _ ↦ forall_congr' fun A ↦ ?_
  let := abelianCohomologyCommGroup hX t k A
  exact ⟨fun h ↦ ⟨uniqueOfSubsingleton 1⟩, fun ⟨_⟩ ↦ inferInstance⟩

/-- Monotonicity of `HasAbelianCohomologicalDimensionLE` in `n`. -/
theorem HasAbelianCohomologicalDimensionLE.mono {t : X _⦋0⦌} {m n : WithBot ℕ}
    (h : HasAbelianCohomologicalDimensionLE X hX t m) (hmn : m ≤ n) :
    HasAbelianCohomologicalDimensionLE X hX t n :=
  fun k hk A ↦ h k (lt_of_le_of_lt hmn hk) A

/-- Final-object invariance of `HasAbelianCohomologicalDimensionLE`. -/
theorem hasAbelianCohomologicalDimensionLE_iff_of_isFinal {t₁ t₂ : X _⦋0⦌}
    (ht₁ : IsFinal X t₁) (ht₂ : IsFinal X t₂) (n : WithBot ℕ) :
    HasAbelianCohomologicalDimensionLE X hX t₁ n ↔
      HasAbelianCohomologicalDimensionLE X hX t₂ n := by
  let := hX.connectivityAmbient.quasicategory
  refine forall₂_congr fun k _ ↦ forall_congr' fun A ↦ ?_
  exact (ToposCohomologyGroups.cohomologySetEquivOfFinal ht₁ ht₂
    (abelianEMTarget hX k A)).subsingleton_congr

/-! #### Loop-object and target-level essential-image comparison -/

omit [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)] in
/-- The target of `eilenbergMacLaneLoop hC m` at any `p : EM_{m+1}(X)` is a loop object of `p`
in the sense of `HigherToposTheory.IsLoopObject`. -/
private theorem isLoopObject_eilenbergMacLaneLoop (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (p : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌) :
    IsLoopObject p.val
      (ToposCohomologyGroups.emTarget
        ((eilenbergMacLaneLoop hX.connectivityAmbient m).app (op ⦋0⦌) p).val) := by
  let := hX.connectivityAmbient.quasicategory
  let hC := hX.connectivityAmbient
  let pPt : (pointedObjects X : SSet.{u + 1}) _⦋0⦌ :=
    ⟨p.val, eilenbergMacLaneObjects_le_pointedObjects (m + 1) (op ⦋0⦌) p.2⟩
  let V : AugmentedSimplicialObjectIn X :=
    (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u + 1} X).symm
      ((cechNerveFunctor X hC.hasZeroTruncationLimits).app (op ⦋0⦌) p.val)
  have hV : IsCechNerveOf V (arrowVertexEdge p.val) :=
    isCechNerveOf_cechNerveFunctor X hC.hasZeroTruncationLimits p.val
  have hTgtEq :
      ToposCohomologyGroups.emTarget
          ((eilenbergMacLaneLoop hC m).app (op ⦋0⦌) p).val =
        V.app (op ⦋0⦌) (augmentedSimplexVertex 1) := by
    have hLoopEq :
        ((eilenbergMacLaneLoop hC m).app (op ⦋0⦌) p).val =
          ((loopObject X hC.hasZeroTruncationLimits).app (op ⦋0⦌) pPt).val :=
      congrArg (fun f : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) ⟶
          (pointedObjects X : SSet.{u + 1}) ↦ (f.app (op ⦋0⦌) p).val) (eilenbergMacLaneLoop_ι hC m)
    rw [ToposCohomologyGroups.emTarget, hLoopEq]
    have hDeg := yonedaEquiv_degree_loopGroupObject hC.hasZeroTruncationLimits
      hC.admitsFiniteColimits_op pPt 1
    have hEval : ((loopObject X hC.hasZeroTruncationLimits).app (op ⦋0⦌) pPt).val =
        (SSet.yonedaEquiv ((simplicialObjectVertexEquiv (pointedObjects X : SSet.{u + 1})
          ((loopGroupObject X hC.hasZeroTruncationLimits).app (op ⦋0⦌) pPt).val).degree 1)).val := by
      have h1 : ((loopObject X hC.hasZeroTruncationLimits).app (op ⦋0⦌) pPt) =
          SSet.yonedaEquiv ((simplicialObjectVertexEquiv (pointedObjects X : SSet.{u + 1})
            ((loopGroupObject X hC.hasZeroTruncationLimits).app (op ⦋0⦌) pPt).val).degree 1) := by
        change (simplicialObjectEvaluation (pointedObjects X : SSet.{u + 1}) 1).app (op ⦋0⦌)
          ((loopGroupObject X hC.hasZeroTruncationLimits).app (op ⦋0⦌) pPt).val = _
        rw [simplicialObjectEvaluation_eq_evalAtDegree]
        let u := ((loopGroupObject X hC.hasZeroTruncationLimits).app (op ⦋0⦌) pPt).val
        have hfv : functionSpaceVertexEquiv (simplexCategoryNerve.{u + 1}).op
            (pointedObjects X : SSet.{u + 1})
            (simplicialObjectVertexEquiv (pointedObjects X : SSet.{u + 1}) u) = u := by
          apply (simplicialObjectVertexEquiv (pointedObjects X : SSet.{u + 1})).injective
          exact GroupoidResolutionReflectivity.simplicialObjectVertexEquiv_functionSpaceVertexEquiv _
        have hEq := evalAtDegree_app_functionSpaceVertexEquiv
          (simplicialObjectVertexEquiv (pointedObjects X : SSet.{u + 1}) u) 1
        rwa [hfv] at hEq
      exact congrArg Subtype.val h1
    rw [hEval, hDeg, cechUnderlyingGroupoid_vertex_eq, AugmentedSimplicialObjectIn.forget_degree]
    have hc : SSet.yonedaEquiv (SSet.const (augmentedSimplexVertex.{u + 1} 1) ≫ V) =
        V.app (op ⦋0⦌) (augmentedSimplexVertex 1) := by
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
    exact hc
  rw [hTgtEq]
  obtain ⟨f, f', hsq⟩ := hV.exists_isSquareWithSides_cechSquare_zero
  have hpb : IsPullbackSquare (cechSquare V 0) := isPullbackSquare_cechSquare hV.1 0
  have hedge : (evaluatedEdge p.val).edge = (arrowVertexEdge p.val).edge :=
    (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry
      p.val).trans (arrowVertexEdge_edge_eq p.val).symm
  exact isLoopObject_iff.2 ⟨f, f', cechSquare V 0, hpb,
    hsq.of_edge_eq rfl rfl hedge hedge⟩

omit [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)] in
/-- Uniqueness of `IsLoopObject` up to isomorphism in `hX` when the pointed objects are isomorphic
in `hX` via a commutative square. -/
private theorem nonempty_iso_of_isLoopObject (hX : IsInfinityTopos.{u, u + 1} X)
    {p p' : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌} {x x' : X _⦋0⦌}
    (hx : IsLoopObject p x) (hx' : IsLoopObject p' x') :
    letI := hX.connectivityAmbient.quasicategory
    ∀ (e₀ : HomotopyCategory.mk (ToposCohomologyGroups.emSource p) ≅
        HomotopyCategory.mk (ToposCohomologyGroups.emSource p'))
      (e₁ : HomotopyCategory.mk (ToposCohomologyGroups.emTarget p) ≅
        HomotopyCategory.mk (ToposCohomologyGroups.emTarget p')),
      e₀.hom ≫ homMk (evaluatedEdge p') = homMk (evaluatedEdge p) ≫ e₁.hom →
      Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk x') := by
  let := hX.connectivityAmbient.quasicategory
  intro e₀ e₁ hsq
  obtain ⟨q, q', s, hs, h⟩ := isLoopObject_iff.1 hx
  obtain ⟨r, r', s', hs', h'⟩ := isLoopObject_iff.1 hx'
  have hpb : IsPullbackObject (homMk (evaluatedEdge p)) (homMk (evaluatedEdge p)) x :=
    hs.isPullbackObject h
  have hpb' : IsPullbackObject (homMk (evaluatedEdge p')) (homMk (evaluatedEdge p')) x' :=
    hs'.isPullbackObject h'
  have h1 : IsPullbackObject (homMk (evaluatedEdge p) ≫ e₁.hom)
      (homMk (evaluatedEdge p) ≫ e₁.hom) x :=
    hpb.comp_isIso e₁.hom
  rw [← hsq] at h1
  have h2 : IsPullbackObject (e₀.hom ≫ homMk (evaluatedEdge p'))
      (e₀.hom ≫ homMk (evaluatedEdge p')) x' :=
    ((hpb'.isIso_comp e₀.hom).symm.isIso_comp e₀.hom).symm
  exact h1.nonempty_iso h2

omit [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)] in
/-- If `p : t ⟶ Y` and `p' : t' ⟶ Y'` have final sources, `Y ≅ Z` and `Z ≅ Y'` in `hX`, and `Z`
carries a `GrpObj` structure in `hX`, then there is an isomorphism `Y ≅ Y'` intertwining `p` and
`p'`. -/
private theorem exists_iso_intertwining_of_grpObj
    {p p' : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌}
    (hp : IsFinal X (ToposCohomologyGroups.emSource p))
    (hp' : IsFinal X (ToposCohomologyGroups.emSource p'))
    {Z : X.HomotopyCategory} :
    letI := hX.connectivityAmbient.quasicategory
    letI : HasFiniteProducts X.HomotopyCategory :=
      ToposCohomologyGroups.hasFiniteProducts_homotopyCategory hX
    letI : CartesianMonoidalCategory X.HomotopyCategory :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    GrpObj Z →
    (HomotopyCategory.mk (ToposCohomologyGroups.emTarget p) ≅ Z) →
    (Z ≅ HomotopyCategory.mk (ToposCohomologyGroups.emTarget p')) →
    ∃ (e₀ : HomotopyCategory.mk (ToposCohomologyGroups.emSource p) ≅
        HomotopyCategory.mk (ToposCohomologyGroups.emSource p'))
      (e₁ : HomotopyCategory.mk (ToposCohomologyGroups.emTarget p) ≅
        HomotopyCategory.mk (ToposCohomologyGroups.emTarget p')),
      e₀.hom ≫ homMk (evaluatedEdge p') = homMk (evaluatedEdge p) ≫ e₁.hom := by
  let := hX.connectivityAmbient.quasicategory
  let : HasFiniteProducts X.HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory hX
  let : CartesianMonoidalCategory X.HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  intro _ eL eR
  let hT := ToposCohomologyGroups.isTerminalOfIsFinal hp
  let hT' := ToposCohomologyGroups.isTerminalOfIsFinal hp'
  let e₀ := hT.uniqueUpToIso hT'
  let hU : HomotopyCategory.mk (ToposCohomologyGroups.emSource p) ≅ 𝟙_ X.HomotopyCategory :=
    hT.uniqueUpToIso isTerminalTensorUnit
  let a : 𝟙_ X.HomotopyCategory ⟶ Z := hU.inv ≫ homMk (evaluatedEdge p) ≫ eL.hom
  let b : 𝟙_ X.HomotopyCategory ⟶ Z := hU.inv ≫ e₀.hom ≫ homMk (evaluatedEdge p') ≫ eR.inv
  let c : 𝟙_ X.HomotopyCategory ⟶ Z := a⁻¹ * b
  let tr : Z ⟶ Z := (𝟙 Z) * (toUnit Z ≫ c)
  let trInv : Z ⟶ Z := (𝟙 Z) * (toUnit Z ≫ c⁻¹)
  have htr_comp (d₁ d₂ : 𝟙_ X.HomotopyCategory ⟶ Z) :
      ((𝟙 Z) * (toUnit Z ≫ d₁)) ≫ ((𝟙 Z) * (toUnit Z ≫ d₂)) =
        (𝟙 Z) * (toUnit Z ≫ (d₁ * d₂)) := by
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, toUnit_unique (_ ≫ toUnit Z) (toUnit Z),
      _root_.mul_assoc, MonObj.comp_mul]
  have htr_one : (𝟙 Z) * (toUnit Z ≫ (1 : 𝟙_ X.HomotopyCategory ⟶ Z)) = 𝟙 Z := by
    have : (toUnit Z ≫ (1 : 𝟙_ X.HomotopyCategory ⟶ Z)) = (1 : Z ⟶ Z) := by
      change toUnit Z ≫ (toUnit (𝟙_ X.HomotopyCategory) ≫ η[Z]) = toUnit Z ≫ η[Z]
      rw [← Category.assoc, toUnit_unique (toUnit Z ≫ toUnit _) (toUnit Z)]
    rw [this, _root_.mul_one]
  let eTr : Z ≅ Z :=
    { hom := tr
      inv := trInv
      hom_inv_id := by rw [htr_comp, mul_inv_cancel, htr_one]
      inv_hom_id := by rw [htr_comp, inv_mul_cancel, htr_one] }
  refine ⟨e₀, eL ≪≫ eTr ≪≫ eR, ?_⟩
  have ha_tr : a ≫ tr = b := by
    change a ≫ ((𝟙 Z) * (toUnit Z ≫ c)) = b
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc,
      toUnit_unique (a ≫ toUnit Z) (𝟙 _), Category.id_comp]
    exact mul_inv_cancel_left a b
  have hcomp : homMk (evaluatedEdge p) ≫ eL.hom ≫ tr = e₀.hom ≫ homMk (evaluatedEdge p') ≫ eR.inv := by
    calc
      homMk (evaluatedEdge p) ≫ eL.hom ≫ tr = hU.hom ≫ a ≫ tr := by simp [a, Category.assoc]
      _ = hU.hom ≫ b := by rw [ha_tr]
      _ = e₀.hom ≫ homMk (evaluatedEdge p') ≫ eR.inv := by simp [b]
  calc
    e₀.hom ≫ homMk (evaluatedEdge p')
      = (e₀.hom ≫ homMk (evaluatedEdge p') ≫ eR.inv) ≫ eR.hom := by simp [Category.assoc]
    _ = (homMk (evaluatedEdge p) ≫ eL.hom ≫ tr) ≫ eR.hom := by rw [hcomp]
    _ = homMk (evaluatedEdge p) ≫ (eL ≪≫ eTr ≪≫ eR).hom := by simp [eTr, Category.assoc]

/-- Helper: every `p : EM_{k}(X)` for `k ≥ 2` is isomorphic in `h(EM_k(X))` to `abelianEMObject hX k A`
for `A := π_k(p)`. -/
private theorem exists_abelianEMObject_iso_of_two_le (m : ℕ)
    (p : (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    letI := hX.connectivityAmbient.quasicategory
    letI : (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}).Quasicategory :=
      quasicategory_eilenbergMacLaneObjects X (m + 2)
    ∃ A : CommGrp (discreteObjectsCategory X),
      Nonempty (HomotopyCategory.mk p ≅ HomotopyCategory.mk (abelianEMObject hX (m + 2) A)) := by
  let := hX.connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X (m + 2)
  let π := eilenbergMacLaneToCommGrp hX.connectivityAmbient
    (SiteSheafUniversalProperty.giraud hX).2.2.2 m
  let A : CommGrp (discreteObjectsCategory X) := nerveEquiv (π.app (op ⦋0⦌) p)
  have hA : π.app (op ⦋0⦌) p = nerveVertex A := ComposableArrows.ext₀ rfl
  obtain ⟨e⟩ := (areHomotopic_comp_eilenbergMacLaneCommGrpInverse hX m).symm.nonempty_iso_app p
  refine ⟨A, ⟨e ≪≫ eqToIso (congrArg HomotopyCategory.mk ?_)⟩⟩
  change (eilenbergMacLaneCommGrpInverse hX m).app (op ⦋0⦌) (π.app (op ⦋0⦌) p) =
    (eilenbergMacLaneCommGrpInverse hX m).app (op ⦋0⦌) (nerveVertex A)
  rw [hA]

/-- Helper: every `p₂ : EM_2(X)` satisfies `Ω p₂ ≅ abelianEMObject hX 1 (π_2(p₂))` in `h(EM_1(X))`. -/
private theorem nonempty_loop_two_iso_abelianEMObject_one
    (p₂ : (eilenbergMacLaneObjects X 2 : SSet.{u + 1}) _⦋0⦌) :
    letI := hX.connectivityAmbient.quasicategory
    letI : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}).Quasicategory :=
      quasicategory_eilenbergMacLaneObjects X 1
    ∃ A : CommGrp (discreteObjectsCategory X),
      Nonempty (HomotopyCategory.mk ((eilenbergMacLaneLoop hX.connectivityAmbient 1).app (op ⦋0⦌) p₂) ≅
        HomotopyCategory.mk (abelianEMObject hX 1 A)) := by
  let := hX.connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects X 2 : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X 2
  let : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X 1
  obtain ⟨A, ⟨e₂⟩⟩ := exists_abelianEMObject_iso_of_two_le hX 0 p₂
  have eLoop :
      HomotopyCategory.mk ((eilenbergMacLaneLoop hX.connectivityAmbient 1).app (op ⦋0⦌) p₂) ≅
        HomotopyCategory.mk ((eilenbergMacLaneLoop hX.connectivityAmbient 1).app (op ⦋0⦌)
          (abelianEMObject hX 2 A)) :=
    (mapHomotopyCategory (eilenbergMacLaneLoop hX.connectivityAmbient 1)).mapIso e₂
  obtain ⟨e₁⟩ := (areHomotopic_abelianClassifyingMap_loop_succ hX 0).nonempty_iso_app (nerveVertex A)
  exact ⟨A, ⟨eLoop ≪≫ e₁⟩⟩

/-- Helper: for any `A : CommGrp (Disc X)`, `emTarget (Ω (Ω K(A, 2)))` is isomorphic in `hX` to
`abelianEMTarget hX 0 A`. -/
private theorem nonempty_double_loop_target_iso_zero
    (A : CommGrp (discreteObjectsCategory X)) :
    letI := hX.connectivityAmbient.quasicategory
    Nonempty (HomotopyCategory.mk
        (ToposCohomologyGroups.emTarget
          ((eilenbergMacLaneLoop hX.connectivityAmbient 0).app (op ⦋0⦌)
            ((eilenbergMacLaneLoop hX.connectivityAmbient 1).app (op ⦋0⦌)
              (abelianEMObject hX 2 A))).val) ≅
      HomotopyCategory.mk (abelianEMTarget hX 0 A)) := by
  let := hX.connectivityAmbient.quasicategory
  let : (truncatedObjects 0 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (eilenbergMacLaneObjects X 2 : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X 2
  -- By `areHomotopic_eilenbergMacLaneToCommGrp_forget 0`, `Ω²` on `EM_2(X)` is homotopic to
  -- `eilenbergMacLaneToCommGrp 0 ≫ forget`.
  have hfg := areHomotopic_eilenbergMacLaneToCommGrp_forget hX.connectivityAmbient
    (SiteSheafUniversalProperty.giraud hX).2.2.2 0
  have h1 : AreHomotopic
      (eilenbergMacLaneCommGrpInverse hX 0 ≫ eilenbergMacLaneLoopUnderlying hX.connectivityAmbient 2)
      (nerveMap (CommGrp.forget (discreteObjectsCategory X))) := by
    have hcomm :
        eilenbergMacLaneToCommGrp hX.connectivityAmbient
          (SiteSheafUniversalProperty.giraud hX).2.2.2 0 ≫
          nerveMap (CommGrp.forget₂Grp (discreteObjectsCategory X)) ≫
          nerveGrpForget (discreteObjectsCategory X) =
        eilenbergMacLaneToCommGrp hX.connectivityAmbient
          (SiteSheafUniversalProperty.giraud hX).2.2.2 0 ≫
          nerveMap (CommGrp.forget (discreteObjectsCategory X)) :=
      rfl
    have h1a : AreHomotopic
        (eilenbergMacLaneCommGrpInverse hX 0 ≫
          eilenbergMacLaneLoopUnderlying hX.connectivityAmbient 2)
        (eilenbergMacLaneCommGrpInverse hX 0 ≫
          eilenbergMacLaneToCommGrp hX.connectivityAmbient
            (SiteSheafUniversalProperty.giraud hX).2.2.2 0 ≫
          nerveMap (CommGrp.forget (discreteObjectsCategory X))) := by
      rw [← hcomm]
      exact hfg.symm.comp_left _
    have h1b : AreHomotopic
        (eilenbergMacLaneCommGrpInverse hX 0 ≫
          eilenbergMacLaneToCommGrp hX.connectivityAmbient
            (SiteSheafUniversalProperty.giraud hX).2.2.2 0 ≫
          nerveMap (CommGrp.forget (discreteObjectsCategory X)))
        (nerveMap (CommGrp.forget (discreteObjectsCategory X))) := by
      rw [← Category.assoc]
      simpa only [Category.id_comp] using
        (areHomotopic_eilenbergMacLaneCommGrpInverse_comp hX 0).comp_right
          (nerveMap (CommGrp.forget (discreteObjectsCategory X)))
    exact h1a.trans h1b
  obtain ⟨iNerve⟩ := h1.nonempty_iso_app (nerveVertex A)
  -- Apply `counit ⋙ discreteObjectsInclusion X` to `iNerve`.
  let G : (nerve (discreteObjectsCategory X)).HomotopyCategory ⥤ X.HomotopyCategory :=
    (nerveAdjunction.counit.app (Cat.of (discreteObjectsCategory X))).toFunctor ⋙
      discreteObjectsInclusion X
  have hG_lhs :
      G.obj (HomotopyCategory.mk ((eilenbergMacLaneCommGrpInverse hX 0 ≫
        eilenbergMacLaneLoopUnderlying hX.connectivityAmbient 2).app (op ⦋0⦌) (nerveVertex A))) =
      HomotopyCategory.mk
        (ToposCohomologyGroups.emTarget
          ((eilenbergMacLaneLoop hX.connectivityAmbient 0).app (op ⦋0⦌)
            ((eilenbergMacLaneLoop hX.connectivityAmbient 1).app (op ⦋0⦌)
              (abelianEMObject hX 2 A))).val) := by
    have htri :
        mapHomotopyCategory (eilenbergMacLaneLoopDiscrete hX.connectivityAmbient 2 ≫
          truncatedObjectsZeroToNerve X) ⋙ G =
        mapHomotopyCategory (eilenbergMacLaneLoopDiscrete hX.connectivityAmbient 2 ≫
          (truncatedObjects 0 X).ι) := by
      let u := nerveAdjunction.unit.app (truncatedObjects 0 X : SSet.{u + 1})
      let ε := nerveAdjunction.counit.app (hoFunctor.obj (truncatedObjects 0 X : SSet.{u + 1}))
      have htri' : hoFunctor.map u ≫ ε = 𝟙 _ :=
        nerveAdjunction.left_triangle_components (truncatedObjects 0 X : SSet.{u + 1})
      have hcat :
          hoFunctor.map (eilenbergMacLaneLoopDiscrete hX.connectivityAmbient 2 ≫ u) ≫
            (ε ≫ hoFunctor.map (truncatedObjects 0 X).ι) =
          hoFunctor.map (eilenbergMacLaneLoopDiscrete hX.connectivityAmbient 2 ≫
            (truncatedObjects 0 X).ι) := by
        rw [hoFunctor.map_comp, Category.assoc, ← Category.assoc (hoFunctor.map u), htri',
          Category.id_comp, ← hoFunctor.map_comp]
      exact congrArg Cat.Hom.toFunctor hcat
    have hObj := Functor.congr_obj htri (HomotopyCategory.mk (abelianEMObject hX 2 A))
    have hComp : (eilenbergMacLaneCommGrpInverse hX 0 ≫
          eilenbergMacLaneLoopUnderlying hX.connectivityAmbient 2).app (op ⦋0⦌) (nerveVertex A) =
        (eilenbergMacLaneLoopDiscrete hX.connectivityAmbient 2 ≫ truncatedObjectsZeroToNerve X).app
          (op ⦋0⦌) (abelianEMObject hX 2 A) := by
      rw [eilenbergMacLaneLoopDiscrete_comp]
      rfl
    rw [hComp]
    change (mapHomotopyCategory (eilenbergMacLaneLoopDiscrete hX.connectivityAmbient 2 ≫
      truncatedObjectsZeroToNerve X) ⋙ G).obj (HomotopyCategory.mk (abelianEMObject hX 2 A)) = _
    rw [hObj]
    change HomotopyCategory.mk ((eilenbergMacLaneLoopDiscrete hX.connectivityAmbient 2 ≫
      (truncatedObjects 0 X).ι).app (op ⦋0⦌) (abelianEMObject hX 2 A)) = _
    rw [eilenbergMacLaneLoopDiscrete_ι hX.connectivityAmbient 2]
    congr 1
    have hIt : Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) 2) ≫
        iteratedLoopObject X hX.connectivityAmbient.hasZeroTruncationLimits 2 =
      eilenbergMacLaneLoop hX.connectivityAmbient 1 ≫
        eilenbergMacLaneLoop hX.connectivityAmbient 0 ≫
        Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) 0) := by
      rw [← eilenbergMacLaneIteratedLoop_ι hX.connectivityAmbient 2]
      change (eilenbergMacLaneLoop hX.connectivityAmbient 1 ≫
          eilenbergMacLaneLoop hX.connectivityAmbient 0 ≫ 𝟙 _) ≫ _ = _
      simp only [Category.comp_id, Category.assoc]
    rw [← Category.assoc, hIt, Category.assoc, Category.assoc]
    rfl
  have hG_rhs :
      G.obj (HomotopyCategory.mk ((nerveMap (CommGrp.forget (discreteObjectsCategory X))).app
        (op ⦋0⦌) (nerveVertex A))) =
      (discreteObjectsInclusion X).obj A.X := by
    rw [nerveMap_app_nerveVertex]
    exact congrArg (discreteObjectsInclusion X).obj (counit_obj_nerveVertex A.X)
  obtain ⟨e₀⟩ := nonempty_abelianEMTargetFunctor_zero_iso hX
  have hZero :
      (abelianEMTargetFunctor hX 0).obj A = HomotopyCategory.mk (abelianEMTarget hX 0 A) :=
    homotopyCategoryFunctor_obj _ A
  exact ⟨eqToIso hG_lhs.symm ≪≫ G.mapIso iNerve ≪≫ eqToIso hG_rhs ≪≫
    (e₀.app A).symm ≪≫ eqToIso hZero⟩

/-- **Forward essential-image comparison (`AbelianEMTarget ⊆ IsAbelianEilenbergMacLaneObject`).**
For every `k : ℕ` and `A : CommGrp (Disc X)`, there is an abelian Eilenberg–MacLane object `p`
(in the sense of `CohomologicalDimension.IsAbelianEilenbergMacLaneObject`) whose target is
isomorphic in `hX` to `K(A, k)`. -/
theorem exists_isAbelianEilenbergMacLaneObject_iso (k : ℕ)
    (A : CommGrp (discreteObjectsCategory X)) :
    letI := hX.connectivityAmbient.quasicategory
    ∃ p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌,
      IsAbelianEilenbergMacLaneObject k p ∧
        Nonempty (HomotopyCategory.mk (ToposCohomologyGroups.emTarget p) ≅
          HomotopyCategory.mk (abelianEMTarget hX k A)) := by
  let := hX.connectivityAmbient.quasicategory
  match k with
  | 0 =>
    let p₂ := abelianEMObject hX 2 A
    let p₁ := (eilenbergMacLaneLoop hX.connectivityAmbient 1).app (op ⦋0⦌) p₂
    let p₀ := (eilenbergMacLaneLoop hX.connectivityAmbient 0).app (op ⦋0⦌) p₁
    refine ⟨p₀.val, ?_, nonempty_double_loop_target_iso_zero hX A⟩
    exact isAbelianEilenbergMacLaneObject_zero_iff.2
      ⟨mem_eilenbergMacLaneObjects_iff.1 p₀.2, p₁.val, p₂.val,
        mem_eilenbergMacLaneObjects_iff.1 p₁.2,
        mem_eilenbergMacLaneObjects_iff.1 p₂.2,
        isLoopObject_eilenbergMacLaneLoop hX 0 p₁,
        isLoopObject_eilenbergMacLaneLoop hX 1 p₂⟩
  | 1 =>
    let : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}).Quasicategory :=
      quasicategory_eilenbergMacLaneObjects X 1
    let p₂ := abelianEMObject hX 2 A
    let p₁ := (eilenbergMacLaneLoop hX.connectivityAmbient 1).app (op ⦋0⦌) p₂
    obtain ⟨e₁⟩ := (areHomotopic_abelianClassifyingMap_loop_succ hX 0).nonempty_iso_app (nerveVertex A)
    refine ⟨p₁.val, ?_, ⟨(ToposCohomologyGroups.emTargetFunctor X 1).mapIso e₁⟩⟩
    exact isAbelianEilenbergMacLaneObject_one_iff.2
      ⟨mem_eilenbergMacLaneObjects_iff.1 p₁.2, p₂.val,
        mem_eilenbergMacLaneObjects_iff.1 p₂.2,
        isLoopObject_eilenbergMacLaneLoop hX 1 p₂⟩
  | m + 2 =>
    refine ⟨(abelianEMObject hX (m + 2) A).val, ?_, ⟨Iso.refl _⟩⟩
    exact (isAbelianEilenbergMacLaneObject_iff_of_two_le (by omega)).2
      (isEilenbergMacLaneObject_abelianEMObject hX (m + 2) A)

/-- Helper: for any `p₂ : EM_2(X)`, the target of `Ω p₂` carries a `GrpObj` structure in `hX`
(because `Ω p₂ ≅ K(A, 1)` for `A : CommGrp (Disc X)` and `abelianEMTargetFunctor hX 1` preserves
finite products). -/
private theorem nonempty_grpObj_target_abelianEMObject_one (A : CommGrp (discreteObjectsCategory X)) :
    letI := hX.connectivityAmbient.quasicategory
    letI : HasFiniteProducts X.HomotopyCategory :=
      ToposCohomologyGroups.hasFiniteProducts_homotopyCategory hX
    letI : CartesianMonoidalCategory X.HomotopyCategory :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    Nonempty (GrpObj (HomotopyCategory.mk (abelianEMTarget hX 1 A))) := by
  let := hX.connectivityAmbient.quasicategory
  let : HasFiniteProducts X.HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory hX
  let : CartesianMonoidalCategory X.HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  have : PreservesFiniteProducts (abelianEMTargetFunctor hX 1) :=
    preservesFiniteProducts_abelianEMTargetFunctor hX 1
  let : (abelianEMTargetFunctor hX 1).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts (abelianEMTargetFunctor hX 1)
  let : GrpObj A := commGrpGrpObj A
  have hObj : (abelianEMTargetFunctor hX 1).obj A = HomotopyCategory.mk (abelianEMTarget hX 1 A) :=
    homotopyCategoryFunctor_obj _ A
  let G : Grp X.HomotopyCategory := (abelianEMTargetFunctor hX 1).mapGrp.obj (Grp.mk A)
  exact ⟨hObj ▸ G.grp⟩

/-- **Reverse essential-image comparison (`IsAbelianEilenbergMacLaneObject ⊆ AbelianEMTarget`).**
For every `k : ℕ` and every `p` satisfying `IsAbelianEilenbergMacLaneObject k p`, there exists an
abelian group object `A : CommGrp (Disc X)` whose `K(A, k)` is isomorphic in `hX` to `emTarget p`. -/
theorem exists_abelianEMTarget_iso_of_isAbelianEilenbergMacLaneObject (k : ℕ)
    {p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌}
    (hp : IsAbelianEilenbergMacLaneObject k p) :
    letI := hX.connectivityAmbient.quasicategory
    ∃ A : CommGrp (discreteObjectsCategory X),
      Nonempty (HomotopyCategory.mk (ToposCohomologyGroups.emTarget p) ≅
        HomotopyCategory.mk (abelianEMTarget hX k A)) := by
  let := hX.connectivityAmbient.quasicategory
  let : HasFiniteProducts X.HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory hX
  let : CartesianMonoidalCategory X.HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  match k with
  | 0 =>
    let : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}).Quasicategory :=
      quasicategory_eilenbergMacLaneObjects X 1
    obtain ⟨_, p₁, p₂, hp₁, hp₂, hloop₀, hloop₁⟩ := isAbelianEilenbergMacLaneObject_zero_iff.1 hp
    let p₂' : (eilenbergMacLaneObjects X 2 : SSet.{u + 1}) _⦋0⦌ :=
      ⟨p₂, mem_eilenbergMacLaneObjects_iff.2 hp₂⟩
    obtain ⟨A, ⟨e₂⟩⟩ := exists_abelianEMObject_iso_of_two_le hX 0 p₂'
    let q₂ := abelianEMObject hX 2 A
    let q₁ := (eilenbergMacLaneLoop hX.connectivityAmbient 1).app (op ⦋0⦌) q₂
    let q₀ := (eilenbergMacLaneLoop hX.connectivityAmbient 0).app (op ⦋0⦌) q₁
    -- First show `emTarget p₁ ≅ emTarget q₁` via `IsLoopObject p₂ (emTarget p₁)` and `e₂ : p₂' ≅ q₂`.
    have he₂_arrow :
        HomotopyCategory.mk p₂ ≅ HomotopyCategory.mk q₂.val :=
      (mapHomotopyCategory (eilenbergMacLaneObjects X 2).ι).mapIso e₂
    have hnat₂ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_naturality
      he₂_arrow.hom
    obtain ⟨iso₁⟩ := nonempty_iso_of_isLoopObject hX hloop₁
      (isLoopObject_eilenbergMacLaneLoop hX 1 q₂)
      ((mapHomotopyCategory (arrowEndpoint X 0)).mapIso he₂_arrow)
      ((mapHomotopyCategory (arrowEndpoint X 1)).mapIso he₂_arrow)
      hnat₂
    -- `emTarget q₁ ≅ abelianEMTarget hX 1 A`, which carries a `GrpObj` structure in `hX`.
    obtain ⟨eLoop₁⟩ := (areHomotopic_abelianClassifyingMap_loop_succ hX 0).nonempty_iso_app
      (nerveVertex A)
    let iso₁' : HomotopyCategory.mk (ToposCohomologyGroups.emTarget q₁.val) ≅
        HomotopyCategory.mk (abelianEMTarget hX 1 A) :=
      (ToposCohomologyGroups.emTargetFunctor X 1).mapIso eLoop₁
    obtain ⟨grpA1⟩ := nonempty_grpObj_target_abelianEMObject_one hX A
    obtain ⟨e₀, e₁, hsq₁⟩ := exists_iso_intertwining_of_grpObj hX
      (isEilenbergMacLaneObject_iff.1 (mem_eilenbergMacLaneObjects_iff.1 q₁.2)).1
      (isEilenbergMacLaneObject_iff.1 hp₁).1
      grpA1 iso₁' (iso₁'.symm ≪≫ iso₁.symm)
    -- Now `IsLoopObject q₁ (emTarget q₀)` and `IsLoopObject p₁ (emTarget p)` give `emTarget q₀ ≅ emTarget p`.
    obtain ⟨iso₀⟩ := nonempty_iso_of_isLoopObject hX
      (isLoopObject_eilenbergMacLaneLoop hX 0 q₁) hloop₀ e₀ e₁ hsq₁
    obtain ⟨isoTarget₀⟩ := nonempty_double_loop_target_iso_zero hX A
    exact ⟨A, ⟨iso₀.symm ≪≫ isoTarget₀⟩⟩
  | 1 =>
    let : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}).Quasicategory :=
      quasicategory_eilenbergMacLaneObjects X 1
    obtain ⟨_, p₂, hp₂, hloop₁⟩ := isAbelianEilenbergMacLaneObject_one_iff.1 hp
    let p₂' : (eilenbergMacLaneObjects X 2 : SSet.{u + 1}) _⦋0⦌ :=
      ⟨p₂, mem_eilenbergMacLaneObjects_iff.2 hp₂⟩
    obtain ⟨A, ⟨e₂⟩⟩ := exists_abelianEMObject_iso_of_two_le hX 0 p₂'
    let q₂ := abelianEMObject hX 2 A
    let q₁ := (eilenbergMacLaneLoop hX.connectivityAmbient 1).app (op ⦋0⦌) q₂
    have he₂_arrow : HomotopyCategory.mk p₂ ≅ HomotopyCategory.mk q₂.val :=
      (mapHomotopyCategory (eilenbergMacLaneObjects X 2).ι).mapIso e₂
    have hnat₂ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_naturality
      he₂_arrow.hom
    obtain ⟨iso₁⟩ := nonempty_iso_of_isLoopObject hX hloop₁
      (isLoopObject_eilenbergMacLaneLoop hX 1 q₂)
      ((mapHomotopyCategory (arrowEndpoint X 0)).mapIso he₂_arrow)
      ((mapHomotopyCategory (arrowEndpoint X 1)).mapIso he₂_arrow)
      hnat₂
    obtain ⟨eLoop₁⟩ := (areHomotopic_abelianClassifyingMap_loop_succ hX 0).nonempty_iso_app
      (nerveVertex A)
    exact ⟨A, ⟨iso₁ ≪≫ (ToposCohomologyGroups.emTargetFunctor X 1).mapIso eLoop₁⟩⟩
  | m + 2 =>
    let : (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}).Quasicategory :=
      quasicategory_eilenbergMacLaneObjects X (m + 2)
    let p' : (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨p, mem_eilenbergMacLaneObjects_iff.2 hp.isEilenbergMacLaneObject⟩
    obtain ⟨A, ⟨e⟩⟩ := exists_abelianEMObject_iso_of_two_le hX m p'
    have h1 : (ToposCohomologyGroups.emTargetFunctor X (m + 2)).obj (HomotopyCategory.mk p') =
        HomotopyCategory.mk (ToposCohomologyGroups.emTarget p) := rfl
    have h2 : (ToposCohomologyGroups.emTargetFunctor X (m + 2)).obj
          (HomotopyCategory.mk (abelianEMObject hX (m + 2) A)) =
        HomotopyCategory.mk (abelianEMTarget hX (m + 2) A) := rfl
    exact ⟨A, ⟨eqToIso h1.symm ≪≫
      (ToposCohomologyGroups.emTargetFunctor X (m + 2)).mapIso e ≪≫ eqToIso h2⟩⟩

/-- **Bridge Theorem 1 (HTT Definition 7.2.2.18 ↔ `CohomologicalDimension.HasCohomologicalDimensionLE`).**
In every `∞`-topos `X`, the literal printed Definition 7.2.2.18 (vanishing of `H^k(X; A)` for all
`k > n` and `A : CommGrp (Disc X)`) is unconditionally equivalent to the mounted
`HasCohomologicalDimensionLE X t n` predicate of `Chapter7/CohomologicalDimension.lean`. -/
theorem hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimensionLE
    {t : X _⦋0⦌} (n : WithBot ℕ) :
    HasAbelianCohomologicalDimensionLE X hX t n ↔ HasCohomologicalDimensionLE X t n := by
  let := hX.connectivityAmbient.quasicategory
  rw [hasAbelianCohomologicalDimensionLE_iff, hasCohomologicalDimensionLE_iff]
  constructor
  · intro h k hk p hp
    obtain ⟨A, ⟨e⟩⟩ := exists_abelianEMTarget_iso_of_isAbelianEilenbergMacLaneObject hX k hp
    have : Subsingleton (abelianCohomologySet hX t k A) := h k hk A
    have hEquiv : (HomotopyCategory.mk t ⟶ HomotopyCategory.mk (ToposCohomologyGroups.emTarget p)) ≃
        abelianCohomologySet hX t k A :=
      (Iso.homCongr (Iso.refl _) e).trans
        (abelianCohomologySetEquivHom hX t k A).symm
    exact hEquiv.subsingleton
  · intro h k hk A
    obtain ⟨p, hp, ⟨e⟩⟩ := exists_isAbelianEilenbergMacLaneObject_iso hX k A
    have : Subsingleton (HomotopyCategory.mk t ⟶
        HomotopyCategory.mk (ToposCohomologyGroups.emTarget p)) := h k hk p hp
    have hEquiv : abelianCohomologySet hX t k A ≃
        (HomotopyCategory.mk t ⟶ HomotopyCategory.mk (ToposCohomologyGroups.emTarget p)) :=
      (abelianCohomologySetEquivHom hX t k A).trans (Iso.homCongr (Iso.refl _) e.symm)
    exact hEquiv.subsingleton

/-! #### Bridge Theorem 2: comparison with `ToposCohomologyGroups.HasCohomologicalDimLE` -/

/-- Helper: `homotopyCategoryFunctor (abelianClassifyingMap hX k)` preserves finite products for
every `k : ℕ`. -/
private theorem preservesFiniteProducts_abelianClassifyingFunctor
    (hX : IsInfinityTopos.{u, u + 1} X) (k : ℕ) :
    letI := hX.connectivityAmbient.quasicategory
    letI : (eilenbergMacLaneObjects X k : SSet.{u + 1}).Quasicategory :=
      quasicategory_eilenbergMacLaneObjects X k
    PreservesFiniteProducts (homotopyCategoryFunctor (abelianClassifyingMap hX k)) := by
  let := hX.connectivityAmbient.quasicategory
  match k with
  | 0 =>
    let : (eilenbergMacLaneObjects X 0 : SSet.{u + 1}).Quasicategory :=
      quasicategory_eilenbergMacLaneObjects X 0
    -- Compare via the equivalence `eilenbergMacLaneZeroToNerve` and `PointedObjectCategory.forget`.
    -- Actually `abelianClassifyingMap hX 0 = nerveMap commGrpToPointed ≫ eilenbergMacLaneZeroInverse hX`,
    -- and `eilenbergMacLaneZeroInverse hX` is a categorical equivalence!
    have hK₀ : PreservesFiniteProducts (homotopyCategoryFunctor (eilenbergMacLaneZeroInverse hX)) :=
      preservesFiniteProducts_homotopyCategoryFunctor (eilenbergMacLaneZeroInverse hX)
        fun J _ q hq ↦ (isProductDiagram_eilenbergMacLaneZeroInverse hX hq).1
    have hP : PreservesFiniteProducts (commGrpToPointed (X := X)) := by
      have hTerm : PreservesLimit (Functor.empty.{0} (CommGrp (discreteObjectsCategory X)))
          (commGrpToPointed (X := X)) := by
        refine preservesLimit_of_preserves_limit_cone
          (CartesianMonoidalCategory.isTerminalTensorUnit (C := CommGrp (discreteObjectsCategory X)))
          ((Limits.isLimitMapConeEmptyConeEquiv _ _).symm ?_)
        refine IsTerminal.ofUniqueHom (fun P ↦ ObjectProperty.homMk
          (Arrow.homMk (isTerminalTensorUnit.from P.obj.left) (toUnit P.obj.right)
            (toUnit_unique _ _))) (fun P f ↦ ?_)
        apply ObjectProperty.hom_ext
        apply Arrow.hom_ext
        · exact isTerminalTensorUnit.hom_ext _ _
        · exact toUnit_unique _ _
      have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (commGrpToPointed (X := X)) :=
        ⟨fun {K} ↦ preservesLimit_of_iso_diagram (commGrpToPointed (X := X))
          (Functor.emptyExt (Functor.empty.{0} (CommGrp (discreteObjectsCategory X))) K)⟩
      have : PreservesLimitsOfShape (Discrete WalkingPair) (commGrpToPointed (X := X)) := by
        refine ⟨fun {K} ↦ ?_⟩
        let A := K.obj ⟨WalkingPair.left⟩
        let B := K.obj ⟨WalkingPair.right⟩
        let eK : pair A B ≅ K := Discrete.natIso fun ⟨j⟩ ↦ by cases j <;> exact Iso.refl _
        suffices PreservesLimit (pair A B) (commGrpToPointed (X := X)) from
          preservesLimit_of_iso_diagram _ eK
        refine preservesLimit_of_preserves_limit_cone
          (CartesianMonoidalCategory.tensorProductIsBinaryProduct A B) ?_
        refine (Limits.isLimitMapConeBinaryFanEquiv _ (fst A B) (snd A B)).symm ?_
        refine BinaryFan.IsLimit.mk _
          (fun {P} f g ↦
            let fR : P.obj.right ⟶ A.X := f.hom.right
            let gR : P.obj.right ⟶ B.X := g.hom.right
            ObjectProperty.homMk (Arrow.homMk (isTerminalTensorUnit.from P.obj.left)
              (lift fR gR) (by
                change isTerminalTensorUnit.from P.obj.left ≫ η[(A ⊗ B).X] =
                  P.obj.hom ≫ lift fR gR
                apply CartesianMonoidalCategory.hom_ext
                · rw [Category.assoc, Category.assoc, lift_fst]
                  have hf : f.hom.left ≫ η[A.X] = P.obj.hom ≫ fR := Arrow.w f.hom
                  rw [← hf]
                  have hη : η[(A ⊗ B).X] ≫ fst A.X B.X = η[A.X] :=
                    IsMonHom.one_hom (fst A B).hom.hom.hom
                  rw [hη]
                  congr 1
                  exact isTerminalTensorUnit.hom_ext _ _
                · rw [Category.assoc, Category.assoc, lift_snd]
                  have hg : g.hom.left ≫ η[B.X] = P.obj.hom ≫ gR := Arrow.w g.hom
                  rw [← hg]
                  have hη : η[(A ⊗ B).X] ≫ snd A.X B.X = η[B.X] :=
                    IsMonHom.one_hom (snd A B).hom.hom.hom
                  rw [hη]
                  congr 1
                  exact isTerminalTensorUnit.hom_ext _ _)))
          (fun f g ↦ by
            apply ObjectProperty.hom_ext
            apply Arrow.hom_ext
            · exact isTerminalTensorUnit.hom_ext _ _
            · exact lift_fst _ _)
          (fun f g ↦ by
            apply ObjectProperty.hom_ext
            apply Arrow.hom_ext
            · exact isTerminalTensorUnit.hom_ext _ _
            · exact lift_snd _ _)
          (fun f g m hm₁ hm₂ ↦ by
            apply ObjectProperty.hom_ext
            apply Arrow.hom_ext
            · exact isTerminalTensorUnit.hom_ext _ _
            · apply CartesianMonoidalCategory.hom_ext
              · exact (congrArg (fun u ↦ u.hom.right) hm₁).trans (lift_fst _ _).symm
              · exact (congrArg (fun u ↦ u.hom.right) hm₂).trans (lift_snd _ _).symm)
      exact PreservesFiniteProducts.of_preserves_binary_and_terminal _
    have : PreservesFiniteProducts (commGrpToPointed (X := X) ⋙
        homotopyCategoryFunctor (eilenbergMacLaneZeroInverse hX)) :=
      ⟨fun _ ↦ inferInstance⟩
    exact preservesFiniteProducts_of_iso
      (homotopyCategoryFunctorNerveMapIso commGrpToPointed (eilenbergMacLaneZeroInverse hX)).symm
  | 1 =>
    let : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}).Quasicategory :=
      quasicategory_eilenbergMacLaneObjects X 1
    have hK₁ : PreservesFiniteProducts (homotopyCategoryFunctor (eilenbergMacLaneOneInverse hX)) :=
      preservesFiniteProducts_homotopyCategoryFunctor (eilenbergMacLaneOneInverse hX)
        fun J _ q hq ↦ (isProductDiagram_eilenbergMacLaneOneInverse hX hq).1
    have : PreservesFiniteProducts (CommGrp.forget₂Grp (discreteObjectsCategory X)) :=
      preservesFiniteProducts_commGrpForget₂Grp
    have : PreservesFiniteProducts (CommGrp.forget₂Grp (discreteObjectsCategory X) ⋙
        homotopyCategoryFunctor (eilenbergMacLaneOneInverse hX)) :=
      ⟨fun _ ↦ inferInstance⟩
    exact preservesFiniteProducts_of_iso
      (homotopyCategoryFunctorNerveMapIso (CommGrp.forget₂Grp (discreteObjectsCategory X))
        (eilenbergMacLaneOneInverse hX)).symm
  | m + 2 =>
    let : (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}).Quasicategory :=
      quasicategory_eilenbergMacLaneObjects X (m + 2)
    exact preservesFiniteProducts_homotopyCategoryFunctor (eilenbergMacLaneCommGrpInverse hX m)
      fun J _ q hq ↦ (isProductDiagram_eilenbergMacLaneCommGrpInverse hX m hq).1

/-- **Bridge Theorem 2 (HTT Definition 7.2.2.18 ↔ `ToposCohomologyGroups.HasCohomologicalDimLE`).**
In every `∞`-topos `X`, the literal printed Definition 7.2.2.18 is unconditionally equivalent to
`ToposCohomologyGroups.HasCohomologicalDimLE X hX t n` (which quantifies over internal
`CommGrp (h(EM_k(X)))`). -/
theorem hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimLE
    {t : X _⦋0⦌} (n : WithBot ℕ) :
    HasAbelianCohomologicalDimensionLE X hX t n ↔
      ToposCohomologyGroups.HasCohomologicalDimLE X hX t n := by
  let := hX.connectivityAmbient.quasicategory
  constructor
  · intro h k hk
    cases k with
    | zero =>
      let : (eilenbergMacLaneObjects X 0 : SSet.{u + 1}).Quasicategory :=
        quasicategory_eilenbergMacLaneObjects X 0
      let : HasFiniteProducts (eilenbergMacLaneObjects X 0 : SSet.{u + 1}).HomotopyCategory :=
        ToposCohomologyGroups.hasFiniteProducts_homotopyCategory_eilenbergMacLaneObjects hX 0
      let : CartesianMonoidalCategory
          (eilenbergMacLaneObjects X 0 : SSet.{u + 1}).HomotopyCategory :=
        CartesianMonoidalCategory.ofHasFiniteProducts
      let : BraidedCategory (eilenbergMacLaneObjects X 0 : SSet.{u + 1}).HomotopyCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
      intro K
      let F₀ : (eilenbergMacLaneObjects X 0 : SSet.{u + 1}).HomotopyCategory ⥤
          discreteObjectsCategory X :=
        mapHomotopyCategory (eilenbergMacLaneZeroToPointed hX.connectivityAmbient ≫
          pointedObjectsTarget _)
      have hF₀_incl : F₀ ⋙ discreteObjectsInclusion X =
          ToposCohomologyGroups.emTargetFunctor X 0 := by
        have hcat :
            hoFunctor.map (eilenbergMacLaneZeroToPointed hX.connectivityAmbient ≫
              pointedObjectsTarget _) ≫ hoFunctor.map (truncatedObjects 0 X).ι =
            hoFunctor.map ((eilenbergMacLaneObjects X 0).ι ≫ arrowEndpoint X 1) := by
          rw [← hoFunctor.map_comp, Category.assoc,
            eilenbergMacLaneZeroToPointed_target_ι hX.connectivityAmbient]
        exact congrArg Cat.Hom.toFunctor hcat
      have hF₀_prod : PreservesFiniteProducts F₀ := by
        have hTarget : PreservesFiniteProducts (ToposCohomologyGroups.emTargetFunctor X 0) :=
          ToposCohomologyGroups.preservesFiniteProducts_emTargetFunctor hX 0
        obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 X)).ordinary
        refine ⟨fun J ↦ ⟨fun {D} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩
        have hMap : IsLimit ((discreteObjectsInclusion X).mapCone (F₀.mapCone c)) := by
          have h1 : IsLimit ((F₀ ⋙ discreteObjectsInclusion X).mapCone c) := by
            rw [hF₀_incl]
            exact isLimitOfPreserves (ToposCohomologyGroups.emTargetFunctor X 0) hc
          exact h1
        refine ⟨IsLimit.mk (fun s ↦ ff.preimage (hMap.lift ((discreteObjectsInclusion X).mapCone s)))
          (fun s j ↦ ff.map_injective (by
            let f := hMap.lift ((discreteObjectsInclusion X).mapCone s)
            have hg : (discreteObjectsInclusion X).map (ff.preimage f) = f := ff.map_preimage f
            exact (Functor.map_comp (discreteObjectsInclusion X) _ _).trans
              ((congrArg (· ≫ _) hg).trans (hMap.fac ((discreteObjectsInclusion X).mapCone s) j))))
          (fun s m hm ↦ ff.map_injective (by
            let f := hMap.lift ((discreteObjectsInclusion X).mapCone s)
            have hg : (discreteObjectsInclusion X).map (ff.preimage f) = f := ff.map_preimage f
            exact (hMap.uniq ((discreteObjectsInclusion X).mapCone s)
              ((discreteObjectsInclusion X).map m) fun j ↦ by
                change (discreteObjectsInclusion X).map m ≫
                    (discreteObjectsInclusion X).map ((F₀.mapCone c).π.app j) =
                  (discreteObjectsInclusion X).map (s.π.app j)
                rw [← Functor.map_comp, hm j]).trans hg.symm))⟩
      let : F₀.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F₀
      let : F₀.Braided := Functor.Braided.ofChosenFiniteProducts F₀
      let A : CommGrp (discreteObjectsCategory X) := F₀.mapCommGrp.obj K
      obtain ⟨e₀⟩ := nonempty_abelianEMTargetFunctor_zero_iso hX
      have hObj : (abelianEMTargetFunctor hX 0).obj A =
          HomotopyCategory.mk (abelianEMTarget hX 0 A) :=
        homotopyCategoryFunctor_obj _ A
      have hTgt : (discreteObjectsInclusion X).obj A.X =
          HomotopyCategory.mk
            (ToposCohomologyGroups.emTarget (HomotopyCategory.objEquiv K.X).val) := by
        change (F₀ ⋙ discreteObjectsInclusion X).obj K.X = _
        rw [hF₀_incl]
        change (mapHomotopyCategory ((eilenbergMacLaneObjects X 0).ι ≫ arrowEndpoint X 1)).obj K.X = _
        rw [← HomotopyCategory.objEquiv.symm_apply_apply K.X]
        rfl
      have : Subsingleton (ToposCohomologyGroups.cohomologySet t (abelianEMTarget hX 0 A)) :=
        h 0 hk A
      exact (ToposCohomologyGroups.cohomologySetEquivOfIso t
        (eqToIso hTgt.symm ≪≫ (e₀.app A).symm ≪≫ eqToIso hObj)).subsingleton
    | succ k' =>
      cases k' with
      | zero =>
        let : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}).Quasicategory :=
          quasicategory_eilenbergMacLaneObjects X 1
        let : HasFiniteProducts (eilenbergMacLaneObjects X 1 : SSet.{u + 1}).HomotopyCategory :=
          ToposCohomologyGroups.hasFiniteProducts_homotopyCategory_eilenbergMacLaneObjects hX 1
        let : CartesianMonoidalCategory
            (eilenbergMacLaneObjects X 1 : SSet.{u + 1}).HomotopyCategory :=
          CartesianMonoidalCategory.ofHasFiniteProducts
        let : BraidedCategory (eilenbergMacLaneObjects X 1 : SSet.{u + 1}).HomotopyCategory :=
          BraidedCategory.ofCartesianMonoidalCategory
        intro K
        let eCounit := Cat.equivOfIso (asIso (nerveAdjunction.counit.app
          (Cat.of (Grp (discreteObjectsCategory X)))))
        let F₁ : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}).HomotopyCategory ⥤
            Grp (discreteObjectsCategory X) :=
          mapHomotopyCategory (eilenbergMacLaneOneToGrp hX.connectivityAmbient) ⋙ eCounit.functor
        have hF₁_equiv : F₁.IsEquivalence :=
          @Functor.isEquivalence_trans _ _ _ _ _ _
            (mapHomotopyCategory (eilenbergMacLaneOneToGrp hX.connectivityAmbient))
            eCounit.functor
            hX.isCategoricalEquivalence_eilenbergMacLaneOneToGrp.isEquivalence_mapHomotopyCategory
            eCounit.isEquivalence_functor
        have : PreservesFiniteProducts F₁ := ⟨fun _ ↦ inferInstance⟩
        let : F₁.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F₁
        let : F₁.Braided := Functor.Braided.ofChosenFiniteProducts F₁
        let G : Grp (Grp (discreteObjectsCategory X)) := F₁.mapGrp.obj K.toGrp
        have : IsCommMonObj G.X.X := eckmannHilton_grp_isCommMonObj G.X
        let A : CommGrp (discreteObjectsCategory X) := CommGrp.mk G.X.X
        have hFA_nonempty : Nonempty (F₁.obj (HomotopyCategory.mk (abelianEMObject hX 1 A)) ≅ F₁.obj K.X) := by
          obtain ⟨eInv⟩ := (areHomotopic_eilenbergMacLaneOneInverse_comp hX).nonempty_mapHomotopyCategory_iso
          have hMap :
              mapHomotopyCategory (eilenbergMacLaneOneInverse hX ≫
                eilenbergMacLaneOneToGrp hX.connectivityAmbient) =
              mapHomotopyCategory (eilenbergMacLaneOneInverse hX) ⋙
                mapHomotopyCategory (eilenbergMacLaneOneToGrp hX.connectivityAmbient) :=
            congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
          have hId : mapHomotopyCategory (𝟙 (nerve (Grp (discreteObjectsCategory X)))) = 𝟭 _ :=
            congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)
          let hcomp :
              mapHomotopyCategory (eilenbergMacLaneOneInverse hX) ⋙ F₁ ≅ eCounit.functor :=
            (Functor.associator _ _ _).symm ≪≫
              Functor.isoWhiskerRight (eqToIso hMap.symm ≪≫ eInv ≪≫ eqToIso hId) eCounit.functor ≪≫
              Functor.leftUnitor eCounit.functor
          have hObjA :
              HomotopyCategory.mk (abelianEMObject hX 1 A) =
                (mapHomotopyCategory (eilenbergMacLaneOneInverse hX)).obj
                  (HomotopyCategory.mk (nerveVertex ((CommGrp.forget₂Grp _).obj A))) := by
            change HomotopyCategory.mk ((eilenbergMacLaneOneInverse hX).app (op ⦋0⦌)
              ((nerveMap (CommGrp.forget₂Grp _)).app (op ⦋0⦌) (nerveVertex A))) = _
            rw [nerveMap_app_nerveVertex]
            rfl
          rw [hObjA]
          exact ⟨hcomp.app _ ≪≫ eqToIso (counit_obj_nerveVertex ((CommGrp.forget₂Grp _).obj A))⟩
        obtain ⟨hFA⟩ := hFA_nonempty
        let hKiso : HomotopyCategory.mk (abelianEMObject hX 1 A) ≅ K.X :=
          F₁.preimageIso hFA
        have hKeq :
            HomotopyCategory.mk
                (ToposCohomologyGroups.emTarget (HomotopyCategory.objEquiv K.X).val) =
              (ToposCohomologyGroups.emTargetFunctor X 1).obj K.X := by
          change _ = (mapHomotopyCategory ((eilenbergMacLaneObjects X 1).ι ≫ arrowEndpoint X 1)).obj K.X
          rw [← HomotopyCategory.objEquiv.symm_apply_apply K.X]
          rfl
        have : Subsingleton (ToposCohomologyGroups.cohomologySet t (abelianEMTarget hX 1 A)) :=
          h 1 hk A
        have hTargetA :
            (ToposCohomologyGroups.emTargetFunctor X 1).obj
                (HomotopyCategory.mk (abelianEMObject hX 1 A)) =
              HomotopyCategory.mk (abelianEMTarget hX 1 A) := rfl
        exact (ToposCohomologyGroups.cohomologySetEquivOfIso t
          (eqToIso hKeq ≪≫ (ToposCohomologyGroups.emTargetFunctor X 1).mapIso hKiso.symm ≪≫
            eqToIso hTargetA)).subsingleton
      | succ m =>
        let : (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}).Quasicategory :=
          quasicategory_eilenbergMacLaneObjects X (m + 2)
        let : HasFiniteProducts (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}).HomotopyCategory :=
          ToposCohomologyGroups.hasFiniteProducts_homotopyCategory_eilenbergMacLaneObjects hX (m + 2)
        let : CartesianMonoidalCategory
            (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}).HomotopyCategory :=
          CartesianMonoidalCategory.ofHasFiniteProducts
        let : BraidedCategory (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}).HomotopyCategory :=
          BraidedCategory.ofCartesianMonoidalCategory
        intro K
        obtain ⟨A, ⟨e⟩⟩ := exists_abelianEMObject_iso_of_two_le hX m (HomotopyCategory.objEquiv K.X)
        have : Subsingleton (ToposCohomologyGroups.cohomologySet t (abelianEMTarget hX (m + 2) A)) :=
          h (m + 2) hk A
        have hTargetA :
            (ToposCohomologyGroups.emTargetFunctor X (m + 2)).obj
                (HomotopyCategory.mk (abelianEMObject hX (m + 2) A)) =
              HomotopyCategory.mk (abelianEMTarget hX (m + 2) A) := rfl
        have hTargetK :
            HomotopyCategory.mk
                (ToposCohomologyGroups.emTarget (HomotopyCategory.objEquiv K.X).val) =
              (ToposCohomologyGroups.emTargetFunctor X (m + 2)).obj
                (HomotopyCategory.mk (HomotopyCategory.objEquiv K.X)) := rfl
        exact (ToposCohomologyGroups.cohomologySetEquivOfIso t
          (eqToIso hTargetK ≪≫ (ToposCohomologyGroups.emTargetFunctor X (m + 2)).mapIso e ≪≫
            eqToIso hTargetA)).subsingleton
  · intro h k hk A
    let : (eilenbergMacLaneObjects X k : SSet.{u + 1}).Quasicategory :=
      quasicategory_eilenbergMacLaneObjects X k
    let : HasFiniteProducts (eilenbergMacLaneObjects X k : SSet.{u + 1}).HomotopyCategory :=
      ToposCohomologyGroups.hasFiniteProducts_homotopyCategory_eilenbergMacLaneObjects hX k
    let : CartesianMonoidalCategory (eilenbergMacLaneObjects X k : SSet.{u + 1}).HomotopyCategory :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    let : BraidedCategory (eilenbergMacLaneObjects X k : SSet.{u + 1}).HomotopyCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : BraidedCategory (CommGrp (discreteObjectsCategory X)) :=
      BraidedCategory.ofCartesianMonoidalCategory
    have : PreservesFiniteProducts (homotopyCategoryFunctor (abelianClassifyingMap hX k)) :=
      preservesFiniteProducts_abelianClassifyingFunctor hX k
    let : (homotopyCategoryFunctor (abelianClassifyingMap hX k)).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    let : (homotopyCategoryFunctor (abelianClassifyingMap hX k)).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    let K : CommGrp (eilenbergMacLaneObjects X k : SSet.{u + 1}).HomotopyCategory :=
      (homotopyCategoryFunctor (abelianClassifyingMap hX k)).mapCommGrp.obj
        (commGrpToCommGrpCommGrp.obj A)
    have hSub : Subsingleton
        (ToposCohomologyGroups.emCohomologySet t (HomotopyCategory.objEquiv K.X).val) :=
      h k hk K
    have hKeq : HomotopyCategory.objEquiv K.X = abelianEMObject hX k A :=
      HomotopyCategory.objEquiv.apply_symm_apply _
    rw [hKeq] at hSub
    exact hSub

/-! #### Immediate corollaries for the literal printed Definition 7.2.2.18 -/

/-- **HTT Corollary 7.2.2.30 (first sentence, literal printed Definition 7.2.2.18).**
Every `∞`-topos of homotopy dimension `≤ n` has cohomological dimension `≤ n`. -/
theorem hasAbelianCohomologicalDimensionLE_of_hasHomotopyDimensionLE
    {t : X _⦋0⦌} {n : WithBot ℕ} (ht : IsFinal X t) (hn : HasHomotopyDimensionLE X t n) :
    HasAbelianCohomologicalDimensionLE X hX t n :=
  (hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimensionLE hX n).2
    (hX.hasCohomologicalDimensionLE ht hn)

/-- **Exact cohomological dimension `0` of `spaces` (upper bound).** -/
theorem hasAbelianCohomologicalDimensionLE_zero_spaces
    [CartesianMonoidalCategory (discreteObjectsCategory spaces.{u})]
    [BraidedCategory (discreteObjectsCategory spaces.{u})]
    {t : spaces.{u} _⦋0⦌} (ht : IsFinal spaces.{u} t) :
    HasAbelianCohomologicalDimensionLE spaces.{u} isInfinityTopos_spaces t ((0 : ℕ) : WithBot ℕ) :=
  hasAbelianCohomologicalDimensionLE_of_hasHomotopyDimensionLE isInfinityTopos_spaces ht
    (hasHomotopyDimensionLE_zero_spaces ht)

/-- **Exact cohomological dimension `0` of `spaces` (lower bound: not `≤ -1`).** -/
theorem not_hasAbelianCohomologicalDimensionLE_bot_spaces
    [CartesianMonoidalCategory (discreteObjectsCategory spaces.{u})]
    [BraidedCategory (discreteObjectsCategory spaces.{u})]
    {t : spaces.{u} _⦋0⦌} (ht : IsFinal spaces.{u} t) :
    ¬ HasAbelianCohomologicalDimensionLE spaces.{u} isInfinityTopos_spaces t ⊥ := by
  rw [hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimLE]
  exact ToposCohomologyGroups.not_hasCohomologicalDimLE_bot_spaces ht

/-- **Grothendieck vanishing for Noetherian spaces (HTT Corollary 7.2.4.20, literal printed
Definition 7.2.2.18).** If `T` is a Noetherian topological space of Krull dimension `≤ n`, then
`Shv(T)` has cohomological dimension `≤ n` in the literal sense of Definition 7.2.2.18. -/
theorem hasAbelianCohomologicalDimensionLE_sheavesOfSpace_of_noetherianSpace
    (T : Type u) [TopologicalSpace T] [TopologicalSpace.NoetherianSpace T]
    {n : WithBot ℕ} (hdim : topologicalKrullDim T ≤ n.map fun k : ℕ ↦ (k : ℕ∞))
    [CartesianMonoidalCategory
      (discreteObjectsCategory (sheavesOfSpace (ULift.{u + 1} T) spaces.{u} : SSet.{u + 1}))]
    [BraidedCategory
      (discreteObjectsCategory (sheavesOfSpace (ULift.{u + 1} T) spaces.{u} : SSet.{u + 1}))] :
    ∀ t, IsFinal (sheavesOfSpace (ULift.{u + 1} T) spaces.{u} : SSet.{u + 1}) t →
      HasAbelianCohomologicalDimensionLE
        (sheavesOfSpace (ULift.{u + 1} T) spaces.{u} : SSet.{u + 1})
        (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} T)) t n := by
  intro t ht
  rw [hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimensionLE]
  exact (hasCohomologicalDimensionLE_sheavesOfSpace_of_noetherianSpace T hdim).2 t ht

end CohomologicalDimensionBridge

end

end HigherToposTheory.AbelianSheafCohomology
