module

public import HigherToposTheory.Chapter5.SmallFilteredSubposetsOfSpaces
public import HigherToposTheory.Chapter6.ZeroToposClassification

import HigherToposTheory.Chapter4.SmallSubcomplexIndex
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.IndFinitePosetDiagrams
import all HigherToposTheory.Chapter5.SaturatedFactorizationSystems
import all HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
import all HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization

/-!
# Factorizations through small solutions of equivalence tests

Let `X` be a `κ`-accessible quasicategory. An equivalence test is a transformation `t` of
space-valued functors on `X`; an object `x` solves it if the map of spaces `t(x)` is an equivalence.
We consider a family of tests whose sources and targets commute with small `κ`-filtered colimits and
show that every map from a `κ`-compact object to a common solution factors through a common solution
which is `τ`-compact, for each `τ` which is large with respect to `κ` and to the sizes of the tests.

The proof writes the solution as the colimit of `κ`-compact objects on a `κ`-filtered partially
ordered set and applies the corrected form of HTT Lemma 5.5.4.4 to find a small `κ`-filtered part of
this set, through which the given map factors, on whose colimit the tests are equivalences too.

## Main results

* `equivalenceTestEdge`, `IsContinuousTest`
* `exists_compact_factorization_of_equivalenceTests`
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Legs of cones -/

section Legs

variable {K X : SSet.{u}}

private theorem conePoint_comp_eq_const (c : simplicialRightCone K ⟶ X) :
    conePoint K ≫ c = SSet.const (colimitConeApex c) :=
  (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero _)

/-- The leg of a cone on the diagram `p` at a vertex of its base. -/
private def legEdge {p : K ⟶ X} {c : simplicialRightCone K ⟶ X} (hc : coneBase K ≫ c = p)
    (k : K _⦋0⦌) : X.Edge (p.app (op ⦋0⦌) k) (colimitConeApex c) :=
  (coneLeg c (conePoint_comp_eq_const c) k).ofEq (congrArg (fun q ↦ q.app (op ⦋0⦌) k) hc) rfl

private theorem coneLegMap_map {L : SSet.{u}} (j : L ⟶ K) (k : L _⦋0⦌) :
    coneLegMap k ≫ simplicialRightConeFunctor.map j = coneLegMap (j.app (op ⦋0⦌) k) := by
  change (_ ≫ simplicialJoinBifunctor.map _) ≫ simplicialJoinBifunctor.map _ = _
  rw [Category.assoc, ← Functor.map_comp, coneLegMap, ← SSet.const_comp]
  rfl

private theorem homMk_comp_eq_of_triangle {x y z : X _⦋0⦌} {f : X.Edge x y} {g : X.Edge y z}
    {h : X.Edge x z} (T : (Δ[2] : SSet.{u}) ⟶ X)
    (h₂ : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T) = f.edge)
    (h₀ : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ T) = g.edge)
    (h₁ : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ T) = h.edge) :
    homMk f ≫ homMk g = homMk h :=
  HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv T)
    (by rw [← h₂, stdSimplex.yonedaEquiv_δ_comp]) (by rw [← h₀, stdSimplex.yonedaEquiv_δ_comp])
    (by rw [← h₁, stdSimplex.yonedaEquiv_δ_comp]))

private theorem joinStdIso_zero_right_edge (i : Fin 2) :
    stdSimplex.δ.{u} (i.succ : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) := by
  have h : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) =
      SimplexCategory.δ i.succ := by fin_cases i <;> decide
  have hn := HigherToposTheory.simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  rw [h, CategoryTheory.Functor.map_id] at hn
  apply (cancel_mono (simplicialJoinStdIso.{u} 0 1).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  exact ((congrArg ((simplicialJoinStdIso.{u} 0 0).inv ≫ ·) hn).trans
    (Iso.inv_hom_id_assoc _ _)).symm

private theorem joinStdIso_zero_target :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv = simplicialJoinInr _ _ := by
  apply (cancel_mono (simplicialJoinStdIso 0 1).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine Eq.trans ?_ (HigherToposTheory.simplicialJoinStdIso_inr 0 1).symm
  exact congrArg (stdSimplex.{u}.map) (show SimplexCategory.δ (0 : Fin 3) =
    AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ from by decide)

private theorem map_const_join_comp (k : K _⦋0⦌) (i : Fin 2) (q : simplicialJoin K Δ[1] ⟶ X) :
    simplicialJoinBifunctor.map (SSet.const (X := Δ[0]) k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫ q =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) ≫
        simplicialJoinBifunctor.map (SSet.const (X := Δ[0]) k ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ q := by
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- Two cones on the same diagram, the first of which is a colimit cone, are related by a map of
cone points which is compatible with the legs. -/
private theorem exists_edge_colimitConeApex [X.Quasicategory] {p : K ⟶ X}
    {c c' : simplicialRightCone K ⟶ X} (hc : IsColimitDiagram c) (hb : coneBase K ≫ c = p)
    (hb' : coneBase K ≫ c' = p) : ∃ e : X.Edge (colimitConeApex c) (colimitConeApex c'),
      ∀ k : K _⦋0⦌, homMk (legEdge hb k) ≫ homMk e = homMk (legEdge hb' k) := by
  obtain ⟨q, h₀, h₁⟩ := exists_joinInterval_of_isColimitDiagram c c' hb hb' hc
  have key (i : Fin 2) : stdSimplex.δ i ≫ simplicialJoinInr K Δ[1] =
      conePoint K ≫ joinIntervalConeInclusion K i.rev := by
    have h := simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ.{u} i)
    fin_cases i <;> exact h.symm
  let e : X.Edge (colimitConeApex c) (colimitConeApex c') :=
    Edge.mk (SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ q))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, key, Category.assoc]
          exact congrArg (fun d ↦ SSet.yonedaEquiv (conePoint K ≫ d)) h₀)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, key, Category.assoc]
          exact congrArg (fun d ↦ SSet.yonedaEquiv (conePoint K ≫ d)) h₁)
  refine ⟨e, fun k ↦ homMk_comp_eq_of_triangle ((simplicialJoinStdIso 0 1).inv ≫
    simplicialJoinBifunctor.map (SSet.const (X := Δ[0]) k ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ q) ?_ ?_ ?_⟩
  · have h := joinStdIso_zero_right_edge.{u} 1
    refine congrArg SSet.yonedaEquiv ?_
    subst h₀
    change stdSimplex.δ (2 : Fin 3) ≫ _ = _ at h
    rw [← Category.assoc, h, Category.assoc, ← map_const_join_comp k (1 : Fin 2)]
    rfl
  · refine congrArg SSet.yonedaEquiv ?_
    rw [← Category.assoc, joinStdIso_zero_target, ← Category.assoc, simplicialJoinInr_naturality,
      Category.id_comp]
  · have h := joinStdIso_zero_right_edge.{u} 0
    refine congrArg SSet.yonedaEquiv ?_
    subst h₁
    change stdSimplex.δ (1 : Fin 3) ≫ _ = _ at h
    rw [← Category.assoc, h, Category.assoc, ← map_const_join_comp k (0 : Fin 2)]
    rfl

end Legs

/-! ### Colimits on posets -/

private theorem small_nerve_poset (A : Type v) [PartialOrder A] [Small.{w} A] :
    FunctorToTypes.Small.{w} (nerve A) := fun d ↦
  small_of_injective (f := fun (x : (nerve A).obj d) i ↦ x.obj i)
    fun a b h ↦ ComposableArrows.ext (congrFun h) (by subsingleton)

private theorem isKappaFiltered_nerve_of_isCardinalFiltered (A : Type v) [PartialOrder A]
    {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered A κ] :
    IsKappaFiltered (nerve A) κ := by
  refine (isKappaFiltered_iff_shared _ _).2
    (isKappaFiltered_nerve_of_upperBounds (Fact.out : κ.IsRegular) fun S hS ↦ ?_)
  exact ⟨IsCardinalFiltered.max (Subtype.val : S → A) hS,
    fun a ha ↦ leOfHom (IsCardinalFiltered.toMax (Subtype.val : S → A) hS ⟨a, ha⟩)⟩

/-- Every object of a `κ`-accessible quasicategory is the colimit of a diagram of `κ`-compact
objects on a small `κ`-filtered poset. -/
private theorem exists_poset_colimitCone {X : SSet.{u + 1}} [X.Quasicategory] {κ : Cardinal.{u}}
    [Fact κ.IsRegular] (hX : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ) (x : X _⦋0⦌) :
    ∃ (I : Type (u + 1)) (_ : PartialOrder I) (_ : Small.{u} I) (_ : IsCardinalFiltered I κ)
      (c : simplicialRightCone (nerve I) ⟶ X), IsColimitDiagram c ∧
        (∀ i, IsKappaCompactObject.{u + 1, u, u} κ ((coneBase (nerve I) ≫ c).app (op ⦋0⦌) i)) ∧
        Nonempty (HomotopyCategory.mk (colimitConeApex c) ≅ HomotopyCategory.mk x) := by
  obtain ⟨hCol, B, _, _, f, -, hComp, hGen⟩ := hX
  obtain ⟨K, _, hK, d, c, hcd, hc, ⟨e⟩⟩ := hGen x
  let K₀ : SSet.{u} := FunctorToTypes.shrink.{u} K
  let eK : (SSet.uliftFunctor.{u + 1, u}).obj K₀ ≅ K := IndAmbient.shrinkLiftIso.{u, u + 1} K
  have hK₀ : IsKappaFiltered K₀ κ := by
    have h1 : IsKappaFiltered ((SSet.uliftFunctor.{u + 1, u}).obj K₀) κ :=
      (isKappaFiltered_iff_of_iso eK κ).2 hK
    exact (isKappaFiltered_iff_shared _ _).2
      ((isKappaFiltered_ulift_iff K₀ κ).1 ((isKappaFiltered_iff_shared _ _).1 h1))
  obtain ⟨A, _, j₀, hA, hj₀⟩ := exists_cofinal_filteredPoset hK₀
  have : IsCardinalFiltered (ULift.{u + 1} A) κ := by
    refine ⟨fun {J} _ F hF ↦ ?_⟩
    have hSet : HasCardinalLT (Set.range fun j ↦ (F.obj j).down) κ :=
      (hasCardinalLT_of_hasCardinalLT_arrow hF).of_surjective
        (Set.rangeFactorization _) Set.rangeFactorization_surjective
    obtain ⟨b, hb⟩ := hA _ hSet
    exact ⟨{ pt := ⟨b⟩, ι.app j := homOfLE (hb _ ⟨j, rfl⟩) }⟩
  let j : nerve (ULift.{u + 1} A) ⟶ K :=
    (nerveULiftIso A).hom ≫ (SSet.uliftFunctor.{u + 1, u}).map j₀ ≫ eK.hom
  have hj : IsCofinal j := (isCofinal_of_isIso (nerveULiftIso A).hom).comp
    (((isCofinal_cofinalLift_iff.{u, u + 1} j₀).2 hj₀).comp (isCofinal_of_isIso eK.hom))
  have hb : coneBase (nerve (ULift.{u + 1} A)) ≫ simplicialRightConeFunctor.map j ≫ c =
      j ≫ d ≫ f := by
    rw [← hcd, ← Category.assoc, ← Category.assoc j]
    exact congrArg (· ≫ c) (simplicialRightConeDiagram.naturality j).symm
  refine ⟨ULift.{u + 1} A, inferInstance, inferInstance, inferInstance,
    simplicialRightConeFunctor.map j ≫ c, (hj.isColimitDiagram_reindex_iff c).2 hc,
    fun i ↦ ?_, ⟨eqToIso (congrArg HomotopyCategory.mk ?_) ≪≫ e⟩⟩
  · rw [hb]
    exact hComp _
  · exact congrArg (c.app (op ⦋0⦌)) (simplicialRightConeVertex_map j)

/-! ### Equivalence tests -/

section Tests

variable {X : SSet.{u + 1}} {κ : Cardinal.{u}}

/-- The value of a transformation `t` of space-valued functors on `X` at an object `x`. -/
@[expose] def equivalenceTestEdge
    (t : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⊗ (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1})
    (x : X _⦋0⦌) : (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  transformationEdge t (ULift.up x)

/-- The source and the target of the transformation `t` of space-valued functors on `X` preserve
small `κ`-filtered colimits. -/
@[expose] def IsContinuousTest (κ : Cardinal.{u})
    (t : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⊗ (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1}) :
    Prop :=
  ∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
    ∀ c : simplicialRightCone K ⟶ X, IsColimitDiagram c →
      IsColimitDiagram (IndAmbient.liftCone.{u + 1, u + 2} c ≫ ι₀ ≫ t) ∧
        IsColimitDiagram (IndAmbient.liftCone.{u + 1, u + 2} c ≫ ι₁ ≫ t)

variable {t : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⊗ (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1}}

private theorem const_app_zero {Y Z : SSet.{v}} (z : Z _⦋0⦌) (y : Y _⦋0⦌) :
    (SSet.const z : Y ⟶ Z).app (op ⦋0⦌) y = z := by
  change Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z
  have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by ext i; fin_cases i; rfl
  rw [this, op_id, CategoryTheory.Functor.map_id]
  rfl

private theorem isEquivalenceEdge_equivalenceTestEdge_congr [X.Quasicategory] {x y : X _⦋0⦌}
    (h : Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y)) :
    IsEquivalenceEdge (equivalenceTestEdge t x) ↔ IsEquivalenceEdge (equivalenceTestEdge t y) := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  have hL : (L.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  obtain ⟨i⟩ := h
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom i.hom
  have h₁ : AreHomotopic (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X) (SSet.const y) := by
    have h := (areHomotopic_const_of_isIso f
      (show IsIso (homMk f) from hf ▸ Iso.isIso_hom i)).comp_left (stdSimplex.δ (0 : Fin 2))
    rwa [SSet.comp_const, stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq,
      SSet.yonedaEquiv_symm_zero] at h
  obtain ⟨j⟩ := (areHomotopic_uliftFunctor_map.{u + 1, u + 2} h₁).nonempty_iso_app
    (ULift.up (stdSimplex.obj₀Equiv.symm 0))
  let G : L.obj X ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj spaces.{u + 1} := curry ((β_ _ _).hom ≫ t)
  have hG (z : X _⦋0⦌) : (functorSimplicialSetVertexEquiv _ _).symm (equivalenceTestEdge t z) =
      G.app (op ⦋0⦌) (ULift.up z) := by
    have h : edgeOfArrowVertex (G.app (op ⦋0⦌) (ULift.up z)) = equivalenceTestEdge t z := by
      refine (edgeOfArrowVertex_curry _ _).trans ?_
      change _ = lift (SSet.const (ULift.up z)) (𝟙 _) ≫ t
      rw [← Category.assoc]
      congr 1
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, ← h]
    exact arrowVertex_edgeOfArrowVertex _
  have hc (z : X _⦋0⦌) : (L.map (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).app (op ⦋0⦌)
      (ULift.up (stdSimplex.obj₀Equiv.symm 0)) = ULift.up z :=
    congrArg ULift.up (const_app_zero z _)
  refine isEquivalenceEdge_iff_of_areHomotopic ?_
  rw [AreHomotopic, hG, hG, ← hc x, ← hc y]
  exact ⟨(mapHomotopyCategory G).mapIso j⟩

/-- A continuous test at the colimit of a filtered diagram is computed by the diagram. -/
private theorem inducesColimitEquivalence_iff_testEdge (ht : IsContinuousTest κ t)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    {c : simplicialRightCone K ⟶ X} (hc : IsColimitDiagram c) {p : K ⟶ X}
    (hp : coneBase K ≫ c = p) :
    InducesColimitEquivalence ((SSet.uliftFunctor.{u + 2, u + 1}).map p ▷ Δ[1] ≫ t) ↔
      IsEquivalenceEdge (equivalenceTestEdge t (colimitConeApex c)) := by
  have : FunctorToTypes.Small.{u + 1} ((SSet.uliftFunctor.{u + 2, u + 1}).obj K) :=
    fun _ ↦ small_of_injective ULift.down_injective
  have hQ : IsColimitTransformation ((SSet.uliftFunctor.{u + 2, u + 1}).map p ▷ Δ[1] ≫ t)
      (IndAmbient.liftCone.{u + 1, u + 2} c ▷ Δ[1] ≫ t) := by
    refine ⟨?_, ?_, ?_⟩
    · subst hp
      rw [← Category.assoc, ← comp_whiskerRight]
      exact congrArg (· ▷ _ ≫ t) (IndAmbient.liftCone_diagram.{u + 1, u + 2} c)
    · exact (ht hK c hc).1
    · exact (ht hK c hc).2
  refine hQ.inducesColimitEquivalence_iff.trans (Eq.to_iff (congrArg IsEquivalenceEdge ?_))
  have hv : (IndAmbient.liftCone.{u + 1, u + 2} c).app (op ⦋0⦌) (simplicialRightConeVertex _) =
      ULift.up (colimitConeApex c) := by
    have h := IndAmbient.liftCone_point.{u + 1, u + 2} c
    have h' : simplicialJoinInr K Δ[0] ≫ c = SSet.const (colimitConeApex c) :=
      conePoint_comp_eq_const c
    rw [h', IndAmbient.lift_const] at h
    exact (congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const _)
  change lift (SSet.const _) (𝟙 _) ≫ _ ▷ _ ≫ t = lift (SSet.const _) (𝟙 _) ≫ t
  rw [lift_whiskerRight_assoc, SSet.const_comp, hv]

/-- **Small solutions of equivalence tests.** Let `X` be `κ`-accessible and let `t` be a family of
fewer than `τ` transformations of space-valued functors on `X` which commute with small `κ`-filtered
colimits and have essentially `τ`-small values at the `κ`-compact objects. Then every map from a
`κ`-compact object to an object at which all `t γ` are equivalences factors through a `τ`-compact
object with the same property. -/
theorem exists_compact_factorization_of_equivalenceTests [X.Quasicategory] {τ : Cardinal.{u}}
    [Fact κ.IsRegular] [Fact τ.IsRegular] (hX : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hκτ : κ < τ) (hSharp : HasSharpCardinalBound κ τ) (hτ : Cardinal.aleph0 < τ)
    {Γ : Type w} (hΓ : HasCardinalLT Γ τ)
    (t : Γ → ((SSet.uliftFunctor.{u + 2, u + 1}).obj X ⊗ (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1}))
    (ht : ∀ γ, IsContinuousTest κ (t γ))
    (hsmall : ∀ γ x, IsKappaCompactObject.{u + 1, u, u} κ x → ∀ i : (Δ[1] : SSet.{u + 2}) _⦋0⦌,
      IsEssentiallyCardinalSmallSpace τ ((t γ).app (op ⦋0⦌) (ULift.up x, i)))
    {a n : X _⦋0⦌} (ha : IsKappaCompactObject.{u + 1, u, u} κ a)
    (hn : ∀ γ, IsEquivalenceEdge (equivalenceTestEdge (t γ) n))
    (g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk n) :
    ∃ s : X _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ s ∧
      (∀ γ, IsEquivalenceEdge (equivalenceTestEdge (t γ) s)) ∧
        ∃ (h : HomotopyCategory.mk a ⟶ HomotopyCategory.mk s)
          (k : HomotopyCategory.mk s ⟶ HomotopyCategory.mk n), h ≫ k = g := by
  obtain ⟨I, _, _, _, c, hc, hcomp, ⟨e⟩⟩ := exists_poset_colimitCone hX n
  have := small_nerve_poset.{u + 1, u} I
  have hI : IsKappaFiltered (nerve I) κ := isKappaFiltered_nerve_of_isCardinalFiltered I
  let p : nerve I ⟶ X := coneBase (nerve I) ≫ c
  -- The given map factors through a stage of the diagram.
  obtain ⟨g', hg'⟩ := exists_edge_of_homotopyCategory_hom (g ≫ e.inv)
  obtain ⟨k, i, ⟨σ⟩⟩ := factor_along_cone_leg c (conePoint_comp_eq_const c) g'
    (((isKappaCompactObject_iff_geometric a).1 ha).2 hI c hc)
  have hσ : homMk i ≫ homMk (legEdge (c := c) (p := p) rfl k) = g ≫ e.inv :=
    (HomotopyCategory.homMk_comp_homMk σ).trans hg'
  -- A small filtered part of the diagram through this stage on which the tests are equivalences.
  obtain ⟨U, hiU, hU, _, hUt⟩ :=
    exists_smallFilteredSubposet_inducesColimitEquivalence_of_essentiallySmall (I := I) hκτ hSharp
      hτ hΓ (fun γ ↦ (SSet.uliftFunctor.{u + 2, u + 1}).map p ▷ Δ[1] ≫ t γ)
      (fun γ v ↦ hsmall γ _ (hcomp v.1.down) v.2)
      (fun γ ↦ (inducesColimitEquivalence_iff_testEdge (ht γ) hI hc rfl).2
        ((isEquivalenceEdge_equivalenceTestEdge_congr ⟨e⟩).2 (hn γ)))
      {nerveEquiv k} (hasCardinalLT_of_finite _ _ hτ.le)
  have : Small.{u} U := small_of_injective Subtype.val_injective
  have := small_nerve_poset.{u + 1, u} U
  have hUI : IsKappaFiltered (nerve U) κ := isKappaFiltered_nerve_of_isCardinalFiltered U
  let j : nerve U ⟶ nerve I := nerveMap U.mono_coe.functor
  obtain ⟨c', hc'b, hc'⟩ := hX.1.exists_colimit hUI (j ≫ p)
  have hb : coneBase (nerve U) ≫ simplicialRightConeFunctor.map j ≫ c = j ≫ p := by
    rw [← Category.assoc]
    exact (congrArg (· ≫ c) (simplicialRightConeDiagram.naturality j).symm).trans
      (Category.assoc _ _ _)
  obtain ⟨f, hf⟩ := exists_edge_colimitConeApex hc' hc'b hb
  obtain ⟨k, rfl⟩ : ∃ k' : (nerve U) _⦋0⦌, j.app (op ⦋0⦌) k' = k :=
    ⟨nerveEquiv.symm ⟨nerveEquiv k, hiU rfl⟩, nerveEquiv.injective rfl⟩
  have hτκ : τ.IsRegular := Fact.out
  refine ⟨colimitConeApex c', ?_, fun γ ↦ ?_, homMk i ≫ homMk (legEdge hc'b k), ?_⟩
  · refine IsKappaCompactObject.of_isColimitDiagram_smallCardinal (hX.1.of_le hτκ hκτ.le)
      (hasCardinalLT_nerve_of_partialOrder hτ.le hU) c' hc' fun l ↦ ?_
    rw [hc'b]
    exact (hcomp (j.app (op ⦋0⦌) l)).of_le hτκ hκτ.le
  · refine (inducesColimitEquivalence_iff_testEdge (ht γ) hUI hc' hc'b).1 ?_
    have h := hUt γ
    unfold restrictTransformation at h
    rw [← Category.assoc, ← comp_whiskerRight, ← Functor.map_comp] at h
    exact h
  · have hapex : colimitConeApex (simplicialRightConeFunctor.map j ≫ c) = colimitConeApex c :=
      congrArg (c.app (op ⦋0⦌)) (simplicialRightConeVertex_map j)
    have hleg : (legEdge hb k).edge = (legEdge (c := c) (p := p) rfl (j.app (op ⦋0⦌) k)).edge := by
      change SSet.yonedaEquiv (coneLegMap k ≫ simplicialRightConeFunctor.map j ≫ c) =
        SSet.yonedaEquiv (coneLegMap (j.app (op ⦋0⦌) k) ≫ c)
      rw [← coneLegMap_map, Category.assoc]
    have h := SaturatedFactorization.homMk_comp_eqToHom _ _ hleg rfl
      (congrArg HomotopyCategory.mk hapex)
    rw [eqToHom_refl, Category.id_comp] at h
    refine ⟨homMk f ≫ eqToHom (congrArg HomotopyCategory.mk hapex) ≫ e.hom, ?_⟩
    rw [Category.assoc, ← Category.assoc _ (homMk f), hf, ← Category.assoc (homMk (legEdge hb k)),
      ← h]
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ e.hom) hσ).trans ((Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) e.inv_hom_id).trans (Category.comp_id g)))

end Tests

end

end HigherToposTheory
