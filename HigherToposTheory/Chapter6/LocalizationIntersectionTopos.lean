module

public import HigherToposTheory.Chapter6.CotopologicalLocalizations
public import HigherToposTheory.Chapter6.LocalizationIntersection
public import HigherToposTheory.Chapter7.LeftExactReflectionIntersections
public import HigherToposTheory.Chapter7.ColouredWellOrder
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.ReflectiveTopos
import HigherToposTheory.Chapter7.ToposFilteredColimits
import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
import Mathlib.Order.Prod.Lex.Basic
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter7.LeftExactReflections

/-!
# Intersections of accessible left exact localizations of an ∞-topos

[HTT Lemma 6.3.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=623)
(April 9, 2017, printed p. 605): for an ∞-topos `X` and a small family of accessible left exact
localization functors `Lα : X → X`, the intersection `⋂ Lα X` is an accessible left exact
localization of `X`.

The printed proof chooses a regular cardinal `κ` such that every `Lα` commutes with `κ`-filtered
colimits, builds a transfinite sequence `{Fγ}γ≤βκ` in `Fun(X, X)` with `F₀ = id`, colimits at
limit stages and `Fγ+1 = Lα ∘ Fγ` for `γ = βδ + α`, and verifies (a) and (b) for `F = Fβκ`.
The transfinite sequence is the one of `exists_isLeftExactReflection_forall`
(`Chapter7/LeftExactReflectionIntersections`), indexed by the well-ordered set
`κ ×ₗ A` of `exists_colouredWellOrder_of_small`: the colour of `(δ, α)` is `α`, and the
elements of each colour are cofinal and `κ`-filtered, which is the cofinality argument of (b).

* `IsLocalizationEndofunctor.essentialImageProperty_colimitConeApex`: the essential image of a
  localization endofunctor which commutes with `κ`-filtered colimits is closed under them
  (the last step of (b)).
* `IsLocalizationEndofunctor.exists_isLeftExactReflection`: a left exact localization
  endofunctor gives a left exact reflection onto its essential image.
* `IsLeftExactReflection.isAccessibleLeftExactLocalizationEndofunctor`: conversely, a left exact
  reflection onto a full subcategory closed under `κ`-filtered colimits gives an accessible left
  exact localization endofunctor with that essential image.
* `isColimitDiagram_comp_fullSubcategory_ι`: the inclusion of a full subcategory closed under
  `κ`-filtered colimits preserves them.
* `exists_isAccessibleLeftExactLocalizationEndofunctor_localizationIntersection`: HTT Lemma 6.3.3.4,
  including "in particular an ∞-topos". The printed proof uses that filtered colimits
  in `X` are left exact (HTT Example 7.3.4.7). For an arbitrary ambient universe this enters as
  the explicit hypothesis `HasLeftExactFilteredColimits X`, exactly the printed statement of
  Example 7.3.4.7 for `X`.
* `exists_isAccessibleLeftExactLocalizationEndofunctor_localizationIntersection_of_isInfinityTopos`:
  HTT Lemma 6.3.3.4 without that hypothesis, for an ∞-topos `X` with `IsInfinityTopos.{u, v} X` in
  any ambient universe. Example 7.3.4.7 is then `IsInfinityTopos.hasLeftExactFilteredColimits`.
* `IsAccessibleLeftExactLocalizationEndofunctor.isAccessibleLeftExactLocalization_iff`: an
  endofunctor is an accessible left exact localization endofunctor exactly when its corestriction
  to the essential image is an accessible left exact localization in the sense of
  `IsAccessibleLeftExactLocalization` (HTT Definition 6.5.2.17).
* `exists_isAccessibleLeftExactLocalization_localizationIntersection_of_isInfinityTopos`: HTT
  Lemma 6.3.3.4 with the conclusion in that form, for `X : SSet.{u + 1}`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.FunctorFilteredColimits
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### The index set of the transfinite sequence -/

/-- For every regular cardinal `κ` and every nonempty `u`-small set `β` of colours there is a small
well-ordered set `J` with a colouring `c : J → β` such that the elements of each colour (other than
the least element) are cofinal in `J` and `κ`-filtered. It is the lexicographic product `κ ×ₗ β`
for a well-ordering of `β`; this is the ordinal `βκ` of the proof of HTT Lemma 6.3.3.4. -/
theorem exists_colouredWellOrder_of_small {κ : Cardinal.{u}} (hκ : κ.IsRegular) (β : Type u)
    [Nonempty β] :
    ∃ (J : Type (max u v)) (_ : LinearOrder J) (_ : WellFoundedLT J) (_ : OrderBot J)
      (_ : Small.{u} J) (c : J → β), ∀ b,
        IsCofinal (nerveSubsetInclusion ({j | ⊥ < j ∧ c j = b} : Set J)) ∧
          IsKappaFiltered (nerve ({j | ⊥ < j ∧ c j = b} : Set J)) κ := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  have : Nonempty κ.ord.ToType := by
    rw [Ordinal.nonempty_toType_iff]
    exact fun h ↦ hκ.ne_zero (Cardinal.ord_eq_zero.1 h)
  -- a well-ordering of the colours: the initial ordinal of their cardinality
  let O := (Cardinal.mk β).ord.ToType
  have : Nonempty O := by
    rw [Ordinal.nonempty_toType_iff, ne_eq, Cardinal.ord_eq_zero]
    exact Cardinal.mk_ne_zero β
  let eβ : O ≃ β := (Cardinal.eq.1 (by simp [O])).some
  let I := ULift.{v} κ.ord.ToType
  let B := ULift.{v} O
  let J := I ×ₗ B
  have : WellFoundedLT J := inferInstance
  have : Nonempty J := inferInstance
  let : OrderBot J := WellFoundedLT.toOrderBot J
  let c : J → β := fun j ↦ eβ (ofLex j).2.down
  have key (b : β) (S : Set J) (hS : HasCardinalLT S κ) :
      ∃ j : J, (⊥ < j ∧ c j = b) ∧ ∀ i ∈ S, i ≤ j := by
    let f : S → κ.ord.ToType := fun i ↦ (ofLex i.1).1.down
    obtain ⟨a, ha⟩ : ∃ a, ∀ i, f i ≤ a :=
      ⟨IsCardinalFiltered.max f hS, fun i ↦ leOfHom (IsCardinalFiltered.toMax f hS i)⟩
    obtain ⟨a', ha'⟩ := exists_gt a
    have h (i : J) (hi : (ofLex i).1.down ≤ a) : i < toLex (ULift.up a', ULift.up (eβ.symm b)) :=
      Prod.Lex.lt_iff.2 (.inl (hi.trans_lt ha'))
    refine ⟨toLex (ULift.up a', ULift.up (eβ.symm b)), ⟨?_, eβ.apply_symm_apply b⟩,
      fun i hi ↦ (h i (ha ⟨i, hi⟩)).le⟩
    exact bot_le.trans_lt (h (toLex (ULift.up a, ULift.up (eβ.symm b))) le_rfl)
  refine ⟨J, inferInstance, inferInstance, inferInstance, ?_, c, fun b ↦
    isCofinal_and_isKappaFiltered_of_forall_exists _ hκ (key b)⟩
  exact small_of_injective (β := κ.ord.ToType × O)
    (f := fun j ↦ ((ofLex j).1.down, (ofLex j).2.down)) fun x y h ↦ by
      simp only [Prod.mk.injEq] at h
      exact ofLex.injective (Prod.ext (ULift.down_injective h.1) (ULift.down_injective h.2))

private theorem small_nerve_of_small {J : Type w} [PartialOrder J] [Small.{u} J] :
    FunctorToTypes.Small.{u} (nerve J) := fun d ↦ by
  change Small.{u} (ComposableArrows J d.unop.len)
  refine small_of_injective (f := fun x (i : Fin (d.unop.len + 1)) ↦ x.obj i) fun a b h ↦ ?_
  exact CategoryTheory.Functor.ext (fun i ↦ congrFun h i) fun _ _ _ ↦ Subsingleton.elim _ _

variable {X : SSet.{v}}

/-! ### Step (b): essential images are closed under filtered colimits -/

/-- **The last step of (b) in the proof of HTT Lemma 6.3.3.4.** Let `L` be a localization
endofunctor which commutes with `κ`-filtered colimits. Then the essential image of `L` is closed
under `κ`-filtered colimits: the cone point of a `κ`-filtered colimit diagram of objects of
`L X` lies in `L X`. -/
theorem IsLocalizationEndofunctor.essentialImageProperty_colimitConeApex [X.Quasicategory]
    {L : X ⟶ X} (hL : IsLocalizationEndofunctor L) {κ : Cardinal.{u}}
    (hκ : IsKappaContinuousOfSize L κ) {K : SSet.{v}} [FunctorToTypes.Small.{u} K]
    (hK : IsKappaFiltered K κ) (q : simplicialRightCone K ⟶ X) (hq : IsColimitDiagram q)
    (hk : ∀ k : K _⦋0⦌, essentialImageProperty L (SSet.HomotopyCategory.mk
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    essentialImageProperty L (SSet.HomotopyCategory.mk (colimitConeApex q)) := by
  have adj : IsQuasicategoryLeftAdjoint (toEssentialImage L) (essentialImageSubcategory L).ι :=
    ((localizationUnitCriterion L).out 1 2).1 hL
  let i := (essentialImageSubcategory L).ι
  let p : K ⟶ (essentialImageSubcategory L : SSet.{v}) :=
    Subcomplex.lift _ (range_le_fullSubcategory_of_vertices _ _ hk)
  have hp : p ≫ i = simplicialRightConeDiagram.app K ≫ q := Subcomplex.lift_ι _ _
  have hqL : IsColimitDiagram (q ≫ L) := hκ.preserves_colimit hK q hq
  have hc : AreHomotopic (i ≫ toEssentialImage L) (𝟙 _) :=
    adj.areHomotopic_counit (isFullyFaithful_fullSubcategory_ι _)
  have hbase : AreHomotopic (simplicialRightConeDiagram.app K ≫ q)
      (simplicialRightConeDiagram.app K ≫ q ≫ L) := by
    have h := (hc.comp_left p).comp_right i
    have hpL : p ≫ i ≫ L = simplicialRightConeDiagram.app K ≫ q ≫ L := by
      rw [← Category.assoc, hp, Category.assoc]
    simp only [Category.assoc, Category.comp_id] at h
    rw [show toEssentialImage L ≫ i = L from toEssentialImage_ι L, hpL, hp] at h
    exact h.symm
  obtain ⟨e⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base hq hqL hbase
  refine ⟨SSet.HomotopyCategory.mk (colimitConeApex q), ⟨?_⟩⟩
  have happ : colimitConeApex (q ≫ L) = L.app (op ⦋0⦌) (colimitConeApex q) := by
    have h := SSet.yonedaEquiv_comp (simplicialJoinInr K (Δ[0] : SSet.{v}) ≫ q) L
    exact h
  exact eqToIso (by rw [happ]; rfl) ≪≫ e.symm

/-! ### Left exact localizations and left exact reflections -/

/-- A left exact localization endofunctor gives a left exact reflection onto its essential
image: its unit, curried to an edge of `Fun(X, X)` from the identity. -/
theorem IsLocalizationEndofunctor.exists_isLeftExactReflection [X.Quasicategory] {L : X ⟶ X}
    (hL : IsLocalizationEndofunctor L) (hlex : IsLeftExact L) :
    ∃ η : (Δ[1] : SSet.{v}) ⟶ (ihom X).obj X,
      IsLeftExactReflection (essentialImageProperty L) η := by
  obtain ⟨η, hη⟩ := ((localizationUnitCriterion L).out 1 3).1 hL
  obtain ⟨h₀, h₁⟩ := δ_curry η.h η.h₀ η.h₁
  refine ⟨curry η.h, h₀, ?_, fun x ↦ ?_⟩
  · rw [h₁, functorOfPoint_pointOfFunctor]
    exact hlex
  · rw [evalAtVertex_curry]
    have h := η.isLocalizationMorphism_app hη x
    rwa [LocalizationUnit.app, simplicialHomotopy_component_yoneda] at h

/-- The unit of a left exact reflection, as a transformation from the identity to the reflector. -/
private theorem IsLeftExactReflection.exists_localizationUnit
    {P : ObjectProperty X.HomotopyCategory} {θ : (Δ[1] : SSet.{v}) ⟶ (ihom X).obj X}
    (hθ : IsLeftExactReflection P θ) :
    ∃ η : LocalizationUnit (functorOfPoint (stdSimplex.δ (0 : Fin 2) ≫ θ)),
      ∀ x, SSet.yonedaEquiv.symm (η.app x).edge = θ ≫ evalAtVertex x X := by
  obtain ⟨e₀, e₁⟩ := δ_curry (uncurry θ) rfl rfl
  rw [curry_uncurry] at e₀ e₁
  have h₀ : ι₀ ≫ uncurry θ = 𝟙 X := by
    rw [← functorOfPoint_pointOfFunctor (ι₀ ≫ uncurry θ), ← e₀, hθ.source_eq,
      functorOfPoint_pointOfFunctor]
  have h₁ : ι₁ ≫ uncurry θ = functorOfPoint (stdSimplex.δ (0 : Fin 2) ≫ θ) := by
    rw [← functorOfPoint_pointOfFunctor (ι₁ ≫ uncurry θ), ← e₁]
  let η : LocalizationUnit (functorOfPoint (stdSimplex.δ (0 : Fin 2) ≫ θ)) :=
    simplicialHomotopyOfCylinder (uncurry θ) h₀ h₁
  refine ⟨η, fun x ↦ ?_⟩
  rw [LocalizationUnit.app, simplicialHomotopy_component_yoneda]
  have h := evalAtVertex_curry (uncurry θ) x
  rw [curry_uncurry] at h
  exact h.symm

private theorem simplicialRightCone_vertex_cases' {K : SSet.{v}}
    (z : (simplicialRightCone K) _⦋0⦌) :
    (∃ k : K _⦋0⦌, (simplicialRightConeDiagram.app K).app (op ⦋0⦌) k = z) ∨
      z = simplicialRightConeVertex K := by
  rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{v}) z with ⟨k, rfl⟩ | ⟨a, rfl⟩
  · exact Or.inl ⟨k, rfl⟩
  · right
    have ha : (SSet.const a : (Δ[0] : SSet.{v}) ⟶ Δ[0]) = 𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have h := congrArg (fun u : (Δ[0] : SSet.{v}) ⟶ Δ[0] ↦
      SSet.yonedaEquiv (u ≫ simplicialRightConePoint.app K)) ha
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Category.id_comp] at h
    exact h

/-- Let `R` be a full subcategory of `X` closed under `κ`-filtered colimits, where `X` has small
colimits. Then the inclusion of `R` preserves `κ`-filtered colimits. -/
theorem isColimitDiagram_comp_fullSubcategory_ι [X.Quasicategory]
    {R : ObjectProperty X.HomotopyCategory} (hC : PresheafAmbient.AdmitsSmallColimits.{u} X)
    {κ : Cardinal.{u}}
    (hR : ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
      ∀ q : simplicialRightCone K ⟶ X, IsColimitDiagram q →
        (∀ k : K _⦋0⦌, R (SSet.HomotopyCategory.mk
          ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) →
        R (SSet.HomotopyCategory.mk (colimitConeApex q)))
    {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ (fullSubcategory X R : SSet.{v})) (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ (fullSubcategory X R).ι) := by
  let i := (fullSubcategory X R).ι
  obtain ⟨r, hr, hrc⟩ := hC (K := K) (simplicialRightConeDiagram.app K ≫ c ≫ i)
  have hbaseR (k : K _⦋0⦌) : R (SSet.HomotopyCategory.mk
      ((simplicialRightConeDiagram.app K ≫ r).app (op ⦋0⦌) k)) := by
    rw [hr]
    exact (mem_fullSubcategory_obj_zero _ _).1
      ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k).property
  have hmem (z : (simplicialRightCone K) _⦋0⦌) :
      R (SSet.HomotopyCategory.mk (r.app (op ⦋0⦌) z)) := by
    rcases simplicialRightCone_vertex_cases' z with ⟨k, rfl⟩ | rfl
    · exact hbaseR k
    · have h := hR hK r hrc hbaseR
      rw [simplicialRightConeVertex, ← SSet.yonedaEquiv_comp]
      exact h
  let r' : simplicialRightCone K ⟶ (fullSubcategory X R : SSet.{v}) :=
    Subcomplex.lift r (range_le_fullSubcategory_of_vertices R r hmem)
  have hr'ι : r' ≫ i = r := Subcomplex.lift_ι _ _
  have hr'c : IsColimitDiagram (r' ≫ i) := hr'ι ▸ hrc
  have hr' : IsColimitDiagram r' := isColimitDiagram_of_fullSubcategory R r' hr'c
  have hbase : simplicialRightConeDiagram.app K ≫ c =
      simplicialRightConeDiagram.app K ≫ r' := by
    rw [← cancel_mono i]
    simp only [Category.assoc]
    rw [hr'ι, hr]
  exact isColimitDiagram_comp_of_base_eq i hbase hc hr' hr'c

/-- **A left exact reflection gives an accessible left exact localization.** Let `X` have small
colimits and finite limits, and let `θ` be a left exact reflection onto a replete full
subcategory `R` which is closed under `κ`-filtered colimits. Then the reflector is an accessible
left exact localization endofunctor with essential image `R`. -/
theorem IsLeftExactReflection.isAccessibleLeftExactLocalizationEndofunctor [X.Quasicategory]
    {R : ObjectProperty X.HomotopyCategory} [R.IsClosedUnderIsomorphisms]
    {θ : (Δ[1] : SSet.{v}) ⟶ (ihom X).obj X} (hθ : IsLeftExactReflection R θ)
    (hfin : AdmitsFiniteColimits X.op) (hC : PresheafAmbient.AdmitsSmallColimits.{u} X)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hR : ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
      ∀ q : simplicialRightCone K ⟶ X, IsColimitDiagram q →
        (∀ k : K _⦋0⦌, R (SSet.HomotopyCategory.mk
          ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) →
        R (SSet.HomotopyCategory.mk (colimitConeApex q))) :
    IsAccessibleLeftExactLocalizationEndofunctor.{u}
        (functorOfPoint (stdSimplex.δ (0 : Fin 2) ≫ θ)) ∧
      essentialImageProperty (functorOfPoint (stdSimplex.δ (0 : Fin 2) ≫ θ)) = R := by
  obtain ⟨η, hη⟩ := hθ.exists_localizationUnit
  obtain ⟨hF, hEq⟩ := isLocalizationEndofunctor_of_isLocalizationMorphism (P := R) η
    fun x ↦ (hη x).symm ▸ hθ.isLocalizationMorphism x
  refine ⟨⟨hF, hθ.isLeftExact, κ, inferInstance, inferInstance, hκ, fun _ d ↦ hC d,
    fun {K} _ hK c hc ↦ ?_⟩, hEq⟩
  obtain ⟨L', adj, -, hL'⟩ := hθ.exists_leftAdjoint hfin
  have h := isColimitDiagram_comp_fullSubcategory_ι hC hR hK (c ≫ L')
    (adj.isColimitDiagram_comp c hc)
  have e : c ≫ functorOfPoint (stdSimplex.δ (0 : Fin 2) ≫ θ) =
      (c ≫ L') ≫ (fullSubcategory X R).ι := by
    rw [← hL', Category.assoc]
  exact (congrArg IsColimitDiagram e).mpr h

/-! ### HTT Lemma 6.3.3.4 -/

/-- The identity is a localization endofunctor. -/
theorem isLocalizationEndofunctor_id [X.Quasicategory] : IsLocalizationEndofunctor (𝟙 X) :=
  ⟨X, inferInstance, 𝟙 X, 𝟙 X,
    isQuasicategoryLeftAdjoint_of_areHomotopic_id ⟨Iso.refl _⟩ ⟨Iso.refl _⟩,
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.id X)).1,
    NaturallyEquivalent.refl _⟩

/-- The identity of an ∞-category with small colimits is an accessible left exact
localization. -/
theorem isAccessibleLeftExactLocalizationEndofunctor_id [X.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{u} X) :
    IsAccessibleLeftExactLocalizationEndofunctor.{u} (𝟙 X) :=
  ⟨isLocalizationEndofunctor_id,
    isLeftExact_of_isCategoricalEquivalence (SimplicialMap.IsCategoricalEquivalence.id X),
    Cardinal.aleph0, inferInstance, inferInstance, Cardinal.isRegular_aleph0,
    fun _ d ↦ hC d, fun _ c hc ↦ (congrArg IsColimitDiagram (Category.comp_id c)).mpr hc⟩

/-- The identity is a left exact reflection onto all objects. -/
private theorem exists_isLeftExactReflection_id [X.Quasicategory] :
    ∃ η : (Δ[1] : SSet.{v}) ⟶ (ihom X).obj X,
      IsLeftExactReflection (essentialImageProperty (𝟙 X)) η :=
  isLocalizationEndofunctor_id.exists_isLeftExactReflection
    (isLeftExact_of_isCategoricalEquivalence (SimplicialMap.IsCategoricalEquivalence.id X))

/-- Every object lies in the essential image of the identity. -/
theorem essentialImageProperty_id (y : X.HomotopyCategory) :
    essentialImageProperty (𝟙 X) y :=
  ⟨y, ⟨eqToIso (by
    induction y using SSet.HomotopyCategory.rec with
    | mk x => rfl)⟩⟩

/-- **HTT Lemma 6.3.3.4.** Let `X` be an ∞-topos and `{Lα}α∈A` a small family of accessible left
exact localization functors `X → X`. Then `⋂ Lα X` is an accessible left exact localization of
`X`: there is an accessible left exact localization endofunctor `F` of `X` with essential image
`⋂ Lα X`. In particular, the full subcategory `⋂ Lα X` is an ∞-topos.

The printed proof uses that filtered colimits in `X` are left exact (HTT Example 7.3.4.7); this
enters as the hypothesis `hlex`. -/
theorem exists_isAccessibleLeftExactLocalizationEndofunctor_localizationIntersection
    {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X)
    (hlex : HasLeftExactFilteredColimits.{max (u + 1) v, u} X)
    {A : Type u} (L : A → (X ⟶ X))
    (hL : ∀ a, IsAccessibleLeftExactLocalizationEndofunctor.{u} (L a)) :
    ∃ F : X ⟶ X, IsAccessibleLeftExactLocalizationEndofunctor.{u} F ∧
      essentialImageProperty F = localizationIntersection L ∧
      IsInfinityTopos.{u, v}
        (fullSubcategory X (localizationIntersection L) : SSet.{max (u + 1) v}) := by
  let : X.Quasicategory := hX.quasicategory_ambient
  obtain ⟨C, hCq, L₀, R₀, adj₀, hR₀, hL₀, κ₀, hκ₀⟩ := id hX
  choose κa hκa using fun a ↦ (hL a).2.2
  -- a regular cardinal `κ` such that every `Lα` commutes with `κ`-filtered colimits
  let κ : Cardinal.{u} := Order.succ (max Cardinal.aleph0 (max κ₀ (⨆ a, κa a)))
  have hκ : κ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hle₀ : κ₀ ≤ κ := (le_max_left _ _).trans ((le_max_right _ _).trans (Order.le_succ _))
  have hle (a : A) : κa a ≤ κ :=
    (le_ciSup (Cardinal.bddAbove_of_small (s := Set.range κa)) a).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (Order.le_succ _)))
  -- the colours: the identity and the `Lα`
  let P : Option A → ObjectProperty X.HomotopyCategory := fun b ↦
    match b with
    | none => essentialImageProperty (𝟙 X)
    | some a => essentialImageProperty (L a)
  have hP : ∀ b, ∃ η, IsLeftExactReflection (P b) η := by
    rintro (_ | a)
    · exact exists_isLeftExactReflection_id
    · exact (hL a).1.exists_isLeftExactReflection (hL a).2.1
  choose η hη using hP
  have hclosed (b : Option A) {K : SSet.{max (u + 1) v}} [FunctorToTypes.Small.{u} K]
      (hK : IsKappaFiltered K κ) (q : simplicialRightCone K ⟶ X) (hq : IsColimitDiagram q)
      (hk : ∀ k : K _⦋0⦌, P b (SSet.HomotopyCategory.mk
        ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
      P b (SSet.HomotopyCategory.mk (colimitConeApex q)) := by
    cases b with
    | none => exact essentialImageProperty_id _
    | some a =>
      exact (hL a).1.essentialImageProperty_colimitConeApex (hκa a)
        (hK.of_le (hκa a).isRegular (hle a)) q hq hk
  -- the transfinite sequence: colour `(δ, α) ∈ κ ×ₗ A` applies `Lα`
  obtain ⟨J, _, _, _, _, c, hc⟩ :=
    exists_colouredWellOrder_of_small.{u, max (u + 1) v} hκ (Option A)
  have : FunctorToTypes.Small.{u} (nerve J) := small_nerve_of_small
  obtain ⟨θ, hθ⟩ := exists_isLeftExactReflection_forall P hη hX.admitsSmallColimits
    hX.admitsFiniteColimits_op hlex hclosed c (fun b ↦ (hc b).1) fun b ↦ (hc b).2
  have hR : (fun x ↦ ∀ b, P b x) = localizationIntersection L := by
    funext y
    apply propext
    refine ⟨fun h a ↦ h (some a), fun h b ↦ ?_⟩
    cases b with
    | none => exact essentialImageProperty_id _
    | some a => exact h a
  rw [hR] at hθ
  have hclosedR {K : SSet.{max (u + 1) v}} [FunctorToTypes.Small.{u} K]
      (hK : IsKappaFiltered K κ) (q : simplicialRightCone K ⟶ X) (hq : IsColimitDiagram q)
      (hk : ∀ k : K _⦋0⦌, localizationIntersection L (SSet.HomotopyCategory.mk
        ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
      localizationIntersection L (SSet.HomotopyCategory.mk (colimitConeApex q)) := fun a ↦
    hclosed (some a) hK q hq fun k ↦ hk k a
  obtain ⟨hF, hFR⟩ := hθ.isAccessibleLeftExactLocalizationEndofunctor hX.admitsFiniteColimits_op
    hX.admitsSmallColimits hκ hclosedR
  refine ⟨_, hF, hFR, ?_⟩
  -- in particular an ∞-topos: compose the presentation of `X` with the reflection
  obtain ⟨L', adj, hL', -⟩ := hθ.exists_leftAdjoint hX.admitsFiniteColimits_op
  let : C.Quasicategory := hCq
  let : (PresheafAmbient.presheaves.{u, v} C).Quasicategory := hκ₀.sourceQuasicategory
  let i := (fullSubcategory X (localizationIntersection L)).ι
  refine isInfinityTopos_of_presheafEquivalence (categoricalEquivalences.id_mem _)
    (isQuasicategoryLeftAdjoint_comp L₀ L' R₀ i adj₀ adj)
    (SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_fullSubcategory_ι _) hR₀)
    (IsKappaLeftExact.comp hL₀ hL') hκ
    fun {K} _ hK c hc ↦ ?_
  have h₁ := isColimitDiagram_comp_fullSubcategory_ι hX.admitsSmallColimits hclosedR hK c hc
  have h₂ := adj₀.isColimitDiagram_comp_right hR₀ (fun d ↦ admitsSmallColimits_presheaves C d)
    (fun c' hc' ↦ hκ₀.preserves_colimit (hK.of_le hκ₀.isRegular hle₀) c' hc') (c ≫ i) h₁
  exact (congrArg IsColimitDiagram (Category.assoc c i R₀)).mp h₂

/-- **HTT Lemma 6.3.3.4.** Let `X` be an ∞-topos and `{Lα}` a small family of accessible left
exact localization endofunctors of `X`. Then the intersection `⋂ Lα X` is the essential image of
an accessible left exact localization of `X`, and it is an ∞-topos. Filtered colimits in `X` are
left exact by HTT Example 7.3.4.7 (`IsInfinityTopos.hasLeftExactFilteredColimits`). -/
theorem exists_isAccessibleLeftExactLocalizationEndofunctor_localizationIntersection_of_isInfinityTopos
    {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X)
    {A : Type u} (L : A → (X ⟶ X))
    (hL : ∀ a, IsAccessibleLeftExactLocalizationEndofunctor.{u} (L a)) :
    ∃ F : X ⟶ X, IsAccessibleLeftExactLocalizationEndofunctor.{u} F ∧
      essentialImageProperty F = localizationIntersection L ∧
      IsInfinityTopos.{u, v}
        (fullSubcategory X (localizationIntersection L) : SSet.{max (u + 1) v}) :=
  exists_isAccessibleLeftExactLocalizationEndofunctor_localizationIntersection hX
    hX.hasLeftExactFilteredColimits L hL

/-- **Comparison with HTT Definition 6.5.2.17.** In a quasicategory with finite limits, an
endofunctor `E` is an accessible left exact localization endofunctor if and only if its
corestriction to its essential image is an accessible left exact localization of `X` onto that
full subcategory, in the sense of `IsAccessibleLeftExactLocalization`. -/
theorem IsAccessibleLeftExactLocalizationEndofunctor.isAccessibleLeftExactLocalization_iff
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : AdmitsFiniteColimits X.op) (E : X ⟶ X) :
    IsAccessibleLeftExactLocalizationEndofunctor.{u} E ↔
      IsAccessibleLeftExactLocalization (essentialImageProperty E) (toEssentialImage E) := by
  let : (essentialImageSubcategory E : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hG : SimplicialMap.IsFullyFaithful (essentialImageSubcategory E).ι :=
    isFullyFaithful_fullSubcategory_ι _
  constructor
  · rintro ⟨hE, hlex, κ, hκ⟩
    refine ⟨((localizationUnitCriterion E).out 1 2).1 hE, ?_, κ, by rwa [toEssentialImage_ι]⟩
    apply (isLeftExact_iff_preservesFiniteLimitDiagrams hX _).2
    intro K hK q hq
    apply isLimitDiagram_of_fullyFaithful hG
    rw [Category.assoc, toEssentialImage_ι]
    exact (isLeftExact_iff_preservesFiniteLimitDiagrams hX E).1 hlex K q hq
  · rintro ⟨hAdj, hlex, κ, hκ⟩
    refine ⟨((localizationUnitCriterion E).out 1 2).2 hAdj, ?_, κ, by
      rwa [toEssentialImage_ι] at hκ⟩
    apply (isLeftExact_iff_preservesFiniteLimitDiagrams hX E).2
    intro K hK q hq
    rw [← toEssentialImage_ι E, ← Category.assoc]
    exact hAdj.isLimitDiagram_comp _
      ((isLeftExact_iff_preservesFiniteLimitDiagrams hX _).1 hlex K q hq)

/-- **HTT Lemma 6.3.3.4, in the form of HTT Definition 6.5.2.17.** Let `X` be an ∞-topos and
`{Lα}` a small family of accessible left exact localization endofunctors of `X`. Then the full
subcategory `⋂ Lα X` is an accessible left exact localization of `X`
(`IsAccessibleLeftExactLocalization`), and it is an ∞-topos. -/
theorem exists_isAccessibleLeftExactLocalization_localizationIntersection_of_isInfinityTopos
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {A : Type u} (L : A → (X ⟶ X))
    (hL : ∀ a, IsAccessibleLeftExactLocalizationEndofunctor.{u} (L a)) :
    ∃ R : X ⟶ (fullSubcategory X (localizationIntersection L) : SSet.{u + 1}),
      IsAccessibleLeftExactLocalization (localizationIntersection L) R ∧
      IsInfinityTopos.{u, u + 1}
        (fullSubcategory X (localizationIntersection L) : SSet.{u + 1}) := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨F, hF, hEq, hT⟩ :=
    exists_isAccessibleLeftExactLocalizationEndofunctor_localizationIntersection_of_isInfinityTopos
      hX L hL
  have h := (IsAccessibleLeftExactLocalizationEndofunctor.isAccessibleLeftExactLocalization_iff
    hX.admitsFiniteColimits_op F).1 hF
  have key : ∀ P, essentialImageProperty F = P →
      ∃ R : X ⟶ (fullSubcategory X P : SSet.{u + 1}), IsAccessibleLeftExactLocalization P R := by
    rintro _ rfl
    exact ⟨_, h⟩
  obtain ⟨R, hR⟩ := key _ hEq
  exact ⟨R, hR, hT⟩

end

end HigherToposTheory
