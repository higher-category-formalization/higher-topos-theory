module

public import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
public import HigherToposTheory.Chapter5.ColimitDiagramRestriction
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
public import HigherToposTheory.Chapter7.SmallColimitsLeftExact

import all HigherToposTheory.Chapter5.ColimitDiagramRestriction
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter5.SmallLimitsOpposite
import HigherToposTheory.Chapter6.LeftExactLocalizations.LimitComparisonTransport
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Filtered colimits in left exact localizations

[HTT Example 7.3.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=787),
April 9, 2017, printed p. 769. The reflector acts on the ambient colimit
family pulled back along the inclusion on functor quasicategories. Extending
the counit over this family gives a section on the original localized
diagrams and a natural equivalence at their cone points. Pointwise limits
and limit preservation by the right adjoint and by the two left exact maps
then give preservation of the specified finite limit cones.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

open EquivalenceCylinderBoundaryReduction

noncomputable section

private theorem extend_counit {A B C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {L : C ⟶ D} {G : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G) (i : A ⟶ B) [Mono i]
    (p : A ⟶ D) (q : B ⟶ C) (hq : i ≫ q = p ≫ G) :
    ∃ H : B ⊗ (Δ[1] : SSet.{u}) ⟶ D, IsEquivalenceCylinder H ∧
      ι₀ ≫ H = q ≫ L ∧ i ≫ ι₁ ≫ H = p := by
  let : D.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj.op
  let ε := (p ▷ (Δ[1] : SSet.{u})) ≫ η.opCounit.h
  have hε : IsEquivalenceCylinder ε := η.isEquivalenceCylinder_whisker_opCounit hη hG p
  have h₀ : ι₀ ≫ ε = i ≫ (q ≫ L) := by
    dsimp only [ε]
    rw [SSet.ι₀_comp_assoc, η.opCounit.h₀, ← Category.assoc, ← hq, Category.assoc]
  obtain ⟨H, hH₀, hHi, hH⟩ := exists_equivalenceCylinder_extension_of_mono i (q ≫ L) ε h₀
    ((isIso_homMk_iff_nonempty_invStruct _).1 hε)
  refine ⟨H, (isIso_homMk_iff_nonempty_invStruct _).2 hH, hH₀, ?_⟩
  rw [← SSet.ι₁_comp_assoc, hHi]
  dsimp only [ε]
  rw [SSet.ι₁_comp_assoc, η.opCounit.h₁, Category.comp_id]

/-- A reflective subcategory with a left exact reflector inherits finite limits. -/
theorem IsQuasicategoryLeftAdjoint.admitsFiniteColimits_op_of_reflective {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {G : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (hL : IsLeftExact L) (hC : AdmitsFiniteColimits C.op) :
    AdmitsFiniteColimits D.op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨q, hq, hlim⟩ := hAdj.exists_isLimitDiagram_of_leftExact hG hL p
    (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC K _)
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem limitDiagram_postcomp_rightAdjoint {I K C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] [K.Finite] {L : C ⟶ D} {G : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hC : AdmitsFiniteColimits C.op)
    (hD : AdmitsFiniteColimits D.op)
    (q : simplicialLeftCone K ⟶ (ihom I).obj D) (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ (ihom I).map G) := by
  apply (FunctorFilteredColimits.isFiniteLimitDiagram_functor_iff hC _).2
  intro s
  rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
  exact hAdj.isLimitDiagram_comp _ ((FunctorFilteredColimits.isFiniteLimitDiagram_functor_iff hD q).1 hq s)

private theorem equivalenceCylinder_precomp {A B D : SSet.{u}} [D.Quasicategory]
    (i : A ⟶ B) {H : B ⊗ (Δ[1] : SSet.{u}) ⟶ D} (h : IsEquivalenceCylinder H) :
    IsEquivalenceCylinder ((i ▷ (Δ[1] : SSet.{u})) ≫ H) := by
  apply (isEquivalenceCylinder_iff _).2
  intro a
  rw [cylinderEdge_whiskerRight]
  exact (isEquivalenceCylinder_iff H).1 h _

private theorem leftExact_of_equivalenceCylinder {A D : SSet.{u}} [D.Quasicategory]
    (hA : AdmitsFiniteColimits A.op) {H : A ⊗ (Δ[1] : SSet.{u}) ⟶ D}
    [A.Quasicategory] (hH : IsEquivalenceCylinder H) (h₀ : IsLeftExact (ι₀ ≫ H)) :
    IsLeftExact (ι₁ ≫ H) := by
  apply (isLeftExact_iff_preservesFiniteLimitDiagrams hA _).2
  intro K hK q hq
  have he₀ : IsLimitDiagram (ι₀ ≫ ((q ▷ (Δ[1] : SSet.{u})) ≫ H)) := by
    rw [SSet.ι₀_comp_assoc]
    exact (isLeftExact_iff_preservesFiniteLimitDiagrams hA _).1 h₀ K q hq
  have he₁ := (isLimitDiagram_iff_of_equivalenceCylinder _ (equivalenceCylinder_precomp q hH)).1 he₀
  rwa [SSet.ι₁_comp_assoc] at he₁

set_option backward.isDefEq.respectTransparency false in
private theorem coneFamily_vertex {A F C : SSet.{u}} (k : F ⟶ (ihom A).obj C)
    (v : F _⦋0⦌) :
    functorSimplicialSetVertexEquiv A C (k.app (op ⦋0⦌) v) =
      lift (𝟙 A) (SSet.const v) ≫ uncurry k := by
  rw [functorVertex_eq_simplex]
  change _ ≫ uncurry (SSet.yonedaEquiv.symm (k.app (op ⦋0⦌) v)) = _
  rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, ← Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem uncurry_section_base {I C : SSet.{u}}
    (s : functorSimplicialSet I C ⟶ (colimitDiagrams I C : SSet.{u}))
    (hs : s ≫ colimitDiagramRestriction I C = 𝟙 _) :
    (simplicialRightConeDiagram.app I ▷ functorSimplicialSet I C) ≫
      uncurry (s ≫ (colimitDiagrams I C).ι) = (ihom.ev I).app C := by
  have hs' : (s ≫ (colimitDiagrams I C).ι) ≫
      (pre (simplicialRightConeDiagram.app I)).app C = 𝟙 _ := by
    rw [Category.assoc]
    exact hs
  have h := congrArg (fun f : (ihom I).obj C ⟶ (ihom I).obj C ↦ uncurry f) hs'
  rw [uncurry_pre_app] at h
  exact h.trans (uncurry_id_eq_ev I C)

private theorem apexInclusion_natural {I X Y : SSet.{u}} (f : X ⟶ Y) :
    colimitDiagramApexInclusion I X ≫ HigherToposTheory.simplicialJoin I Δ[0] ◁ f =
      f ≫ colimitDiagramApexInclusion I Y := by
  rw [colimitDiagramApexInclusion, colimitDiagramApexInclusion, lift_whiskerLeft, comp_lift,
    Category.id_comp, Category.comp_id, ← Category.assoc]
  exact congrArg (fun g ↦ lift (g ≫ HigherToposTheory.simplicialJoinInr I Δ[0]) f)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem uncurry_section_apex {I C : SSet.{u}}
    (s : functorSimplicialSet I C ⟶ (colimitDiagrams I C : SSet.{u})) :
    colimitDiagramApexInclusion I (functorSimplicialSet I C) ≫
      uncurry (s ≫ (colimitDiagrams I C).ι) = colimitFunctorFromSection s := by
  rw [uncurry_eq, ← Category.assoc, apexInclusion_natural]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem exists_colimitSection_of_family {I C : SSet.{u}}
    (Q : simplicialRightCone I ⊗ functorSimplicialSet I C ⟶ C)
    (hQ : (simplicialRightConeDiagram.app I ▷ functorSimplicialSet I C) ≫ Q =
      (ihom.ev I).app C)
    (hCol : ∀ v : (functorSimplicialSet I C) _⦋0⦌,
      IsColimitDiagram (K := I) (lift (𝟙 _) (SSet.const v) ≫ Q)) :
    ∃ s : functorSimplicialSet I C ⟶ (colimitDiagrams I C : SSet.{u}),
      s ≫ colimitDiagramRestriction I C = 𝟙 _ ∧
      colimitFunctorFromSection s = colimitDiagramApexInclusion I (functorSimplicialSet I C) ≫ Q := by
  let P := colimitDiagrams I C
  have hr : SSet.Subcomplex.range (curry Q) ≤ P := by
    intro n x hx
    obtain ⟨y, rfl⟩ := hx
    apply (mem_colimitDiagrams _).2
    intro v
    have h := NatTrans.naturality_apply (curry Q) v.op y
    change IsColimitDiagram (K := I) (functorSimplicialSetVertexEquiv _ _
      (((ihom (simplicialRightCone I)).obj C).map v.op ((curry Q).app n y)))
    rw [← h]
    have hx := coneFamily_vertex (curry Q : functorSimplicialSet I C ⟶
      (ihom (simplicialRightCone I)).obj C) ((functorSimplicialSet I C).map v.op y)
    rw [uncurry_curry] at hx
    exact hx.symm ▸ hCol _
  let s := SSet.Subcomplex.lift (curry Q) hr
  have hs : s ≫ P.ι = curry Q := SSet.Subcomplex.lift_ι _ _
  refine ⟨s, ?_, ?_⟩
  · apply uncurry_injective
    rw [colimitDiagramRestriction, ← Category.assoc]
    change uncurry ((s ≫ P.ι) ≫ (pre (simplicialRightConeDiagram.app I)).app C) = _
    rw [hs, uncurry_pre_app, uncurry_curry]
    exact hQ.trans (uncurry_id_eq_ev I C).symm
  · rw [← uncurry_section_apex, show s ≫ (colimitDiagrams I C).ι = curry Q from hs, uncurry_curry]

set_option backward.isDefEq.respectTransparency false in
private theorem coneFamily_restrict_parameter {A F F' C : SSet.{u}} (Q : A ⊗ F ⟶ C)
    (j : F' ⟶ F) (v : F' _⦋0⦌) :
    lift (𝟙 A) (SSet.const v) ≫ A ◁ j ≫ Q =
      lift (𝟙 A) (SSet.const (j.app (op ⦋0⦌) v)) ≫ Q := by
  rw [← Category.assoc, lift_whiskerLeft, SSet.const_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem localization_colimit_family {I C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {L : C ⟶ D} {G : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (s : functorSimplicialSet I C ⟶ (colimitDiagrams I C : SSet.{u}))
    (hs : s ≫ colimitDiagramRestriction I C = 𝟙 _) :
    ∃ t : functorSimplicialSet I D ⟶ (colimitDiagrams I D : SSet.{u}),
      t ≫ colimitDiagramRestriction I D = 𝟙 _ ∧
      ∃ H : functorSimplicialSet I D ⊗ (Δ[1] : SSet.{u}) ⟶ D, IsEquivalenceCylinder H ∧
        ι₀ ≫ H = (ihom I).map G ≫ colimitFunctorFromSection s ≫ L ∧
        ι₁ ≫ H = colimitFunctorFromSection t := by
  let F := functorSimplicialSet I D
  let j : F ⟶ functorSimplicialSet I C := (ihom I).map G
  let A := HigherToposTheory.simplicialJoin I (Δ[0] : SSet.{u})
  let b : I ⟶ A := simplicialRightConeDiagram.app I
  let Q := uncurry (s ≫ (colimitDiagrams I C).ι)
  let B := A ◁ j ≫ Q
  let i := b ▷ F
  let : Mono b := mono_rightConeInclusion I
  let : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    rintro ⟨x, a⟩ ⟨y, a'⟩ h
    change (b.app d x, a) = (b.app d y, a') at h
    exact Prod.ext ((mono_iff_injective (b.app d)).1 inferInstance (Prod.mk.inj h).1)
      (Prod.mk.inj h).2
  have hbase : i ≫ B = (ihom.ev I).app D ≫ G := by
    dsimp only [i, B]
    rw [← Category.assoc, ← whisker_exchange b j, Category.assoc]
    change I ◁ j ≫ (b ▷ functorSimplicialSet I C) ≫ Q = _
    rw [uncurry_section_base s hs]
    exact (ihom.ev I).naturality G
  obtain ⟨E, hE, h₀, h₁⟩ := extend_counit hAdj hG i ((ihom.ev I).app D) B hbase
  have hCol (v : F _⦋0⦌) : IsColimitDiagram (K := I) (lift (𝟙 A) (SSet.const v) ≫ ι₁ ≫ E) := by
    let k : A ⟶ A ⊗ F := lift (𝟙 A) (SSet.const v)
    have hi : IsColimitDiagram (K := I) (k ≫ B) := by
      rw [show k ≫ B = _ from coneFamily_restrict_parameter Q j v, ← coneFamily_vertex]
      exact (mem_colimitDiagrams_vertex _).1 (s.app (op ⦋0⦌) (j.app (op ⦋0⦌) v)).property
    have hstart : IsColimitDiagram (K := I) (ι₀ ≫ ((k ▷ (Δ[1] : SSet.{u})) ≫ E)) := by
      rw [SSet.ι₀_comp_assoc, h₀, ← Category.assoc]
      exact hAdj.isColimitDiagram_comp _ hi
    have hEnd := (colimitDiagram_iff_of_equivalenceCylinder _
      (equivalenceCylinder_precomp k hE)).1 hstart
    rwa [SSet.ι₁_comp_assoc] at hEnd
  obtain ⟨t, ht, hApex⟩ := exists_colimitSection_of_family (ι₁ ≫ E) h₁ hCol
  let a := colimitDiagramApexInclusion I F
  refine ⟨t, ht, (a ▷ (Δ[1] : SSet.{u})) ≫ E,
    equivalenceCylinder_precomp a hE, ?_, ?_⟩
  · rw [SSet.ι₀_comp_assoc, h₀]
    change a ≫ A ◁ j ≫ Q ≫ L = _
    rw [← Category.assoc a, show a ≫ A ◁ j = _ from apexInclusion_natural (I := I) j,
      Category.assoc, ← Category.assoc _ Q]
    exact congrArg (fun f ↦ j ≫ f ≫ L) (uncurry_section_apex s)
  · rw [SSet.ι₁_comp_assoc]
    exact hApex.symm

set_option backward.isDefEq.respectTransparency false in
/-- Let `L ⊣ G` with `G : D ⟶ C` fully faithful and `L` left exact, where `C` has finite
limits. A left exact colimit section of shape `I` in `C` gives one in `D`. Its colimit
functor is naturally equivalent to postcomposition with `G`, followed by the ambient colimit
functor and by `L`. This is the argument of HTT Example 7.3.4.6 for an arbitrary
reflective left exact localization, without passing through the essential image. -/
theorem IsQuasicategoryLeftAdjoint.leftExactColimitSection_of_reflective {I C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {G : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (hL : IsLeftExact L) (hC : AdmitsFiniteColimits C.op)
    (s : functorSimplicialSet I C ⟶ (colimitDiagrams I C : SSet.{u}))
    (hs : s ≫ colimitDiagramRestriction I C = 𝟙 _)
    (hColim : IsLeftExact (colimitFunctorFromSection s)) :
    ∃ t : functorSimplicialSet I D ⟶ (colimitDiagrams I D : SSet.{u}),
      t ≫ colimitDiagramRestriction I D = 𝟙 _ ∧ IsLeftExact (colimitFunctorFromSection t) ∧
      ∃ H : functorSimplicialSet I D ⊗ (Δ[1] : SSet.{u}) ⟶ D, IsEquivalenceCylinder H ∧
        ι₀ ≫ H = (ihom I).map G ≫ colimitFunctorFromSection s ≫ L ∧
        ι₁ ≫ H = colimitFunctorFromSection t := by
  let : (functorSimplicialSet I D).Quasicategory := functorSimplicialSet_quasicategory I D
  have hD := hAdj.admitsFiniteColimits_op_of_reflective hG hL hC
  have hFun := FunctorFilteredColimits.admitsFiniteLimits_functor I D hD
  obtain ⟨t, ht, H, hH, h₀, h₁⟩ := localization_colimit_family hAdj hG s hs
  refine ⟨t, ht, ?_, H, hH, h₀, h₁⟩
  rw [← h₁]
  apply leftExact_of_equivalenceCylinder hFun hH
  rw [h₀]
  apply (isLeftExact_iff_preservesFiniteLimitDiagrams hFun _).2
  intro K hK q hq
  rw [← Category.assoc q, ← Category.assoc]
  have hqG := limitDiagram_postcomp_rightAdjoint hAdj hC hD q hq
  have hqColim := (isLeftExact_iff_preservesFiniteLimitDiagrams
    (FunctorFilteredColimits.admitsFiniteLimits_functor I C hC) _).1 hColim K _ hqG
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams hC L).1 hL K _ hqColim

set_option backward.isDefEq.respectTransparency false in
/-- The reflection onto the essential image of a left exact localization endofunctor is a left
exact left adjoint of the fully faithful inclusion. -/
private theorem essentialImage_reflective {C : SSet.{u}} [C.Quasicategory] {E : C ⟶ C}
    (hE : IsLocalizationEndofunctor E) (hExact : IsLeftExact E) (hC : AdmitsFiniteColimits C.op) :
    let : (essentialImageSubcategory E : SSet.{u}).Quasicategory :=
      fullSubcategory_quasicategory _
    IsQuasicategoryLeftAdjoint (toEssentialImage E) (essentialImageSubcategory E).ι ∧
      SimplicialMap.IsFullyFaithful (essentialImageSubcategory E).ι ∧
      IsLeftExact (toEssentialImage E) := by
  intro
  have hG : SimplicialMap.IsFullyFaithful (essentialImageSubcategory E).ι :=
    isFullyFaithful_fullSubcategory_ι _
  refine ⟨((localizationUnitCriterion E).out 1 2).1 hE, hG, ?_⟩
  apply (isLeftExact_iff_preservesFiniteLimitDiagrams hC _).2
  intro K hK q hq
  apply isLimitDiagram_of_fullyFaithful hG
  rw [Category.assoc, toEssentialImage_ι]
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams hC E).1 hExact K q hq

/-- The left exact colimit functor on the essential image of a localization is
computed, up to natural equivalence, by inclusion of diagrams, ambient colimit
and reflection. The resulting colimit section extends the original diagrams. -/
theorem IsLocalizationEndofunctor.leftExactColimitSection {I C : SSet.{u}}
    [C.Quasicategory] {E : C ⟶ C} (hE : IsLocalizationEndofunctor E)
    (hExact : IsLeftExact E) (hC : AdmitsFiniteColimits C.op)
    (s : functorSimplicialSet I C ⟶ (colimitDiagrams I C : SSet.{u}))
    (hs : s ≫ colimitDiagramRestriction I C = 𝟙 _)
    (hColim : IsLeftExact (colimitFunctorFromSection s)) :
    let D : SSet.{u} := essentialImageSubcategory E
    ∃ t : functorSimplicialSet I D ⟶ (colimitDiagrams I D : SSet.{u}),
      t ≫ colimitDiagramRestriction I D = 𝟙 _ ∧ IsLeftExact (colimitFunctorFromSection t) ∧
      ∃ H : functorSimplicialSet I D ⊗ (Δ[1] : SSet.{u}) ⟶ D, IsEquivalenceCylinder H ∧
        ι₀ ≫ H = (ihom I).map (essentialImageSubcategory E).ι ≫
          colimitFunctorFromSection s ≫ toEssentialImage E ∧
        ι₁ ≫ H = colimitFunctorFromSection t := by
  let : (essentialImageSubcategory E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨hAdj, hG, hL⟩ := essentialImage_reflective hE hExact hC
  exact hAdj.leftExactColimitSection_of_reflective hG hL hC s hs hColim

/-- **HTT Example 7.3.4.6, existence form.** If `C` has finite limits and a left exact colimit
functor for every small filtered shape, then so does the essential image of a left exact
localization `E` of `C`. -/
theorem IsLocalizationEndofunctor.hasLeftExactFilteredColimits_essentialImage {C : SSet.{u}}
    [C.Quasicategory] {E : C ⟶ C} (hE : IsLocalizationEndofunctor E)
    (hExact : IsLeftExact E) (hC : AdmitsFiniteColimits C.op)
    (hFiltered : FunctorFilteredColimits.HasLeftExactFilteredColimits.{u, v} C) :
    FunctorFilteredColimits.HasLeftExactFilteredColimits.{u, v}
      (essentialImageSubcategory E : SSet.{u}) := by
  intro I _ hI
  obtain ⟨M⟩ := hFiltered I hI
  obtain ⟨t, ht, hLex, -⟩ :=
    hE.leftExactColimitSection hExact hC M.chooseCone M.restrict_chooseCone M.leftExact
  exact ⟨⟨t, ht, hLex⟩⟩

/-- The essential image of a left exact localization of a quasicategory with finite limits has
finite limits. -/
theorem IsLocalizationEndofunctor.admitsFiniteColimits_op_essentialImage {C : SSet.{u}}
    [C.Quasicategory] {E : C ⟶ C} (hE : IsLocalizationEndofunctor E)
    (hExact : IsLeftExact E) (hC : AdmitsFiniteColimits C.op) :
    AdmitsFiniteColimits (essentialImageSubcategory E : SSet.{u}).op := by
  let : (essentialImageSubcategory E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨hAdj, hG, hL⟩ := essentialImage_reflective hE hExact hC
  exact hAdj.admitsFiniteColimits_op_of_reflective hG hL hC

/-- **HTT Example 7.3.4.6.** Let `C` have finite limits (a consequence of presentability by HTT
Corollary 5.5.2.4) and a left exact colimit functor for every small filtered shape. Then in the
essential image of a left exact localization `E` of `C`, filtered colimits are left exact in the
sense of HTT Definition 7.3.4.2: every colimit functor of a small filtered shape is left exact.
Such colimit functors exist by `hasLeftExactFilteredColimits_essentialImage`. -/
theorem IsLocalizationEndofunctor.filteredColimitsAreLeftExact_essentialImage {C : SSet.{u}}
    [C.Quasicategory] {E : C ⟶ C} (hE : IsLocalizationEndofunctor E)
    (hExact : IsLeftExact E) (hC : AdmitsFiniteColimits C.op)
    (hFiltered : FunctorFilteredColimits.HasLeftExactFilteredColimits.{u, v} C) :
    FunctorFilteredColimits.FilteredColimitsAreLeftExact.{u, v}
      (essentialImageSubcategory E : SSet.{u}) := by
  let : (essentialImageSubcategory E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  exact (hE.hasLeftExactFilteredColimits_essentialImage hExact hC hFiltered
    ).filteredColimitsAreLeftExact (hE.admitsFiniteColimits_op_essentialImage hExact hC)

end

end HigherToposTheory
