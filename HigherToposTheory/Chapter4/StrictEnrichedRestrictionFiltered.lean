module

public import HigherToposTheory.Chapter4.StrictEnrichedDiagramModel
public import HigherToposTheory.Chapter2.JoyalModelCategory
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramRestriction
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# The filtered reduction for the literal enriched restriction

HTT Proposition 4.2.4.4 reduces the original map to its restrictions on
small chunks. The input stage estimates apply to the source simplices and
to the uncurried target simplices separately.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HomotopicalAlgebra
open scoped Simplicial

universe s a h w v

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private def isColimitOfStageMonos {I : Type v} [SmallCategory I]
    [IsFiltered I] {F : I ⥤ SSet.{v}} (c : Cocone F)
    (hm : ∀ i, Mono (c.ι.app i))
    (hs : ∀ n (x : c.pt.obj n), ∃ i y, (c.ι.app i).app n y = x) : IsColimit c := by
  apply evaluationJointlyReflectsColimits
  intro n
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    obtain ⟨i, y, he⟩ := hs n x
    exact ⟨i, y, he.symm⟩
  · intro i x y he
    let : Mono (c.ι.app i) := hm i
    have h := (mono_iff_injective ((c.ι.app i).app n)).1 inferInstance he
    subst y
    exact ⟨i, 𝟙 _, rfl⟩

private def isArrowColimit {I K : Type*} [Category* I] [Category* K]
    {F : I ⥤ Arrow K} (c : Cocone F)
    (hl : IsColimit (Arrow.leftFunc.mapCocone c))
    (hr : IsColimit (Arrow.rightFunc.mapCocone c)) : IsColimit c where
  desc t := Arrow.homMk (hl.desc (Arrow.leftFunc.mapCocone t))
    (hr.desc (Arrow.rightFunc.mapCocone t)) (hl.hom_ext fun i ↦ by
      change (c.ι.app i).left ≫ hl.desc (Arrow.leftFunc.mapCocone t) ≫ t.pt.hom =
        (c.ι.app i).left ≫ c.pt.hom ≫ hr.desc (Arrow.rightFunc.mapCocone t)
      calc
        _ = (t.ι.app i).left ≫ t.pt.hom := by
          rw [← Category.assoc, show (c.ι.app i).left ≫ hl.desc (Arrow.leftFunc.mapCocone t) =
            (t.ι.app i).left from hl.fac _ _]
        _ = (F.obj i).hom ≫ (t.ι.app i).right := Arrow.w (t.ι.app i)
        _ = _ := by
          rw [← show (c.ι.app i).right ≫ hr.desc (Arrow.rightFunc.mapCocone t) =
            (t.ι.app i).right from hr.fac _ _, ← Category.assoc, ← Arrow.w (c.ι.app i),
            Category.assoc]
          rfl)
  fac t i := by
    apply Arrow.hom_ext
    · exact hl.fac _ _
    · exact hr.fac _ _
  uniq t m h := by
    apply Arrow.hom_ext
    · exact hl.uniq (Arrow.leftFunc.mapCocone t) m.left (fun i ↦ congrArg (fun f ↦ f.left) (h i))
    · exact hr.uniq (Arrow.rightFunc.mapCocone t) m.right (fun i ↦ congrArg (fun f ↦ f.right) (h i))

private theorem fullInclusionNerve_id {B : Type a} [Category.{h} B]
    [EnrichedOrdinaryCategory SSet.{s} B] (P : ObjectProperty B) :
    fullInclusionNerve (show P ≤ P from le_rfl) = 𝟙 _ := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro σ
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ ?_)
  simp [fullInclusionNerve, EnrichedFunctor.comp, fullInclusion]

private theorem fullInclusionNerve_comp {B : Type a} [Category.{h} B]
    [EnrichedOrdinaryCategory SSet.{s} B] {P Q R : ObjectProperty B} (hp : P ≤ Q) (hq : Q ≤ R) :
    fullInclusionNerve hp ≫ fullInclusionNerve hq = fullInclusionNerve (hp.trans hq) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro σ
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ ?_)
  simp [fullInclusionNerve, EnrichedFunctor.comp, fullInclusion]

private theorem fullInclusionNerve_mono {B : Type a} [Category.{h} B]
    [EnrichedOrdinaryCategory SSet.{s} B] {P Q : ObjectProperty B} (hp : P ≤ Q) :
    Mono (fullInclusionNerve hp) := by
  let (n : SimplexCategoryᵒᵖ) : Mono ((fullInclusionNerve hp).app n) :=
    (mono_iff_injective _).2 (fullInclusionNerve_app_injective hp n)
  exact NatTrans.mono_of_mono_app _

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A] [ModelCategory A]
  (C : SmallSimplicialCategory.{s}) [ModelCategory (EnrichedFunctorCategory SSet.{s} C A)]
  (hEval : ∀ (F : EnrichedFunctorCategory SSet.{s} C A), IsCofibrant F → IsFibrant F →
    ∀ x : C, IsCofibrant (F.toEnrichedFunctor.obj x) ∧ IsFibrant (F.toEnrichedFunctor.obj x))
  {S : SSet.{s}} (f : coherentRealization.obj S ⟶ C)

local notation "res" => bifibrantRestriction C

private def stageRestrictionInclusion {W W' : ObjectProperty A} (h : W ≤ W') :
    Arrow.mk (res W hEval f) ⟶ Arrow.mk (res W' hEval f) :=
  Arrow.homMk (fullInclusionNerve (bifibrantDiagrams_mono C W h))
    ((ihom ((SSet.uliftFunctor.{a, s}).obj S)).map (fullInclusionNerve (bifibrantObjects_mono W h)))
    (restriction_fullInclusion C (bifibrantDiagrams C W) (bifibrantObjects W)
      (fun F x ↦ ⟨F.property.1 x, hEval F.obj F.property.2.1 F.property.2.2 x⟩)
      (bifibrantDiagrams_mono C W h) (bifibrantObjects_mono W h)
      (fun F x ↦ ⟨F.property.1 x, hEval F.obj F.property.2.1 F.property.2.2 x⟩) f)

variable {I : Type (max a s)} [Preorder I] (V : I → ObjectProperty A) (hV : Monotone V)
  (U : ObjectProperty A) (hVU : ∀ i, V i ≤ U)

private def stageRestrictionDiagram : I ⥤ Arrow SSet.{max a s} where
  obj i := Arrow.mk (res (V i) hEval f)
  map g := stageRestrictionInclusion C hEval f (hV (leOfHom g))
  map_id i := by
    let Shape := (SSet.uliftFunctor.{a, s}).obj S
    apply Arrow.hom_ext
    · exact fullInclusionNerve_id _
    · change (ihom Shape).map (fullInclusionNerve _) = 𝟙 _
      rw [fullInclusionNerve_id, (ihom Shape).map_id]
  map_comp g g' := by
    let Shape := (SSet.uliftFunctor.{a, s}).obj S
    apply Arrow.hom_ext
    · exact (fullInclusionNerve_comp _ _).symm
    · change (ihom Shape).map (fullInclusionNerve _) =
        (ihom Shape).map (fullInclusionNerve _) ≫ (ihom Shape).map (fullInclusionNerve _)
      rw [← (ihom Shape).map_comp, fullInclusionNerve_comp]

private def stageRestrictionCocone : Cocone (stageRestrictionDiagram C hEval f V hV) where
  pt := Arrow.mk (res U hEval f)
  ι :=
    { app i := stageRestrictionInclusion C hEval f (hVU i)
      naturality i j _ := by
        let Shape := (SSet.uliftFunctor.{a, s}).obj S
        apply Arrow.hom_ext
        · exact (fullInclusionNerve_comp _ _).trans (Category.comp_id _).symm
        · change (ihom Shape).map (fullInclusionNerve _) ≫ (ihom Shape).map (fullInclusionNerve _) =
            (ihom Shape).map (fullInclusionNerve _) ≫ 𝟙 _
          rw [← (ihom Shape).map_comp, fullInclusionNerve_comp, Category.comp_id] }

variable {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
variable (hcover : ∀ X, U X → ∃ i, V i X)

private def stageRestrictionSourceIsColimit (hC : HasCardinalLT C κ) :
    IsColimit (Arrow.leftFunc.mapCocone (stageRestrictionCocone C hEval f V hV U hVU)) := by
  let := isFiltered_of_isCardinalFiltered I κ
  apply isColimitOfStageMonos
  · intro i
    exact fullInclusionNerve_mono (bifibrantDiagrams_mono C (V i) (hVU i))
  · exact exists_bifibrantDiagramSimplex_at_stage C U hC V hV hVU hcover

private def stageRestrictionTargetIsColimit
    (hS : ∀ n : SimplexCategory,
      HasCardinalLT (((SSet.uliftFunctor.{a, s}).obj S ⊗ Δ[n.len]).obj (op ⦋0⦌)) κ) :
    IsColimit (Arrow.rightFunc.mapCocone (stageRestrictionCocone C hEval f V hV U hVU)) := by
  let Shape := (SSet.uliftFunctor.{a, s}).obj S
  let := isFiltered_of_isCardinalFiltered I κ
  apply isColimitOfStageMonos
  · intro i
    let : Mono (fullInclusionNerve (bifibrantObjects_mono (V i) (hVU i))) :=
      fullInclusionNerve_mono _
    exact inferInstanceAs (Mono ((ihom Shape).map
      (fullInclusionNerve (bifibrantObjects_mono (V i) (hVU i)))))
  · intro n x
    let X := enrichedNerve (bifibrantObjects U).FullSubcategory
    change ((ihom Shape).obj X).obj n at x
    let x' : SSet.stdSimplex.obj n.unop ⟶ (ihom Shape).obj X := SSet.yonedaEquiv.symm x
    obtain ⟨i, g, hg⟩ :=
      exists_bifibrantObjectNerve_map_at_stage U V hV hVU hcover (hS n.unop) (uncurry x')
    let inc := fullInclusionNerve (bifibrantObjects_mono (V i) (hVU i))
    have he : curry g ≫ (ihom Shape).map inc = x' := by
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry]
      exact hg
    refine ⟨i, SSet.yonedaEquiv (curry g), ?_⟩
    change ((ihom Shape).map inc).app n (SSet.yonedaEquiv (curry g)) = x
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv he).trans (Equiv.apply_symm_apply _ _))

include hV hVU hcover in
set_option maxHeartbeats 800000 in
/-- The original restriction is the filtered colimit of the literal stage
restrictions when the two support bounds apply. The bound on the uncurried
target simplices is measured on the original lifted shape. -/
theorem bifibrantRestriction_isCategoricalEquivalence_of_cover
    (hC : HasCardinalLT C κ)
    (hS : ∀ n : SimplexCategory,
      HasCardinalLT (((SSet.uliftFunctor.{a, s}).obj S ⊗ Δ[n.len]).obj (op ⦋0⦌)) κ)
    (hstage : ∀ i, SimplicialMap.IsCategoricalEquivalence (res (V i) hEval f)) :
    SimplicialMap.IsCategoricalEquivalence (res U hEval f) := by
  let := isFiltered_of_isCardinalFiltered I κ
  let c := stageRestrictionCocone C hEval f V hV U hVU
  let hl := stageRestrictionSourceIsColimit C hEval f V hV U hVU hcover hC
  let hr := stageRestrictionTargetIsColimit C hEval f V hV U hVU hcover hS
  have hF (i : I) : SSet.categoricalEquivalences ((stageRestrictionDiagram C hEval f V hV).obj i).hom :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 (hstage i)
  have hc : IsColimit c := isArrowColimit c hl hr
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences (res U hEval f)).2
  change SSet.categoricalEquivalences c.pt.hom
  exact categoricalEquivalences_of_isColimit_filtered hc hF

end

end HigherToposTheory.StrictSimplicialDiagrams
