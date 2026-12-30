module

public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.UndercategoryVertexChange

/-!
# The limit comparison for an attachment

Apply the pushout decomposition theorem to the opposite diagrams. Its
trivial Kan fibration lifts a chosen cone on the whole diagram, thereby
retaining the supplied cone itself when forming the comparison span.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.DiagramDecomposition
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison

/-- Restriction of a right cone along a map of its base diagrams. -/
noncomputable abbrev restrictRightCone {A B : SSet.{u}} (i : A ⟶ B) :
    simplicialRightCone A ⟶ simplicialRightCone B :=
  simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u}))

set_option backward.isDefEq.respectTransparency false in
/-- For a pushout of shapes, the supplied colimit cones of the three
pieces induce a comparison span. Its pushout cone restricts to the
supplied colimit cone of the whole shape, including the original apex. -/
theorem exists_spanComparison_of_suppliedColimit
    {B A F K C : SSet.{u}} [C.Quasicategory]
    {i : B ⟶ F} {j : B ⟶ A} {b : F ⟶ K} {a : A ⟶ K}
    (h : IsPushout i j b a) [Mono i]
    (p : K ⟶ C)
    (total : simplicialRightCone K ⟶ C)
    (hTotal : simplicialRightConeDiagram.app K ≫ total = p)
    (hColim : IsColimitDiagram total)
    (boundary : simplicialRightCone B ⟶ C)
    (hBoundary : simplicialRightConeDiagram.app B ≫ boundary = (j ≫ a) ≫ p)
    (hColBoundary : IsColimitDiagram boundary)
    (prior : simplicialRightCone A ⟶ C)
    (hPrior : simplicialRightConeDiagram.app A ≫ prior = a ≫ p)
    (hColPrior : IsColimitDiagram prior)
    (face : simplicialRightCone F ⟶ C)
    (hFace : simplicialRightConeDiagram.app F ≫ face = b ≫ p)
    (hColFace : IsColimitDiagram face) :
    ∃ (r : decompositionSSet (spanDiagram h) ⟶ C)
      (cone : simplicialRightCone (decompositionSSet (spanDiagram h)) ⟶ C),
      prefixInclusion (spanDiagram h) ≫ r = p ∧
      coneMap (spanDiagram h) .mid ≫ r = boundary ∧
      coneMap (spanDiagram h) .left ≫ r = prior ∧
      coneMap (spanDiagram h) .right ≫ r = face ∧
      simplicialRightConeDiagram.app _ ≫ cone = r ∧
      restrictRightCone (prefixInclusion (spanDiagram h)) ≫ cone = total ∧
      IsColimitDiagram (restrictRightCone (spanHornInclusion h) ≫ cone) := by
  obtain ⟨⟨r, hr, hm, hl, hf⟩, hTriv⟩ :=
    exists_spanDecomposition_extension_and_trivialKanFibrations h p
      boundary hBoundary hColBoundary prior hPrior hColPrior face hFace hColFace
  let pre := prefixInclusion (spanDiagram h)
  let horn := spanHornInclusion h
  let prefixRestriction := simplicialUndercategoryChange (r := p) r pre (𝟙 C)
    (by rw [Category.comp_id]; exact hr)
  let hornRestriction := simplicialUndercategoryChange (r := horn ≫ r) r horn (𝟙 C) (by simp)
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨total, hTotal⟩
  have hc : IsInfinityColimit p c := (isInfinityColimit_iff_isColimitDiagram _ _).2
    (by dsimp only [c]; rwa [Equiv.apply_symm_apply])
  obtain ⟨d, hd⟩ := trivialKanFibrations_surjective_zero (f := prefixRestriction) (hTriv r hr hm hl hf).1 c
  let cone := (simplicialUndercategoryVertexEquiv r d).val
  have hRestrict {S : SSet.{u}} (v : S ⟶ decompositionSSet (spanDiagram h)) {q : S ⟶ C}
      (hq : v ≫ r ≫ 𝟙 C = q) :
      (simplicialUndercategoryVertexEquiv q
        ((simplicialUndercategoryChange (r := q) r v (𝟙 C) hq).app (op ⦋0⦌) d)).val =
          restrictRightCone v ≫ cone := by
    rw [simplicialUndercategoryVertexEquiv_change, Category.comp_id]
  have hCone : restrictRightCone pre ≫ cone = total := by
    calc
      _ = (simplicialUndercategoryVertexEquiv p (prefixRestriction.app (op ⦋0⦌) d)).val :=
        (hRestrict pre (q := p) ((Category.comp_id _).trans hr)).symm
      _ = total := by rw [hd]; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hSpan : IsInfinityColimit (horn ≫ r) (hornRestriction.app (op ⦋0⦌) d) :=
    (isInfinityColimit_iff_isPushout_of_spanDecomposition h p r hr
      (hm.symm ▸ hColBoundary) (hl.symm ▸ hColPrior) (hf.symm ▸ hColFace) d).1 (hd.symm ▸ hc)
  refine ⟨r, cone, hr, hm, hl, hf, (simplicialUndercategoryVertexEquiv r d).property, hCone, ?_⟩
  rw [← hRestrict horn (q := horn ≫ r) (by rw [Category.comp_id])]
  exact (isInfinityColimit_iff_isColimitDiagram _ _).1 hSpan

/-- The comparison from a colimit cocone to a specified cocone on the
same diagram, in the original homotopy category of cocones. -/
noncomputable def underConeComparison {K C : SSet.{u}} [C.Quasicategory]
    {p : K ⟶ C} {a : (simplicialUndercategory p) _⦋0⦌} (ha : IsInfinityColimit p a)
    (b : (simplicialUndercategory p) _⦋0⦌) :
    SSet.HomotopyCategory.mk a ⟶ SSet.HomotopyCategory.mk b :=
  ((isInfinityColimit_iff_isHInitial p a).1 ha).isInitial_homotopyCategory.some.to _

/-- Any edge comparing those same literal cones represents their universal
comparison after projection to the original category. -/
theorem projectedConeEdge_eq_of_colimit {K C : SSet.{u}} [C.Quasicategory]
    {p : K ⟶ C} {a b : (simplicialUndercategory p) _⦋0⦌} (ha : IsInfinityColimit p a)
    (f : SSet.Edge a b) :
    HomotopyCategory.homMk (f.map (simplicialUndercategoryProjection p)) =
      (mapHomotopyCategory (simplicialUndercategoryProjection p)).map (underConeComparison ha b) := by
  change (mapHomotopyCategory (simplicialUndercategoryProjection p)).map (HomotopyCategory.homMk f) = _
  congr 1
  exact ((isInfinityColimit_iff_isHInitial p a).1 ha).isInitial_homotopyCategory.some.hom_ext _ _

/-- Projecting a composite of two comparisons agrees with the direct
comparison from the initial cocone. It is enough that the second edge was
formed after restricting its original base diagram. -/
theorem projectedConeComparison_comp {A B C : SSet.{u}} [C.Quasicategory]
    {q : B ⟶ C} (i : A ⟶ B) {a : (simplicialUndercategory (i ≫ q)) _⦋0⦌}
    (ha : IsInfinityColimit (i ≫ q) a)
    {b c : (simplicialUndercategory q) _⦋0⦌} (g : SSet.Edge b c) :
    let r := simplicialUndercategoryChange (r := i ≫ q) q i (𝟙 C) (by rw [Category.comp_id])
    let eval := mapHomotopyCategory (simplicialUndercategoryProjection (i ≫ q))
    eval.map (underConeComparison ha (r.app (op ⦋0⦌) b)) ≫
      eval.map (HomotopyCategory.homMk (g.map r)) =
        eval.map (underConeComparison ha (r.app (op ⦋0⦌) c)) := by
  intro r eval
  rw [← Functor.map_comp]
  congr 1
  exact ((isInfinityColimit_iff_isHInitial _ _).1 ha).isInitial_homotopyCategory.some.hom_ext _ _

end HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
