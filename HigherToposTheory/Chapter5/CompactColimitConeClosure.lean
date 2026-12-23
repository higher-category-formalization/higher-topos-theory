module

public import HigherToposTheory.Chapter5.CompactObjectConeComparison
public import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherToposTheory.Chapter3.MappingRightFibration
import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits

/-!
# Compactness on the original colimit cone

The two actual undercategory restrictions in the proof of
[HTT Corollary 5.3.4.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=419)
are trivial Kan fibrations. Their pullbacks identify the geometric test
for the original diagram with the compactness test at the original apex.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

/-- The undercategory of the given diagram, considered over its ambient category. -/
abbrev diagramUndercategory {A C : SSet.{u}} (p : A ⟶ C) : Over C :=
  Over.mk (simplicialUndercategoryProjection p)

/-- Restrict extensions along the original map of sources, keeping the free target. -/
def diagramUndercategoryRestrict {A B C : SSet.{u}} {p : B ⟶ C} {r : A ⟶ C}
    (i : A ⟶ B) (h : i ≫ p = r) :
    diagramUndercategory p ⟶ diagramUndercategory r :=
  Over.homMk (simplicialUndercategoryChange p i (𝟙 C) (by rw [Category.comp_id, h]))
    ((simplicialUndercategoryChange_projection p i (𝟙 C) _).trans (Category.comp_id _))

/-- An actual trivial fibration between two diagram undercategories identifies
the tests on the supplied filtered colimit cone. -/
theorem geometric_undercategoryConeComparison_iff_of_trivialKanFibration
    {A B C L : SSet.{u}} [C.Quasicategory] {p : A ⟶ C} {r : B ⟶ C}
    (m : diagramUndercategory p ⟶ diagramUndercategory r)
    (hm : trivialKanFibrations m.left) (d : simplicialRightCone L ⟶ C) :
    simplicialGeometricWeakEquivalences (undercategoryConeComparison p d) ↔
      simplicialGeometricWeakEquivalences (undercategoryConeComparison r d) := by
  let F := Over.pullback d
  have hP (X : Over C) (hX : leftFibrations X.hom) : leftFibrations (F.obj X).hom :=
    leftFibrations.pullback_snd _ _ hX
  have hf (D : SSet.{u}) (q : D ⟶ C) : leftFibrations (diagramUndercategory q).hom :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection q)
  have hm' : (monomorphisms SSet.{u}).rlp (F.map m).left := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hm
    exact (monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_overPullbackMap d m).flip hm
  have h : LeftFibrationCovariantZigzag (F.obj (diagramUndercategory p))
      (F.obj (diagramUndercategory r)) :=
    Relation.EqvGen.rel _ _ ⟨hP _ (hf _ _), hP _ (hf _ _), F.map m,
      covariantHEquivalences_of_rlp_monomorphisms _ hm'⟩
  exact h.geometric_restriction_iff (simplicialRightConeDiagram.app L)

/-- The undercategory comparison induced by restricting to the supplied cone's diagram. -/
abbrev colimitUndercategoryToDiagram {K C : SSet.{u}} (q : simplicialRightCone K ⟶ C) :=
  diagramUndercategoryRestrict (p := q) (simplicialRightConeDiagram.app K) rfl

/-- The undercategory comparison induced by restricting to the supplied cone's apex. -/
abbrev colimitUndercategoryToApex {K C : SSet.{u}} (q : simplicialRightCone K ⟶ C) :=
  diagramUndercategoryRestrict (p := q) (simplicialRightConePoint.app K) rfl

theorem trivialKanFibrations_colimitUndercategoryToDiagram {K C : SSet.{u}}
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q) :
    trivialKanFibrations (colimitUndercategoryToDiagram q).left :=
  (isColimitDiagram_iff_trivialKanFibrations_coneRestriction q).1 hq

theorem trivialKanFibrations_colimitUndercategoryToApex {K C : SSet.{u}} [C.Quasicategory]
    (q : simplicialRightCone K ⟶ C) :
    trivialKanFibrations (colimitUndercategoryToApex q).left :=
  trivialKanFibrations_simplicialUndercategoryRestrict
    (simplicialRightConePoint.app K) (isRightAnodyne_simplicialRightConePoint K) q

/-- On every test cone the given diagram and the original colimit apex have
equivalent geometric comparisons. -/
theorem IsColimitDiagram.geometric_undercategoryConeComparison_iff {K C L : SSet.{u}}
    [C.Quasicategory] {q : simplicialRightCone K ⟶ C} (hq : IsColimitDiagram q)
    (d : simplicialRightCone L ⟶ C) :
    simplicialGeometricWeakEquivalences
        (undercategoryConeComparison (simplicialRightConeDiagram.app K ≫ q) d) ↔
      simplicialGeometricWeakEquivalences
        (undercategoryConeComparison (simplicialRightConePoint.app K ≫ q) d) :=
  (geometric_undercategoryConeComparison_iff_of_trivialKanFibration
    (colimitUndercategoryToDiagram q) (trivialKanFibrations_colimitUndercategoryToDiagram q hq) d).symm.trans
  (geometric_undercategoryConeComparison_iff_of_trivialKanFibration
    (colimitUndercategoryToApex q) (trivialKanFibrations_colimitUndercategoryToApex q) d)

set_option backward.isDefEq.respectTransparency false in
/-- The geometric comparison for the original diagram suffices for native
compactness at the original colimit apex. -/
theorem IsColimitDiagram.isKappaCompactObject_of_undercategoryConeComparison
    {K C : SSet.{u}} {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u,v,w} C κ)
    {q : simplicialRightCone K ⟶ C} (hq : IsColimitDiagram q)
    (h : ∀ {L : SSet.{u}} [FunctorToTypes.Small.{w} L], IsKappaFiltered L κ →
      ∀ d : simplicialRightCone L ⟶ C, IsColimitDiagram d → simplicialGeometricWeakEquivalences
        (undercategoryConeComparison (simplicialRightConeDiagram.app K ≫ q) d)) :
    IsKappaCompactObject.{u,v,w} κ (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q)) := by
  let : C.Quasicategory := hC.quasicategory
  apply (isKappaCompactObject_iff_undercategoryConeComparison hC _).2
  intro L _ hL d hd
  exact (hq.geometric_undercategoryConeComparison_iff d).1 (h hL d hd)

/-- The full subcategory on the native compact objects. -/
abbrev kappaCompactObjectSubcategory (C : SSet.{u}) (κ : Cardinal.{v}) : C.Subcomplex :=
  fullSubcategory C (fun x ↦ IsKappaCompactObject.{u,v,w} κ (SSet.HomotopyCategory.objEquiv x))

set_option backward.isDefEq.respectTransparency false in
/-- When the original diagram and apex are compact, the original cone lifts
to a colimit cone in the full compact subcategory. -/
theorem IsColimitDiagram.lift_to_kappaCompactObjectSubcategory {K C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} {q : simplicialRightCone K ⟶ C} (hq : IsColimitDiagram q)
    (hp : Subcomplex.range (simplicialRightConeDiagram.app K ≫ q) ≤
      kappaCompactObjectSubcategory.{u,v,w} C κ)
    (hz : IsKappaCompactObject.{u,v,w} κ (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q))) :
    ∃ c : simplicialRightCone K ⟶ (kappaCompactObjectSubcategory.{u,v,w} C κ : SSet.{u}),
      c ≫ (kappaCompactObjectSubcategory.{u,v,w} C κ).ι = q ∧ IsColimitDiagram c := by
  let P : ObjectProperty C.HomotopyCategory :=
    fun x ↦ IsKappaCompactObject.{u,v,w} κ (SSet.HomotopyCategory.objEquiv x)
  let F := (fullSubcategory C P : SSet.{u})
  let i : F ⟶ C := (fullSubcategory C P).ι
  have ha : Subcomplex.range (simplicialRightConePoint.app K ≫ q) ≤ fullSubcategory C P := by
    apply range_le_fullSubcategory_of_vertices P
    intro x
    have hx : x = stdSimplex.obj₀Equiv.symm (0 : Fin 1) :=
      stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    subst x
    have h₀ : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    change IsKappaCompactObject.{u,v,w} κ
      ((simplicialRightConePoint.app K ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    have he := SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u})) (simplicialRightConePoint.app K ≫ q)
    rw [Category.id_comp, h₀] at he
    exact he ▸ hz
  let c : simplicialRightCone K ⟶ F :=
    Subcomplex.lift q (simplicialJoin_range_le_fullSubcategory P q hp ha)
  have hc : c ≫ i = q := Subcomplex.lift_ι _ _
  refine ⟨c, hc, ?_⟩
  let p := simplicialRightConeDiagram.app K ≫ c
  let a := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have hae : (simplicialUndercategoryVertexEquiv p a).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hb : IsInfinityColimit (p ≫ i)
      ((simplicialUndercategoryPostcomp p i).app (op ⦋0⦌) a) := by
    rwa [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp, hae, hc]
  exact hae ▸ (isInfinityColimit_iff_isColimitDiagram p a).1
    (isInfinityColimit_of_fullSubcategory P p a hb)

end HigherToposTheory
