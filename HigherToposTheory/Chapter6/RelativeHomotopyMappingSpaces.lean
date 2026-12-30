module

public import HigherToposTheory.Chapter6.RelativeHomotopyTruncation
public import LeanFormalizations.Quasicategories.SectionSpaceLimits

import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter5.PresentableSmallLimits
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter4.FatJoinGeneral
import HigherToposTheory.Chapter4.Idempotents
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import all LeanFormalizations.Quasicategories.TriangleSectionFamilies
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.SliceConnectivity
import LeanFormalizations.Quasicategories.RightConeAnodyne
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import LeanFormalizations.Quasicategories.FibrationDuality

/-!
# Mapping spaces of the evaluated sphere limits

For the boundary in HTT Remark 6.5.1.5, mapping into a sphere limit over its
last-vertex evaluation is modeled by joined cones with prescribed evaluation.
The comparison is over the original point slice, so that taking section
spaces gives a natural comparison on arbitrary test diagrams over that slice.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.Chapter5.ArrowLimits (isLimitDiagram_iff_trivialKanFibrations_restrict
  trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne)
open scoped Simplicial CategoryTheory.Prod MonoidalCategory

universe u w

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

private theorem restrict_comp {A B K C : SSet.{u}} {p : K ⟶ C} {q : B ⟶ C} {r : A ⟶ C}
    (j : A ⟶ B) (k : B ⟶ K) (hk : k ≫ p = q) (hj : j ≫ q = r) :
    simplicialOvercategoryRestrict k hk ≫ simplicialOvercategoryRestrict j hj =
      simplicialOvercategoryRestrict (j ≫ k) ((Category.assoc _ _ _).trans (by rw [hk, hj])) := by
  apply (simplicialOvercategoryHomEquiv r (simplicialOvercategory p)).injective
  apply Subtype.ext
  have h : (simplicialOvercategoryHomEquiv q (simplicialOvercategory p)
      (simplicialOvercategoryRestrict k hk)).val =
        simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory p) ×ₘ k) ≫
          (simplicialOvercategoryHomEquiv p (simplicialOvercategory p) (𝟙 _)).val := by
    simpa only [Category.id_comp] using simplicialOvercategoryHomEquiv_restrict k hk (𝟙 _)
  rw [simplicialOvercategoryHomEquiv_restrict j hj, h, ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
  simpa only [Category.id_comp] using (simplicialOvercategoryHomEquiv_restrict
    (j ≫ k) (show (j ≫ k) ≫ p = r by rw [Category.assoc, hk, hj]) (𝟙 _)).symm

private theorem restrict_id {K C : SSet.{u}} (p : K ⟶ C) :
    simplicialOvercategoryRestrict (𝟙 K) (Category.id_comp p) = 𝟙 _ := by
  apply (simplicialOvercategoryHomEquiv p (simplicialOvercategory p)).injective
  apply Subtype.ext
  nth_rw 1 [← Category.id_comp (simplicialOvercategoryRestrict _ _)]
  rw [simplicialOvercategoryHomEquiv_restrict, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem leftAnodyne_prefixPoint {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    leftAnodyneExtensions
      (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i)) := by
  let P := (Δ[0] : SSet.{u})
  let eA := simplicialJoinOpIso P A
  let eB := simplicialJoinOpIso P B
  let eP : P.op ≅ P := SSet.stdSimplex.opIso ⦋0⦌
  let F := SSet.opEquivalence.{u}.functor
  let eA' := eA ≪≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso ((Iso.refl A.op).prod eP)
  let eB' := eB ≪≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso ((Iso.refl B.op).prod eP)
  let j := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 P ×ₘ i)
  have h : F.map j ≫ eB'.hom =
      eA'.hom ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (F.map i ×ₘ 𝟙 P) := by
    dsimp only [eA', eB', Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Iso.prod_hom,
      Iso.refl_hom, eA, eB, j, F]
    erw [← Category.assoc, simplicialJoinOpIso_naturality, Category.assoc, Category.assoc]
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 2
  intro X Y p hp
  apply (F.hasLiftingProperty_iff_of_isEquivalence j p).1
  exact (HasLiftingProperty.iff_of_arrow_iso_left
    (Arrow.isoMk' _ _ eA' eB' h.symm) (F.map p)).2
    (rightAnodyneExtensions_simplicialJoin_map_point (F.map i) _
      ((leftFibrations_iff_op_rightFibrations p).1 hp))

/-- Restrict cones to the chosen vertex of a constant diagram. This right
fibration lives over the actual slice, with the last vertex used for spheres. -/
def coneEvaluation {K C : SSet.{u}} (x : C _⦋0⦌) (b : (Δ[0] : SSet.{u}) ⟶ K) :
    simplicialOvercategory (SSet.const x : K ⟶ C) ⟶
      simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) :=
  simplicialOvercategoryRestrict b (SSet.comp_const b x)

/-- A map of based shapes induces restriction over the original point slice. -/
theorem restrict_coneEvaluation {K L C : SSet.{u}} (x : C _⦋0⦌)
    (a : K ⟶ L) (b : (Δ[0] : SSet.{u}) ⟶ K) :
    simplicialOvercategoryRestrict a (SSet.comp_const a x) ≫ coneEvaluation x b =
      coneEvaluation x (b ≫ a) :=
  restrict_comp b a _ _

/-- The restrictions of arbitrary test probes are the maps of sections of
the original join extensions. -/
theorem coneEvaluation_probe {K C T : SSet.{u}} (x : C _⦋0⦌) (b : (Δ[0] : SSet.{u}) ⟶ K)
    (t : T ⟶ simplicialOvercategory (SSet.const x : K ⟶ C)) :
    (simplicialOvercategoryHomEquiv _ T (t ≫ coneEvaluation x b)).val =
      simplicialJoinBifunctor.map (𝟙 T ×ₘ b) ≫
        (simplicialOvercategoryHomEquiv _ T t).val :=
  simplicialOvercategoryHomEquiv_restrict b _ t

/-- Both original hemisphere restrictions are over the last-vertex evaluation. -/
theorem hemisphere_restrict_coneEvaluation (i : ℕ) {C : SSet.{u}} (x : C _⦋0⦌) :
    simplicialOvercategoryRestrict (equatorLower i ≫ lowerSphere i) (SSet.comp_const _ x) ≫
        coneEvaluation x (SSet.const (boundaryLastVertex i)) =
      coneEvaluation x (SSet.const (boundaryLastVertex (i + 1))) ∧
    simplicialOvercategoryRestrict (equatorUpper i ≫ upperSphere i) (SSet.comp_const _ x) ≫
        coneEvaluation x (SSet.const (boundaryLastVertex i)) =
      coneEvaluation x (SSet.const (boundaryLastVertex (i + 1))) := by
  constructor
  · rw [restrict_coneEvaluation, equatorLastVertex_lowerSphere]
  · rw [restrict_coneEvaluation, equatorLastVertex_sphere]

/-- Restriction of extensions of the entire limit cone to the constant
sphere diagram. -/
def sphereConeRestriction {C : SSet.{u}} {x : C _⦋0⦌} {n : ℕ}
    (τ : SphereTruncation x n) :
    simplicialOvercategory τ.cone ⟶ simplicialOvercategory (SSet.const x : Equator n ⟶ C) :=
  simplicialOvercategoryRestrict (simplicialJoinInr _ _) τ.cone_restrict

private theorem trivial_restrict_of_limit {K C : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) {p : K ⟶ C}
    (hp : simplicialJoinInr _ _ ≫ q = p) (h : IsLimitDiagram q) :
    trivialKanFibrations (simplicialOvercategoryRestrict (simplicialJoinInr _ _) hp) := by
  subst p
  exact (isLimitDiagram_iff_trivialKanFibrations_restrict q).1 h

theorem sphereConeRestriction_trivialKanFibrations {C : SSet.{u}} {x : C _⦋0⦌} {n : ℕ}
    (τ : SphereTruncation x n) : trivialKanFibrations (sphereConeRestriction τ) :=
  trivial_restrict_of_limit τ.cone τ.cone_restrict τ.isLimit

/-- Restriction to the actual evaluation edge of the chosen sphere limit. -/
def sphereConeToEvaluation {C : SSet.{u}} {x : C _⦋0⦌} {n : ℕ}
    (τ : SphereTruncation x n) :
    simplicialOvercategory τ.cone ⟶
      simplicialOvercategory (SSet.yonedaEquiv.symm τ.evaluation.edge) :=
  simplicialOvercategoryRestrict (sphereEvaluationEdge n) τ.evaluation_eq.symm

theorem sphereConeToEvaluation_trivialKanFibrations {C : SSet.{u}} [C.Quasicategory]
    {x : C _⦋0⦌} {n : ℕ} (τ : SphereTruncation x n) :
    trivialKanFibrations (sphereConeToEvaluation τ) := by
  apply trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
  unfold sphereEvaluationEdge
  apply leftFibrations.llp.comp_mem
  · exact leftFibrations.llp.of_isIso _
  · let b : (Δ[0] : SSet.{u}) ⟶ Equator n := SSet.const (boundaryLastVertex n)
    let : Mono b := stdSimplex.isTerminalObj₀.mono_from b
    exact leftAnodyne_prefixPoint b

private theorem eval_target {C : SSet.{u}} {x : C _⦋0⦌} {n : ℕ} (τ : SphereTruncation x n) :
    stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm τ.evaluation.edge =
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) :=
  τ.evaluation.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero x)

/-- Terminal endpoint restriction on the slice classified by the evaluation edge. -/
def sphereEvaluationTarget {C : SSet.{u}} {x : C _⦋0⦌} {n : ℕ}
    (τ : SphereTruncation x n) :
    simplicialOvercategory (SSet.yonedaEquiv.symm τ.evaluation.edge) ⟶
      simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) :=
  simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (eval_target τ)

/-- The span comparing mapping spaces is a span over the original point slice. -/
theorem sphereConeEvaluation_comm {C : SSet.{u}} {x : C _⦋0⦌} {n : ℕ}
    (τ : SphereTruncation x n) :
    sphereConeToEvaluation τ ≫ sphereEvaluationTarget τ =
      sphereConeRestriction τ ≫ coneEvaluation x (SSet.const (boundaryLastVertex n)) := by
  unfold sphereConeToEvaluation sphereEvaluationTarget sphereConeRestriction coneEvaluation
  rw [restrict_comp, restrict_comp]
  congr 1
  unfold sphereEvaluationEdge
  erw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
    Category.assoc, Iso.hom_inv_id_assoc, simplicialJoinInr_naturality]

private theorem restrict_congr {A B C : SSet.{u}} {p : B ⟶ C} {r : A ⟶ C}
    {i j : A ⟶ B} (e : i = j) (hi : i ≫ p = r) (hj : j ≫ p = r) :
    simplicialOvercategoryRestrict i hi = simplicialOvercategoryRestrict j hj := by
  subst j
  rfl

private def restrictIso {A B C : SSet.{u}} (e : A ≅ B) {p : B ⟶ C} {r : A ⟶ C}
    (h : e.hom ≫ p = r) : simplicialOvercategory p ≅ simplicialOvercategory r where
  hom := simplicialOvercategoryRestrict e.hom h
  inv := simplicialOvercategoryRestrict e.inv (by rw [← h, Iso.inv_hom_id_assoc])
  hom_inv_id := by rw [restrict_comp, restrict_congr e.inv_hom_id _ (Category.id_comp p), restrict_id]
  inv_hom_id := by rw [restrict_comp, restrict_congr e.hom_inv_id _ (Category.id_comp r), restrict_id]

private def joinedConeSliceIso {K C : SSet.{u}} {p : K ⟶ C}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (h : simplicialJoinInr _ _ ≫ q = p) :
    simplicialOvercategory
      (SSet.const ((simplicialOvercategoryVertexEquiv p).symm ⟨q, h⟩) :
        (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory p) ≅ simplicialOvercategory q := by
  subst p
  exact HigherToposTheory.iteratedOvercategoryIso q

private theorem joinedConeSliceIso_projection {K C : SSet.{u}} {p : K ⟶ C}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (h : simplicialJoinInr _ _ ≫ q = p) :
    (joinedConeSliceIso q h).hom ≫ simplicialOvercategoryRestrict (simplicialJoinInr _ _) h =
      simplicialOvercategoryProjection
        (SSet.const ((simplicialOvercategoryVertexEquiv p).symm ⟨q, h⟩) :
          (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory p) := by
  subst p
  exact HigherToposTheory.iteratedOvercategoryIso_hom_restrict q

abbrev edgeSimplex {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) :
    (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm e.edge

private abbrev joinPointIso := HigherToposTheory.simplicialJoinStdIso.{u} 0 0

private def edgeJoinDiagram {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) :
    simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ C := joinPointIso.hom ≫ edgeSimplex e

private theorem edgeSimplex_target {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) :
    stdSimplex.δ (0 : Fin 2) ≫ edgeSimplex e = SSet.const y :=
  e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y)

private theorem edgeJoinBoundary {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ edgeJoinDiagram e = SSet.const y := by
  change LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ edgeSimplex e = _
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr]
  exact edgeSimplex_target e

private abbrev edgeJoinVertex {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) :=
  (simplicialOvercategoryVertexEquiv (SSet.const y)).symm ⟨edgeJoinDiagram e, edgeJoinBoundary e⟩

private theorem edgeJoinVertex_eq {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) :
    edgeJoinVertex e = overcategoryVertex e := by
  apply (simplicialOvercategoryVertexEquiv (SSet.const y)).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (simplicialOvercategoryVertexEquiv_overcategoryVertex e).symm

private abbrev edgeJoinSlice {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) :=
  joinedConeSliceIso (edgeJoinDiagram e) (edgeJoinBoundary e)

private abbrev edgeJoinRestriction {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) :
    joinPointIso.inv ≫ edgeJoinDiagram e = edgeSimplex e :=
  Iso.inv_hom_id_assoc joinPointIso _

private theorem edgeJoin_inv_target :
    stdSimplex.δ (0 : Fin 2) ≫ joinPointIso.{u}.inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
  change stdSimplex.δ (0 : Fin 2) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
    LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]
  rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- View the original iterated slice over an edge as the slice classified
by the edge simplex itself. -/
def edgeSliceIso {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) :
    simplicialOvercategory (SSet.const (overcategoryVertex e) : (Δ[0] : SSet.{u}) ⟶ _) ≅
      simplicialOvercategory (SSet.yonedaEquiv.symm e.edge) :=
  eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _))
    (edgeJoinVertex_eq e).symm) ≪≫ edgeJoinSlice e ≪≫ restrictIso joinPointIso.symm (edgeJoinRestriction e)

private theorem pointProjection_transport {C : SSet.{u}} {a b : C _⦋0⦌} (h : a = b) :
    eqToHom (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C)) h) ≫
      simplicialOvercategoryProjection (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C) =
    simplicialOvercategoryProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C) := by
  subst b
  simp

theorem edgeSliceIso_projection {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) :
    (edgeSliceIso e).hom ≫ simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2))
        (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y)) =
      simplicialOvercategoryProjection
        (SSet.const (overcategoryVertex e) : (Δ[0] : SSet.{u}) ⟶ _) := by
  have h : (restrictIso joinPointIso.symm (edgeJoinRestriction e)).hom ≫
        simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (edgeSimplex_target e) =
      simplicialOvercategoryRestrict (simplicialJoinInr _ _) (edgeJoinBoundary e) := by
    change simplicialOvercategoryRestrict joinPointIso.inv (edgeJoinRestriction e) ≫ _ = _
    rw [restrict_comp]
    exact restrict_congr edgeJoin_inv_target _ _
  simp only [edgeSliceIso, Iso.trans_hom, eqToIso.hom, Category.assoc]
  rw [h]
  exact (congrArg (_ ≫ ·) (joinedConeSliceIso_projection (edgeJoinDiagram e) (edgeJoinBoundary e))).trans
    (pointProjection_transport (edgeJoinVertex_eq e).symm)

/-- The apex-to-last-vertex limit represents the evaluated cone functor
through two trivial Kan fibrations over the original point slice. -/
def sphereConeToRepresentable {C : SSet.{u}} {x : C _⦋0⦌} {n : ℕ}
    (τ : SphereTruncation x n) :
    simplicialOvercategory τ.cone ⟶
      simplicialOvercategory (SSet.const (overcategoryVertex τ.evaluation) : (Δ[0] : SSet.{u}) ⟶ _) :=
  sphereConeToEvaluation τ ≫ (edgeSliceIso τ.evaluation).inv

theorem sphereConeToRepresentable_projection {C : SSet.{u}} {x : C _⦋0⦌} {n : ℕ}
    (τ : SphereTruncation x n) :
    sphereConeToRepresentable τ ≫ simplicialOvercategoryProjection _ =
      sphereConeRestriction τ ≫ coneEvaluation x (SSet.const (boundaryLastVertex n)) := by
  unfold sphereConeToRepresentable
  rw [Category.assoc, ← edgeSliceIso_projection, Iso.inv_hom_id_assoc]
  exact sphereConeEvaluation_comm τ

theorem sphereConeToRepresentable_trivialKanFibrations {C : SSet.{u}} [C.Quasicategory]
    {x : C _⦋0⦌} {n : ℕ} (τ : SphereTruncation x n) :
    trivialKanFibrations (sphereConeToRepresentable τ) :=
  trivialKanFibrations.comp_mem _ _ (sphereConeToEvaluation_trivialKanFibrations τ)
    (trivialKanFibrations.of_isIso _)

/-- Sections of the joined limit-cone comparison, contravariant in every test
diagram mapping into the original point slice. -/
def sphereConeSectionsToRepresentable {C : SSet.{u}} {x : C _⦋0⦌} {n : ℕ}
    (τ : SphereTruncation x n) :
    sectionSpaceFunctor (sphereConeRestriction τ ≫ coneEvaluation x (SSet.const (boundaryLastVertex n))) ⟶
      sectionSpaceFunctor (simplicialOvercategoryProjection
        (SSet.const (overcategoryVertex τ.evaluation) : (Δ[0] : SSet.{u}) ⟶ _)) :=
  sectionSpacePostcomposeNatTrans _ _ _ (sphereConeToRepresentable_projection τ)

/-- On the same test diagrams the other leg maps into the actual cones over
the constant sphere, with prescribed last-vertex evaluation. -/
def sphereConeSectionsToEvaluatedCones {C : SSet.{u}} {x : C _⦋0⦌} {n : ℕ}
    (τ : SphereTruncation x n) :
    sectionSpaceFunctor (sphereConeRestriction τ ≫ coneEvaluation x (SSet.const (boundaryLastVertex n))) ⟶
      sectionSpaceFunctor (coneEvaluation x (SSet.const (boundaryLastVertex n))) :=
  sectionSpacePostcomposeNatTrans _ _ _ rfl


section HemisphereRestriction

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {C : SSet.{u}} {x y : C _⦋0⦌}

/-- The constant family of the given arrow on a diagram shape. -/
def cylinderDiagram (f : Edge x y) (K : SSet.{u}) : K ⊗ Δ[1] ⟶ C :=
  snd K Δ[1] ≫ SSet.yonedaEquiv.symm f.edge

theorem cylinderDiagram_top (f : Edge x y) (K : SSet.{u}) :
    SSet.ι₁ ≫ cylinderDiagram f K = SSet.const y := by
  rw [cylinderDiagram, ← Category.assoc, SSet.ι₁_snd]
  have h := congrArg (stdSimplex.isTerminalObj₀.from K ≫ ·) (edgeSimplex_target f)
  rw [← Category.assoc, stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const] at h
  exact h

private theorem cylinderDiagram_map (f : Edge x y) {K L : SSet.{u}} (j : K ⟶ L) :
    (j ▷ (Δ[1] : SSet.{u})) ≫ cylinderDiagram f L = cylinderDiagram f K := by
  rw [cylinderDiagram, cylinderDiagram, ← Category.assoc, whiskerRight_snd]

/-- Overcategory restriction to the terminal face of a constant cylinder
diagram. All extensions of the lower lift retain their coherent image. -/
def cylinderTop (f : Edge x y) (K : SSet.{u}) :
    simplicialOvercategory (cylinderDiagram f K) ⟶ simplicialOvercategory (SSet.const y : K ⟶ C) :=
  simplicialOvercategoryRestrict SSet.ι₁ (cylinderDiagram_top f K)

/-- Restriction of a family of extensions of the supplied arrow. -/
def cylinderRestrict (f : Edge x y) {K L : SSet.{u}} (j : K ⟶ L) :
    simplicialOvercategory (cylinderDiagram f L) ⟶ simplicialOvercategory (cylinderDiagram f K) :=
  simplicialOvercategoryRestrict (j ▷ (Δ[1] : SSet.{u})) (cylinderDiagram_map f j)

theorem cylinderRestrict_cylinderTop (f : Edge x y) {K L : SSet.{u}} (j : K ⟶ L) :
    cylinderRestrict f j ≫ cylinderTop f K =
      cylinderTop f L ≫ simplicialOvercategoryRestrict j (SSet.comp_const j y) := by
  unfold cylinderRestrict cylinderTop
  rw [restrict_comp, restrict_comp]
  apply restrict_congr
  exact SSet.ι₁_comp j

/-- A constant-diagram cone over the sphere together with an extension of the
entire supplied arrow on the lower hemisphere. -/
abbrev hemisphereSource (f : Edge x y) (i : ℕ) : SSet.{u} :=
  pullback (simplicialOvercategoryRestrict (lowerSphere i)
    (SSet.comp_const (lowerSphere i) y)) (cylinderTop f (Lower i))

/-- The upper hemisphere together with an extension of the supplied arrow
along the common equator. -/
abbrev hemisphereTarget (f : Edge x y) (i : ℕ) : SSet.{u} :=
  pullback (simplicialOvercategoryRestrict (equatorUpper i)
    (SSet.comp_const (equatorUpper i) y)) (cylinderTop f (Equator i))

/-- Evaluate a cylinder extension over the chosen vertex, as an extension
of the original given edge. -/
def cylinderEvaluation (f : Edge x y) {K : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ K) :
    simplicialOvercategory (cylinderDiagram f K) ⟶
      simplicialOvercategory (SSet.yonedaEquiv.symm f.edge) :=
  cylinderRestrict f b ≫ simplicialOvercategoryRestrict
    (lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u}))) (by
      rw [cylinderDiagram, lift_snd_assoc, Category.id_comp])

theorem cylinderRestrict_evaluation (f : Edge x y) {K L : SSet.{u}} (j : K ⟶ L)
    (b : (Δ[0] : SSet.{u}) ⟶ K) :
    cylinderRestrict f j ≫ cylinderEvaluation f b = cylinderEvaluation f (b ≫ j) := by
  unfold cylinderEvaluation cylinderRestrict
  rw [← Category.assoc, restrict_comp]
  rw [restrict_congr (comp_whiskerRight b j _).symm]

/-- Projection recording the actual arrow at the equatorial last vertex on
the lower lift. -/
def hemisphereSourceEvaluation (f : Edge x y) (i : ℕ) :
    hemisphereSource f i ⟶ simplicialOvercategory (SSet.yonedaEquiv.symm f.edge) :=
  pullback.snd _ _ ≫ cylinderEvaluation f (SSet.const (boundaryLastVertex i) ≫ equatorLower i)

/-- Projection recording the same actual arrow after restricting to the
equator. -/
def hemisphereTargetEvaluation (f : Edge x y) (i : ℕ) :
    hemisphereTarget f i ⟶ simplicialOvercategory (SSet.yonedaEquiv.symm f.edge) :=
  pullback.snd _ _ ≫ cylinderEvaluation f (SSet.const (boundaryLastVertex i))

/-- Restrict to the upper diagram and to the equator of the lower lift. -/
def hemisphereRestriction (f : Edge x y) (i : ℕ) : hemisphereSource f i ⟶ hemisphereTarget f i :=
  pullback.lift
    (pullback.fst _ _ ≫ simplicialOvercategoryRestrict (upperSphere i) (SSet.comp_const _ y))
    (pullback.snd _ _ ≫ cylinderRestrict f (equatorLower i)) (by
      simp only [Category.assoc, cylinderRestrict_cylinderTop, ← pullback.condition_assoc]
      rw [restrict_comp, restrict_comp, restrict_congr (isPushout_hemispheres i).w])

/-- The map covers the same extension of the original edge, with equality
of the two evaluations at the actual equatorial last vertex. -/
theorem hemisphereRestriction_evaluation (f : Edge x y) (i : ℕ) :
    hemisphereRestriction f i ≫ hemisphereTargetEvaluation f i = hemisphereSourceEvaluation f i := by
  rw [hemisphereTargetEvaluation, ← Category.assoc, hemisphereRestriction, pullback.lift_snd,
    Category.assoc, cylinderRestrict_evaluation, hemisphereSourceEvaluation]

/-- The native hemisphere restriction acts on section spaces of arbitrary
test diagrams over the supplied edge classifier. -/
def hemisphereSectionRestriction (f : Edge x y) (i : ℕ) :
    sectionSpaceFunctor (hemisphereSourceEvaluation f i) ⟶
      sectionSpaceFunctor (hemisphereTargetEvaluation f i) :=
  sectionSpacePostcomposeNatTrans _ _ _ (hemisphereRestriction_evaluation f i)

end HemisphereRestriction

section CylinderComparison

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {A K C : SSet.{u}} {x y : C _⦋0⦌}

private theorem categorical_of_trivial {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : trivialKanFibrations p) : categoricalEquivalences p :=
  categoricalEquivalence_of_rlp_monomorphisms (trivialKanFibrations_eq_rlp_monomorphisms ▸ hp)

private theorem trivial_of_rightFibration_categorical {X Y : SSet.{u}} [Y.Quasicategory]
    {p : X ⟶ Y} (hp : IsRightFibration p) (he : categoricalEquivalences p) :
    trivialKanFibrations p := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨(categoricalFibrations_iff_quasicategoryIsofibrations p).2
    (quasicategoryIsofibrations_of_isRightFibration hp), he⟩

private theorem trivial_restrict_of_split [C.Quasicategory] (q : A ⟶ C)
    (r : K ⟶ A) (j s : A ⟶ K) [Mono j] (hs : leftAnodyneExtensions s)
    (hj : j ≫ r = 𝟙 A) (hsr : s ≫ r = 𝟙 A) :
    trivialKanFibrations (simplicialOvercategoryRestrict (p := r ≫ q) j (by
      rw [← Category.assoc, hj, Category.id_comp])) := by
  have w (i : A ⟶ K) (hi : i ≫ r = 𝟙 A) :
      simplicialOvercategoryRestrict r (rfl : r ≫ q = r ≫ q) ≫
        simplicialOvercategoryRestrict (p := r ≫ q) i (by rw [← Category.assoc, hi, Category.id_comp]) =
      𝟙 _ := by
    rw [restrict_comp, restrict_congr hi _ (Category.id_comp q), restrict_id]
  have hS := categorical_of_trivial
    (trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne s hs
      (p := r ≫ q) (r := q) (by rw [← Category.assoc, hsr, Category.id_comp]))
  have hR := categoricalEquivalences.of_postcomp _ _ hS
    ((w s hsr).symm ▸ categoricalEquivalences.id_mem (simplicialOvercategory q))
  exact trivial_of_rightFibration_categorical
    (isRightFibration_simplicialOvercategoryRestrict j _)
    (categoricalEquivalences.of_precomp _ _ hR
      ((w j hj).symm ▸ categoricalEquivalences.id_mem (simplicialOvercategory q)))

private theorem restrict_trivial_of_diagram_eq [C.Quasicategory] {j : A ⟶ K}
    {p p' : K ⟶ C} {q : A ⟶ C} (e : p = p') (h : j ≫ p = q)
    (h' : j ≫ p' = q) (ht : trivialKanFibrations (simplicialOvercategoryRestrict j h')) :
    trivialKanFibrations (simplicialOvercategoryRestrict j h) := by
  subst p'
  exact ht

/-- For a shape with a left-anodyne vertex, any vertex evaluates the
constant-diagram cones by a trivial Kan fibration. -/
theorem coneEvaluation_trivialKanFibrations [C.Quasicategory] (x : C _⦋0⦌)
    (b a : (Δ[0] : SSet.{u}) ⟶ K) (ha : leftAnodyneExtensions a) :
    trivialKanFibrations (coneEvaluation x b) := by
  let r := stdSimplex.isTerminalObj₀.from K
  let : Mono b := stdSimplex.isTerminalObj₀.mono_from _
  exact restrict_trivial_of_diagram_eq (SSet.comp_const r x).symm _ _
    (trivial_restrict_of_split (SSet.const x) r b a ha
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))

private theorem whiskerRight_section {A B : SSet.{u}} {i : A ⟶ B} (hi : leftAnodyneExtensions i)
    (K : SSet.{u}) : leftAnodyneExtensions (i ▷ K) :=
  LeanFormalizations.Quasicategories.leftAnodyneExtensions_whiskerRight hi K

private abbrev vertexCylinder (b : (Δ[0] : SSet.{u}) ⟶ K) : (Δ[1] : SSet.{u}) ⟶ K ⊗ Δ[1] :=
  lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ b) (𝟙 _)

private theorem vertexCylinder_eq (b : (Δ[0] : SSet.{u}) ⟶ K) :
    vertexCylinder b =
      lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 _) ≫ (b ▷ (Δ[1] : SSet.{u})) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [vertexCylinder]

private theorem cylinderEvaluation_eq (f : Edge x y) (b : (Δ[0] : SSet.{u}) ⟶ K) :
    cylinderEvaluation f b = simplicialOvercategoryRestrict (vertexCylinder b)
      (by rw [cylinderDiagram, lift_snd_assoc, Category.id_comp]) := by
  unfold cylinderEvaluation cylinderRestrict
  rw [restrict_comp]
  exact restrict_congr (vertexCylinder_eq b).symm _ _

/-- Evaluation at any vertex of the contractible shape preserves the
extension of the original edge. -/
theorem cylinderEvaluation_trivialKanFibrations [C.Quasicategory] (f : Edge x y)
    (b a : (Δ[0] : SSet.{u}) ⟶ K) (ha : leftAnodyneExtensions a) :
    trivialKanFibrations (cylinderEvaluation f b) := by
  let : Mono (vertexCylinder b) := mono_of_mono_fac (lift_snd _ _)
  have hs : leftAnodyneExtensions (vertexCylinder a) := by
    let i : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] :=
      lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 _)
    have : IsIso i := by
      refine ⟨⟨snd _ _, lift_snd _ _, ?_⟩⟩
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [i]
    rw [vertexCylinder_eq]
    exact leftFibrations.llp.comp_mem i _ (leftFibrations.llp.of_isIso i)
      (whiskerRight_section ha _)
  rw [cylinderEvaluation_eq]
  exact trivial_restrict_of_split (edgeSimplex f) (snd _ _) (vertexCylinder b) (vertexCylinder a)
    hs (lift_snd _ _) (lift_snd _ _)

/-- Restrict the slice of the edge to its terminal vertex. -/
def edgeTargetSlice (f : Edge x y) :
    simplicialOvercategory (SSet.yonedaEquiv.symm f.edge) ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) :=
  simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (edgeSimplex_target f)

theorem cylinderEvaluation_top (f : Edge x y) (b : (Δ[0] : SSet.{u}) ⟶ K) :
    cylinderEvaluation f b ≫ edgeTargetSlice f = cylinderTop f K ≫ coneEvaluation y b := by
  rw [cylinderEvaluation_eq]
  unfold edgeTargetSlice cylinderTop coneEvaluation
  rw [restrict_comp, restrict_comp]
  apply restrict_congr
  apply CartesianMonoidalCategory.hom_ext
  · simp only [vertexCylinder, Category.assoc, lift_fst, SSet.ι₁_fst, Category.comp_id]
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
      (𝟙 (Δ[0] : SSet.{u})), Category.id_comp]
  · simp only [vertexCylinder, Category.assoc, lift_snd, Category.comp_id, SSet.ι₁_snd]
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]

end CylinderComparison

section SourceComparison

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {C K : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}

private abbrev pointedCylinderCorner (f : Edge x y) (b : (Δ[0] : SSet.{u}) ⟶ K) : SSet.{u} :=
  pullback (coneEvaluation y b) (edgeTargetSlice f)

private def pointedCylinderComparison (f : Edge x y) (b : (Δ[0] : SSet.{u}) ⟶ K) :
    simplicialOvercategory (cylinderDiagram f K) ⟶ pointedCylinderCorner f b :=
  pullback.lift (cylinderTop f K) (cylinderEvaluation f b) (cylinderEvaluation_top f b).symm

set_option backward.isDefEq.respectTransparency false in
private theorem pointedCylinderComparison_rightFibration (f : Edge x y) (b : (Δ[0] : SSet.{u}) ⟶ K) :
    IsRightFibration (pointedCylinderComparison f b) := by
  let P := (Δ[0] : SSet.{u})
  let I := (Δ[1] : SSet.{u})
  let v : P ⟶ I := stdSimplex.δ (0 : Fin 2)
  let : Mono b := stdSimplex.isTerminalObj₀.mono_from _
  let : Mono v := stdSimplex.isTerminalObj₀.mono_from _
  let box := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) b v
  let p := cylinderDiagram f K
  let q := box.ι ≫ p
  let k₀ : K ⟶ K ⊗ P := lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)
  let e₀ : K ≅ K ⊗ P := ⟨k₀, fst _ _, lift_fst _ _, by
    apply CartesianMonoidalCategory.hom_ext
    · simp [k₀]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let k₁ : I ⟶ P ⊗ I := lift (stdSimplex.isTerminalObj₀.from I) (𝟙 I)
  let e₁ : I ≅ P ⊗ I := ⟨k₁, snd _ _, lift_snd _ _, by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [k₁]⟩
  let e₂ : P ≅ P ⊗ P := ⟨lift (𝟙 P) (𝟙 P), fst _ _, lift_fst _ _, by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let a := e₀.hom ≫ box.inl
  let c := e₁.hom ≫ box.inr
  have e₀v : e₀.hom ≫ (K ◁ v) = SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · change (k₀ ≫ (K ◁ stdSimplex.δ (0 : Fin 2))) ≫ fst K Δ[1] = SSet.ι₁ ≫ fst K Δ[1]
      simp [k₀, SSet.ι₁_fst]
    · change (k₀ ≫ (K ◁ stdSimplex.δ (0 : Fin 2))) ≫ snd K Δ[1] = SSet.ι₁ ≫ snd K Δ[1]
      simp [k₀, SSet.ι₁_snd, stdSimplex.δ_zero_eq_const]
  have ha : a ≫ box.ι = SSet.ι₁ := by
    rw [Category.assoc, box.inl_ι]
    exact e₀v
  have hc : c ≫ box.ι = vertexCylinder b := by
    rw [Category.assoc, box.inr_ι]
    exact (vertexCylinder_eq b).symm
  have h₀ : e₂.hom ≫ (b ▷ P) = b ≫ e₀.hom := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [e₂, e₀, k₀]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₁ : e₂.hom ≫ (P ◁ v) = v ≫ e₁.hom := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [e₂, e₁, k₁]
  have po : IsPushout b v a c := box.isPushout.of_iso e₂.symm e₀.symm e₁.symm (Iso.refl _)
    (by change (b ▷ P) ≫ e₀.inv = e₂.inv ≫ b
        rw [Iso.comp_inv_eq, Category.assoc, ← h₀, Iso.inv_hom_id_assoc])
    (by change (P ◁ v) ≫ e₁.inv = e₂.inv ≫ v
        rw [Iso.comp_inv_eq, Category.assoc, ← h₁, Iso.inv_hom_id_assoc])
    (by simp [a]) (by simp [c])
  have ha' : a ≫ q = SSet.const y := by
    rw [← Category.assoc, ha]
    exact cylinderDiagram_top f K
  have hc' : c ≫ q = edgeSimplex f := by
    rw [← Category.assoc, hc]
    exact lift_snd_assoc _ _ _
  have hv : v ≫ edgeSimplex f = SSet.const y := edgeSimplex_target f
  have pb : IsPullback (simplicialOvercategoryRestrict a ha') (simplicialOvercategoryRestrict c hc')
      (coneEvaluation y b) (edgeTargetSlice f) :=
    isPullback_simplicialOvercategoryRestrict_of_isPushout po ha' hc' (SSet.comp_const b y) hv
  let m := simplicialOvercategoryRestrict (p := p) (r := q) box.ι rfl
  let : Mono box.ι := SSet.mono_pushoutProduct box
  have hm : rightFibrations m :=
    (isRightFibration_iff_rightFibrations m).1 (isRightFibration_simplicialOvercategoryRestrict _ _)
  have he : m ≫ pb.isoPullback.hom = pointedCylinderComparison f b := by
    apply pullback.hom_ext
    · rw [Category.assoc, pb.isoPullback_hom_fst, pointedCylinderComparison, pullback.lift_fst]
      unfold m cylinderTop
      rw [restrict_comp]
      exact restrict_congr ha _ _
    · rw [Category.assoc, pb.isoPullback_hom_snd, pointedCylinderComparison, pullback.lift_snd,
        cylinderEvaluation_eq]
      unfold m
      rw [restrict_comp]
      exact restrict_congr hc _ _
  rw [← he, isRightFibration_iff_rightFibrations]
  exact rightFibrations.comp_mem _ _ hm (rightFibrations.of_isIso _)

private theorem pointedCylinderComparison_trivial (f : Edge x y)
    (b a : (Δ[0] : SSet.{u}) ⟶ K) (ha : leftAnodyneExtensions a) :
    trivialKanFibrations (pointedCylinderComparison f b) := by
  let m := pointedCylinderComparison f b
  let p := pullback.snd (coneEvaluation y b) (edgeTargetSlice f)
  have hp : trivialKanFibrations p :=
    trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _) (coneEvaluation_trivialKanFibrations y b a ha)
  let : InnerFibration p :=
    (innerFibration_iff p).2 fun _ _ i hi ↦
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ hp) i
        (innerHornInclusions_le_monomorphisms _ hi)
  let : (pointedCylinderCorner f b).Quasicategory := quasicategory_of_innerFibration p
  have hcomp : m ≫ p = cylinderEvaluation f b := pullback.lift_snd _ _ _
  exact trivial_of_rightFibration_categorical (pointedCylinderComparison_rightFibration f b)
    (categoricalEquivalences.of_postcomp m p (categorical_of_trivial hp)
      (hcomp.symm ▸ categorical_of_trivial (cylinderEvaluation_trivialKanFibrations f b a ha)))

abbrev sphereLast (i : ℕ) : (Δ[0] : SSet.{u}) ⟶ Sphere i :=
  SSet.const (boundaryLastVertex (i + 1))

private abbrev lowerLast (i : ℕ) : (Δ[0] : SSet.{u}) ⟶ Lower i :=
  SSet.const (boundaryLastVertex i) ≫ equatorLower i

private theorem lowerLast_sphere (i : ℕ) : lowerLast.{u} i ≫ lowerSphere i = sphereLast i := by
  erw [Category.assoc, equatorLastVertex_lowerSphere]

/-- Pull the actual evaluated sphere cones back over the supplied edge. -/
abbrev hemisphereEvaluatedSource (f : Edge x y) (i : ℕ) : SSet.{u} :=
  pullback (coneEvaluation y (sphereLast i)) (edgeTargetSlice f)

/-- Forgetting the coherent extension over the lower hemisphere leaves the
original sphere cones with the prescribed last-vertex evaluation. -/
def hemisphereSourceComparison (f : Edge x y) (i : ℕ) :
    hemisphereSource f i ⟶ hemisphereEvaluatedSource f i :=
  pullback.lift (pullback.fst _ _) (hemisphereSourceEvaluation f i) (by
    rw [hemisphereSourceEvaluation, Category.assoc, cylinderEvaluation_top, ← pullback.condition_assoc,
      restrict_coneEvaluation, lowerLast_sphere])

omit [C.Quasicategory] in
theorem hemisphereSourceComparison_projection (f : Edge x y) (i : ℕ) :
    hemisphereSourceComparison f i ≫ pullback.snd _ _ = hemisphereSourceEvaluation f i :=
  pullback.lift_snd _ _ _

/-- The lower-lift comparison is a base change of the cylinder corner
comparison, so it is a trivial Kan fibration over the original test base. -/
theorem hemisphereSourceComparison_trivialKanFibrations (f : Edge x y) (i : ℕ) :
    trivialKanFibrations (hemisphereSourceComparison f i) := by
  let b := lowerLast.{u} i
  let r := simplicialOvercategoryRestrict (lowerSphere i) (SSet.comp_const _ y)
  let p := cylinderTop f (Lower i)
  let m := pointedCylinderComparison f b
  let ev := coneEvaluation y (sphereLast i)
  let evL := coneEvaluation y b
  let v := edgeTargetSlice f
  have w : r ≫ evL = ev := (restrict_coneEvaluation y _ b).trans
    (congrArg (coneEvaluation y) (lowerLast_sphere i))
  let n : hemisphereEvaluatedSource f i ⟶ pointedCylinderCorner f b :=
    pullback.lift (pullback.fst ev v ≫ r) (pullback.snd ev v) (by
      rw [Category.assoc, w, pullback.condition])
  have hn : n ≫ pullback.fst evL v = pullback.fst ev v ≫ r := pullback.lift_fst _ _ _
  have hm : m ≫ pullback.fst evL v = p := pullback.lift_fst _ _ _
  have pb₀ : IsPullback (pullback.fst ev v) n r (pullback.fst evL v) := by
    have outer : IsPullback (n ≫ pullback.snd evL v) (pullback.fst ev v) v (r ≫ evL) := by
      rw [show n ≫ pullback.snd evL v = pullback.snd ev v from pullback.lift_snd _ _ _, w]
      exact (IsPullback.of_hasPullback ev v).flip
    exact (outer.of_right hn (IsPullback.of_hasPullback evL v).flip).flip
  have outer : IsPullback (hemisphereSourceComparison f i ≫ pullback.fst ev v)
      (pullback.snd r p) r (m ≫ pullback.fst evL v) := by
    rw [hm, hemisphereSourceComparison, pullback.lift_fst]
    exact IsPullback.of_hasPullback r p
  have hs : hemisphereSourceComparison f i ≫ pullback.fst ev v = pullback.fst r p :=
    pullback.lift_fst _ _ _
  have hn' : n ≫ pullback.snd evL v = pullback.snd ev v := pullback.lift_snd _ _ _
  have hm' : m ≫ pullback.snd evL v = cylinderEvaluation f b := pullback.lift_snd _ _ _
  have comm : hemisphereSourceComparison f i ≫ n = pullback.snd r p ≫ m := by
    apply pullback.hom_ext
    · rw [Category.assoc, hn, ← Category.assoc, hs, Category.assoc, hm, pullback.condition]
    · rw [Category.assoc, hn', hemisphereSourceComparison_projection,
        hemisphereSourceEvaluation, Category.assoc, hm']
  exact trivialKanFibrations.of_isPullback (outer.of_right comm pb₀).flip
    (pointedCylinderComparison_trivial f b (simplicialJoinInl _ _)
      (leftAnodyneExtensions_simplicialJoinInl_point _))

end SourceComparison

section TargetComparison

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {C K L : SSet.{u}} {x y : C _⦋0⦌}

private theorem categorical_restrict_of_leftCofinal [C.Quasicategory] (j : K ⟶ L)
    (hj : IsLeftCofinal j) {p : L ⟶ C} {q : K ⟶ C} (h : j ≫ p = q) :
    categoricalEquivalences (simplicialOvercategoryRestrict j h) := by
  let F := factorizationData leftAnodyneExtensions leftFibrations j
  have hp := (isLeftCofinal_iff_rlp_leftFactor j F).1 hj
  obtain ⟨s, _, hs, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms hp
  have hS := categorical_of_trivial
    (trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne s
      (leftAnodyneExtensions_of_section hp s hs) (p := F.p ≫ p) (r := p)
      (by rw [← Category.assoc, hs, Category.id_comp]))
  have hP : categoricalEquivalences (simplicialOvercategoryRestrict F.p (p := p) rfl) := by
    apply categoricalEquivalences.of_postcomp _ _ hS
    rw [restrict_comp, restrict_congr hs _ (Category.id_comp p), restrict_id]
    exact categoricalEquivalences.id_mem _
  have hcomp : (F.i ≫ F.p) ≫ p = q := by rw [F.fac]; exact h
  have hi : F.i ≫ F.p ≫ p = q := (Category.assoc _ _ _).symm.trans hcomp
  rw [restrict_congr F.fac.symm h hcomp, ← restrict_comp F.i F.p rfl hi]
  exact categoricalEquivalences.comp_mem _ _ hP
    (categorical_of_trivial
      (trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne _ F.hi _))

private theorem categorical_restrict_of_equivalence [C.Quasicategory] (j : K ⟶ L)
    (hj : categoricalEquivalences j) {p : L ⟶ C} {q : K ⟶ C} (h : j ≫ p = q) :
    categoricalEquivalences (simplicialOvercategoryRestrict j h) :=
  categorical_restrict_of_leftCofinal j
    ((isLeftCofinal_iff_isCofinal_opFunctor j).2 (isCofinal_of_isCategoricalEquivalence
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 ((categoricalEquivalences_op_iff j).2 hj)))) h

private abbrev point := (Δ[0] : SSet.{u})
private abbrev pointMap (K : SSet.{u}) := stdSimplex.isTerminalObj₀.from K

private def addPoint (K : SSet.{u}) : K ⟶ K ⊗ point :=
  lift (𝟙 K) (pointMap K)

private def pointProduct (K : SSet.{u}) : K ≅ K ⊗ point :=
  ⟨addPoint K, fst _ _, lift_fst _ _, by
    apply CartesianMonoidalCategory.hom_ext
    · simp [addPoint]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private def fatPointCylinder (K : SSet.{u}) : K ⊗ Δ[1] ⟶ fatJoin K point :=
  (addPoint K ▷ (Δ[1] : SSet.{u})) ≫ fatJoinCylinder K point

private theorem fatPointCylinder_top (K : SSet.{u}) :
    SSet.ι₁ ≫ fatPointCylinder K = pointMap K ≫ fatJoinInr K point := by
  rw [fatPointCylinder, ← Category.assoc, SSet.ι₁_comp,
    Category.assoc, ι₁_fatJoinCylinder, ← Category.assoc, addPoint, lift_snd]

private theorem fatPoint_isPushout (K : SSet.{u}) :
    IsPushout (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) (pointMap K) (fatPointCylinder K) (fatJoinInr K point) := by
  let l : (K ⊗ point) ⊗ Δ[1] ⟶ fatJoinLower K point := pushout.inl _ _
  let : IsIso (fst K point) := (pointProduct K).isIso_inv
  let : IsIso l := (IsPushout.of_hasPushout (SSet.ι₀ : K ⊗ point ⟶ _) (fst K point)).isIso_inl_of_isIso
  let e := (tensorRight (Δ[1] : SSet.{u})).mapIso (pointProduct K) ≪≫ asIso l
  refine (IsPushout.of_hasPushout (fatJoinUpperEnd K point) (snd K point)).of_iso'
    (pointProduct K) e (Iso.refl point) (Iso.refl _) ?_ ?_ ?_ ?_
  · change (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) ≫ ((addPoint K ▷ (Δ[1] : SSet.{u})) ≫ l) =
      addPoint K ≫ fatJoinUpperEnd K point
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, fatJoinUpperEnd]
  · change pointMap K ≫ 𝟙 point = addPoint K ≫ snd K point
    rw [Category.comp_id, addPoint, lift_snd]
  · change fatPointCylinder K ≫ 𝟙 _ =
      ((addPoint K ▷ (Δ[1] : SSet.{u})) ≫ l) ≫ pushout.inl _ _
    rw [Category.comp_id, fatPointCylinder, fatJoinCylinder, Category.assoc]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, fatJoinInr]

private abbrev upperCylinderShape (j : K ⟶ L) := pushout (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) j

private def collapseUpper (j : K ⟶ L) : upperCylinderShape j ⟶ fatJoin K point :=
  pushout.desc (fatPointCylinder K) (pointMap L ≫ fatJoinInr K point) (by
    rw [fatPointCylinder_top, ← Category.assoc]
    exact congrArg (· ≫ fatJoinInr K point) (stdSimplex.isTerminalObj₀.hom_ext _ _))

private theorem collapseUpper_leftCofinal (j : K ⟶ L) (h : IsLeftCofinal (pointMap L)) :
    IsLeftCofinal (collapseUpper j) := by
  let a : K ⟶ K ⊗ Δ[1] := SSet.ι₁
  let s := IsPushout.of_hasPushout a j
  have ht : IsPushout a (j ≫ pointMap L) (fatPointCylinder K) (fatJoinInr K point) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (j ≫ pointMap L) (pointMap K)]
    exact fatPoint_isPushout K
  have hc : IsPushout (pushout.inr a j) (pointMap L) (collapseUpper j) (fatJoinInr K point) := by
    have hb : IsPushout a (j ≫ pointMap L) (pushout.inl a j ≫ collapseUpper j)
        (fatJoinInr K point) := by
      rw [collapseUpper, pushout.inl_desc]
      exact ht
    exact hb.of_top (pushout.inr_desc _ _ _) s
  let : Mono a := mono_of_mono_fac (SSet.ι₁_fst K)
  let : Mono (pushout.inr a j) :=
    IsStableUnderCobaseChange.of_isPushout (P := monomorphisms SSet.{u}) s.flip (show Mono a from inferInstance)
  exact isLeftCofinal_of_isPushout_of_mono_top hc h

private def upperCylinderDiagram (f : Edge x y) (j : K ⟶ L) : upperCylinderShape j ⟶ C :=
  pushout.desc (cylinderDiagram f K) (SSet.const y : L ⟶ C)
    ((cylinderDiagram_top f K).trans (SSet.comp_const j y).symm)

/-- The right cone of the constant diagram on the arrow, encoding the actual
constant diagram in its codomain slice. -/
def rightConeDiagram (f : Edge x y) (K : SSet.{u}) : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C :=
  simplicialJoinBifunctor.map (pointMap K ×ₘ 𝟙 point) ≫ joinPointIso.hom ≫ edgeSimplex f

private theorem compare_fatPoint_projection (K : SSet.{u}) :
    fatJoinComparison K point ≫
        simplicialJoinBifunctor.map (pointMap K ×ₘ 𝟙 point) ≫ joinPointIso.hom =
      fatJoinProjection K point := by
  have h := fatJoinComparison_comp_projection K point
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from point) (𝟙 point)] at h
  exact h

private theorem collapseUpper_diagram (f : Edge x y) (j : K ⟶ L) :
    collapseUpper j ≫ fatJoinComparison K point ≫ rightConeDiagram f K =
      upperCylinderDiagram f j := by
  have h : fatJoinComparison K point ≫ rightConeDiagram f K = fatJoinProjection K point ≫ edgeSimplex f := by
    simpa only [rightConeDiagram, Category.assoc] using
      (congrArg (· ≫ edgeSimplex f) (compare_fatPoint_projection K))
  rw [h]
  apply pushout.hom_ext
  · rw [← Category.assoc, collapseUpper, pushout.inl_desc, upperCylinderDiagram, pushout.inl_desc]
    simp [fatPointCylinder, cylinderDiagram]
  · rw [← Category.assoc, collapseUpper, pushout.inr_desc, Category.assoc, fatJoinInr_projection_assoc,
      ← stdSimplex.δ_zero_eq_const, edgeSimplex_target, SSet.comp_const]
    exact (pushout.inr_desc _ _ _).symm

private theorem upperCylinderOver_isPullback (f : Edge x y) (i : ℕ) :
    IsPullback
      (simplicialOvercategoryRestrict (p := upperCylinderDiagram f (equatorUpper i))
        (pushout.inr (SSet.ι₁ : Equator.{u} i ⟶ _) (equatorUpper i)) (pushout.inr_desc _ _ _))
      (simplicialOvercategoryRestrict (p := upperCylinderDiagram f (equatorUpper i))
        (pushout.inl (SSet.ι₁ : Equator.{u} i ⟶ _) (equatorUpper i)) (pushout.inl_desc _ _ _))
      (simplicialOvercategoryRestrict (equatorUpper i) (SSet.comp_const _ y))
      (cylinderTop f (Equator i)) :=
  isPullback_simplicialOvercategoryRestrict_of_isPushout
    (IsPushout.of_hasPushout (SSet.ι₁ : Equator.{u} i ⟶ _) (equatorUpper i)).flip
    (pushout.inr_desc _ _ _) (pushout.inl_desc _ _ _)
    (SSet.comp_const _ _) (cylinderDiagram_top f _)

private def upperCylinderOverPullback (f : Edge x y) (i : ℕ) :
    simplicialOvercategory (upperCylinderDiagram f (equatorUpper i)) ≅ hemisphereTarget f i :=
  (upperCylinderOver_isPullback f i).isoPullback

/-- Extending the joined equator restricts to the original upper hemisphere
and to the cylinder along its boundary. -/
def hemisphereTargetComparison (f : Edge x y) (i : ℕ) :
    simplicialOvercategory (rightConeDiagram f (Equator i)) ⟶ hemisphereTarget f i :=
  simplicialOvercategoryRestrict (fatJoinComparison (Equator i) point) rfl ≫
    simplicialOvercategoryRestrict (collapseUpper (equatorUpper i)) (collapseUpper_diagram f _)
      ≫ (upperCylinderOverPullback f i).hom

set_option backward.isDefEq.respectTransparency false in
/-- The upper hemisphere can be collapsed in the constant diagram before
identifying its fat cone with the joined equator. -/
theorem hemisphereTargetComparison_categoricalEquivalences [C.Quasicategory]
    (f : Edge x y) (i : ℕ) : categoricalEquivalences (hemisphereTargetComparison f i) :=
  categoricalEquivalences.comp_mem _ _
    (categorical_restrict_of_equivalence _ (categoricalEquivalences_fatJoinComparison _ _) _)
    (categoricalEquivalences.comp_mem _ _
      (categorical_restrict_of_leftCofinal _ (collapseUpper_leftCofinal _
        ((isLeftCofinal_terminal_iff_isWeaklyContractible _).2 (isWeaklyContractible_stdSimplex _))) _)
      (categoricalEquivalences.of_isIso _))

end TargetComparison

section TargetEvaluation

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {K C : SSet.{u}} {x y : C _⦋0⦌}

private abbrev joinVertexEdge (b : (Δ[0] : SSet.{u}) ⟶ K) :
    (Δ[1] : SSet.{u}) ⟶ simplicialJoin K (Δ[0] : SSet.{u}) :=
  joinPointIso.inv ≫ simplicialJoinBifunctor.map (b ×ₘ 𝟙 (Δ[0] : SSet.{u}))

set_option backward.isDefEq.respectTransparency false in
private theorem joinVertexEdge_diagram (f : Edge x y) (b : (Δ[0] : SSet.{u}) ⟶ K) :
    joinVertexEdge b ≫ rightConeDiagram f K = edgeSimplex f := by
  simp only [joinVertexEdge, rightConeDiagram, Category.assoc]
  rw [← Category.assoc (simplicialJoinBifunctor.map (b ×ₘ 𝟙 (Δ[0] : SSet.{u})))
      (simplicialJoinBifunctor.map (pointMap K ×ₘ 𝟙 point)),
    ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
    stdSimplex.isTerminalObj₀.hom_ext (b ≫ pointMap K) (𝟙 (Δ[0] : SSet.{u})), ← prod_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem vertexCylinder_fatPointCylinder (b : (Δ[0] : SSet.{u}) ⟶ K) :
    vertexCylinder b ≫ fatPointCylinder K ≫ fatJoinComparison K point = joinVertexEdge b := by
  have hnat := fatJoinCylinderComparison_naturality b (𝟙 point)
  have hprod : vertexCylinder b ≫ (addPoint K ▷ (Δ[1] : SSet.{u})) =
      (vertexCylinder (𝟙 point) ≫ (addPoint point ▷ (Δ[1] : SSet.{u}))) ≫
        ((b ⊗ₘ 𝟙 point) ▷ (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [vertexCylinder, addPoint]
    · simp [vertexCylinder]
  have hpt : vertexCylinder (𝟙 point) ≫ (addPoint point ▷ (Δ[1] : SSet.{u})) ≫
      fatJoinCylinderComparison point point = joinPointIso.inv := by
    apply (cancel_mono joinPointIso.hom).1
    have h := fatJoinCylinderComparison_comp_projection point point
    erw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from point) (𝟙 point),
      ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
    simp only [Category.assoc, Iso.inv_hom_id]
    change vertexCylinder (𝟙 point) ≫ (addPoint point ▷ (Δ[1] : SSet.{u})) ≫
      fatJoinCylinderComparison point point ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom = _
    erw [h, whiskerRight_snd, lift_snd]
  unfold fatPointCylinder
  rw [Category.assoc, fatJoinCylinder_comparison, ← Category.assoc, hprod, Category.assoc,
    hnat, ← Category.assoc, Category.assoc (vertexCylinder _), hpt]

/-- Evaluation on the edge obtained from the actual last-vertex inclusion
in the joined right cone. -/
def rightConeEvaluation (f : Edge x y) (b : (Δ[0] : SSet.{u}) ⟶ K) :
    simplicialOvercategory (rightConeDiagram f K) ⟶
      simplicialOvercategory (SSet.yonedaEquiv.symm f.edge) :=
  simplicialOvercategoryRestrict (joinVertexEdge b) (joinVertexEdge_diagram f b)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the upper-hemisphere target with the joined equator
preserves the extension of the original edge at the last vertex. -/
theorem hemisphereTargetComparison_evaluation (f : Edge x y) (i : ℕ) :
    hemisphereTargetComparison f i ≫ hemisphereTargetEvaluation f i =
      rightConeEvaluation f (SSet.const (boundaryLastVertex i)) := by
  let b : point ⟶ Equator.{u} i := SSet.const (boundaryLastVertex i)
  let j := equatorUpper.{u} i
  have h : (upperCylinderOverPullback f i).hom ≫ pullback.snd _ _ =
      simplicialOvercategoryRestrict (p := upperCylinderDiagram f j)
        (pushout.inl (SSet.ι₁ : Equator.{u} i ⟶ _) j) (pushout.inl_desc _ _ _) :=
    (upperCylinderOver_isPullback f i).isoPullback_hom_snd
  have hP : hemisphereTargetComparison f i ≫ pullback.snd _ _ =
      simplicialOvercategoryRestrict (fatJoinComparison (Equator i) point) rfl ≫
        simplicialOvercategoryRestrict (collapseUpper j) (collapseUpper_diagram f j) ≫
          simplicialOvercategoryRestrict (p := upperCylinderDiagram f j)
            (pushout.inl (SSet.ι₁ : Equator.{u} i ⟶ _) j) (pushout.inl_desc _ _ _) := by
    simp only [hemisphereTargetComparison, Category.assoc, h]
    rfl
  rw [hemisphereTargetEvaluation, ← Category.assoc, hP, cylinderEvaluation_eq, rightConeEvaluation]
  let I := (Δ[1] : SSet.{u})
  let m := vertexCylinder b
  let n := pushout.inl (SSet.ι₁ : Equator.{u} i ⟶ Equator i ⊗ I) j
  let s := collapseUpper j
  let t := fatJoinComparison (Equator.{u} i) point
  let p := rightConeDiagram f (Equator i)
  let q := upperCylinderDiagram f j
  let r := cylinderDiagram f (Equator i)
  have hn : n ≫ q = r := pushout.inl_desc _ _ _
  have hm : m ≫ r = edgeSimplex f := lift_snd_assoc _ _ _
  have hs : s ≫ t ≫ p = q := collapseUpper_diagram f j
  have ht : t ≫ p = t ≫ p := rfl
  have hnm := restrict_comp m n hn hm
  have hns := restrict_comp (m ≫ n) s hs ((Category.assoc _ _ _).trans (by rw [hn, hm]))
  have hts := restrict_comp ((m ≫ n) ≫ s) t ht
    ((Category.assoc _ _ _).trans (by rw [hs, Category.assoc, hn, hm]))
  change simplicialOvercategoryRestrict t ht ≫ simplicialOvercategoryRestrict s hs ≫
      simplicialOvercategoryRestrict n hn ≫ simplicialOvercategoryRestrict m hm = _
  rw [hnm, hns, hts]
  apply restrict_congr
  have h : n ≫ s = fatPointCylinder (Equator i) := pushout.inl_desc _ _ _
  rw [Category.assoc m n, h, Category.assoc]
  exact vertexCylinder_fatPointCylinder b

end TargetEvaluation

section SliceReassociation

local notation "SJ" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "SJinr" => LeanFormalizations.Quasicategories.simplicialJoinInr
local notation "SJmap" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor

variable {K L C : SSet.{u}} (p : L ⟶ C) (q : K ⟶ simplicialOvercategory p)

private abbrev joinExtension : SJ K L ⟶ C := (simplicialOvercategoryHomEquiv p K q).val

private theorem joinExtension_restrict {J : SSet.{u}} (a : J ⟶ K) :
    joinExtension p (a ≫ q) =
      (SJmap).map (a ×ₘ 𝟙 L) ≫ joinExtension p q :=
  simplicialOvercategoryHomEquiv_naturality p a q

set_option backward.isDefEq.respectTransparency false in
private def reassociationProbe (T : SSet.{u}) :
    (T ⟶ simplicialOvercategory q) ≃ (T ⟶ simplicialOvercategory (joinExtension p q)) := by
  let E := simplicialJoinAssociator T K L
  let h (g : SJ T K ⟶ simplicialOvercategory p) :
      SJinr T K ≫ g = q ↔
        (SJmap).map (SJinr T K ×ₘ 𝟙 L) ≫ joinExtension p g =
          joinExtension p q := by
    rw [← joinExtension_restrict]
    exact ⟨congrArg (joinExtension p), fun e ↦
      (simplicialOvercategoryHomEquiv p K).injective (Subtype.ext e)⟩
  refine (simplicialOvercategoryHomEquiv q T).trans (?_ : _ ≃
    { r : SJ T (SJ K L) ⟶ C // SJinr _ _ ≫ r = joinExtension p q })
      |>.trans (simplicialOvercategoryHomEquiv (joinExtension p q) T).symm
  refine
    { toFun := fun g ↦ ⟨E.inv ≫ joinExtension p g.val, ?_⟩
      invFun := fun r ↦ ⟨(simplicialOvercategoryHomEquiv p (SJ T K)).symm
        ⟨E.hom ≫ r.val, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have he : SJinr T (SJ K L) ≫ E.inv =
        (SJmap).map (SJinr T K ×ₘ 𝟙 L) := by
      rw [Iso.comp_inv_eq]
      exact (simplicialJoinMapInr_comp_associator T K L).symm
    rw [← Category.assoc, he]
    exact (h _).1 g.property
  · change SJinr (SJ T K) L ≫ E.hom ≫ r.val = p
    have hE : SJinr (SJ T K) L ≫ E.hom = SJinr K L ≫ SJinr T (SJ K L) := by
      rw [← simplicialJoinMapInr_comp_associator, ← Category.assoc,
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
    rw [← Category.assoc, hE, Category.assoc, r.property]
    exact (simplicialOvercategoryHomEquiv p K q).property
  · apply (h _).2
    rw [show joinExtension p ((simplicialOvercategoryHomEquiv p (SJ T K)).symm _) =
      E.hom ≫ r.val from congrArg Subtype.val (Equiv.apply_symm_apply _ _),
      ← Category.assoc]
    exact (congrArg (· ≫ r.val) (simplicialJoinMapInr_comp_associator T K L)).trans r.property
  · intro g
    apply Subtype.ext
    apply (simplicialOvercategoryHomEquiv p (SJ T K)).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    exact E.hom_inv_id_assoc _
  · intro r
    apply Subtype.ext
    change E.inv ≫ joinExtension p ((simplicialOvercategoryHomEquiv p (SJ T K)).symm _) = r.val
    rw [show joinExtension p ((simplicialOvercategoryHomEquiv p (SJ T K)).symm _) =
      E.hom ≫ r.val from congrArg Subtype.val (Equiv.apply_symm_apply _ _)]
    exact E.inv_hom_id_assoc _

private theorem reassociationProbe_val {T : SSet.{u}} (f : T ⟶ simplicialOvercategory q) :
    joinExtension (joinExtension p q) (reassociationProbe p q T f) =
      (simplicialJoinAssociator T K L).inv ≫ joinExtension p (joinExtension q f) := by
  exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem reassociationProbe_natural {T T' : SSet.{u}} (k : T ⟶ T')
    (f : T' ⟶ simplicialOvercategory q) :
    reassociationProbe p q T (k ≫ f) = k ≫ reassociationProbe p q T' f := by
  apply (simplicialOvercategoryHomEquiv _ T).injective
  apply Subtype.ext
  change joinExtension _ _ = joinExtension _ _
  simp only [reassociationProbe_val]
  erw [joinExtension_restrict q f k, joinExtension_restrict p
    (joinExtension q f) ((SJmap).map (k ×ₘ 𝟙 K)),
    joinExtension_restrict (joinExtension p q) _ k, reassociationProbe_val]
  have h := simplicialJoinAssociator_naturality k (𝟙 K) (𝟙 L)
  simp only [← prod_id, CategoryTheory.Functor.map_id] at h
  have hn : (simplicialJoinAssociator T K L).inv ≫
        (SJmap).map ((SJmap).map (k ×ₘ 𝟙 K) ×ₘ 𝟙 L) =
      (SJmap).map (k ×ₘ 𝟙 (SJ K L)) ≫ (simplicialJoinAssociator T' K L).inv := by
    rw [Iso.eq_comp_inv]
    exact (Iso.inv_comp_eq (simplicialJoinAssociator T K L)).2 h
  rw [← Category.assoc, hn, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Reassociate the join of any test diagram with the fixed diagram of a
slice. The fixed diagram need not be a point. -/
def diagramSliceReassociation :
    simplicialOvercategory q ≅ simplicialOvercategory
      (simplicialOvercategoryHomEquiv p K q).val where
  hom := reassociationProbe p q _ (𝟙 _)
  inv := (reassociationProbe p q _).symm (𝟙 _)
  hom_inv_id := by
    apply (reassociationProbe p q _).injective
    rw [reassociationProbe_natural, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← reassociationProbe_natural, Category.comp_id, Equiv.apply_symm_apply]

private theorem diagramSliceReassociation_probe {T : SSet.{u}} (f : T ⟶ simplicialOvercategory q) :
    joinExtension (joinExtension p q) (f ≫ (diagramSliceReassociation p q).hom) =
      (simplicialJoinAssociator T K L).inv ≫ joinExtension p (joinExtension q f) := by
  rw [diagramSliceReassociation, ← reassociationProbe_natural, Category.comp_id, reassociationProbe_val]

set_option backward.isDefEq.respectTransparency false in
/-- Join reassociation sends restriction of the fixed diagram to restriction
in the same factor of the reassociated join. -/
theorem diagramSliceReassociation_restrict {J : SSet.{u}} (a : J ⟶ K) :
    (diagramSliceReassociation p q).hom ≫
      simplicialOvercategoryRestrict ((SJmap).map (a ×ₘ 𝟙 L))
        (simplicialOvercategoryHomEquiv_naturality p a q).symm =
    simplicialOvercategoryRestrict a rfl ≫ (diagramSliceReassociation p (a ≫ q)).hom := by
  let T := simplicialOvercategory q
  apply (simplicialOvercategoryHomEquiv (joinExtension p (a ≫ q)) T).injective
  apply Subtype.ext
  change joinExtension _ _ = joinExtension _ _
  have h₀ :
      joinExtension (joinExtension p (a ≫ q))
          ((diagramSliceReassociation p q).hom ≫
            simplicialOvercategoryRestrict ((SJmap).map (a ×ₘ 𝟙 L))
              (simplicialOvercategoryHomEquiv_naturality p a q).symm) =
        (SJmap).map (𝟙 T ×ₘ (SJmap).map (a ×ₘ 𝟙 L)) ≫
          joinExtension (joinExtension p q) ((diagramSliceReassociation p q).hom) :=
    simplicialOvercategoryHomEquiv_restrict _ _ _
  have h₁ : joinExtension (joinExtension p q) ((diagramSliceReassociation p q).hom) =
      (simplicialJoinAssociator T K L).inv ≫ joinExtension p (joinExtension q (𝟙 T)) := by
    simpa only [Category.id_comp] using diagramSliceReassociation_probe p q (𝟙 T)
  have h₂ : joinExtension (a ≫ q) (simplicialOvercategoryRestrict a rfl) =
      (SJmap).map (𝟙 T ×ₘ a) ≫ joinExtension q (𝟙 T) := by
    have h := simplicialOvercategoryHomEquiv_restrict a rfl (𝟙 T)
    erw [Category.id_comp] at h
    exact h
  erw [h₀, diagramSliceReassociation_probe, h₁, h₂,
    joinExtension_restrict p (joinExtension q (𝟙 T)) ((SJmap).map (𝟙 T ×ₘ a)),
    ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, simplicialJoinAssociator_naturality, Iso.inv_hom_id_assoc]

end SliceReassociation

section SliceProjection

variable {K L C : SSet.{u}} (p : L ⟶ C) (q : K ⟶ simplicialOvercategory p)

private theorem joinExtension_inr :
    simplicialJoinInr K L ≫ joinExtension p q = p :=
  (simplicialOvercategoryHomEquiv p K q).property

set_option backward.isDefEq.respectTransparency false in
/-- The reassociation retains the projection into the original slice. -/
theorem diagramSliceReassociation_projection :
    (diagramSliceReassociation p q).hom ≫
      simplicialOvercategoryRestrict (simplicialJoinInr K L)
        (simplicialOvercategoryHomEquiv p K q).property =
      simplicialOvercategoryProjection q := by
  let T := simplicialOvercategory q
  apply (simplicialOvercategoryHomEquiv p T).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_restrict]
  have h : joinExtension (joinExtension p q) ((diagramSliceReassociation p q).hom) =
      (simplicialJoinAssociator T K L).inv ≫ joinExtension p (joinExtension q (𝟙 T)) := by
    simpa only [Category.id_comp] using diagramSliceReassociation_probe p q (𝟙 T)
  change _ ≫ joinExtension (joinExtension p q) ((diagramSliceReassociation p q).hom) =
    joinExtension p (simplicialOvercategoryProjection q)
  have hp := simplicialOvercategoryProjection_homEquiv q (𝟙 T)
  erw [Category.id_comp] at hp
  erw [h, hp, joinExtension_restrict, ← Category.assoc]
  have w : simplicialJoinBifunctor.map (𝟙 T ×ₘ simplicialJoinInr K L) ≫
      (simplicialJoinAssociator T K L).inv =
    simplicialJoinBifunctor.map (simplicialJoinInl T K ×ₘ 𝟙 L) := by
    erw [Iso.comp_inv_eq]
    exact (simplicialJoinMapInl_comp_associator T K L).symm
  erw [w]
  rfl

end SliceProjection

section OriginalTarget

variable {C K : SSet.{u}} {x y : C _⦋0⦌}

abbrev pointSlice (C : SSet.{u}) (y : C _⦋0⦌) :=
  simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)

abbrev pointClass {C : SSet.{u}} (y : C _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ C := SSet.const y

private theorem const_overcategory_join (f : Edge x y) :
    (simplicialOvercategoryHomEquiv (pointClass y) K (SSet.const (overcategoryVertex f))).val =
      rightConeDiagram f K := by
  let g : (Δ[0] : SSet.{u}) ⟶ pointSlice C y := SSet.const (overcategoryVertex f)
  have h : (simplicialOvercategoryHomEquiv (pointClass y) (Δ[0] : SSet.{u}) g).val =
      joinPointIso.hom ≫ edgeSimplex f := by
    rw [show g = SSet.yonedaEquiv.symm (overcategoryVertex f) from
      (SSet.yonedaEquiv_symm_zero _).symm, ← simplicialOvercategoryVertexEquiv_apply_val]
    exact simplicialOvercategoryVertexEquiv_overcategoryVertex f
  have w := simplicialOvercategoryHomEquiv_naturality (pointClass y) (pointMap K) g
  rw [SSet.comp_const, h] at w
  exact w

/-- The joined target identifies with the original cones in the codomain
slice of the given edge. -/
def rightConeSliceIso (f : Edge x y) (K : SSet.{u}) :
    simplicialOvercategory (SSet.const (overcategoryVertex f) : K ⟶ pointSlice C y) ≅
      simplicialOvercategory (rightConeDiagram f K) :=
  diagramSliceReassociation (pointClass y) _ ≪≫
    eqToIso (congrArg simplicialOvercategory (const_overcategory_join f))

private theorem rightConeDiagram_point (f : Edge x y) :
    joinPointIso.inv ≫ rightConeDiagram f (Δ[0] : SSet.{u}) = edgeSimplex f := by
  unfold rightConeDiagram
  rw [stdSimplex.isTerminalObj₀.hom_ext (pointMap point) (𝟙 point), ← prod_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]

def nativeBaseIso (f : Edge x y) :
    pointSlice (pointSlice C y) (overcategoryVertex f) ≅
      simplicialOvercategory (SSet.yonedaEquiv.symm f.edge) :=
  rightConeSliceIso f point ≪≫ restrictIso joinPointIso.symm (rightConeDiagram_point f)

private theorem restrict_diagram_eq {B : SSet.{u}} {p p' : K ⟶ C} {q q' : B ⟶ C}
    {a : B ⟶ K} (e : p = p') (d : q = q') (h : a ≫ p = q) (h' : a ≫ p' = q') :
    eqToHom (congrArg simplicialOvercategory e) ≫ simplicialOvercategoryRestrict a h' =
      simplicialOvercategoryRestrict a h ≫ eqToHom (congrArg simplicialOvercategory d) := by
  subst p' q'
  simp

private theorem diagramSliceReassociation_restrictTo {A B L : SSet.{u}} (p : L ⟶ C)
    {q : B ⟶ simplicialOvercategory p} {r : A ⟶ simplicialOvercategory p} (a : A ⟶ B)
    (h : a ≫ q = r) :
    (diagramSliceReassociation p q).hom ≫
      simplicialOvercategoryRestrict (simplicialJoinBifunctor.map (a ×ₘ 𝟙 L))
        ((simplicialOvercategoryHomEquiv_naturality p a q).symm.trans (congrArg (joinExtension p) h)) =
      simplicialOvercategoryRestrict a h ≫ (diagramSliceReassociation p r).hom := by
  subst r
  exact diagramSliceReassociation_restrict p q a

private theorem rightConeDiagram_restrict (f : Edge x y) {A : SSet.{u}} (a : A ⟶ K) :
    simplicialJoinBifunctor.map (a ×ₘ 𝟙 point) ≫ rightConeDiagram f K = rightConeDiagram f A := by
  unfold rightConeDiagram
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
    stdSimplex.isTerminalObj₀.hom_ext (a ≫ pointMap K) (pointMap A)]

private theorem rightConeSliceIso_restrict (f : Edge x y) {A : SSet.{u}} (a : A ⟶ K) :
    (rightConeSliceIso f K).hom ≫
      simplicialOvercategoryRestrict (simplicialJoinBifunctor.map (a ×ₘ 𝟙 point))
        (rightConeDiagram_restrict f a) =
      simplicialOvercategoryRestrict a (SSet.comp_const a (overcategoryVertex f)) ≫
        (rightConeSliceIso f A).hom := by
  simp only [rightConeSliceIso, Iso.trans_hom, eqToIso.hom, Category.assoc]
  have h := simplicialOvercategoryHomEquiv_naturality (pointClass y) a
    (SSet.const (overcategoryVertex f) : K ⟶ pointSlice C y)
  rw [SSet.comp_const] at h
  rw [restrict_diagram_eq (const_overcategory_join f) (const_overcategory_join f) h.symm
    (rightConeDiagram_restrict f a), ← Category.assoc]
  erw [diagramSliceReassociation_restrictTo (pointClass y) a (SSet.comp_const a (overcategoryVertex f)),
    Category.assoc]

/-- The comparison is over the actual last-vertex map in the original
codomain slice. -/
theorem rightConeSliceIso_evaluation (f : Edge x y) (b : (Δ[0] : SSet.{u}) ⟶ K) :
    (rightConeSliceIso f K).hom ≫ rightConeEvaluation f b =
      coneEvaluation (overcategoryVertex f) b ≫ (nativeBaseIso f).hom := by
  simp only [nativeBaseIso, Iso.trans_hom, rightConeEvaluation, coneEvaluation]
  rw [← Category.assoc (simplicialOvercategoryRestrict b _), ← rightConeSliceIso_restrict f b,
    Category.assoc]
  change _ = _ ≫ simplicialOvercategoryRestrict _ _ ≫
    simplicialOvercategoryRestrict joinPointIso.inv (rightConeDiagram_point f)
  rw [restrict_comp]

/-- The terminal endpoint of the classifier is the projection of the
original iterated slice. -/
theorem nativeBaseIso_projection (f : Edge x y) :
    (nativeBaseIso f).hom ≫ edgeTargetSlice f =
      simplicialOvercategoryProjection
        (SSet.const (overcategoryVertex f) : (Δ[0] : SSet.{u}) ⟶ pointSlice C y) := by
  simp only [nativeBaseIso, Iso.trans_hom, Category.assoc]
  have h : (restrictIso joinPointIso.symm (rightConeDiagram_point f)).hom ≫ edgeTargetSlice f =
      simplicialOvercategoryRestrict (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0])
        (by
          rw [← edgeJoin_inv_target, Category.assoc, rightConeDiagram_point]
          exact edgeSimplex_target f) := by
    change simplicialOvercategoryRestrict joinPointIso.inv (rightConeDiagram_point f) ≫
      simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (edgeSimplex_target f) = _
    rw [restrict_comp]
    exact restrict_congr edgeJoin_inv_target _ _
  rw [h]
  simp only [rightConeSliceIso, Iso.trans_hom, eqToIso.hom, Category.assoc]
  rw [restrict_diagram_eq (const_overcategory_join f) (rfl : pointClass y = pointClass y) _,
    eqToHom_refl, Category.comp_id, diagramSliceReassociation_projection]
  exact joinExtension_inr (pointClass y) (pointClass (overcategoryVertex f))

/-- The target comparison in the actual iterated slice, instantiated at
the original last vertex of the degree-\(i\) equator. -/
def nativeTargetComparison (f : Edge x y) (i : ℕ) :
    simplicialOvercategory (SSet.const (overcategoryVertex f) : Equator i ⟶ pointSlice C y) ⟶
      hemisphereTarget f i :=
  (rightConeSliceIso f (Equator i)).hom ≫ hemisphereTargetComparison f i

theorem nativeTargetComparison_evaluation (f : Edge x y) (i : ℕ) :
    nativeTargetComparison f i ≫ hemisphereTargetEvaluation f i =
      coneEvaluation (overcategoryVertex f) (SSet.const (boundaryLastVertex i)) ≫ (nativeBaseIso f).hom := by
  rw [nativeTargetComparison, Category.assoc, hemisphereTargetComparison_evaluation,
    rightConeSliceIso_evaluation]

theorem nativeTargetComparison_categoricalEquivalences [C.Quasicategory] (f : Edge x y) (i : ℕ) :
    categoricalEquivalences (nativeTargetComparison f i) :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (hemisphereTargetComparison_categoricalEquivalences f i)

end OriginalTarget

section EvaluatedProduct

variable {C : SSet.{u}} {a b : C _⦋0⦌}

private abbrev pairShape := ((Δ[0] : SSet.{u}) ⨿ Δ[0])

private def pairDiagram (a b : C _⦋0⦌) : pairShape ⟶ C :=
  coprod.desc (pointClass a) (pointClass b)

/-- The edge from the apex of a joined cone to the chosen diagram vertex. -/
def limitEvaluationEdge {K : SSet.{u}} (k : (Δ[0] : SSet.{u}) ⟶ K) :
    (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) K :=
  joinPointIso.inv ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k)

/-- The binary product in the original slice over the second factor, with
the actual edge obtained by restricting its limit cone. -/
structure EvaluatedProduct {C : SSet.{u}} (a b : C _⦋0⦌) where
  cone : simplicialJoin (Δ[0] : SSet.{u}) ((Δ[0] : SSet.{u}) ⨿ Δ[0]) ⟶ C
  cone_restrict : simplicialJoinInr _ _ ≫ cone = coprod.desc (pointClass a) (pointClass b)
  isLimit : IsLimitDiagram cone
  apex : C _⦋0⦌
  evaluation : Edge apex b
  evaluation_eq : SSet.yonedaEquiv.symm evaluation.edge =
    limitEvaluationEdge (coprod.inr : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⨿ Δ[0]) ≫ cone

private theorem pointJoinVertexEdge_target {K : SSet.{u}} (k : (Δ[0] : SSet.{u}) ⟶ K) :
    stdSimplex.δ (0 : Fin 2) ≫ limitEvaluationEdge k = k ≫ simplicialJoinInr (Δ[0] : SSet.{u}) K := by
  unfold limitEvaluationEdge
  erw [← Category.assoc, edgeJoin_inv_target, simplicialJoinInr_naturality]

private theorem limitEvaluationEdge_leftAnodyne {K : SSet.{u}} (k : (Δ[0] : SSet.{u}) ⟶ K) :
    leftAnodyneExtensions (limitEvaluationEdge k) := by
  let : Mono k := stdSimplex.isTerminalObj₀.mono_from _
  exact leftFibrations.llp.comp_mem _ _ (leftFibrations.llp.of_isIso _) (leftAnodyne_prefixPoint k)

/-- The coproduct of two degreewise small simplicial sets is degreewise small. -/
private theorem small_coprod {K : SSet.{max (u + 1) w}} [hK : FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} (K ⨿ K) := by
  intro d
  let E := (evaluation SimplexCategoryᵒᵖ (Type (max (u + 1) w))).obj d
  let : Small.{u} (K.obj d) := hK d
  let e := (asIso (coprodComparison E K K)).symm ≪≫ Types.binaryCoproductIso (K.obj d) (K.obj d)
  exact small_of_injective e.toEquiv.injective

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Presentability supplies this product at the same smallness bound as the
sphere terms. -/
theorem exists_evaluatedProduct {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsIndPresentableQuasicategory.{u,w} C) (a b : C _⦋0⦌) :
    Nonempty (EvaluatedProduct a b) := by
  let : FunctorToTypes.Small.{u} (Δ[0] : SSet.{max (u + 1) w}) := fun _ ↦ inferInstance
  let : FunctorToTypes.Small.{u} (pairShape : SSet.{max (u + 1) w}) :=
    small_coprod
  obtain ⟨q, hq, hlim⟩ := ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).2
    hC).exists_limitDiagram (pairDiagram a b)
  change simplicialJoinInr _ _ ≫ q = pairDiagram a b at hq
  let k : (Δ[0] : SSet.{max (u + 1) w}) ⟶ pairShape := coprod.inr
  let e := limitEvaluationEdge k ≫ q
  have he : stdSimplex.δ (0 : Fin 2) ≫ e = pointClass b := by
    change _ ≫ (limitEvaluationEdge k ≫ q) = _
    erw [← Category.assoc, pointJoinVertexEdge_target, Category.assoc, hq]
    exact coprod.inr_desc _ _
  let ev : Edge (C.δ 1 (SSet.yonedaEquiv e)) b :=
    ⟨SSet.yonedaEquiv e, rfl, by
      change C.δ 0 (SSet.yonedaEquiv e) = b
      rw [← stdSimplex.yonedaEquiv_δ_comp, he, SSet.yonedaEquiv_const]⟩
  exact ⟨⟨q, hq, hlim, _, ev, Equiv.symm_apply_apply _ _⟩⟩

private theorem pairSlices_isPullback (a b : C _⦋0⦌) :
    IsPullback
      (simplicialOvercategoryRestrict (p := pairDiagram a b) coprod.inl (coprod.inl_desc _ _))
      (simplicialOvercategoryRestrict (p := pairDiagram a b) coprod.inr (coprod.inr_desc _ _))
      (simplicialOvercategoryProjection (pointClass a))
      (simplicialOvercategoryProjection (pointClass b)) := by
  let Z := (⊥_ SSet.{u})
  let p : Z ⟶ C := initial.to C
  let π := simplicialOvercategoryProjection p
  let : IsIso π := HigherToposTheory.isIso_simplicialOvercategoryProjection_of_isInitial (E := Z) initialIsInitial p
  have po : IsPushout (initial.to (Δ[0] : SSet.{u})) (initial.to (Δ[0] : SSet.{u}))
      coprod.inl coprod.inr := IsPushout.of_hasBinaryCoproduct' (Δ[0] : SSet.{u}) Δ[0]
  let r₁ := simplicialOvercategoryRestrict (initial.to (Δ[0] : SSet.{u}))
    (initial.hom_ext (_ ≫ pointClass a) p)
  let r₂ := simplicialOvercategoryRestrict (initial.to (Δ[0] : SSet.{u}))
    (initial.hom_ext (_ ≫ pointClass b) p)
  have pb : IsPullback
      (simplicialOvercategoryRestrict (p := pairDiagram a b) coprod.inl (coprod.inl_desc _ _))
      (simplicialOvercategoryRestrict (p := pairDiagram a b) coprod.inr (coprod.inr_desc _ _)) r₁ r₂ :=
    isPullback_simplicialOvercategoryRestrict_of_isPushout po (coprod.inl_desc _ _) (coprod.inr_desc _ _)
      (initial.hom_ext (_ ≫ pointClass a) p) (initial.hom_ext (_ ≫ pointClass b) p)
  refine pb.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso π) ?_ ?_ ?_ ?_
  · simp
  · simp
  · exact (simplicialOvercategoryRestrict_projection _ _).trans (Category.id_comp _).symm
  · exact (simplicialOvercategoryRestrict_projection _ _).trans (Category.id_comp _).symm

private def pairSlicesIso (a b : C _⦋0⦌) :
    simplicialOvercategory (pairDiagram a b) ≅ pullback
      (simplicialOvercategoryProjection (pointClass a)) (simplicialOvercategoryProjection (pointClass b)) :=
  (pairSlices_isPullback a b).isoPullback

set_option backward.isDefEq.respectTransparency false in
private def productConeRestriction (P : EvaluatedProduct a b) :
    simplicialOvercategory P.cone ⟶ simplicialOvercategory (pairDiagram a b) :=
  simplicialOvercategoryRestrict (simplicialJoinInr _ _) P.cone_restrict

set_option backward.isDefEq.respectTransparency false in
private def productConeToEdge (P : EvaluatedProduct a b) :
    simplicialOvercategory P.cone ⟶ simplicialOvercategory (edgeSimplex P.evaluation) :=
  simplicialOvercategoryRestrict (limitEvaluationEdge coprod.inr) P.evaluation_eq.symm

/-- The map from the joined product limit cone to the actual product of
the two represented families. -/
def productConeToPair (P : EvaluatedProduct a b) :
    simplicialOvercategory P.cone ⟶
      pullback (simplicialOvercategoryProjection (pointClass a))
        (simplicialOvercategoryProjection (pointClass b)) :=
  productConeRestriction P ≫ (pairSlicesIso a b).hom

/-- The other leg of the product comparison, over the original point slice
of the second factor. -/
def productConeToRepresentable (P : EvaluatedProduct a b) :
    simplicialOvercategory P.cone ⟶ pointSlice (pointSlice C b) (overcategoryVertex P.evaluation) :=
  productConeToEdge P ≫ (edgeSliceIso P.evaluation).inv

set_option backward.isDefEq.respectTransparency false in
theorem productConeToRepresentable_projection (P : EvaluatedProduct a b) :
    productConeToRepresentable P ≫ simplicialOvercategoryProjection (pointClass (overcategoryVertex P.evaluation)) =
      productConeToPair P ≫ pullback.snd _ _ := by
  rw [productConeToRepresentable, Category.assoc, ← edgeSliceIso_projection, Iso.inv_hom_id_assoc]
  unfold productConeToEdge productConeToPair
  rw [Category.assoc, show (pairSlicesIso a b).hom ≫ pullback.snd _ _ =
    simplicialOvercategoryRestrict (p := pairDiagram a b) coprod.inr (coprod.inr_desc _ _) from
      (pairSlices_isPullback a b).isoPullback_hom_snd]
  unfold productConeRestriction
  erw [restrict_comp, restrict_comp]
  exact restrict_congr
    (pointJoinVertexEdge_target (coprod.inr : (Δ[0] : SSet.{u}) ⟶ pairShape)) _ _

theorem productConeToPair_trivialKanFibrations (P : EvaluatedProduct a b) :
    trivialKanFibrations (productConeToPair P) :=
  trivialKanFibrations.comp_mem _ _ (trivial_restrict_of_limit P.cone P.cone_restrict P.isLimit)
    (trivialKanFibrations.of_isIso _)

set_option backward.isDefEq.respectTransparency false in
theorem productConeToRepresentable_trivialKanFibrations [C.Quasicategory] (P : EvaluatedProduct a b) :
    trivialKanFibrations (productConeToRepresentable P) :=
  trivialKanFibrations.comp_mem _ _
    (trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne _
      (limitEvaluationEdge_leftAnodyne (coprod.inr : (Δ[0] : SSet.{u}) ⟶ pairShape)) P.evaluation_eq.symm) (trivialKanFibrations.of_isIso _)

end EvaluatedProduct

section SplitRestriction

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {C K L : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}

private theorem constFinal_projection_trivial (hx : IsFinal C x)
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hLim : IsLimitDiagram q) :
    trivialKanFibrations (simplicialOvercategoryProjection (SSet.const x : K ⟶ C)) := by
  let a := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ q)
  have hA : IsFinal C a := by
    apply (isTruncatedObject_neg_two_iff_isFinal a).1
    apply hLim.isTruncatedObject
    intro v
    rw [hq]
    have h0 : (⦋0⦌.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) := by
      apply Quiver.Hom.unop_inj
      apply SimplexCategory.Hom.ext
      apply DFunLike.ext
      intro j
      exact @Subsingleton.elim (Fin 1) inferInstance _ _
    change IsTruncatedObject (-2) (C.map (⦋0⦌.const ⦋0⦌ 0).op x)
    rw [h0, CategoryTheory.Functor.map_id]
    exact (isTruncatedObject_neg_two_iff_isFinal x).2 hx
  have ha : simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ q = SSet.const a := by
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_const _).symm
  let r := simplicialOvercategoryRestrict (simplicialJoinInl _ _) ha
  let s := simplicialOvercategoryRestrict (simplicialJoinInr _ _) hq
  have htR : trivialKanFibrations r :=
    trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne _
      (leftAnodyneExtensions_simplicialJoinInl_point _) _
  have htS : trivialKanFibrations s := trivial_restrict_of_limit q hq hLim
  have hW : s ≫ simplicialOvercategoryProjection (SSet.const x : K ⟶ C) =
      r ≫ simplicialOvercategoryProjection (pointClass a) := by
    rw [simplicialOvercategoryRestrict_projection, simplicialOvercategoryRestrict_projection]
  exact trivial_of_rightFibration_categorical (isRightFibration_simplicialOvercategoryProjection _)
    (categoricalEquivalences.of_precomp _ _ (categorical_of_trivial htS)
      (hW.symm ▸ categoricalEquivalences.comp_mem _ _ (categorical_of_trivial htR)
        (categorical_of_trivial ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection a).1 hA))))

omit [C.Quasicategory] in
private theorem cylinderBottom_diagram (f : Edge x y) (K : SSet.{u}) :
    SSet.ι₀ ≫ cylinderDiagram f K = SSet.const x := by
  rw [cylinderDiagram, ← Category.assoc, SSet.ι₀_snd]
  have hx := f.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero x)
  have w := congrArg (stdSimplex.isTerminalObj₀.from K ≫ ·) hx
  rw [← Category.assoc, stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const] at w
  exact w

private theorem cylinderFinal_projection_trivial (f : Edge x y) (hx : IsFinal C x)
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hLim : IsLimitDiagram q) :
    trivialKanFibrations (simplicialOvercategoryProjection (cylinderDiagram f K)) := by
  let r := simplicialOvercategoryRestrict SSet.ι₀ (cylinderBottom_diagram f K)
  have hr : trivialKanFibrations r :=
    trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne _
      (leftAnodyneExtensions_initialCylinderEndpoint K) _
  have h := trivialKanFibrations.comp_mem r _ hr (constFinal_projection_trivial hx q hq hLim)
  rwa [simplicialOvercategoryRestrict_projection] at h

private theorem cylinderRestrict_trivial_of_final (f : Edge x y) (j : K ⟶ L) [Mono j]
    (hx : IsFinal C x)
    (qK : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (qL : simplicialJoin (Δ[0] : SSet.{u}) L ⟶ C)
    (hK : simplicialJoinInr _ _ ≫ qK = SSet.const x)
    (hL : simplicialJoinInr _ _ ≫ qL = SSet.const x)
    (hk : IsLimitDiagram qK) (hl : IsLimitDiagram qL) :
    trivialKanFibrations (cylinderRestrict f j) := by
  let : Mono (j ▷ (Δ[1] : SSet.{u})) := by
    constructor
    intro P l r h
    apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono j).1
      simpa only [Category.assoc, whiskerRight_fst] using
        congrArg (· ≫ fst L (Δ[1] : SSet.{u})) h
    · simpa only [Category.assoc, whiskerRight_snd] using
        congrArg (· ≫ snd L (Δ[1] : SSet.{u})) h
  apply trivial_of_rightFibration_categorical
  · exact isRightFibration_simplicialOvercategoryRestrict _ _
  · apply categoricalEquivalences.of_postcomp _ (simplicialOvercategoryProjection (cylinderDiagram f K))
      (categorical_of_trivial (cylinderFinal_projection_trivial f hx qK hK hk))
    rw [cylinderRestrict, simplicialOvercategoryRestrict_projection]
    exact categorical_of_trivial (cylinderFinal_projection_trivial f hx qL hL hl)

omit [C.Quasicategory] in
/-- Restricting the lifted lower hemisphere is the base change of
restriction of the cylinder along the actual equator. -/
theorem hemisphereRestriction_isPullback (f : Edge x y) (i : ℕ) :
    IsPullback (hemisphereRestriction f i)
      (pullback.snd (simplicialOvercategoryRestrict (lowerSphere i) (SSet.comp_const _ y))
        (cylinderTop f (Lower i)))
      (pullback.snd (simplicialOvercategoryRestrict (equatorUpper i) (SSet.comp_const _ y))
        (cylinderTop f (Equator i)))
      (cylinderRestrict f (equatorLower i)) := by
  let a := simplicialOvercategoryRestrict (lowerSphere i) (SSet.comp_const _ y)
  let b := simplicialOvercategoryRestrict (upperSphere i) (SSet.comp_const _ y)
  let c := simplicialOvercategoryRestrict (equatorLower i) (SSet.comp_const _ y)
  let d := simplicialOvercategoryRestrict (equatorUpper i) (SSet.comp_const _ y)
  let p := cylinderTop f (Lower i)
  let q := cylinderTop f (Equator i)
  let r := cylinderRestrict f (equatorLower i)
  have pb : IsPullback b a d c :=
    (isPullback_simplicialOvercategoryRestrict_of_isPushout (isPushout_hemispheres i) _ _ _ _).flip
  have h : IsPullback (hemisphereRestriction f i ≫ pullback.fst d q)
      (pullback.snd a p) d (r ≫ q) := by
    rw [hemisphereRestriction, pullback.lift_fst, cylinderRestrict_cylinderTop]
    exact (IsPullback.of_hasPullback a p).paste_horiz pb
  exact h.of_right (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback d q)

/-- If the source of the supplied arrow is final, the same hemisphere map
is a trivial Kan fibration. The two limits here are limits of the constant
diagrams on the final source. -/
theorem hemisphereRestriction_trivial_of_final (f : Edge x y) (i : ℕ) (hx : IsFinal C x)
    (qE : simplicialJoin (Δ[0] : SSet.{u}) (Equator i) ⟶ C)
    (qL : simplicialJoin (Δ[0] : SSet.{u}) (Lower i) ⟶ C)
    (hE : simplicialJoinInr _ _ ≫ qE = SSet.const x)
    (hL : simplicialJoinInr _ _ ≫ qL = SSet.const x)
    (he : IsLimitDiagram qE) (hl : IsLimitDiagram qL) :
    trivialKanFibrations (hemisphereRestriction f i) := by
  let : Mono (equatorLower.{u} i) := mono_equatorLower i
  exact trivialKanFibrations.of_isPullback (hemisphereRestriction_isPullback f i).flip
    (cylinderRestrict_trivial_of_final f _ hx qE qL hE hL he hl)

end SplitRestriction

section PointedRestriction

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {C : SSet.{u}} {x y : C _⦋0⦌}

private def coneConstant (y : C _⦋0⦌) (K : SSet.{u}) :
    pointSlice C y ⟶ simplicialOvercategory (SSet.const y : K ⟶ C) :=
  simplicialOvercategoryRestrict (stdSimplex.isTerminalObj₀.from K) (SSet.comp_const _ y)

private theorem coneConstant_restrict {K L : SSet.{u}} (j : K ⟶ L) :
    coneConstant y L ≫ simplicialOvercategoryRestrict j (SSet.comp_const j y) = coneConstant y K := by
  rw [coneConstant, coneConstant, restrict_comp]
  exact restrict_congr (stdSimplex.isTerminalObj₀.hom_ext _ _) _ _

private def cylinderConstant (f : Edge x y) (K : SSet.{u}) :
    simplicialOvercategory (edgeSimplex f) ⟶ simplicialOvercategory (cylinderDiagram f K) :=
  simplicialOvercategoryRestrict (p := edgeSimplex f) (r := cylinderDiagram f K) (snd K (Δ[1] : SSet.{u})) rfl

set_option backward.isDefEq.respectTransparency false in
private theorem cylinderConstant_restrict (f : Edge x y) {K L : SSet.{u}} (j : K ⟶ L) :
    cylinderConstant f L ≫ cylinderRestrict f j = cylinderConstant f K := by
  rw [cylinderConstant, cylinderConstant, cylinderRestrict, restrict_comp]
  exact restrict_congr (whiskerRight_snd _ _) _ _

set_option backward.isDefEq.respectTransparency false in
private theorem cylinderConstant_top (f : Edge x y) (K : SSet.{u}) :
    cylinderConstant f K ≫ cylinderTop f K = edgeTargetSlice f ≫ coneConstant y K := by
  rw [cylinderConstant, cylinderTop, edgeTargetSlice, coneConstant, restrict_comp, restrict_comp]
  apply restrict_congr
  rw [SSet.ι₁_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem cylinderConstant_evaluation (f : Edge x y) {K : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ K) :
    cylinderConstant f K ≫ cylinderEvaluation f b = 𝟙 _ := by
  rw [cylinderConstant, cylinderEvaluation_eq, restrict_comp, ← restrict_id (edgeSimplex f)]
  exact restrict_congr (lift_snd _ _) _ _

/-- The constant sphere and constant lower lift give the distinguished
section over the original edge classifier. -/
def hemisphereSourcePoint (f : Edge x y) (i : ℕ) :
    simplicialOvercategory (SSet.yonedaEquiv.symm f.edge) ⟶ hemisphereSource f i :=
  pullback.lift (edgeTargetSlice f ≫ coneConstant y (Sphere i)) (cylinderConstant f (Lower i)) (by
    rw [Category.assoc, coneConstant_restrict, cylinderConstant_top])

/-- The constant upper hemisphere and equator give the distinguished section
over the same original edge classifier. -/
def hemisphereTargetPoint (f : Edge x y) (i : ℕ) :
    simplicialOvercategory (SSet.yonedaEquiv.symm f.edge) ⟶ hemisphereTarget f i :=
  pullback.lift (edgeTargetSlice f ≫ coneConstant y (Upper i)) (cylinderConstant f (Equator i)) (by
    rw [Category.assoc, coneConstant_restrict, cylinderConstant_top])

theorem hemisphereSourcePoint_evaluation (f : Edge x y) (i : ℕ) :
    hemisphereSourcePoint f i ≫ hemisphereSourceEvaluation f i = 𝟙 _ := by
  rw [hemisphereSourceEvaluation, ← Category.assoc, hemisphereSourcePoint, pullback.lift_snd,
    cylinderConstant_evaluation]

theorem hemisphereTargetPoint_evaluation (f : Edge x y) (i : ℕ) :
    hemisphereTargetPoint f i ≫ hemisphereTargetEvaluation f i = 𝟙 _ := by
  rw [hemisphereTargetEvaluation, ← Category.assoc, hemisphereTargetPoint, pullback.lift_snd,
    cylinderConstant_evaluation]

/-- The actual restriction carries the constant family of lower lifts
to the constant family of equator lifts, over the entire classifier. -/
theorem hemisphereRestriction_point (f : Edge x y) (i : ℕ) :
    hemisphereSourcePoint f i ≫ hemisphereRestriction f i = hemisphereTargetPoint f i := by
  apply pullback.hom_ext
  · simp only [Category.assoc, hemisphereRestriction, pullback.lift_fst, hemisphereSourcePoint,
      hemisphereTargetPoint]
    rw [pullback.lift_fst_assoc, Category.assoc, coneConstant_restrict]
  · simp only [Category.assoc, hemisphereRestriction, pullback.lift_snd, hemisphereSourcePoint,
      hemisphereTargetPoint]
    rw [pullback.lift_snd_assoc, cylinderConstant_restrict]


theorem lowerSphere_mono (i : ℕ) : Mono (lowerSphere.{u} i) := by
  have hm : Mono (prefixPointJoinBoundaryToBoundary.{u} (i + 1) ≫ (boundary (i + 2)).ι) := by
    rw [prefixPointJoinBoundaryToBoundary_ι]
    let : Mono (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ (boundary (i + 1)).ι)) :=
      LeanFormalizations.Quasicategories.simplicialJoin_map_mono _ _
    infer_instance
  exact mono_of_mono_fac (rfl : lowerSphere i ≫ (boundary (i + 2)).ι = _)

end PointedRestriction

section Triangle

variable {C : SSet.{u}} {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}

local notation "P" => (SSet.const z : Δ[0] ⟶ C)

private theorem triangleJoin_face (i : Fin 2) :
    simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (HigherToposTheory.simplicialJoinStdIso 1 0).hom =
        joinPointIso.hom ≫ stdSimplex.δ i.castSucc := by
  have h := HigherToposTheory.simplicialJoinStdIso_naturality.{u}
    (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at h
  refine h.trans (congrArg _ ?_)
  rw [CosimplicialObject.δ]
  congr 1
  ext j : 3
  fin_cases i <;> fin_cases j <;> rfl

private theorem triangleJoin_inl :
    simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫
      (HigherToposTheory.simplicialJoinStdIso 1 0).hom = stdSimplex.δ 2 := by
  rw [HigherToposTheory.simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i <;> rfl

private theorem triangleJoin_inr :
    simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] ≫
      (HigherToposTheory.simplicialJoinStdIso 1 0).hom =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
  rw [HigherToposTheory.simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i; rfl

private def triangleSliceMap (σ : Edge.CompStruct f g h) :
    (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory P :=
  (simplicialOvercategoryHomEquiv P _).symm
    ⟨(HigherToposTheory.simplicialJoinStdIso 1 0).hom ≫ SSet.yonedaEquiv.symm σ.simplex, by
      rw [← Category.assoc, triangleJoin_inr, Category.assoc,
        stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₀]
      exact edgeSimplex_target g⟩

private theorem triangleSliceMap_face (σ : Edge.CompStruct f g h)
    (i : Fin 2) {a : C _⦋0⦌} (e : Edge a z)
    (he : C.δ i.castSucc σ.simplex = e.edge) :
    (simplicialOvercategory P).δ i (SSet.yonedaEquiv (triangleSliceMap σ)) =
      overcategoryVertex e := by
  apply (simplicialOvercategoryVertexEquiv P).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
    simplicialOvercategoryVertexEquiv_apply_val, ← stdSimplex.yonedaEquiv_δ_comp,
    Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality, triangleSliceMap,
    Equiv.apply_symm_apply]
  change simplicialJoinBifunctor.map
    (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (HigherToposTheory.simplicialJoinStdIso 1 0).hom ≫ SSet.yonedaEquiv.symm σ.simplex = _
  rw [← Category.assoc, triangleJoin_face, Category.assoc,
    stdSimplex.δ_comp_yonedaEquiv_symm, he]

/-- View the supplied triangle as the edge from the actual composite to
the second edge, in the original slice over the last vertex. -/
def triangleEdgeInSlice (σ : Edge.CompStruct f g h) :
    Edge (overcategoryVertex h) (overcategoryVertex g) :=
  ⟨SSet.yonedaEquiv (triangleSliceMap σ), triangleSliceMap_face σ 1 _ σ.d₁,
    triangleSliceMap_face σ 0 _ σ.d₀⟩

/-- On the actual slice projection the edge is the supplied first edge. -/
theorem triangleEdgeInSlice_projection (σ : Edge.CompStruct f g h) :
    SSet.yonedaEquiv.symm ((triangleEdgeInSlice σ).map
      (simplicialOvercategoryProjection P)).edge = SSet.yonedaEquiv.symm f.edge := by
  change SSet.yonedaEquiv.symm
    ((simplicialOvercategoryProjection P).app (op ⦋1⦌) (SSet.yonedaEquiv (triangleSliceMap σ))) = _
  rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply,
    simplicialOvercategoryProjection_homEquiv, triangleSliceMap, Equiv.apply_symm_apply]
  change simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫
    (HigherToposTheory.simplicialJoinStdIso 1 0).hom ≫
      SSet.yonedaEquiv.symm σ.simplex = _
  rw [← Category.assoc, triangleJoin_inl, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂]

/-- On the original supplied triangle, the coherent restriction is a
natural transformation on arbitrary test diagrams over its slice classifier. -/
def triangleHemisphereSectionRestriction (σ : Edge.CompStruct f g h) (i : ℕ) :
    sectionSpaceFunctor (hemisphereSourceEvaluation (triangleEdgeInSlice σ) i) ⟶
      sectionSpaceFunctor (hemisphereTargetEvaluation (triangleEdgeInSlice σ) i) :=
  hemisphereSectionRestriction (triangleEdgeInSlice σ) i

end Triangle

end

end HigherToposTheory.RelativeHomotopyBoundary
