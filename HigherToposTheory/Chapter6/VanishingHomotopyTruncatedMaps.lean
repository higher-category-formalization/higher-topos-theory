module

public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter2.StrongFinality
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.SpacesCotensorPoints
import all LeanFormalizations.Quasicategories.EnrichedEquivalence

/-!
# Maps from sphere cotensors to discrete objects

This file unwinds the vanishing of a homotopy group,
[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676)
(April 9, 2017, printed p. 658), into a statement about maps into discrete objects. Let `C` be a
quasicategory with pullbacks and a final object, let `x` be an object with trivial homotopy group
in degree `n`, and let `ev : x ^ Sⁿ → x` be the evaluation at the base point.

- `HasTrivialHomotopyGroup.bijective_sphereEvaluation_comp`: for a `0`-truncated object `T`,
  composition with `ev` is a bijection from the maps `x → T` to the maps `x ^ Sⁿ → T` in the
  homotopy category. The cotensor is any limit cone on the constant sphere, not only the one that
  occurs in the definition. `HasTrivialHomotopyGroup.exists_sphereEvaluation_comp_eq` is the
  existence part. For a cone over the constant sphere the evaluation is `sphereEvaluation`.
- `IsNConnective.hasTrivialHomotopyGroup_source`: if `x → t` is `n`-connective and `t` is final,
  then the homotopy groups of `x` itself are trivial below degree `n`. HTT Definition 6.5.1.10
  gives this for the object `x → t` of the slice over `t`.
- `IsLocalizationMorphism.bijective_homMk_comp`: the universal property of a localization
  morphism on Hom sets of the homotopy category.

For the existence part, a map `φ : x ^ Sⁿ → T` gives a map from `ev` to the projection
`x × T → x` in the slice over `x`. This projection is a base change of `T → t`, so it is
`0`-truncated, and the map factors through the `0`-truncation of `ev`, which is final over `x`.
The factorization is a section of the projection, and its second component is the required map
`x → T`. Uniqueness holds because the constant spheres are a section of `ev`.

The proof works in the homotopy category of the slice and uses the full comparison
`overHomotopyFunctor` with the slice of the homotopy category (HTT Remark 6.2.2.3).

The private lemma `exists_hom_to_pullback` adapts the proof of `exists_lift_of_isCartesianEdge_aux`
in the open Book pull request #1064 by Dharmavati213 (HTT Proposition 6.2.3.10). The version here
also controls the second projection of the pullback.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint simplicialJoinBifunctor simplicialJoinInr
  simplicialJoin IsFinal boundaryLastVertex arrowVertexOfEdge arrowVertexOfEdge_endpoint_zero
  arrowVertexOfEdge_endpoint_one homMk_evaluatedEdge_arrowVertexOfEdge
  exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (comparison evaluatedEdge
  evaluatedEdge_naturality exists_edge_of_comparison_hom compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section Localization

private theorem bijective_eEdge_comp {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {a b : C _⦋0⦌} (e : Edge a b)
    (h : IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge)) {z : C _⦋0⦌}
    (hz : P (SSet.HomotopyCategory.mk z)) :
    Function.Bijective fun k : eVertex C b ⟶ eVertex C z ↦ eEdge e ≫ k := by
  have hiso : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge e)
      (eVertex C z)) := isIso_preHom_of_localizationMorphism P e h z hz
  have hcomp (k : eVertex C b ⟶ eVertex C z) :
      eHomEquiv SimplicialGeometricHomotopyCategory k ≫
        eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge e) (eVertex C z) =
      eHomEquiv SimplicialGeometricHomotopyCategory (eEdge e ≫ k) :=
    LeanFormalizations.Quasicategories.EnrichedEquivalence.precomp _ (eEdge e) k
  constructor
  · intro k l hkl
    apply (eHomEquiv SimplicialGeometricHomotopyCategory).injective
    rw [← cancel_mono (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge e)
      (eVertex C z)), hcomp, hcomp]
    exact congrArg _ hkl
  · intro g
    refine ⟨(eHomEquiv SimplicialGeometricHomotopyCategory).symm
      (eHomEquiv SimplicialGeometricHomotopyCategory g ≫
        inv (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge e) (eVertex C z))), ?_⟩
    apply (eHomEquiv SimplicialGeometricHomotopyCategory).injective
    dsimp only
    rw [← hcomp, Equiv.apply_symm_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The universal property of a localization morphism, read in the homotopy category. -/
theorem IsLocalizationMorphism.bijective_homMk_comp {C : SSet.{u}} [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory} {a b : C _⦋0⦌} {e : Edge a b}
    (h : IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge)) {z : C _⦋0⦌}
    (hz : P (SSet.HomotopyCategory.mk z)) :
    Function.Bijective fun s : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z ↦ homMk e ≫ s := by
  have hb := bijective_eEdge_comp P e h hz
  let G := hoToForgetEnrichment C
  let conj (x : C _⦋0⦌) : (HomotopyCategory.mk x ⟶ HomotopyCategory.mk z) ≃
      (eVertex C x ⟶ eVertex C z) :=
    (hoToForgetEnrichmentFF C).homEquiv.trans
      (Iso.homCongr (eqToIso (hoToForgetEnrichment_obj x)) (eqToIso (hoToForgetEnrichment_obj z)))
  have hconj (s : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z) :
      conj a (homMk e ≫ s) = eEdge e ≫ conj b s := by
    rw [eEdge_eq]
    simp [conj, Functor.FullyFaithful.homEquiv]
  have heq : (fun s : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z ↦ homMk e ≫ s) =
      (conj a).symm ∘ (fun k ↦ eEdge e ≫ k) ∘ conj b := by
    funext s
    simp only [Function.comp_apply, ← hconj, Equiv.symm_apply_apply]
  rw [heq]
  exact (conj a).symm.bijective.comp (hb.comp (conj b).bijective)

end Localization

/-! ### Morphisms of a point slice -/

private theorem overVertexEdgeStruct_overcategoryVertex_edge {C : SSet.{u}} {a x : C _⦋0⦌}
    (f : Edge a x) : (overVertexEdgeStruct x (overcategoryVertex f)).edge = f.edge := by
  change SSet.yonedaEquiv (overVertexEdge x (overcategoryVertex f)) = f.edge
  rw [overVertexEdge, simplicialOvercategoryVertexEquiv_overcategoryVertex,
    Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

/-- The slice projection sends the vertex of an edge to the source of that edge. -/
theorem simplicialOvercategoryProjection_overcategoryVertex {C : SSet.{u}} {a x : C _⦋0⦌}
    (f : Edge a x) :
    (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌)
      (overcategoryVertex f) = a := by
  rw [← (overVertexEdgeStruct x (overcategoryVertex f)).src_eq,
    overVertexEdgeStruct_overcategoryVertex_edge, f.src_eq]

private theorem overHomotopyFunctor_overcategoryVertex {C : SSet.{u}} {a x : C _⦋0⦌}
    (f : Edge a x) : (overHomotopyFunctor x).obj (HomotopyCategory.mk (overcategoryVertex f)) =
      Over.mk (homMk f) := by
  rw [overHomotopyFunctor_obj_mk]
  have key {b : C _⦋0⦌} (g : Edge b x) (h : g.edge = f.edge) :
      Over.mk (homMk g) = Over.mk (homMk f) := by
    have hb : b = a := by rw [← g.src_eq, h, f.src_eq]
    subst hb
    rw [show g = f from Edge.ext h]
  exact key _ (overVertexEdgeStruct_overcategoryVertex_edge f)

private def overIso {C : SSet.{u}} {a x : C _⦋0⦌} (f : Edge a x) :
    (overHomotopyFunctor x).obj (HomotopyCategory.mk (overcategoryVertex f)) ≅ Over.mk (homMk f) :=
  eqToIso (overHomotopyFunctor_overcategoryVertex f)

/-- The map of sources underlying a map between vertices of a point slice. -/
private def sourceHom {C : SSet.{u}} {a b x : C _⦋0⦌} {f : Edge a x} {g : Edge b x}
    (k : HomotopyCategory.mk (overcategoryVertex f) ⟶
      HomotopyCategory.mk (overcategoryVertex g)) :
    HomotopyCategory.mk a ⟶ HomotopyCategory.mk b :=
  ((overIso f).inv ≫ (overHomotopyFunctor x).map k ≫ (overIso g).hom).left

private theorem sourceHom_comp_homMk {C : SSet.{u}} {a b x : C _⦋0⦌} {f : Edge a x} {g : Edge b x}
    (k : HomotopyCategory.mk (overcategoryVertex f) ⟶
      HomotopyCategory.mk (overcategoryVertex g)) : sourceHom k ≫ homMk g = homMk f :=
  Over.w ((overIso f).inv ≫ (overHomotopyFunctor x).map k ≫ (overIso g).hom)

private theorem sourceHom_comp {C : SSet.{u}} {a b c x : C _⦋0⦌} {f : Edge a x} {g : Edge b x}
    {h : Edge c x}
    (k : HomotopyCategory.mk (overcategoryVertex f) ⟶ HomotopyCategory.mk (overcategoryVertex g))
    (l : HomotopyCategory.mk (overcategoryVertex g) ⟶ HomotopyCategory.mk (overcategoryVertex h)) :
    sourceHom (k ≫ l) = sourceHom k ≫ sourceHom l := by
  simp only [sourceHom, ← Over.comp_left]
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

private theorem exists_sourceHom_eq {C : SSet.{u}} [C.Quasicategory] {a b x : C _⦋0⦌}
    {f : Edge a x} {g : Edge b x} (h : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b)
    (hh : h ≫ homMk g = homMk f) :
    ∃ k : HomotopyCategory.mk (overcategoryVertex f) ⟶ HomotopyCategory.mk (overcategoryVertex g),
      sourceHom k = h := by
  let k : Over.mk (homMk f) ⟶ Over.mk (homMk g) := Over.homMk h hh
  obtain ⟨l, hl⟩ := (overHomotopyFunctor x).map_surjective ((overIso f).hom ≫ k ≫ (overIso g).inv)
  refine ⟨l, ?_⟩
  have : (overIso f).inv ≫ (overHomotopyFunctor x).map l ≫ (overIso g).hom = k := by
    simp only [hl, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun m ↦ m.left) this

/-! ### Evaluation of a cone over a constant sphere -/

section Evaluation

variable {C : SSet.{u}} {x : C _⦋0⦌} {n : ℕ}

private theorem δ_one_sphereEvaluationEdge (n : ℕ) :
    stdSimplex.δ 1 ≫ sphereEvaluationEdge.{u} n = simplicialJoinInl _ _ := by
  rw [sphereEvaluationEdge]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((Iso.comp_inv_eq _).2 joinPoints_src.symm)).trans ?_)
  exact (simplicialJoinInl_naturality _ _).trans (Category.id_comp _)

private theorem δ_zero_sphereEvaluationEdge (n : ℕ) :
    stdSimplex.δ 0 ≫ sphereEvaluationEdge.{u} n =
      SSet.const (boundaryLastVertex n) ≫ simplicialJoinInr _ _ := by
  rw [sphereEvaluationEdge]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((Iso.comp_inv_eq _).2 joinPoints_tgt.symm)).trans ?_)
  exact simplicialJoinInr_naturality _ _

/-- Let `q` be a cone over the constant diagram with value `x` on the sphere `∂Δ[n + 1]`. This is
the edge from its apex to `x` given by the last vertex of the sphere. If `q` is a limit cone, it is
the evaluation of the cotensor of `x` by the sphere at the base point. -/
def sphereEvaluation (q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) :
    Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) x :=
  Edge.mk (SSet.yonedaEquiv (sphereEvaluationEdge n ≫ q))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_sphereEvaluationEdge])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_sphereEvaluationEdge,
      Category.assoc, hq, SSet.comp_const, SSet.yonedaEquiv_const])

/-- The evaluation is the restriction of the cone along `sphereEvaluationEdge`. This is the
hypothesis on the evaluation in `HasTrivialHomotopyGroup.exists_sphereEvaluation_comp_eq`. -/
@[simp]
theorem yonedaEquiv_symm_sphereEvaluation_edge
    (q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) :
    SSet.yonedaEquiv.symm (sphereEvaluation q hq).edge = sphereEvaluationEdge n ≫ q :=
  Equiv.symm_apply_apply _ _

end Evaluation

/-! ### Restricting sphere cones to the base point -/

private theorem const_boundaryLastVertex_comp {C : SSet.{u}} (x : C _⦋0⦌) (n : ℕ) :
    (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u})) ≫
      SSet.const x = SSet.const x :=
  SSet.comp_const _ _

/-- The vertex of the slice over the constant sphere given by a cone with that base. -/
private def coneVertex {C : SSet.{u}} {x : C _⦋0⦌} {n : ℕ}
    (q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) :
    (simplicialOvercategory (SSet.const x : (∂Δ[n + 1] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv _).symm ⟨q, hq⟩

/-- Restricting a cone on the constant sphere to the last vertex gives its evaluation edge. -/
private theorem restrict_coneVertex {C : SSet.{u}} {x a : C _⦋0⦌} {n : ℕ}
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) {ev : Edge a x}
    (hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q) :
    (simplicialOvercategoryRestrict _ (const_boundaryLastVertex_comp x n)).app (op ⦋0⦌)
      (coneVertex q hq) = overcategoryVertex ev := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
    simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
    coneVertex, Equiv.apply_symm_apply, hev]
  have hs : sphereEvaluationEdge.{u} n = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (boundaryLastVertex n)) :=
    rfl
  rw [hs, Category.assoc, Iso.hom_inv_id_assoc]

private theorem isHFinal_coneVertex {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌} {n : ℕ}
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q) :
    SimplicialMap.IsHFinal (coneVertex q hq) := by
  have key {b : (∂Δ[n + 1] : SSet.{u}) ⟶ C} (hb : simplicialJoinInr _ _ ≫ q = b) :
      SimplicialMap.IsHFinal ((simplicialOvercategoryVertexEquiv b).symm ⟨q, hb⟩) := by
    subst hb
    exact (isLimitDiagram_iff_isHFinal q).1 hlim
  exact key hq

/-- A cone on the constant sphere maps to a limit cone, and the map lies over the base point. -/
private theorem nonempty_evaluation_hom {C : SSet.{u}} [C.Quasicategory] {x a a' : C _⦋0⦌} {n : ℕ}
    {q q' : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const x) (hlim : IsLimitDiagram q')
    {ev : Edge a x} (hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q)
    {ev' : Edge a' x} (hev' : SSet.yonedaEquiv.symm ev'.edge = sphereEvaluationEdge n ≫ q') :
    Nonempty (HomotopyCategory.mk (overcategoryVertex ev) ⟶
      HomotopyCategory.mk (overcategoryVertex ev')) := by
  obtain ⟨hterm⟩ := (isHFinal_coneVertex hq' hlim).isTerminal_homotopyCategory
  have k := (SSet.mapHomotopyCategory
    (simplicialOvercategoryRestrict _ (const_boundaryLastVertex_comp x n))).map
      (hterm.from (HomotopyCategory.mk (coneVertex q hq)))
  rw [← restrict_coneVertex hq hev, ← restrict_coneVertex hq' hev']
  exact ⟨k⟩

/-- Any two limit cones on the constant sphere have isomorphic evaluations over the base point. -/
private theorem nonempty_evaluation_iso {C : SSet.{u}} [C.Quasicategory] {x a a' : C _⦋0⦌} {n : ℕ}
    {q q' : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const x) (hlim' : IsLimitDiagram q')
    {ev : Edge a x} (hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q)
    {ev' : Edge a' x} (hev' : SSet.yonedaEquiv.symm ev'.edge = sphereEvaluationEdge n ≫ q') :
    Nonempty (HomotopyCategory.mk (overcategoryVertex ev) ≅
      HomotopyCategory.mk (overcategoryVertex ev')) := by
  obtain ⟨hterm⟩ := (isHFinal_coneVertex hq hlim).isTerminal_homotopyCategory
  obtain ⟨hterm'⟩ := (isHFinal_coneVertex hq' hlim').isTerminal_homotopyCategory
  have k := (SSet.mapHomotopyCategory
    (simplicialOvercategoryRestrict _ (const_boundaryLastVertex_comp x n))).mapIso
      (hterm.uniqueUpToIso hterm')
  rw [← restrict_coneVertex hq hev, ← restrict_coneVertex hq' hev']
  exact ⟨k⟩

/-! ### Products with a truncated object -/

private theorem homMk_reindex {C : SSet.{u}} {x y x' y' : C _⦋0⦌} {e : Edge x y}
    {e' : Edge x' y'} (hx : x = x') (hy : y = y') (h : e.edge = e'.edge) :
    homMk e = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e' ≫
      eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
  subst x' y'
  rw [Edge.ext h]
  simp

/-- The class of the arrow given by a vertex of `Fun(Δ¹, C)`. -/
private abbrev arr {C : SSet.{u}} (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    HomotopyCategory.mk ((arrowEndpoint C 0).app _ v) ⟶
      HomotopyCategory.mk ((arrowEndpoint C 1).app _ v) :=
  homMk (evaluatedEdge v)

private theorem arr_square {C : SSet.{u}} {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (F : Edge v w) :
    homMk (F.map (arrowEndpoint C 0)) ≫ arr w = arr v ≫ homMk (F.map (arrowEndpoint C 1)) := by
  have h := evaluatedEdge_naturality (homMk F)
  simp only [SSet.mapHomotopyCategory_map_homMk] at h
  exact h

/-- A pullback square, given as an edge `F` of `Fun(Δ¹, C)` that is Cartesian for target
evaluation, has the weak universal property of a pullback in the homotopy category: two maps from
`z` that agree over the corner come from one map to the pullback. -/
private theorem exists_hom_to_pullback {C : SSet.{u}} [C.Quasicategory]
    {s t : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge s t)
    (hF : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F.edge)) {z : C _⦋0⦌}
    (φ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk ((arrowEndpoint C 1).app _ s))
    (ψ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk ((arrowEndpoint C 0).app _ t))
    (h : ψ ≫ arr t = φ ≫ homMk (F.map (arrowEndpoint C 1))) :
    ∃ χ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk ((arrowEndpoint C 0).app _ s),
      χ ≫ arr s = φ ∧ χ ≫ homMk (F.map (arrowEndpoint C 0)) = ψ := by
  obtain ⟨φe, hφe⟩ : ∃ e : Edge z ((arrowEndpoint C 1).app _ s), homMk e = φ :=
    exists_edge_of_homotopyCategory_hom φ
  let b := arrowVertexOfEdge φe
  have hb₀ : (arrowEndpoint C 0).app _ b = z := arrowVertexOfEdge_endpoint_zero φe
  have hb₁ : (arrowEndpoint C 1).app _ b = (arrowEndpoint C 1).app _ s :=
    arrowVertexOfEdge_endpoint_one φe
  have harrb : arr b = eqToHom (congrArg HomotopyCategory.mk hb₀) ≫ φ ≫
      eqToHom (congrArg HomotopyCategory.mk hb₁.symm) := by
    rw [arr, homMk_evaluatedEdge_arrowVertexOfEdge, hφe]
  -- The square with top `ψ` and left side `φ` is an edge of the arrow quasicategory.
  have hw : (eqToHom (congrArg HomotopyCategory.mk hb₀) ≫ ψ) ≫ arr t =
      arr b ≫ eqToHom (congrArg HomotopyCategory.mk hb₁) ≫ homMk (F.map (arrowEndpoint C 1)) := by
    rw [harrb, Category.assoc, h]
    simp
  let τ : (comparison C).obj (HomotopyCategory.mk b) ⟶
      (comparison C).obj (HomotopyCategory.mk t) :=
    Arrow.homMk (eqToHom (congrArg HomotopyCategory.mk hb₀) ≫ ψ)
      (eqToHom (congrArg HomotopyCategory.mk hb₁) ≫ homMk (F.map (arrowEndpoint C 1))) hw
  obtain ⟨Fe, hFe⟩ := exists_edge_of_comparison_hom τ
  have hFe₀ : homMk (Fe.map (arrowEndpoint C 0)) =
      eqToHom (congrArg HomotopyCategory.mk hb₀) ≫ ψ := by
    have := congrArg Arrow.Hom.left hFe
    simp only [LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison_map_left,
      SSet.mapHomotopyCategory_map_homMk, τ] at this
    exact this
  have hFe₁ : homMk (Fe.map (arrowEndpoint C 1)) =
      eqToHom (congrArg HomotopyCategory.mk hb₁) ≫ homMk (F.map (arrowEndpoint C 1)) := by
    have := congrArg Arrow.Hom.right hFe
    simp only [LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison_map_right,
      SSet.mapHomotopyCategory_map_homMk, τ] at this
    exact this
  -- Lift the triangle over an identity along the Cartesian edge.
  obtain ⟨cs⟩ := compStruct_of_homMk_comp_eq (e := Edge.id ((arrowEndpoint C 1).app _ s))
    (f := F.map (arrowEndpoint C 1)) (g := (Fe.map (arrowEndpoint C 1)).ofEq hb₁ rfl) (by
      rw [homMk_reindex (e := (Fe.map (arrowEndpoint C 1)).ofEq hb₁ rfl)
        (e' := Fe.map (arrowEndpoint C 1)) hb₁.symm rfl rfl, hFe₁]
      simp)
  obtain ⟨σ, hσ₀, hσ₁, hσp⟩ := hF.exists_triangle (SSet.yonedaEquiv.symm Fe.edge)
    (by rw [Edge.δ_zero_yonedaEquiv_symm, Edge.δ_zero_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm cs.simplex)
    (by rw [Edge.CompStruct.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]; rfl)
    (by rw [Edge.CompStruct.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]; rfl)
  have hsrc : ((ihom (Δ[1] : SSet.{u})).obj C).δ 1 (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ)) = b := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
      Category.assoc, hσ₁, Edge.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  have htgt : ((ihom (Δ[1] : SSet.{u})).obj C).δ 0 (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ)) = s := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_zero_δ_two,
      Category.assoc, hσ₀, Edge.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  let Ge : Edge b s := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ)) hsrc htgt
  have hGe₁ : homMk (Ge.map (arrowEndpoint C 1)) = eqToHom (congrArg HomotopyCategory.mk hb₁) := by
    rw [homMk_reindex (e' := Edge.id ((arrowEndpoint C 1).app _ s)) hb₁ rfl,
      HomotopyCategory.homMk_id]
    · simp
    change (arrowEndpoint C 1).app _ (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hσp,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, cs.d₂]
  have hcomp : homMk Ge ≫ homMk F = homMk Fe :=
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv σ)
      (stdSimplex.yonedaEquiv_δ_comp σ 2).symm
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hσ₀, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hσ₁, Equiv.apply_symm_apply]))
  refine ⟨eqToHom (congrArg HomotopyCategory.mk hb₀.symm) ≫ homMk (Ge.map (arrowEndpoint C 0)),
    ?_, ?_⟩
  · rw [Category.assoc, arr_square Ge, hGe₁, harrb]
    simp
  · have h₀ := congrArg (SSet.mapHomotopyCategory (arrowEndpoint C 0)).map hcomp
    simp only [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk, hFe₀] at h₀
    rw [Category.assoc]
    refine (congrArg _ h₀).trans ?_
    simp

private theorem arrowVertexEdge_eq_evaluatedEdge {C : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) : arrowVertexEdge v = evaluatedEdge v :=
  Edge.ext ((arrowVertexEdge_edge_eq v).trans
    (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry v).symm)

/-- Over a final object, the pullback of two objects is a weak product in the homotopy category.
If the second factor is truncated, then the projection to the first factor is a truncated
morphism, as a base change of the map from the second factor to the final object. -/
private theorem exists_truncated_projection {C : SSet.{u}} [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1)) {t : C _⦋0⦌} (ht : IsFinal C t) (x : C _⦋0⦌)
    {T : C _⦋0⦌} (hT : IsTruncatedObject 0 T) :
    ∃ (P : C _⦋0⦌) (p : Edge P x) (r : HomotopyCategory.mk P ⟶ HomotopyCategory.mk T),
      IsTruncatedMorphism 0 p ∧ ∀ {z : C _⦋0⦌} (f : HomotopyCategory.mk z ⟶ HomotopyCategory.mk x)
        (φ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk T),
        ∃ h : HomotopyCategory.mk z ⟶ HomotopyCategory.mk P, h ≫ homMk p = f ∧ h ≫ r = φ := by
  obtain ⟨s, v, F, hF, hs, hv₀, hv₁⟩ : ∃ (s v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
      (F : Edge s v), IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F.edge) ∧
        (arrowEndpoint C 1).app _ s = x ∧ (arrowEndpoint C 0).app _ v = T ∧
          (arrowEndpoint C 1).app _ v = t := by
    obtain ⟨ex, hx₁, hx₀⟩ := ht.exists_hom x
    obtain ⟨eT, hT₁, hT₀⟩ := ht.exists_hom T
    let v := arrowVertexOfEdge (Edge.mk eT hT₁ hT₀)
    have hv₁ : (arrowEndpoint C 1).app _ v = t := arrowVertexOfEdge_endpoint_one _
    obtain ⟨F, hF₀, hF₁, hF⟩ := hp.2 (SSet.yonedaEquiv.symm ex) (SSet.const v) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, hx₀, hv₁])
    have hFv : ((ihom (Δ[1] : SSet.{u})).obj C).δ 0 (SSet.yonedaEquiv F) = v := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hF₀, SSet.yonedaEquiv_const]
    refine ⟨_, v, Edge.mk (SSet.yonedaEquiv F) rfl hFv, ?_, ?_, arrowVertexOfEdge_endpoint_zero _,
      hv₁⟩
    · change IsCartesianEdge _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv F))
      rwa [Equiv.symm_apply_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hF₁,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hx₁]
  subst hs hv₀ hv₁
  have hv : IsTruncatedMorphism 0 (arrowVertexEdge v) :=
    (isTruncatedObject_source_iff_isTruncatedMorphism
      (((isTruncatedObject_neg_two_iff_isFinal _).2 ht).mono (by norm_num)) _).1 hT
  have hs := ((isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1
    hF).isTruncatedMorphism_of_pullback (k := 0) (by rwa [edgeMap_target F])
  rw [edgeMap_source F] at hs
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory
  refine ⟨_, arrowVertexEdge s, homMk (F.map (arrowEndpoint C 0)), hs, fun f φ ↦ ?_⟩
  rw [arrowVertexEdge_eq_evaluatedEdge]
  exact exists_hom_to_pullback F hF f φ (hterm.hom_ext _ _)

/-! ### The main theorems -/

/-- The evaluation edge is the join of the apex with the last vertex of the sphere. -/
theorem sphereEvaluationEdge_eq (n : ℕ) :
    sphereEvaluationEdge.{u} n =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (boundaryLastVertex n)) := by
  rfl

/-- Let `C` be a quasicategory with pullbacks and a final object, and let `x` be an object whose
homotopy group in degree `n` is trivial. Take any limit cone `q` for the cotensor `x ^ Sⁿ`, with
evaluation `ev : a → x` at the base point. Then for every `0`-truncated object `T`, precomposition
with `ev` identifies the homotopy classes of maps `x → T` with those of maps `a → T`. -/
theorem HasTrivialHomotopyGroup.bijective_sphereEvaluation_comp {C : SSet.{u}} [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1)) {t : C _⦋0⦌} (ht : IsFinal C t)
    {x : C _⦋0⦌} {n : ℕ} (hx : HasTrivialHomotopyGroup x n)
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    {a : C _⦋0⦌} {ev : Edge a x}
    (hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q)
    {T : C _⦋0⦌} (hT : IsTruncatedObject 0 T) :
    Function.Bijective
      fun χ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk T ↦ homMk ev ≫ χ := by
  constructor
  · -- The constant spheres give a section of the evaluation.
    obtain ⟨k⟩ := nonempty_evaluation_hom (ev := Edge.id x) (SSet.comp_const _ x) hq hlim (by
      rw [SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) x,
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]) hev
    have hk : sourceHom k ≫ homMk ev = 𝟙 (HomotopyCategory.mk x) :=
      (sourceHom_comp_homMk k).trans (HomotopyCategory.homMk_id x)
    intro χ χ' h
    dsimp only at h
    rw [← Category.id_comp χ, ← hk, Category.assoc, h, reassoc_of% hk]
  · intro φ
    obtain ⟨q', hq', hlim', a', ev', hev', s, hs, unit, hunit⟩ := hx
    obtain ⟨P, p, r, hpT, hlift⟩ := exists_truncated_projection hp ht x hT
    obtain ⟨h, hh₁, hh₂⟩ := hlift (homMk ev) φ
    let := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
    obtain ⟨hterm⟩ :=
      ((isTruncatedObject_neg_two_iff_isHFinal s).1 hs).isTerminal_homotopyCategory
    -- The two evaluations are isomorphic over `x`.
    obtain ⟨i⟩ := nonempty_evaluation_iso hq hlim hq' hlim' hev hev'
    obtain ⟨g, hg⟩ := exists_sourceHom_eq h hh₁
    obtain ⟨w, hw⟩ := exists_sourceHom_eq (f := ev) (g := Edge.id x) (homMk ev) (by simp)
    -- The map to the product factors through the 0-truncation, which is final over `x`.
    obtain ⟨σ, hσ⟩ := (hunit.bijective_homMk_comp (z := overcategoryVertex p)
      ((isTruncatedMorphism_iff_isTruncatedObject_overcategory 0 p).1 hpT)).2 (i.inv ≫ g)
    have hfac : g = w ≫ hterm.from _ ≫ σ := by
      rw [← Category.assoc, hterm.hom_ext (w ≫ hterm.from _) (i.hom ≫ homMk unit),
        Category.assoc]
      exact (i.hom_inv_id_assoc g).symm.trans (congrArg _ hσ.symm)
    refine ⟨sourceHom (f := Edge.id x) (hterm.from _ ≫ σ) ≫ r, ?_⟩
    dsimp only
    rw [← hh₂, ← hg, hfac, sourceHom_comp, hw, Category.assoc]

/-- If the homotopy group of `x` in degree `n` is trivial, then a map from the cotensor `x ^ Sⁿ`
to a `0`-truncated object factors, in the homotopy category, through the evaluation at the base
point. The cotensor and its evaluation are given by an arbitrary limit cone. -/
theorem HasTrivialHomotopyGroup.exists_sphereEvaluation_comp_eq {C : SSet.{u}} [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1)) {t : C _⦋0⦌} (ht : IsFinal C t)
    {x : C _⦋0⦌} {n : ℕ} (hx : HasTrivialHomotopyGroup x n)
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    {a : C _⦋0⦌} {ev : Edge a x}
    (hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q)
    {T : C _⦋0⦌} (hT : IsTruncatedObject 0 T)
    (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk T) :
    ∃ χ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk T, homMk ev ≫ χ = φ :=
  (hx.bijective_sphereEvaluation_comp hp ht hq hlim hev hT).2 φ

/-- Let `t` be a final object of a quasicategory. If `f : x → t` is `n`-connective, then the
homotopy groups of `x` itself are trivial in all degrees below `n`. The definition of
`n`-connectivity gives this for `f` as an object of the slice over `t`, which projects to the
quasicategory by a trivial Kan fibration. -/
theorem IsNConnective.hasTrivialHomotopyGroup_source {C : SSet.{u}} [C.Quasicategory]
    {t : C _⦋0⦌} (ht : IsFinal C t) {x : C _⦋0⦌} {f : Edge x t} {n : WithBot (WithTop ℕ)}
    (hf : IsNConnective n f) {k : ℕ} (hk : ((k : WithTop ℕ) : WithBot (WithTop ℕ)) < n) :
    HasTrivialHomotopyGroup x k := by
  cases n with
  | bot => exact absurd hk not_lt_bot
  | coe n =>
    let := quasicategory_simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
    have h := (hasTrivialHomotopyGroup_iff_of_trivialKanFibration
      ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht)
        (overcategoryVertex f) k).1 (hf.2 k (WithBot.coe_lt_coe.1 hk))
    rwa [simplicialOvercategoryProjection_overcategoryVertex] at h

end

end HigherToposTheory
