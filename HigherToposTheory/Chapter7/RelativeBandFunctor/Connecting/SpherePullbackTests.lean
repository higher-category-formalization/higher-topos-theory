module

import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianMate
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianComparison
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import HigherToposTheory.Chapter6.RelativeHomotopyOriginalBoundary
import HigherToposTheory.Chapter6.RelativeHomotopyTruncation
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.InfinityToposGiraudAxioms
import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopyOriginalSlices
import all HigherToposTheory.Chapter6.RelativeHomotopySlicePullback
import HigherToposTheory.Chapter6.SlicePullbackSquares
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import HigherToposTheory.Chapter7.SphereComultiplication
import HigherToposTheory.Foundations.NaturalMonoidStructures
import HigherToposTheory.Chapter6.SphereEvaluationFunctors
import HigherToposTheory.Chapter6.RelativeHomotopyActionProduct

section
open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {C W R : SSet.{u}} [C.Quasicategory] [R.KanComplex] {x : C _⦋0⦌} {n : ℕ} {r : R _⦋0⦌}
  {i₁ i₂ : (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ W} {j : W ⟶ R} {c : (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ R}
  {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
  {p : simplicialJoin (Δ[0] : SSet.{u}) W ⟶ C}
  [CartesianMonoidalCategory
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
  {s : simplicialJoin (Δ[0] : SSet.{u}) R ⟶ C}

theorem internalTriple (h : IsSphereComultiplication i₁ i₂ j r c)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    (hs : simplicialJoinInr _ _ ≫ s = SSet.const x) (hslim : IsLimitDiagram s) :
    letI := sphereEvaluationGrpObj hq hlim
    let L := lift (cotensorMap hs hq hlim (i₁ ≫ j) h.inl_app)
        (cotensorMap hs hq hlim (i₂ ≫ j) h.inr_app)
    (∃ a, a ≫ L = 𝟙 _) ∧
      L ≫ μ[HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n+1)))] =
        cotensorMap hs hq hlim c h.comul_app := by
  let := sphereEvaluationGrpObj hq hlim
  intro L
  constructor
  · have surj {Z : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory}
        (z : Z ⟶ _) : ∃ a, a ≫ L = z := by
      induction Z using HomotopyCategory.rec with | mk d => ?_
      obtain ⟨g₁,hg₁,e₁⟩ := exists_cotensorClass_eq hq hlim (z ≫ fst _ _)
      obtain ⟨g₂,hg₂,e₂⟩ := exists_cotensorClass_eq hq hlim (z ≫ snd _ _)
      let g := h.isPushout.desc g₁ g₂ (by rw [SSet.const_comp,SSet.const_comp,hg₁,hg₂])
      have := h.anodyne (terminal.from (sliceObjectMaps d)) (HomotopicalAlgebra.mem_fibrations _)
      have sq : CommSq g j (terminal.from _) (terminal.from R) := ⟨terminal.hom_ext _ _⟩
      have h₁ : (i₁ ≫ j) ≫ sq.lift = g₁ := by rw [Category.assoc,sq.fac_left]; exact h.isPushout.inl_desc _ _ _
      have h₂ : (i₂ ≫ j) ≫ sq.lift = g₂ := by rw [Category.assoc,sq.fac_left]; exact h.isPushout.inr_desc _ _ _
      have hG : sq.lift.app (op ⦋0⦌) r = sliceObjectPoint d := by
        rw [← h.inl_app,← hg₁,← h₁]; rfl
      refine ⟨cotensorClass hs hslim sq.lift hG, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
      · dsimp only [L]
        rw [Category.assoc,lift_fst,cotensorClass_comp_cotensorMap hs hslim,← e₁]
        simp only [h₁]
      · dsimp only [L]
        rw [Category.assoc,lift_snd,cotensorClass_comp_cotensorMap hs hslim,← e₂]
        simp only [h₂]
    exact surj (𝟙 _)
  · obtain ⟨G,hG,e⟩ := exists_cotensorClass_eq hs hslim
      (𝟙 (HomotopyCategory.mk (cotensorEvaluation s hs r)))
    dsimp only [L]
    rw [← Category.id_comp (lift _ _ ≫ _),← Category.id_comp (cotensorMap hs hq hlim c h.comul_app),
      ← e,← Category.assoc,comp_lift,cotensorClass_comp_cotensorMap hs hslim,
      cotensorClass_comp_cotensorMap hs hslim,cotensorClass_comp_cotensorMap hs hslim,
      ← Hom.mul_def,← sphereEvaluationHom_sphereClass_eq_cotensorClass,
      ← sphereEvaluationHom_sphereClass_eq_cotensorClass,
      ← sphereEvaluationHom_sphereClass_eq_cotensorClass,← sphereEvaluationHom_mul]
    simp only [Category.assoc,h.sphereClass_comp G hG]

theorem pushTriple {A D : Type*} [Category A] [Category D]
    [CartesianMonoidalCategory A] [CartesianMonoidalCategory D]
    (F : A ⥤ D) [F.Monoidal] {U M : A} [GrpObj M] (l r m : U ⟶ M)
    (h : (∃ a, a ≫ lift l r = 𝟙 _) ∧ lift l r ≫ μ[M] = m) :
    letI := F.grpObjObj (G := M)
    (∃ a, a ≫ lift (F.map l) (F.map r) = 𝟙 _) ∧
    ∀ {T : D} [GrpObj T] (t : F.obj M ⟶ T) [IsMonHom t],
      lift (F.map l ≫ t) (F.map r ≫ t) ≫ μ[T] = F.map m ≫ t := by
  let := F.grpObjObj (G := M)
  obtain ⟨⟨a,ha⟩,hm⟩ := h
  constructor
  · refine ⟨Functor.LaxMonoidal.μ F M M ≫ F.map a, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · have hl := congrArg (· ≫ fst _ _) ha
      rw [Category.assoc,lift_fst,Category.id_comp] at hl
      rw [Category.assoc,lift_fst,Category.assoc,← F.map_comp,hl,Functor.Monoidal.μ_fst,Category.id_comp]
    · have hr := congrArg (· ≫ snd _ _) ha
      rw [Category.assoc,lift_snd,Category.id_comp] at hr
      rw [Category.assoc,lift_snd,Category.assoc,← F.map_comp,hr,Functor.Monoidal.μ_snd,Category.id_comp]
  · intro T _ t _
    have hm' : F.map l * F.map r = F.map m := by
      rw [← F.map_mul,Hom.mul_def,hm]
    rw [Hom.mul_def] at hm'
    rw [← lift_map,Category.assoc,← IsMonHom.mul_hom,← Category.assoc,hm']

theorem projectedTriple {D : Type*} [Category D] [CartesianMonoidalCategory D]
    (F : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory ⥤ D)
    [F.Monoidal] (h : IsSphereComultiplication i₁ i₂ j r c)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    (hs : simplicialJoinInr _ _ ≫ s = SSet.const x) (hslim : IsLimitDiagram s) :
    letI := sphereEvaluationGrpObj hq hlim
    letI := F.grpObjObj (G := HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n+1))))
    let l := F.map (cotensorMap hs hq hlim (i₁ ≫ j) h.inl_app)
    let v := F.map (cotensorMap hs hq hlim (i₂ ≫ j) h.inr_app)
    let m := F.map (cotensorMap hs hq hlim c h.comul_app)
    (∃ a, a ≫ lift l v = 𝟙 _) ∧
    ∀ {T : D} [GrpObj T] (t : F.obj (HomotopyCategory.mk
      (cotensorEvaluation q hq (boundaryLastVertex (n+1)))) ⟶ T) [IsMonHom t],
      lift (l ≫ t) (v ≫ t) ≫ μ[T] = m ≫ t := by
  let := sphereEvaluationGrpObj hq hlim
  exact pushTriple F _ _ _ (internalTriple h hq hlim hs hslim)

end
end HigherToposTheory
open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial
namespace HigherToposTheory
attribute [local instance] quasicategory_simplicialOvercategory
theorem overcategoryVertex_sphereTruncation_eq_cotensorEvaluation
    {D : SSet.{u}} {b : D _⦋0⦌} {n : ℕ} (τ : SphereTruncation b (n + 1)) :
    overcategoryVertex τ.evaluation =
      cotensorEvaluation τ.cone τ.cone_restrict (boundaryLastVertex (n + 1)) := by
  apply (simplicialOvercategoryVertexEquiv (pointClass b)).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex, cotensorEvaluation, coneSliceVertex,
    Equiv.apply_symm_apply, τ.evaluation_eq, sphereEvaluationEdge, ← Category.assoc]
  exact congrArg (· ≫ _) (Iso.hom_inv_id_assoc _ _)

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped MonObj CategoryTheory.Prod
noncomputable section
theorem preservesFiniteProducts_mapHomotopyCategory_spherePullback
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} (f : Edge x y) (g : Edge y z)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F) :
    PreservesFiniteProducts (mapHomotopyCategory (sphereSliceProjection g ≫ typedSlicePullback f F)) := by
  have hXz := isInfinityTopos_simplicialOvercategory hX z
  have hXzg := isInfinityTopos_simplicialOvercategory hXz (overcategoryVertex g)
  have hCat : categoricalEquivalences (sphereSliceProjection g) :=
    categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ sphereSliceProjection_trivialKanFibrations g)
  refine preservesFiniteProducts_mapHomotopyCategory
    (sphereSliceProjection g ≫ typedSlicePullback f F) fun A _ d ↦ ?_
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  obtain ⟨q, hq, hlim⟩ := hXzg.connectivityAmbient.exists_isLimitDiagram (nerve (Discrete A)) d
  have hlim₁ : IsLimitDiagram (q ≫ sphereSliceProjection g) :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences hCat q).2 hlim
  have hlim₂ : IsLimitDiagram ((q ≫ sphereSliceProjection g) ≫ typedSlicePullback f F) :=
    typedSlicePullback_preservesLimits hX.connectivityAmbient.isCartesianFibration f F hF _ hlim₁
  exact ⟨q, hq, hlim, by simpa only [Category.assoc] using hlim₂⟩

/-- Transport a `GrpObj` along an equality of vertices in a quasicategory. -/
@[instance_reducible]
private def grpObjOfEq {D : SSet.{u}} [D.Quasicategory]
    [CartesianMonoidalCategory D.HomotopyCategory]
    {a b : D _⦋0⦌} (hab : a = b) (G : GrpObj (HomotopyCategory.mk a)) :
    GrpObj (HomotopyCategory.mk b) :=
  hab ▸ G

@[instance_reducible]
def projectedGroup {C D : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsInfinityTopos.{u,u+1} C) {b : C _⦋0⦌} {n : ℕ}
    (τ : SphereTruncation b (n + 1)) (F : pointSlice C b ⟶ D)
    (hF : PreservesFiniteProducts (mapHomotopyCategory F))
    [CartesianMonoidalCategory D.HomotopyCategory] :
    GrpObj (HomotopyCategory.mk (F.app (op ⦋0⦌) (overcategoryVertex τ.evaluation))) :=
  letI : HasFiniteProducts (pointSlice C b).HomotopyCategory :=
    (isInfinityTopos_simplicialOvercategory hC b).hasFiniteProducts_homotopyCategory
  letI : CartesianMonoidalCategory (pointSlice C b).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  letI : (mapHomotopyCategory F).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  letI : GrpObj (HomotopyCategory.mk (overcategoryVertex τ.evaluation)) :=
    grpObjOfEq (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ).symm
      (sphereEvaluationGrpObj (n := n) τ.cone_restrict τ.isLimit)
  (mapHomotopyCategory F).grpObjObj (G := HomotopyCategory.mk (overcategoryVertex τ.evaluation))

theorem targetProducts {X : SSet.{u+1}} [X.Quasicategory] (hX : IsInfinityTopos.{u,u+1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) :
    PreservesFiniteProducts (mapHomotopyCategory (triangleBoundaryProjection σ)) := by
  have hz := isInfinityTopos_simplicialOvercategory hX z
  have hg := isInfinityTopos_simplicialOvercategory hz (overcategoryVertex g)
  have he := isInfinityTopos_simplicialOvercategory hg (overcategoryVertex (triangleEdgeInSlice σ))
  have hc := categorical_of_trivial (triangleBoundaryProjection_trivialKanFibrations σ)
  refine preservesFiniteProducts_mapHomotopyCategory (triangleBoundaryProjection σ) fun A _ d ↦ ?_
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  obtain ⟨q,hq,hlim⟩ := he.connectivityAmbient.exists_isLimitDiagram (nerve (Discrete A)) d
  exact ⟨q,hq,hlim,(isLimitDiagram_comp_iff_of_categoricalEquivalences hc q).2 hlim⟩

set_option backward.isDefEq.respectTransparency false in

private theorem transportTriple {D : SSet.{u}} [D.Quasicategory]
    [CartesianMonoidalCategory D.HomotopyCategory] {a b : D _⦋0⦌} (hab : a = b)
    [G : GrpObj (HomotopyCategory.mk a)] {U : D.HomotopyCategory}
    (l r m : U ⟶ HomotopyCategory.mk a)
    (h : (∃ s, s ≫ lift l r = 𝟙 _) ∧ lift l r ≫ μ[HomotopyCategory.mk a] = m) :
    letI := grpObjOfEq hab G
    let e := eqToHom (congrArg HomotopyCategory.mk hab)
    (∃ s, s ≫ lift (l ≫ e) (r ≫ e) = 𝟙 _) ∧
      lift (l ≫ e) (r ≫ e) ≫ μ[HomotopyCategory.mk b] = m ≫ e := by
  subst b
  simpa only [eqToHom_refl,Category.comp_id] using h

def sphereLeg {C : SSet.{u}} [C.Quasicategory] {b : C _⦋0⦌} {n : ℕ}
    (τ : SphereTruncation b (n+1)) {R : SSet.{u}} {r : R _⦋0⦌}
    {s : simplicialJoin (Δ[0] : SSet.{u}) R ⟶ C}
    (hs : simplicialJoinInr _ _ ≫ s = SSet.const b)
    (k : Equator (n+1) ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex (n+1)) = r) :
    HomotopyCategory.mk (cotensorEvaluation s hs r) ⟶ HomotopyCategory.mk (overcategoryVertex τ.evaluation) :=
  cotensorMap hs τ.cone_restrict τ.isLimit k hk ≫ eqToHom (congrArg HomotopyCategory.mk
    (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ).symm)

def HasTriangleLegs {C D : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory]
    {b : C _⦋0⦌} {n : ℕ} (τ : SphereTruncation b (n+1)) (F : pointSlice C b ⟶ D)
    [CartesianMonoidalCategory D.HomotopyCategory]
    [G₀ : GrpObj (HomotopyCategory.mk (F.app (op ⦋0⦌) τ.object))] : Prop :=
  ∀ {W R : SSet.{u+1}} [R.KanComplex] {r : R _⦋0⦌}
    {i₁ i₂ : Equator (n+1) ⟶ W} {j : W ⟶ R} {c : Equator (n+1) ⟶ R}
    (h : IsSphereComultiplication i₁ i₂ j r c)
    {s : simplicialJoin (Δ[0] : SSet.{u+1}) R ⟶ C}
    (hs : simplicialJoinInr _ _ ≫ s = SSet.const b) (_ : IsLimitDiagram s),
    let L := fun k hk => (mapHomotopyCategory F).map (sphereLeg τ hs k hk)
    let a := L (i₁ ≫ j) h.inl_app
    let v := L (i₂ ≫ j) h.inr_app
    let t := homMk (τ.unit.map F)
    (∃ e, e ≫ lift a v = 𝟙 _) ∧
      lift (a ≫ t) (v ≫ t) ≫ μ[HomotopyCategory.mk (F.app (op ⦋0⦌) τ.object)] = L c h.comul_app ≫ t

theorem projectedLegs {C D : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsInfinityTopos.{u,u+1} C) {b : C _⦋0⦌} {n : ℕ}
    (τ : SphereTruncation b (n+1)) (F : pointSlice C b ⟶ D)
    (hF : PreservesFiniteProducts (mapHomotopyCategory F))
    [CartesianMonoidalCategory D.HomotopyCategory]
    [G₀ : GrpObj (HomotopyCategory.mk (F.app (op ⦋0⦌) τ.object))] :
    letI := projectedGroup hC τ F hF
    IsMonHom (homMk (τ.unit.map F)) → HasTriangleLegs τ F := by
  intro ht W R _ r i₁ i₂ j c h s hs hslim
  let : HasFiniteProducts (pointSlice C b).HomotopyCategory :=
    (isInfinityTopos_simplicialOvercategory hC b).hasFiniteProducts_homotopyCategory
  let : CartesianMonoidalCategory (pointSlice C b).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  let : (mapHomotopyCategory F).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let := sphereEvaluationGrpObj (n := n) τ.cone_restrict τ.isLimit
  have ht₀ := transportTriple (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ).symm
    _ _ _ (internalTriple h τ.cone_restrict τ.isLimit hs hslim)
  let := grpObjOfEq (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ).symm
    (sphereEvaluationGrpObj (n := n) τ.cone_restrict τ.isLimit)
  have hp := pushTriple (mapHomotopyCategory F) _ _ _ ht₀
  exact ⟨hp.1, @hp.2 _ _ (homMk (τ.unit.map F)) ht⟩

theorem actualTest {X : SSet.{u+1}} [X.Quasicategory] (hX : IsInfinityTopos.{u,u+1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h} {m : ℕ}
    {τ : SphereTruncation (overcategoryVertex g) (m + 3)}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) (m+2)}
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
    [CartesianMonoidalCategory (pointSlice X x).HomotopyCategory] :
    let _GS : GrpObj (HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex τ.evaluation)))) :=
      projectedGroup (isInfinityTopos_simplicialOvercategory hX z) τ
        (sphereSliceProjection g ≫ typedSlicePullback f F)
        (preservesFiniteProducts_mapHomotopyCategory_spherePullback hX f g F hF)
    let _GT := projectedGroup (isInfinityTopos_simplicialOvercategory
      (isInfinityTopos_simplicialOvercategory hX z) (overcategoryVertex g)) υ
      (triangleBoundaryProjection σ) (targetProducts hX σ)
    ∃ (G : GrpObj (HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))))
      (T : GrpObj (HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object))),
      letI := G
      letI := T
      IsMonHom (homMk (originalSphereUnit τ (typedSlicePullback f F))) ∧
      IsMonHom (homMk (υ.unit.map (triangleBoundaryProjection σ))) ∧
      HasTriangleLegs (G₀ := G) τ (sphereSliceProjection g ≫ typedSlicePullback f F) ∧
      HasTriangleLegs υ (triangleBoundaryProjection σ) := by
  intro GS GT
  have hx := isInfinityTopos_simplicialOvercategory hX x
  obtain ⟨G, hG, _⟩ := hx.existsUnique_grpObj_zeroTruncation
    (τ := originalSphereUnit τ (typedSlicePullback f F)) B.originalSphereUnit_isLocalization
  obtain ⟨T, hT, _⟩ := hx.existsUnique_grpObj_zeroTruncation
    (τ := υ.unit.map (triangleBoundaryProjection σ)) (OriginalTriangleBoundary.targetIsLocalization σ υ)
  let _ := G
  let _ := T
  refine ⟨G, T, hG, hT, ?_, ?_⟩
  · exact projectedLegs (G₀ := G) (isInfinityTopos_simplicialOvercategory hX z) τ _
      (preservesFiniteProducts_mapHomotopyCategory_spherePullback hX f g F hF) hG
  · exact projectedLegs (isInfinityTopos_simplicialOvercategory
      (isInfinityTopos_simplicialOvercategory hX z) (overcategoryVertex g)) υ _ (targetProducts hX σ) hT
end
end HigherToposTheory
end

section
open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section
open RelativeHomotopyBoundary
attribute [local instance] quasicategory_simplicialOvercategory
set_option backward.isDefEq.respectTransparency false in
theorem changedEvalMul {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    [CartesianMonoidalCategory C.HomotopyCategory] [CartesianMonoidalCategory D.HomotopyCategory]
    (Q : C ⟶ D) {x y : C _⦋0⦌} {z w : D _⦋0⦌} (hx : x = y)
    (hz : z = w) (h : Q.app (op ⦋0⦌) x = z) (h' : Q.app (op ⦋0⦌) y = w)
    [G : GrpObj (HomotopyCategory.mk x)] [H : GrpObj (HomotopyCategory.mk z)]
    (hm : ∀ {V : C.HomotopyCategory} (a b : V ⟶ HomotopyCategory.mk x),
      (mapHomotopyCategory Q).map (a*b) ≫ eqToHom (congrArg HomotopyCategory.mk h) =
        ((mapHomotopyCategory Q).map a ≫ eqToHom (congrArg HomotopyCategory.mk h)) *
        ((mapHomotopyCategory Q).map b ≫ eqToHom (congrArg HomotopyCategory.mk h))) :
    letI := grpObjOfEq hx G
    letI := grpObjOfEq hz H
    ∀ {V : C.HomotopyCategory} (a b : V ⟶ HomotopyCategory.mk y),
      (mapHomotopyCategory Q).map (a*b) ≫ eqToHom (congrArg HomotopyCategory.mk h') =
        ((mapHomotopyCategory Q).map a ≫ eqToHom (congrArg HomotopyCategory.mk h')) *
        ((mapHomotopyCategory Q).map b ≫ eqToHom (congrArg HomotopyCategory.mk h')) := by
  subst y w
  exact hm

set_option backward.isDefEq.respectTransparency false in
theorem sameImageGroup {C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    [CartesianMonoidalCategory C.HomotopyCategory] [CartesianMonoidalCategory D.HomotopyCategory]
    [CartesianMonoidalCategory E.HomotopyCategory]
    (Q : C ⟶ D) (F : D ⟶ E)
    [(mapHomotopyCategory F).Monoidal] [(mapHomotopyCategory (Q ≫ F)).Monoidal]
    {x : C _⦋0⦌} [G : GrpObj (HomotopyCategory.mk x)]
    [H : GrpObj ((mapHomotopyCategory Q).obj (HomotopyCategory.mk x))]
    (hm : ∀ {V : C.HomotopyCategory} (a b : V ⟶ HomotopyCategory.mk x),
      (mapHomotopyCategory Q).map (a*b) = (mapHomotopyCategory Q).map a * (mapHomotopyCategory Q).map b) :
    (mapHomotopyCategory (Q ≫ F)).grpObjObj (G := HomotopyCategory.mk x) =
      (mapHomotopyCategory F).grpObjObj (G := (mapHomotopyCategory Q).obj (HomotopyCategory.mk x)) := by
  let L := mapHomotopyCategory (Q ≫ F)
  let R := mapHomotopyCategory F
  let M := HomotopyCategory.mk x
  let N := (mapHomotopyCategory Q).obj M
  let := R.grpObjObj (G := N)
  have hp := isMonHom_of_map_fst_mul_snd L (M := M) (N := R.obj N) (Iso.refl _) (by
    simp only [Iso.refl_hom,Category.comp_id]
    have key (v : M ⊗ M ⟶ M) : L.map v = R.map ((mapHomotopyCategory Q).map v) := by
      exact (HigherToposTheory.RelativeHomotopyBoundary.mapHomotopyCategory_comp_map Q F v).symm
    rw [key,key,key,hm,Functor.map_mul])
  refine GrpObj.ext _ _ (MonObj.ext _ _ ?_)
  have h := hp.mul_hom
  simp only [Iso.refl_hom,Category.comp_id,MonoidalCategory.id_tensorHom_id,Category.id_comp] at h
  exact h
end
end HigherToposTheory
end

section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped MonObj Simplicial CategoryTheory.Prod
universe u
namespace HigherToposTheory
noncomputable section

set_option backward.isDefEq.respectTransparency false in
theorem postMul {C D X : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    [CartesianMonoidalCategory C.HomotopyCategory] [CartesianMonoidalCategory D.HomotopyCategory]
    [CartesianMonoidalCategory X.HomotopyCategory]
    (Q : C ⟶ D) (F : D ⟶ X)
    [(mapHomotopyCategory Q).Monoidal] [(mapHomotopyCategory F).Monoidal]
    {a b t : C _⦋0⦌} (h : a = b) (v : Edge a t) (e : Edge b t) (hv : v.edge = e.edge)
    {w : D _⦋0⦌} (k : Q.app (op ⦋0⦌) t = w)
    {Z : X.HomotopyCategory} (p : (mapHomotopyCategory F).obj (HomotopyCategory.mk w) ⟶ Z)
    [G : GrpObj (HomotopyCategory.mk a)] [H : GrpObj (HomotopyCategory.mk w)] [GrpObj Z] :
    letI := grpObjOfEq h G
    letI : GrpObj (HomotopyCategory.mk (Q.app (op ⦋0⦌) b)) :=
      (mapHomotopyCategory Q).grpObjObj (G := HomotopyCategory.mk b)
    letI := (mapHomotopyCategory F).monObjObj (HomotopyCategory.mk w)
    IsMonHom (homMk (e.map Q) ≫ eqToHom (congrArg HomotopyCategory.mk k)) →
    IsMonHom p →
    ∀ (W : C.HomotopyCategory) (r s : W ⟶ HomotopyCategory.mk a),
      (mapHomotopyCategory (Q ≫ F)).map ((r*s) ≫ homMk v) ≫
        (mapHomotopyCategory F).map (eqToHom (congrArg HomotopyCategory.mk k)) ≫ p =
      ((mapHomotopyCategory (Q ≫ F)).map (r ≫ homMk v) ≫
        (mapHomotopyCategory F).map (eqToHom (congrArg HomotopyCategory.mk k)) ≫ p) *
      ((mapHomotopyCategory (Q ≫ F)).map (s ≫ homMk v) ≫
        (mapHomotopyCategory F).map (eqToHom (congrArg HomotopyCategory.mk k)) ≫ p) := by
  subst b w
  obtain rfl := Edge.ext hv
  intro he hp W r s
  simp only [eqToHom_refl,Category.comp_id] at he ⊢
  let := (mapHomotopyCategory Q).grpObjObj (G := HomotopyCategory.mk a)
  let := (mapHomotopyCategory F).monObjObj (HomotopyCategory.mk (Q.app (op ⦋0⦌) t))
  let : GrpObj ((mapHomotopyCategory Q).obj (HomotopyCategory.mk t)) := H
  let := (mapHomotopyCategory F).monObjObj ((mapHomotopyCategory Q).obj (HomotopyCategory.mk t))
  have hm : IsMonHom ((mapHomotopyCategory Q).map (homMk v)) := by
    rw [mapHomotopyCategory_map_homMk]
    exact he
  simp only [← HigherToposTheory.RelativeHomotopyBoundary.mapHomotopyCategory_comp_map, (mapHomotopyCategory Q).map_comp,
    Functor.map_mul, MonObj.mul_comp]
  erw [CategoryTheory.Functor.map_id,Category.id_comp]
  exact MonObj.mul_comp _ _ p
end
end HigherToposTheory
end

section
open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section
open RelativeHomotopyBoundary
attribute [local instance] quasicategory_simplicialOvercategory
set_option backward.isDefEq.respectTransparency false in
theorem unitTransfer {C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    [CartesianMonoidalCategory C.HomotopyCategory] [CartesianMonoidalCategory D.HomotopyCategory]
    [CartesianMonoidalCategory E.HomotopyCategory]
    (Q : C ⟶ D) (F : D ⟶ E)
    [(mapHomotopyCategory F).Monoidal] [(mapHomotopyCategory (Q ≫ F)).Monoidal]
    {x y : C _⦋0⦌} {z : D _⦋0⦌} (h : Q.app (op ⦋0⦌) x = z)
    (e : Edge x y) (e' : Edge z (Q.app (op ⦋0⦌) y)) (he : (e.map Q).edge = e'.edge)
    [G : GrpObj (HomotopyCategory.mk x)] [H : GrpObj (HomotopyCategory.mk z)]
    [T : GrpObj (HomotopyCategory.mk (F.app (op ⦋0⦌) (Q.app (op ⦋0⦌) y)))]
    (hm : ∀ {V : C.HomotopyCategory} (a b : V ⟶ HomotopyCategory.mk x),
      (mapHomotopyCategory Q).map (a*b) ≫ eqToHom (congrArg HomotopyCategory.mk h) =
        ((mapHomotopyCategory Q).map a ≫ eqToHom (congrArg HomotopyCategory.mk h)) *
        ((mapHomotopyCategory Q).map b ≫ eqToHom (congrArg HomotopyCategory.mk h))) :
    letI : GrpObj (HomotopyCategory.mk ((Q ≫ F).app (op ⦋0⦌) x)) := (mapHomotopyCategory (Q ≫ F)).grpObjObj (G := HomotopyCategory.mk x)
    letI : GrpObj (HomotopyCategory.mk (F.app (op ⦋0⦌) z)) := (mapHomotopyCategory F).grpObjObj (G := HomotopyCategory.mk z)
    letI : GrpObj (HomotopyCategory.mk ((Q ≫ F).app (op ⦋0⦌) y)) := T
    IsMonHom (homMk (e.map (Q ≫ F))) → IsMonHom (homMk (e'.map F)) := by
  subst z
  obtain rfl := Edge.ext he
  simp only [eqToHom_refl,Category.comp_id] at hm
  have hG := sameImageGroup Q F (x := x) (G := G) (H := H) hm
  intro ht
  erw [hG] at ht
  exact ht
end
end HigherToposTheory
end

section
open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section
open RelativeHomotopyBoundary
attribute [local instance] quasicategory_simplicialOvercategory
open LeanFormalizations.Quasicategories
set_option backward.isDefEq.respectTransparency false in
theorem mapMulTo {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) {x : C _⦋0⦌} {y : D _⦋0⦌} (h : F.app (op ⦋0⦌) x = y)
    [CartesianMonoidalCategory (pointSlice C x).HomotopyCategory]
    [CartesianMonoidalCategory (pointSlice D y).HomotopyCategory] {n : ℕ}
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n+1+1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hl : IsLimitDiagram q)
    (hq' : simplicialJoinInr _ _ ≫ q ≫ F = SSet.const y) (hl' : IsLimitDiagram (q ≫ F))
    (he : (pointSliceMapTo F h).app (op ⦋0⦌) (cotensorEvaluation q hq (boundaryLastVertex (n+1))) =
      cotensorEvaluation (q ≫ F) hq' (boundaryLastVertex (n+1))) :
    letI := sphereEvaluationGrpObj hq hl
    letI := sphereEvaluationGrpObj hq' hl'
    ∀ {V : (pointSlice C x).HomotopyCategory}
      (a b : V ⟶ HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n+1)))),
      (mapHomotopyCategory (pointSliceMapTo F h)).map (a*b) ≫ eqToHom (congrArg HomotopyCategory.mk he) =
        ((mapHomotopyCategory (pointSliceMapTo F h)).map a ≫ eqToHom (congrArg HomotopyCategory.mk he)) *
        ((mapHomotopyCategory (pointSliceMapTo F h)).map b ≫ eqToHom (congrArg HomotopyCategory.mk he)) := by
  subst y
  simp only [pointSliceMapTo,eqToHom_refl,Category.comp_id] at he ⊢
  exact fun a b => map_mul_cotensorEvaluation F hq hl hq' hl' a b

set_option backward.isDefEq.respectTransparency false in
theorem mappedUnit {C D E : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (hC : IsInfinityTopos.{u,u+1} C) (hD : IsInfinityTopos.{u,u+1} D)
    {F : C ⟶ D} (hF : IsRightFibration F) (hE : categoricalEquivalences F)
    {x : C _⦋0⦌} {y : D _⦋0⦌} (h : F.app (op ⦋0⦌) x = y)
    {n : ℕ} (τ : SphereTruncation x (n+1)) (U : pointSlice D y ⟶ E)
    (hU : PreservesFiniteProducts (mapHomotopyCategory U))
    (hQ : PreservesFiniteProducts (mapHomotopyCategory (pointSliceMapTo F h ≫ U)))
    [CartesianMonoidalCategory E.HomotopyCategory]
    [T : GrpObj (HomotopyCategory.mk (U.app (op ⦋0⦌) ((pointSliceMapTo F h).app (op ⦋0⦌) τ.object)))] :
    let t := τ.mapRightFibrationEquivalence hF hE h
    letI := projectedGroup hC τ (pointSliceMapTo F h ≫ U) hQ
    letI := projectedGroup hD t U hU
    letI : GrpObj (HomotopyCategory.mk ((pointSliceMapTo F h ≫ U).app (op ⦋0⦌) τ.object)) := T
    letI : GrpObj (HomotopyCategory.mk (U.app (op ⦋0⦌) t.object)) := T
    IsMonHom (homMk (τ.unit.map (pointSliceMapTo F h ≫ U))) → IsMonHom (homMk (t.unit.map U)) := by
  intro t
  let := (isInfinityTopos_simplicialOvercategory hC x).hasFiniteProducts_homotopyCategory
  let := (isInfinityTopos_simplicialOvercategory hD y).hasFiniteProducts_homotopyCategory
  let : CartesianMonoidalCategory (pointSlice C x).HomotopyCategory := .ofHasFiniteProducts
  let : CartesianMonoidalCategory (pointSlice D y).HomotopyCategory := .ofHasFiniteProducts
  let : (mapHomotopyCategory U).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : (mapHomotopyCategory (pointSliceMapTo F h ≫ U)).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let Q := pointSliceMapTo F h
  have hc : Q.app (op ⦋0⦌) (overcategoryVertex τ.evaluation) = overcategoryVertex t.evaluation :=
    pointSliceMapTo_vertex F h rfl τ.evaluation
  have a := (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ).symm
  have b := (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation t).symm
  have d := (congrArg (Q.app (op ⦋0⦌)) a).trans (hc.trans b.symm)
  let G := sphereEvaluationGrpObj τ.cone_restrict τ.isLimit
  let H := sphereEvaluationGrpObj t.cone_restrict t.isLimit
  exact unitTransfer Q U hc τ.unit t.unit rfl (T := T) (G := grpObjOfEq a G) (H := grpObjOfEq b H)
    (changedEvalMul Q a b d hc (G := G) (H := H)
      (mapMulTo F h τ.cone_restrict τ.isLimit t.cone_restrict t.isLimit d))
end
end HigherToposTheory
end

section
open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section
open RelativeHomotopyBoundary
attribute [local instance] quasicategory_simplicialOvercategory
open LeanFormalizations.Quasicategories
set_option backward.isDefEq.respectTransparency false in
theorem movedUnit {C D E : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (hC : IsInfinityTopos.{u,u+1} C) (hD : IsInfinityTopos.{u,u+1} D)
    {F : C ⟶ D} (hF : IsRightFibration F) (hE : categoricalEquivalences F)
    {x : C _⦋0⦌} {y : D _⦋0⦌} (h : F.app (op ⦋0⦌) x = y)
    {n : ℕ} (τ : SphereTruncation x (n+1)) (U : pointSlice D y ⟶ E)
    (hU : PreservesFiniteProducts (mapHomotopyCategory U))
    {P : pointSlice C x ⟶ E} (hp : P = pointSliceMapTo F h ≫ U)
    (hP : PreservesFiniteProducts (mapHomotopyCategory P))
    [CartesianMonoidalCategory E.HomotopyCategory]
    [T : GrpObj (HomotopyCategory.mk (P.app (op ⦋0⦌) τ.object))] :
    let t := τ.mapRightFibrationEquivalence hF hE h
    letI := projectedGroup hC τ P hP
    letI := projectedGroup hD t U hU
    IsMonHom (homMk (τ.unit.map P)) →
    IsMonHom (homMk (t.unit.map U) ≫ eqToHom (congrArg HomotopyCategory.mk
      (show U.app (op ⦋0⦌) t.object = P.app (op ⦋0⦌) τ.object from
        congrArg (fun p => p.app (op ⦋0⦌) τ.object) hp.symm))) := by
  subst P
  intro t ht
  erw [eqToHom_refl,Category.comp_id]
  exact mappedUnit hC hD hF hE h τ U hU hP (T := T) ht

namespace RelativeHomotopyActionReconciliation.Degree
variable {X : SSet.{u+1}} [X.Quasicategory] (hX : IsInfinityTopos.{u,u+1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {e : Edge x z}
    [CartesianMonoidalCategory (pointSlice X x).HomotopyCategory]

set_option backward.isDefEq.respectTransparency false in
theorem targetUnit (σ : Edge.CompStruct f g e) {n : ℕ}
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) (n+1))
    [T : GrpObj (HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object))] :
    let t := triangleTargetSphere σ υ
    letI := projectedGroup (isInfinityTopos_simplicialOvercategory
      (isInfinityTopos_simplicialOvercategory hX z) (overcategoryVertex g)) υ
      (triangleBoundaryProjection σ) (targetProducts hX σ)
    letI := projectedGroup (isInfinityTopos_simplicialOvercategory hX y) t (sphereSliceProjection f)
      (preservesFiniteProducts_mapHomotopyCategory_sphereSliceProjection hX f)
    IsMonHom (homMk (υ.unit.map (triangleBoundaryProjection σ))) →
    IsMonHom (homMk (t.unit.map (sphereSliceProjection f)) ≫ eqToHom (congrArg HomotopyCategory.mk
      (show (sphereSliceProjection f).app (op ⦋0⦌) t.object =
        (triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object from
        congrArg (fun p => p.app (op ⦋0⦌) υ.object) (triangleBoundaryProjection_eq_sphereProjection σ).symm))) :=
  movedUnit (F := sphereSliceProjection g) (P := triangleBoundaryProjection σ) (x := overcategoryVertex (triangleEdgeInSlice σ)) (y := overcategoryVertex f) (n := n) (isInfinityTopos_simplicialOvercategory (isInfinityTopos_simplicialOvercategory hX z)
    (overcategoryVertex g)) (isInfinityTopos_simplicialOvercategory hX y)
    (isRightFibration_of_trivialKanFibrations (sphereSliceProjection_trivialKanFibrations g))
    (categorical_of_trivial (sphereSliceProjection_trivialKanFibrations g))
    (sphereSliceProjection_triangleVertex σ) υ (sphereSliceProjection f)
    (preservesFiniteProducts_mapHomotopyCategory_sphereSliceProjection hX f)
    (triangleBoundaryProjection_eq_sphereProjection σ) (targetProducts hX σ) (T := T)

def sourceSphere (hx : IsFinal X x) (g : Edge y x) {n : ℕ}
    (τ : SphereTruncation (overcategoryVertex g) n) : SphereTruncation y n :=
  let ht := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection x).mp hx
  τ.mapRightFibrationEquivalence (isRightFibration_of_trivialKanFibrations ht)
    (categorical_of_trivial ht) (pointProjection_vertex g)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
theorem sourceUnit (hx : IsFinal X x) (g : Edge y x) {n : ℕ}
    (τ : SphereTruncation (overcategoryVertex g) (n+1))
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    [A : GrpObj (HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
      ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)))] :
    let U := typedSlicePullback f F
    let s := sourceSphere hx g τ
    letI : GrpObj (HomotopyCategory.mk (U.app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex τ.evaluation)))) :=
      projectedGroup (isInfinityTopos_simplicialOvercategory hX x) τ (sphereSliceProjection g ≫ U)
        (preservesFiniteProducts_mapHomotopyCategory_spherePullback hX f g F hF)
    letI := projectedGroup hX s U (preservesFiniteProducts_mapHomotopyCategory_typedSlicePullback hX f F hF)
    letI : GrpObj (HomotopyCategory.mk (U.app (op ⦋0⦌) s.object)) := A
    IsMonHom (homMk (originalSphereUnit τ U)) → IsMonHom (homMk (s.unit.map U)) := by
  have ht := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection x).mp hx
  exact mappedUnit (F := simplicialOvercategoryProjection (pointClass x)) (x := overcategoryVertex g) (y := y) (n := n) (isInfinityTopos_simplicialOvercategory hX x) hX
    (isRightFibration_of_trivialKanFibrations ht) (categorical_of_trivial ht)
    (pointProjection_vertex g) τ (typedSlicePullback f F)
    (preservesFiniteProducts_mapHomotopyCategory_typedSlicePullback hX f F hF)
    (preservesFiniteProducts_mapHomotopyCategory_spherePullback hX f g F hF) (T := A)
end RelativeHomotopyActionReconciliation.Degree
end
end HigherToposTheory
end

section
open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section
open RelativeHomotopyBoundary
attribute [local instance] quasicategory_simplicialOvercategory
set_option backward.isDefEq.respectTransparency false in
theorem imageCompose {C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    [CartesianMonoidalCategory C.HomotopyCategory] [CartesianMonoidalCategory D.HomotopyCategory]
    [CartesianMonoidalCategory E.HomotopyCategory]
    (Q : C ⟶ D) (F : D ⟶ E)
    [(mapHomotopyCategory Q).Monoidal] [(mapHomotopyCategory F).Monoidal]
    [(mapHomotopyCategory (Q ≫ F)).Monoidal]
    {x : C _⦋0⦌} [G : GrpObj (HomotopyCategory.mk x)]
    [H : GrpObj (HomotopyCategory.mk (Q.app (op ⦋0⦌) x))]
    (h : (mapHomotopyCategory Q).grpObjObj (G := HomotopyCategory.mk x) = H) :
    (mapHomotopyCategory (Q ≫ F)).grpObjObj (G := HomotopyCategory.mk x) =
      (mapHomotopyCategory F).grpObjObj (G := HomotopyCategory.mk (Q.app (op ⦋0⦌) x)) := by
  subst H
  let := (mapHomotopyCategory Q).grpObjObj (G := HomotopyCategory.mk x)
  exact sameImageGroup Q F (x := x) (G := G) (H := (mapHomotopyCategory Q).grpObjObj
    (G := HomotopyCategory.mk x)) (fun a b => Functor.map_mul _ a b)
end
end HigherToposTheory
end

section
open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section
open RelativeHomotopyBoundary
attribute [local instance] quasicategory_simplicialOvercategory
open LeanFormalizations.Quasicategories
theorem changeUnitSource {C : SSet.{u}} [C.Quasicategory] [CartesianMonoidalCategory C.HomotopyCategory]
    {x y z : C _⦋0⦌} (h : x = y) (u : Edge y z) (v : Edge x z) (he : v.edge = u.edge)
    [G : GrpObj (HomotopyCategory.mk x)] [H : GrpObj (HomotopyCategory.mk z)] :
    letI := grpObjOfEq h G
    IsMonHom (homMk v) → IsMonHom (homMk u) := by
  subst y
  rw [Edge.ext he]
  exact id

set_option backward.isDefEq.respectTransparency false in
theorem imageTruncation {C D : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsInfinityTopos.{u,u+1} C) (hD : IsInfinityTopos.{u,u+1} D)
    {x : C _⦋0⦌} {n : ℕ} (τ : SphereTruncation x (n+1)) (U : pointSlice C x ⟶ D)
    (hU : PreservesFiniteProducts (mapHomotopyCategory U))
    [CartesianMonoidalCategory D.HomotopyCategory]
    (hL : IsLocalizationMorphism (truncatedObjectProperty 0 D) (SSet.yonedaEquiv.symm (τ.unit.map U).edge))
    [T : GrpObj (HomotopyCategory.mk (U.app (op ⦋0⦌) τ.object))] :
    letI := projectedGroup hC τ U hU
    IsMonHom (homMk (τ.unit.map U)) →
    have := (isInfinityTopos_simplicialOvercategory hC x).hasFiniteProducts_homotopyCategory
    letI : CartesianMonoidalCategory (pointSlice C x).HomotopyCategory := .ofHasFiniteProducts
    letI : (mapHomotopyCategory U).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    letI := sphereEvaluationGrpObj τ.cone_restrict τ.isLimit
    ∃ (G : GrpObj (HomotopyCategory.mk τ.object))
      (v : Edge (cotensorEvaluation τ.cone τ.cone_restrict (boundaryLastVertex (n+1))) τ.object),
      letI := G
      v.edge = τ.unit.edge ∧ IsMonHom (homMk v) ∧
        (mapHomotopyCategory U).grpObjObj (G := HomotopyCategory.mk τ.object) = T := by
  intro ht hp
  let : CartesianMonoidalCategory (pointSlice C x).HomotopyCategory := .ofHasFiniteProducts
  let : (mapHomotopyCategory U).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let J := sphereEvaluationGrpObj τ.cone_restrict τ.isLimit
  have a := (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ).symm
  let v := τ.unit.ofEq a.symm rfl
  obtain ⟨G,hG,-⟩ := hC.existsUnique_grpObj_sphereHomotopyGroup (n := n) (τ := v)
    τ.cone_restrict τ.isLimit τ.isLocalization
  refine ⟨G,v,rfl,hG,?_⟩
  let K := grpObjOfEq a J
  have hK := changeUnitSource a τ.unit v rfl (G := J) (H := G) hG
  let : GrpObj (HomotopyCategory.mk (U.app (op ⦋0⦌) (overcategoryVertex τ.evaluation))) :=
    projectedGroup hC τ U hU
  apply (hD.existsUnique_grpObj_zeroTruncation (τ := τ.unit.map U) hL).unique _ ht
  let := (mapHomotopyCategory U).grpObjObj (G := HomotopyCategory.mk (overcategoryVertex τ.evaluation))
  let := (mapHomotopyCategory U).grpObjObj (G := HomotopyCategory.mk τ.object)
  have h : IsMonHom ((mapHomotopyCategory U).map (homMk τ.unit)) := inferInstance
  rw [mapHomotopyCategory_map_homMk] at h
  exact h
end
end HigherToposTheory
end
