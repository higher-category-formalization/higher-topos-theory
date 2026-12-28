module

public import HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroActionMult
public import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroActionMult
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroAction
import HigherToposTheory.Chapter6.RelativeHomotopyDeltaComparison
import HigherToposTheory.Chapter6.PointedCotensorMaps
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses

/-!
# The canonical group on the degree-one pullback

The isomorphism from the pullback shape to the slice product transports the
sphere group to the raw pullback. Naturality for the identity on the sphere
makes this group independent of both limit cones. Consequently every choice
of cones gives a homomorphism into the same reflected group. We verify its
point and the multiplication used by the degree-zero action in HTT 6.5.1.5.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory

public section

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

namespace RelativeHomotopyActionReconciliation

/-- Any morphism between group objects in a Cartesian monoidal category that preserves
multiplication automatically preserves the unit (`IsMonHom`). -/
private theorem isMonHom_of_mul_hom {𝒞 : Type*} [Category 𝒞] [CartesianMonoidalCategory 𝒞]
    {A B : 𝒞} [GrpObj A] [GrpObj B] (φ : A ⟶ B)
    (hMul : μ[A] ≫ φ = (φ ⊗ₘ φ) ≫ μ[B]) : IsMonHom φ := by
  refine ⟨?_, hMul⟩
  have hOneA : (1 : 𝟙_ 𝒞 ⟶ A) = η[A] := by
    rw [Hom.one_def, toUnit_unique (toUnit (𝟙_ 𝒞)) (𝟙 _), Category.id_comp]
  have hOneB : (1 : 𝟙_ 𝒞 ⟶ B) = η[B] := by
    rw [Hom.one_def, toUnit_unique (toUnit (𝟙_ 𝒞)) (𝟙 _), Category.id_comp]
  have hIdem : (η[A] ≫ φ) * (η[A] ≫ φ) = η[A] ≫ φ := by
    have hEta : η[A] * η[A] = η[A] := by rw [← hOneA, one_mul]
    rw [Hom.mul_def, ← lift_map_assoc, ← hMul, ← Category.assoc, ← Hom.mul_def, hEta]
  have h1 := congrArg (· * (η[A] ≫ φ)⁻¹) hIdem
  rw [mul_assoc, mul_inv_cancel, mul_one, hOneB] at h1
  exact h1

/-- The canonical comparison map `cotensorMap hq₁ hq₂ hlim₂ (𝟙 (Sphere 0)) rfl` between any two
limit-cone realizations of `y^{S¹}` is a group object homomorphism (`IsMonHom`) with respect to
`sphereEvaluationGrpObj`. -/
private theorem isMonHom_cotensorMap_id {D : SSet.{u}} [D.Quasicategory] {b : D _⦋0⦌}
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice D b).HomotopyCategory]
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u}) (Sphere.{u} 0) ⟶ D}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const b) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const b) (hlim₂ : IsLimitDiagram q₂) :
    letI := sphereEvaluationGrpObj hq₁ hlim₁
    letI := sphereEvaluationGrpObj hq₂ hlim₂
    IsMonHom (cotensorMap hq₁ hq₂ hlim₂ (𝟙 (Sphere.{u} 0))
      (k := boundaryLastVertex 1) (k' := boundaryLastVertex 1) rfl) := by
  let _ := sphereEvaluationGrpObj hq₁ hlim₁
  let _ := sphereEvaluationGrpObj hq₂ hlim₂
  let m := cotensorMap hq₁ hq₂ hlim₂ (𝟙 (Sphere.{u} 0))
    (k := boundaryLastVertex 1) (k' := boundaryLastVertex 1) rfl
  apply isMonHom_of_mul_hom m
  let w₁ := cotensorEvaluation q₁ hq₁ (boundaryLastVertex 1)
  obtain ⟨u, hu⟩ : ∃ u : (RelativeHomotopyBoundary.pointSlice D b) _⦋0⦌,
      HomotopyCategory.mk u = HomotopyCategory.mk w₁ ⊗ HomotopyCategory.mk w₁ := by
    generalize hZ : (HomotopyCategory.mk w₁ ⊗ HomotopyCategory.mk w₁) = Z
    induction Z using HomotopyCategory.rec with
    | mk v => exact ⟨v, rfl⟩
  have hMapEval : ∀ (a : SimplicialHomotopyGroup (sliceObjectMaps u) 1 (sliceObjectPoint u)),
      sphereEvaluationHom u hq₁ hlim₁ a ≫ m = sphereEvaluationHom u hq₂ hlim₂ a := fun a ↦ by
    obtain ⟨G, hG, rfl⟩ := SimplicialHomotopyGroup.exists_sphereClass_eq a
    rw [sphereEvaluationHom_sphereClass_eq_cotensorClass,
      sphereEvaluationHom_sphereClass_eq_cotensorClass]
    have hC := cotensorClass_comp_cotensorMap hq₁ hlim₁ hq₂ hlim₂ (𝟙 (Sphere.{u} 0)) rfl G hG
    exact hC
  obtain ⟨a₁, ha₁⟩ := (bijective_sphereEvaluationHom (d := u) hq₁ hlim₁).2
    (eqToHom hu ≫ fst (HomotopyCategory.mk w₁) (HomotopyCategory.mk w₁))
  obtain ⟨a₂, ha₂⟩ := (bijective_sphereEvaluationHom (d := u) hq₁ hlim₁).2
    (eqToHom hu ≫ snd (HomotopyCategory.mk w₁) (HomotopyCategory.mk w₁))
  apply (cancel_epi (eqToHom hu)).1
  have hL : eqToHom hu ≫ μ[HomotopyCategory.mk w₁] =
      sphereEvaluationHom u hq₁ hlim₁ a₁ * sphereEvaluationHom u hq₁ hlim₁ a₂ := by
    rw [ha₁, ha₂, Hom.mul_def, ← comp_lift_assoc, lift_fst_snd, Category.id_comp]
  have hR : eqToHom hu ≫ (m ⊗ₘ m) ≫ μ[HomotopyCategory.mk (cotensorEvaluation q₂ hq₂
        (boundaryLastVertex 1))] =
      (sphereEvaluationHom u hq₁ hlim₁ a₁ ≫ m) * (sphereEvaluationHom u hq₁ hlim₁ a₂ ≫ m) := by
    rw [ha₁, ha₂, Hom.mul_def, ← lift_map_assoc, ← comp_lift_assoc, lift_fst_snd, Category.id_comp]
  rw [← Category.assoc, hL, hR, ← sphereEvaluationHom_mul, hMapEval (a₁ * a₂),
    sphereEvaluationHom_mul, hMapEval a₁, hMapEval a₂]

/-- Transport a `GrpObj` along an equivalence `mapHomotopyCategory Φ` (`categoricalEquivalences Φ`). -/
@[instance_reducible]
private def grpObjMapEquiv {E E' : SSet.{u + 1}} [E.Quasicategory] [E'.Quasicategory]
    [CartesianMonoidalCategory E.HomotopyCategory]
    [CartesianMonoidalCategory E'.HomotopyCategory]
    {Φ : E ⟶ E'} (hΦ : categoricalEquivalences Φ)
    {a : E _⦋0⦌} (G : GrpObj (HomotopyCategory.mk a)) :
    GrpObj (HomotopyCategory.mk (Φ.app (op ⦋0⦌) a)) :=
  let P := mapHomotopyCategory Φ
  have hEqΦ := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences Φ).2 hΦ
  letI : P.IsEquivalence := hEqΦ.isEquivalence_mapHomotopyCategory
  letI : GrpObj (HomotopyCategory.mk a) := G
  let eP := P.asEquivalence
  let eUnit : HomotopyCategory.mk a ≅ eP.inverse.obj (P.obj (HomotopyCategory.mk a)) :=
    eP.unitIso.app (HomotopyCategory.mk a)
  letI : GrpObj (eP.inverse.obj (P.obj (HomotopyCategory.mk a))) :=
    (existsUnique_grpObj_of_iso eUnit).exists.choose
  (existsUnique_grpObj_of_fullyFaithful eP.fullyFaithfulInverse
    (P.obj (HomotopyCategory.mk a))).exists.choose

private theorem grpObjMapEquiv_mul {E E' : SSet.{u + 1}} [E.Quasicategory] [E'.Quasicategory]
    [CartesianMonoidalCategory E.HomotopyCategory]
    [CartesianMonoidalCategory E'.HomotopyCategory]
    {Φ : E ⟶ E'} (hΦ : categoricalEquivalences Φ)
    {a : E _⦋0⦌} (G : GrpObj (HomotopyCategory.mk a)) :
    letI := G
    letI : GrpObj ((mapHomotopyCategory Φ).obj (HomotopyCategory.mk a)) := grpObjMapEquiv hΦ G
    ∀ {Z : E.HomotopyCategory} (u v : Z ⟶ HomotopyCategory.mk a),
      (mapHomotopyCategory Φ).map (u * v) =
        (mapHomotopyCategory Φ).map u * (mapHomotopyCategory Φ).map v := by
  let P := mapHomotopyCategory Φ
  have hEqΦ := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences Φ).2 hΦ
  let : P.IsEquivalence := hEqΦ.isEquivalence_mapHomotopyCategory
  let : GrpObj (HomotopyCategory.mk a) := G
  let eP := P.asEquivalence
  let eUnit : HomotopyCategory.mk a ≅ eP.inverse.obj (P.obj (HomotopyCategory.mk a)) :=
    eP.unitIso.app (HomotopyCategory.mk a)
  have hUnitGrp := existsUnique_grpObj_of_iso eUnit
  let grpInv : GrpObj (eP.inverse.obj (P.obj (HomotopyCategory.mk a))) := hUnitGrp.exists.choose
  have hUnitMon : letI := grpInv; IsMonHom eUnit.hom := hUnitGrp.exists.choose_spec
  let : GrpObj (eP.inverse.obj (P.obj (HomotopyCategory.mk a))) := grpInv
  have hPGrp := existsUnique_grpObj_of_fullyFaithful eP.fullyFaithfulInverse
    (P.obj (HomotopyCategory.mk a))
  have hInvMul : ∀ {Z} (u v : Z ⟶ P.obj (HomotopyCategory.mk a)),
      letI : GrpObj (P.obj (HomotopyCategory.mk a)) := grpObjMapEquiv hΦ G
      eP.inverse.map (u * v) = eP.inverse.map u * eP.inverse.map v := hPGrp.exists.choose_spec
  intro Z u v
  let : GrpObj (P.obj (HomotopyCategory.mk a)) := grpObjMapEquiv hΦ G
  apply eP.fullyFaithfulInverse.map_injective
  rw [hInvMul]
  apply (cancel_epi (eP.unitIso.app Z).hom).1
  have hNat : ∀ (m : Z ⟶ HomotopyCategory.mk a),
      (eP.unitIso.app Z).hom ≫ eP.inverse.map (P.map m) = m ≫ eUnit.hom := fun m ↦
    (eP.unitIso.hom.naturality m).symm
  change (eP.unitIso.app Z).hom ≫ eP.inverse.map (P.map (u * v)) =
    (eP.unitIso.app Z).hom ≫ (eP.inverse.map (P.map u) * eP.inverse.map (P.map v))
  rw [hNat (u * v), Hom.mul_def, Hom.mul_def, comp_lift_assoc, hNat u, hNat v,
    Category.assoc, hUnitMon.mul_hom, lift_map_assoc]

private theorem grpObjMapEquiv_isMonHom {E E' : SSet.{u + 1}} [E.Quasicategory] [E'.Quasicategory]
    [CartesianMonoidalCategory E.HomotopyCategory]
    [CartesianMonoidalCategory E'.HomotopyCategory]
    {Φ : E ⟶ E'} (hΦ : categoricalEquivalences Φ)
    {a b : E _⦋0⦌} (GA : GrpObj (HomotopyCategory.mk a)) (GB : GrpObj (HomotopyCategory.mk b))
    (m : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b)
    (hm : letI := GA; letI := GB; IsMonHom m) :
    letI : GrpObj ((mapHomotopyCategory Φ).obj (HomotopyCategory.mk a)) := grpObjMapEquiv hΦ GA
    letI : GrpObj ((mapHomotopyCategory Φ).obj (HomotopyCategory.mk b)) := grpObjMapEquiv hΦ GB
    IsMonHom ((mapHomotopyCategory Φ).map m) := by
  let P := mapHomotopyCategory Φ
  let : P.IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences Φ).2 hΦ).isEquivalence_mapHomotopyCategory
  let := GA
  let := GB
  let : GrpObj (P.obj (HomotopyCategory.mk a)) := grpObjMapEquiv hΦ GA
  let : GrpObj (P.obj (HomotopyCategory.mk b)) := grpObjMapEquiv hΦ GB
  apply isMonHom_of_mul_hom (P.map m)
  apply (cancel_epi (CartesianMonoidalCategory.prodComparison P
    (HomotopyCategory.mk a) (HomotopyCategory.mk a))).1
  have h := congrArg P.map hm.mul_hom
  rw [P.map_comp, P.map_comp] at h
  have hA := grpObjMapEquiv_mul hΦ GA (fst _ (HomotopyCategory.mk a)) (snd _ _)
  have hB := grpObjMapEquiv_mul hΦ GB (fst _ (HomotopyCategory.mk b)) (snd _ _)
  rw [Hom.mul_def, lift_fst_snd, Category.id_comp, Hom.mul_def] at hA hB
  rw [← Category.assoc, ← CartesianMonoidalCategory.prodComparison_natural_assoc]
  exact (congrArg (· ≫ P.map m) hA.symm).trans
    (h.trans (congrArg (P.map (m ⊗ₘ m) ≫ ·) hB))

private theorem grpObjMapEquiv_unique {E E' : SSet.{u + 1}} [E.Quasicategory] [E'.Quasicategory]
    [CartesianMonoidalCategory E.HomotopyCategory]
    [CartesianMonoidalCategory E'.HomotopyCategory]
    {Φ : E ⟶ E'} (hΦ : categoricalEquivalences Φ)
    {a : E _⦋0⦌} (G : GrpObj (HomotopyCategory.mk a))
    (G' : GrpObj (HomotopyCategory.mk (Φ.app (op ⦋0⦌) a)))
    (hMul : letI := G
      letI : GrpObj ((mapHomotopyCategory Φ).obj (HomotopyCategory.mk a)) := G'
      ∀ {Z : E.HomotopyCategory} (u v : Z ⟶ HomotopyCategory.mk a),
        (mapHomotopyCategory Φ).map (u * v) =
          (mapHomotopyCategory Φ).map u * (mapHomotopyCategory Φ).map v) :
    G' = grpObjMapEquiv hΦ G := by
  let P := mapHomotopyCategory Φ
  let : P.IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences Φ).2 hΦ).isEquivalence_mapHomotopyCategory
  apply GrpObj.ext
  apply MonObj.ext
  apply (cancel_epi (CartesianMonoidalCategory.prodComparison P
    (HomotopyCategory.mk a) (HomotopyCategory.mk a))).1
  exact (hMul (fst _ (HomotopyCategory.mk a)) (snd _ _)).symm.trans
    (grpObjMapEquiv_mul hΦ G _ _)

/-- The canonical raw `GrpObj` on `c.eval (pullBase 1) (pullBase_proj 1)` induced from a sphere
limit cone `q` and slice product cone `P` via `pullShapeIsoSliceProd`. -/
@[instance_reducible]
private def pullShapeRawGrpObj {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsInfinityTopos.{u, u + 1} D) {a b : D _⦋0⦌} (e : Edge a b)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice D a).HomotopyCategory]
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (Sphere.{u + 1} 0) ⟶ D}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const b) (hlim : IsLimitDiagram q)
    (P : SliceProdCone e (cotensorEvaluation q hq (boundaryLastVertex 1)))
    (c : EdgeLimitCone e (arrowShapeProj (SSet.const (boundaryLastVertex 1)))) :
    GrpObj (HomotopyCategory.mk (c.eval (pullBase 1) (pullBase_proj 1))) :=
  let hDb := isInfinityTopos_simplicialOvercategory hD b
  let hDe := isInfinityTopos_simplicialOvercategory hDb (overcategoryVertex e)
  letI : HasFiniteProducts (RelativeHomotopyBoundary.pointSlice D b).HomotopyCategory :=
    hDb.hasFiniteProducts_homotopyCategory
  letI : CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice D b).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  letI : HasFiniteProducts (boundarySlice e).HomotopyCategory :=
    hDe.hasFiniteProducts_homotopyCategory
  letI : CartesianMonoidalCategory (boundarySlice e).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  letI := sphereEvaluationGrpObj hq hlim
  letI : GrpObj (HomotopyCategory.mk ((iterSliceToSource e).app (op ⦋0⦌) (overcategoryVertex P.ev₁))) :=
    grpObjMapEquiv (categoricalEquivalences_iterSliceToSource e) (sliceProdGrpObj e P)
  (existsUnique_grpObj_of_iso
    (pullShapeIsoSliceProd e (boundaryLastVertex 1) hq hlim P c).symm).exists.choose

private theorem transportedGrpObj_eq {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A B D : C} [GrpObj B] [GrpObj D] (e : A ≅ B) (f : A ≅ D)
    (m : B ⟶ D) (hm : IsMonHom m) (h : f.hom = e.hom ≫ m) :
    (existsUnique_grpObj_of_iso e.symm).exists.choose =
      (existsUnique_grpObj_of_iso f.symm).exists.choose := by
  let : GrpObj A := (existsUnique_grpObj_of_iso e.symm).exists.choose
  have : IsMonHom e.symm.hom := (existsUnique_grpObj_of_iso e.symm).exists.choose_spec
  have : IsMonHom e.hom := inferInstanceAs (IsMonHom e.symm.inv)
  have : IsMonHom f.hom := by rw [h]; infer_instance
  exact (existsUnique_grpObj_of_iso f.symm).unique
    (inferInstanceAs (IsMonHom f.inv)) (existsUnique_grpObj_of_iso f.symm).exists.choose_spec

set_option maxHeartbeats 600000 in
/-- **Cone-independence of the canonical `GrpObj` on `pullShape 1`:**
`pullShapeRawGrpObj` is independent of the choice of sphere limit cone `q` and slice product
cone `P`. -/
private theorem pullShapeRawGrpObj_cone_independent {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsInfinityTopos.{u, u + 1} D) {a b : D _⦋0⦌} (e : Edge a b)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice D a).HomotopyCategory]
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (Sphere.{u + 1} 0) ⟶ D}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const b) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const b) (hlim₂ : IsLimitDiagram q₂)
    (P₁ : SliceProdCone e (cotensorEvaluation q₁ hq₁ (boundaryLastVertex 1)))
    (P₂ : SliceProdCone e (cotensorEvaluation q₂ hq₂ (boundaryLastVertex 1)))
    (c : EdgeLimitCone e (arrowShapeProj (SSet.const (boundaryLastVertex 1)))) :
    pullShapeRawGrpObj hD e hq₁ hlim₁ P₁ c = pullShapeRawGrpObj hD e hq₂ hlim₂ P₂ c := by
  let hDb := isInfinityTopos_simplicialOvercategory hD b
  let hDe := isInfinityTopos_simplicialOvercategory hDb (overcategoryVertex e)
  let _ : HasFiniteProducts (RelativeHomotopyBoundary.pointSlice D b).HomotopyCategory :=
    hDb.hasFiniteProducts_homotopyCategory
  let _ : CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice D b).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  let _ : HasFiniteProducts (boundarySlice e).HomotopyCategory :=
    hDe.hasFiniteProducts_homotopyCategory
  let _ : CartesianMonoidalCategory (boundarySlice e).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  let e₁ := pullShapeIsoSliceProd e (boundaryLastVertex 1) hq₁ hlim₁ P₁ c
  let e₂ := pullShapeIsoSliceProd e (boundaryLastVertex 1) hq₂ hlim₂ P₂ c
  have hNat := pullShapeIsoSliceProd_natural e (k₀ := boundaryLastVertex 1)
    (k₀' := boundaryLastVertex 1) (𝟙 (Sphere.{u + 1} 0)) rfl hq₁ hlim₁ hq₂ hlim₂ P₁ P₂ c c
  dsimp only at hNat
  have hResId : c.res c (arrowShapeMap (i := SSet.const (boundaryLastVertex 1))
        (i' := SSet.const (boundaryLastVertex 1)) (𝟙 (Δ[0] : SSet.{u + 1})) (𝟙 (Sphere.{u + 1} 0))
        (by rw [Category.id_comp, Category.comp_id]))
        (arrowShapeMap_proj _ _ _) (pullBase 1) (pullBase_proj 1) (pullBase 1) (pullBase_proj 1)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (arrowShapeZero_map _ _ _) (op ⦋0⦌)) _) =
      𝟙 (HomotopyCategory.mk (c.eval (pullBase 1) (pullBase_proj 1))) := by
    have hMapId : arrowShapeMap (i := SSet.const (boundaryLastVertex 1))
        (i' := SSet.const (boundaryLastVertex 1)) (𝟙 (Δ[0] : SSet.{u + 1})) (𝟙 (Sphere.{u + 1} 0))
        (by rw [Category.id_comp, Category.comp_id]) = 𝟙 _ := by
      dsimp only [arrowShapeMap]
      apply pushout.hom_ext
      · rw [pushout.inl_desc, id_whiskerRight, Category.id_comp, Category.comp_id]
      · rw [pushout.inr_desc, Category.id_comp, Category.comp_id]
    dsimp only [EdgeLimitCone.res]
    rw [edgeConeResMap_congr e _ _ _ _ _ hMapId _ _ _ _ _ _ _ _]
    exact edgeConeResMap_id e c.cone c.base_eq c.isLimit (pullBase 1) (pullBase_proj 1)
  have hResMatch : c.res c (arrowShapeMap (i := SSet.const (boundaryLastVertex 1))
        (i' := SSet.const (boundaryLastVertex 1)) (𝟙 (Δ[0] : SSet.{u + 1})) (𝟙 (Sphere.{u + 1} 0))
        (by rw [Category.id_comp, SSet.const_comp]; rfl))
        (arrowShapeMap_proj _ _ _)
        ((arrowShapeZero (SSet.const (boundaryLastVertex 1))).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (arrowShapeProj_zero_app _ _)
        ((arrowShapeZero (SSet.const (boundaryLastVertex 1))).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (arrowShapeProj_zero_app _ _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (arrowShapeZero_map _ _ _) (op ⦋0⦌)) _) =
      𝟙 (HomotopyCategory.mk (c.eval (pullBase 1) (pullBase_proj 1))) := hResId
  rw [hResMatch, Category.id_comp] at hNat
  have hCotMon : letI := sphereEvaluationGrpObj hq₁ hlim₁
      letI := sphereEvaluationGrpObj hq₂ hlim₂
      IsMonHom (cotensorMap hq₁ hq₂ hlim₂ (𝟙 (Sphere.{u + 1} 0))
        (k := boundaryLastVertex 1) (k' := boundaryLastVertex 1) rfl) :=
    isMonHom_cotensorMap_id hq₁ hlim₁ hq₂ hlim₂
  let G₁ : GrpObj (HomotopyCategory.mk (overcategoryVertex P₁.ev₁)) :=
    letI := sphereEvaluationGrpObj hq₁ hlim₁; sliceProdGrpObj e P₁
  let G₂ : GrpObj (HomotopyCategory.mk (overcategoryVertex P₂.ev₁)) :=
    letI := sphereEvaluationGrpObj hq₂ hlim₂; sliceProdGrpObj e P₂
  have hSliceMon : letI := G₁; letI := G₂
      IsMonHom (sliceProdMap P₁ P₂ (cotensorMap hq₁ hq₂ hlim₂ (𝟙 (Sphere.{u + 1} 0))
        (k := boundaryLastVertex 1) (k' := boundaryLastVertex 1) rfl)) := by
    let : GrpObj (HomotopyCategory.mk (cotensorEvaluation q₁ hq₁ (boundaryLastVertex 1))) :=
      sphereEvaluationGrpObj hq₁ hlim₁
    let : GrpObj (HomotopyCategory.mk (cotensorEvaluation q₂ hq₂ (boundaryLastVertex 1))) :=
      sphereEvaluationGrpObj hq₂ hlim₂
    exact isMonHom_sliceProdMap e P₁ P₂ _ hCotMon
  have hΨMon :
      letI : GrpObj ((mapHomotopyCategory (iterSliceToSource e)).obj
        (HomotopyCategory.mk (overcategoryVertex P₁.ev₁))) :=
        grpObjMapEquiv (categoricalEquivalences_iterSliceToSource e) G₁
      letI : GrpObj ((mapHomotopyCategory (iterSliceToSource e)).obj
        (HomotopyCategory.mk (overcategoryVertex P₂.ev₁))) :=
        grpObjMapEquiv (categoricalEquivalences_iterSliceToSource e) G₂
      IsMonHom ((mapHomotopyCategory (iterSliceToSource e)).map
        (sliceProdMap P₁ P₂ (cotensorMap hq₁ hq₂ hlim₂ (𝟙 (Sphere.{u + 1} 0))
          (k := boundaryLastVertex 1) (k' := boundaryLastVertex 1) rfl))) :=
    grpObjMapEquiv_isMonHom (categoricalEquivalences_iterSliceToSource e) G₁ G₂ _ hSliceMon
  have hHomEq : homMapEq (iterSliceToSource e) rfl rfl
      (sliceProdMap P₁ P₂ (cotensorMap hq₁ hq₂ hlim₂ (𝟙 (Sphere.{u + 1} 0))
        (k := boundaryLastVertex 1) (k' := boundaryLastVertex 1) rfl)) =
      (mapHomotopyCategory (iterSliceToSource e)).map
        (sliceProdMap P₁ P₂ (cotensorMap hq₁ hq₂ hlim₂ (𝟙 (Sphere.{u + 1} 0))
          (k := boundaryLastVertex 1) (k' := boundaryLastVertex 1) rfl)) := by
    dsimp only [homMapEq]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [hHomEq] at hNat
  exact @transportedGrpObj_eq _ _ _ _ _ _
    (grpObjMapEquiv (categoricalEquivalences_iterSliceToSource e) G₁)
    (grpObjMapEquiv (categoricalEquivalences_iterSliceToSource e) G₂) e₁ e₂ _ hΨMon hNat

/-- The canonical `GrpObj` on `(S.pullObj 1).obj` in `ho(pointSlice D a)` obtained by descending
`pullShapeRawGrpObj` along `(S.pullTrunc 1).truncEdge` (independent of cone choices). -/
@[instance_reducible]
def canonicalPullObjGrpObj {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsInfinityTopos.{u, u + 1} D) {a b : D _⦋0⦌} {e : Edge a b}
    (S : RelativeHomotopySeq e)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice D a).HomotopyCategory] :
    GrpObj (HomotopyCategory.mk (S.pullObj 1).obj) :=
  let hqS := hD.connectivityAmbient.exists_isLimitDiagram (Sphere.{u + 1} 0) (SSet.const b)
  let qS := hqS.choose
  let hqS_r := hqS.choose_spec.1
  let hlimS := hqS.choose_spec.2
  let P_S := (exists_sliceProdCone hD e (cotensorEvaluation qS hqS_r (boundaryLastVertex 1))).some
  letI := pullShapeRawGrpObj hD e hqS_r hlimS P_S (S.cones.pull 1)
  ((isInfinityTopos_simplicialOvercategory hD a).existsUnique_grpObj_zeroTruncation
    (S.pullTrunc 1).isLoc).exists.choose

/-- `canonicalPullObjGrpObj hD S` makes `homMk (S.pullTrunc 1).truncEdge` a `GrpObj` homomorphism
from `pullShapeRawGrpObj` for ANY sphere cone `q` and slice product cone `P`. -/
private theorem canonicalPullObjGrpObj_isMonHom_trunc {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsInfinityTopos.{u, u + 1} D) {a b : D _⦋0⦌} {e : Edge a b}
    (S : RelativeHomotopySeq e)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice D a).HomotopyCategory]
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (Sphere.{u + 1} 0) ⟶ D}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const b) (hlim : IsLimitDiagram q)
    (P : SliceProdCone e (cotensorEvaluation q hq (boundaryLastVertex 1))) :
    letI := pullShapeRawGrpObj hD e hq hlim P (S.cones.pull 1)
    letI := canonicalPullObjGrpObj hD S
    IsMonHom (homMk (S.pullTrunc 1).truncEdge) := by
  let hqS := hD.connectivityAmbient.exists_isLimitDiagram (Sphere.{u + 1} 0) (SSet.const b)
  let qS := hqS.choose
  let hqS_r := hqS.choose_spec.1
  let hlimS := hqS.choose_spec.2
  let P_S := (exists_sliceProdCone hD e (cotensorEvaluation qS hqS_r (boundaryLastVertex 1))).some
  have hEq : pullShapeRawGrpObj hD e hq hlim P (S.cones.pull 1) =
      pullShapeRawGrpObj hD e hqS_r hlimS P_S (S.cones.pull 1) :=
    pullShapeRawGrpObj_cone_independent hD e hq hlim hqS_r hlimS P P_S (S.cones.pull 1)
  rw [hEq]
  let _ := pullShapeRawGrpObj hD e hqS_r hlimS P_S (S.cones.pull 1)
  exact ((isInfinityTopos_simplicialOvercategory hD a).existsUnique_grpObj_zeroTruncation
    (S.pullTrunc 1).isLoc).exists.choose_spec

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- `canonicalPullObjGrpObj hD S` satisfies BOTH the unit equation (`(S.pullObj 1).point = toUnit ≫ η`)
and the double-action multiplication equation (`hMulAct2`) of `RelativeHomotopyDegreeZeroActionMult`
for every `cPullAct2`. -/
private theorem canonicalPullObjGrpObj_unit_and_mulAct2 {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsInfinityTopos.{u, u + 1} D) {a b : D _⦋0⦌} {e : Edge a b}
    (S : RelativeHomotopySeq e)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice D a).HomotopyCategory] :
    letI := canonicalPullObjGrpObj hD S
    homMk (S.pullObj 1).point = toUnit _ ≫ η[HomotopyCategory.mk (S.pullObj 1).obj] ∧
    ∀ (cPullAct2 : EdgeLimitCone e (arrowShapeProj (SSet.const act2BaseVertex))),
      cPullAct2.res (S.cones.pull 1) pullToPullAct2_12 (arrowShapeMap_proj _ _ _)
          pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
          (arrowShapeMap_base_id _ _ _) ≫ homMk (S.pullTrunc 1).truncEdge =
        lift
          (cPullAct2.res (S.cones.pull 1) pullToPullAct2_1 (arrowShapeMap_proj _ _ _)
            pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
            (arrowShapeMap_base_id _ _ _) ≫ homMk (S.pullTrunc 1).truncEdge)
          (cPullAct2.res (S.cones.pull 1) pullToPullAct2_2 (arrowShapeMap_proj _ _ _)
            pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
            (arrowShapeMap_base_id _ _ _) ≫ homMk (S.pullTrunc 1).truncEdge) ≫
          μ[HomotopyCategory.mk (S.pullObj 1).obj] := by
  let hDb := isInfinityTopos_simplicialOvercategory hD b
  let hDe := isInfinityTopos_simplicialOvercategory hDb (overcategoryVertex e)
  let _ : HasFiniteProducts (RelativeHomotopyBoundary.pointSlice D b).HomotopyCategory :=
    hDb.hasFiniteProducts_homotopyCategory
  let _ : CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice D b).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  let _ : HasFiniteProducts (boundarySlice e).HomotopyCategory :=
    hDe.hasFiniteProducts_homotopyCategory
  let _ : CartesianMonoidalCategory (boundarySlice e).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  obtain ⟨qS, hqS, hlimS⟩ := hD.connectivityAmbient.exists_isLimitDiagram (Sphere.{u + 1} 0) (SSet.const b)
  let _ : GrpObj (HomotopyCategory.mk (cotensorEvaluation qS hqS (boundaryLastVertex 1))) :=
    sphereEvaluationGrpObj hqS hlimS
  obtain ⟨P_S⟩ := exists_sliceProdCone hD e (cotensorEvaluation qS hqS (boundaryLastVertex 1))
  let _ : GrpObj (HomotopyCategory.mk (overcategoryVertex P_S.ev₁)) := sliceProdGrpObj e P_S
  let _ : GrpObj (HomotopyCategory.mk ((iterSliceToSource e).app (op ⦋0⦌) (overcategoryVertex P_S.ev₁))) :=
    grpObjMapEquiv (categoricalEquivalences_iterSliceToSource e) (sliceProdGrpObj e P_S)
  let eS := pullShapeIsoSliceProd e (boundaryLastVertex 1) hqS hlimS P_S (S.cones.pull 1)
  let _ : GrpObj (HomotopyCategory.mk (S.cones.pullVertex 1)) :=
    pullShapeRawGrpObj hD e hqS hlimS P_S (S.cones.pull 1)
  have heSInvMon : IsMonHom eS.inv :=
    (existsUnique_grpObj_of_iso eS.symm).exists.choose_spec
  have hGrpComp : ∀ {z₁ : (boundarySlice e) _⦋0⦌}
      (u v : HomotopyCategory.mk z₁ ⟶ HomotopyCategory.mk (overcategoryVertex P_S.ev₁)),
      (homMapEq (iterSliceToSource e) rfl rfl (u * v) ≫ eS.inv) =
      (homMapEq (iterSliceToSource e) rfl rfl u ≫ eS.inv) *
      (homMapEq (iterSliceToSource e) rfl rfl v ≫ eS.inv) := fun {z₁} u v ↦ by
    have hMap : ∀ (m : HomotopyCategory.mk z₁ ⟶ HomotopyCategory.mk (overcategoryVertex P_S.ev₁)),
        homMapEq (iterSliceToSource e) rfl rfl m = (mapHomotopyCategory (iterSliceToSource e)).map m := by
      intro m
      dsimp only [homMapEq]
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [hMap (u * v), hMap u, hMap v]
    let _ : GrpObj ((mapHomotopyCategory (iterSliceToSource e)).obj
        (HomotopyCategory.mk (overcategoryVertex P_S.ev₁))) :=
      grpObjMapEquiv (categoricalEquivalences_iterSliceToSource e) (sliceProdGrpObj e P_S)
    rw [grpObjMapEquiv_mul (categoricalEquivalences_iterSliceToSource e)
      (sliceProdGrpObj e P_S) u v, Hom.mul_def, Hom.mul_def, Category.assoc,
      heSInvMon.mul_hom, lift_map_assoc]
  have hτGMon : letI := canonicalPullObjGrpObj hD S; IsMonHom (homMk (S.pullTrunc 1).truncEdge) :=
    canonicalPullObjGrpObj_isMonHom_trunc hD S hqS hlimS P_S
  let _ : GrpObj (HomotopyCategory.mk (S.pullObj 1).obj) := canonicalPullObjGrpObj hD S
  exact pullObj_unit_and_mulAct2_of_trunc hD S hqS hlimS P_S hGrpComp hτGMon

end RelativeHomotopyActionReconciliation

end

end

end HigherToposTheory
