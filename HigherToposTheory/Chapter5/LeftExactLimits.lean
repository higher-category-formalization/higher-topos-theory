module

public import HigherToposTheory.Chapter5.RightExactColimits
import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter5.RightExactUniverse
import HigherToposTheory.Chapter5.SmallLimitsOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.KappaLeftExactFinalVertices
import LeanFormalizations.Quasicategories.KappaLeftExactPoints

/-!
# Left exactness and small limits

[HTT Remark 5.3.2.10, printed p. 393](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=411)
(April 9, 2017) dualizes §5.3.2 from `κ`-right exactness and `κ`-small colimits to `κ`-left
exactness and `κ`-small limits:

- invariance of `IsKappaLeftExact` under cardinal lifts, simplicial universe lifts, composition,
  precomposition by categorical equivalences, and equivalences in the functor quasicategory
  (dual of Proposition 5.3.2.4);
- the point-undercategory pullback criterion testing `κ`-cofilteredness of `A ×_B B_{y/}` at each
  vertex `y` of `B` (dual of Proposition 5.3.2.5);
- preservation of strongly final and H-final objects (dual of Lemma 5.3.2.7);
- `κ`-left exactness of the induced functor `A_{/p} ⟶ B_{/(p ≫ G)}` on Book overcategories of a
  `κ`-small diagram `p : K ⟶ A` (dual of Lemma 5.3.2.8);
- preservation of `κ`-small limits (both slice vertices `IsInfinityLimit` and joined cones
  `IsLimitDiagram`), the converse when the source has `κ`-small limits (`HasKappaSmallLimits`),
  the combined equivalences of Remark 5.3.2.10, and the finite-limit specialization at `κ = ℵ₀`
  (dual of Remark 5.3.2.3 and Proposition 5.3.2.9).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

/-! ### Opposition, universe invariance, and the dual of Proposition 5.3.2.4 -/

/-- At `κ = ℵ₀`, left exactness is right exactness of the simplicial opposite functor. -/
theorem isLeftExact_iff_op {A B : SSet.{u}} (G : A ⟶ B) :
    IsLeftExact G ↔ IsRightExact (SSet.opFunctor.map G) :=
  isKappaLeftExact_iff_op G Cardinal.aleph0.{u}

/-- `κ`-left exactness does not depend on the universe in which the cardinal `κ` is taken. -/
theorem isKappaLeftExact_lift_iff {A B : SSet.{u}} (G : A ⟶ B) (κ : Cardinal.{v}) :
    IsKappaLeftExact G (Cardinal.lift.{w} κ) ↔ IsKappaLeftExact G κ := by
  rw [isKappaLeftExact_iff_op, isKappaRightExact_lift_iff, ← isKappaLeftExact_iff_op]

private def localUliftOpIso (X : SSet.{u}) :
    ((SSet.uliftFunctor.{v, u}).obj X).op ≅ (SSet.uliftFunctor.{v, u}).obj X.op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

private theorem quasicategory_of_iso_local {X Y : SSet.{u}} [X.Quasicategory] (e : X ≅ Y) :
    Y.Quasicategory := by
  have : SSet.InnerFibration e.inv :=
    ⟨MorphismProperty.rlp_of_isIso SSet.innerHornInclusions e.inv⟩
  exact SSet.quasicategory_of_innerFibration e.inv

/-- A simplicial universe lift preserves and reflects `κ`-left exactness. -/
theorem isKappaLeftExact_ulift_iff {A B : SSet.{u}} (G : A ⟶ B) (κ : Cardinal.{w}) :
    IsKappaLeftExact ((SSet.uliftFunctor.{v, u}).map G) κ ↔ IsKappaLeftExact G κ := by
  rw [isKappaLeftExact_iff_op, isKappaLeftExact_iff_op]
  have hNat : SSet.opFunctor.map ((SSet.uliftFunctor.{v, u}).map G) =
      (localUliftOpIso.{u, v} A).hom ≫
        (SSet.uliftFunctor.{v, u}).map (SSet.opFunctor.map G) ≫
          (localUliftOpIso.{u, v} B).inv := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  constructor
  · intro hG
    let : ((SSet.uliftFunctor.{v, u}).obj A).op.Quasicategory := hG.1
    let : ((SSet.uliftFunctor.{v, u}).obj B).op.Quasicategory := hG.2.1
    let : ((SSet.uliftFunctor.{v, u}).obj A.op).Quasicategory :=
      quasicategory_of_iso_local (localUliftOpIso.{u, v} A)
    let : ((SSet.uliftFunctor.{v, u}).obj B.op).Quasicategory :=
      quasicategory_of_iso_local (localUliftOpIso.{u, v} B)
    apply (isKappaRightExact_ulift_iff (SSet.opFunctor.map G) κ).1
    have hEq : (SSet.uliftFunctor.{v, u}).map (SSet.opFunctor.map G) =
        (localUliftOpIso.{u, v} A).inv ≫
          SSet.opFunctor.map ((SSet.uliftFunctor.{v, u}).map G) ≫
            (localUliftOpIso.{u, v} B).hom := by
      rw [hNat]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hEq]
    exact (isKappaRightExact_of_isIso hG.2.2.1 (localUliftOpIso.{u, v} A).inv).comp
      (hG.comp (isKappaRightExact_of_isIso hG.2.2.1 (localUliftOpIso.{u, v} B).hom))
  · intro hG
    let : A.op.Quasicategory := hG.1
    let : B.op.Quasicategory := hG.2.1
    let : ((SSet.uliftFunctor.{v, u}).obj A.op).Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff A.op).2 inferInstance
    let : ((SSet.uliftFunctor.{v, u}).obj B.op).Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff B.op).2 inferInstance
    let : ((SSet.uliftFunctor.{v, u}).obj A).op.Quasicategory :=
      quasicategory_of_iso_local (localUliftOpIso.{u, v} A).symm
    let : ((SSet.uliftFunctor.{v, u}).obj B).op.Quasicategory :=
      quasicategory_of_iso_local (localUliftOpIso.{u, v} B).symm
    have hG' := (isKappaRightExact_ulift_iff (SSet.opFunctor.map G) κ).2 hG
    rw [hNat]
    exact (isKappaRightExact_of_isIso hG'.2.2.1 (localUliftOpIso.{u, v} A).hom).comp
      (hG'.comp (isKappaRightExact_of_isIso hG'.2.2.1 (localUliftOpIso.{u, v} B).inv))

/-- Dual of HTT Proposition 5.3.2.4(1) (Remark 5.3.2.10): a composite of `κ`-left exact functors
is `κ`-left exact. -/
theorem isKappaLeftExact_comp {A B C : SSet.{u}} {κ : Cardinal.{v}} {F : A ⟶ B} {G : B ⟶ C}
    (hF : IsKappaLeftExact F κ) (hG : IsKappaLeftExact G κ) : IsKappaLeftExact (F ≫ G) κ := by
  rw [isKappaLeftExact_iff_op, SSet.opFunctor.map_comp]
  exact ((isKappaLeftExact_iff_op F κ).1 hF).comp ((isKappaLeftExact_iff_op G κ).1 hG)

/-- Dual of the precomposition invariance step in HTT Proposition 5.3.2.4 (Remark 5.3.2.10):
precomposition with a categorical equivalence preserves and reflects `κ`-left exactness. -/
theorem isKappaLeftExact_comp_iff_of_categoricalEquivalence {A B C : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{v}} {F : A ⟶ B}
    (hF : SSet.categoricalEquivalences F) (G : B ⟶ C) :
    IsKappaLeftExact (F ≫ G) κ ↔ IsKappaLeftExact G κ := by
  have : A.op.Quasicategory := quasicategory_op
  have : B.op.Quasicategory := quasicategory_op
  rw [isKappaLeftExact_iff_op, isKappaLeftExact_iff_op, SSet.opFunctor.map_comp]
  exact isKappaRightExact_comp_iff_of_categoricalEquivalence
    ((SSet.categoricalEquivalences_op_iff F).2 hF) (SSet.opFunctor.map G)

/-- Dual of HTT Proposition 5.3.2.4(2) for the shared categorical-equivalence test
(Remark 5.3.2.10). -/
theorem isKappaLeftExact_of_categoricalEquivalence {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) {G : A ⟶ B}
    (hG : SSet.categoricalEquivalences G) : IsKappaLeftExact G κ := by
  rw [← Category.comp_id G]
  exact (isKappaLeftExact_comp_iff_of_categoricalEquivalence hG (𝟙 B)).2
    (isKappaLeftExact_of_isIso hκ (𝟙 B))

/-- Precomposition with a categorical equivalence in the sense of HTT Definition 1.1.5.14
preserves and reflects `κ`-left exactness (Remark 5.3.2.10). -/
theorem isKappaLeftExact_comp_iff_of_isCategoricalEquivalence {A B C : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{v}} {F : A ⟶ B}
    (hF : SimplicialMap.IsCategoricalEquivalence F) (G : B ⟶ C) :
    IsKappaLeftExact (F ≫ G) κ ↔ IsKappaLeftExact G κ :=
  isKappaLeftExact_comp_iff_of_categoricalEquivalence hF.categoricalEquivalences G

/-- Dual of HTT Proposition 5.3.2.4(2) (Remark 5.3.2.10): every categorical equivalence of
∞-categories in the sense of Definition 1.1.5.14 is `κ`-left exact for every regular `κ`. -/
theorem isKappaLeftExact_of_isCategoricalEquivalence {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) {G : A ⟶ B}
    (hG : SimplicialMap.IsCategoricalEquivalence G) : IsKappaLeftExact G κ :=
  isKappaLeftExact_of_categoricalEquivalence hκ hG.categoricalEquivalences

/-- Dual of HTT Proposition 5.3.2.4(3) (Remark 5.3.2.10): `κ`-left exactness is invariant under
equivalence in the functor ∞-category `Fun(A, B)`. -/
theorem IsKappaLeftExact.of_functionSpaceIsoClass_eq {A B : SSet.{u}} {κ : Cardinal.{v}}
    {G G' : A ⟶ B} (hG : IsKappaLeftExact G κ)
    (h : SSet.functionSpaceIsoClass G = SSet.functionSpaceIsoClass G') :
    IsKappaLeftExact G' κ := by
  have : A.Quasicategory := hG.1
  have : B.Quasicategory := hG.2.1
  have : (A ⊗ SSet.coherentIso.{u}).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd A SSet.coherentIso.{u})
  obtain ⟨H, h₀, h₁⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentCylinder_of_functionSpaceIsoClass_eq h
  rw [← h₀] at hG
  rw [← h₁]
  exact (isKappaLeftExact_comp_iff_of_categoricalEquivalence
    (SSet.coherentIso.categoricalEquivalence_cylinder_endpoint A _) H).2
    ((isKappaLeftExact_comp_iff_of_categoricalEquivalence
      (SSet.coherentIso.categoricalEquivalence_cylinder_endpoint A _) H).1 hG)

/-- Dual of HTT Proposition 5.3.2.4(3) as an equivalence (Remark 5.3.2.10): homotopic functors
are `κ`-left exact together. -/
theorem isKappaLeftExact_iff_of_functionSpaceIsoClass_eq {A B : SSet.{u}} {κ : Cardinal.{v}}
    {G G' : A ⟶ B} (h : SSet.functionSpaceIsoClass G = SSet.functionSpaceIsoClass G') :
    IsKappaLeftExact G κ ↔ IsKappaLeftExact G' κ :=
  ⟨fun hG ↦ hG.of_functionSpaceIsoClass_eq h, fun hG' ↦ hG'.of_functionSpaceIsoClass_eq h.symm⟩

/-! ### Dual of Proposition 5.3.2.5: the point-undercategory criterion -/

/-- The Book point undercategory `B_{y/}` of a vertex of an ∞-category is `κ`-cofiltered for
every regular cardinal `κ`, since its identity vertex is strongly initial. -/
theorem isKappaCofiltered_simplicialUndercategory_point {B : SSet.{u}} [B.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (y : B _⦋0⦌) :
    IsKappaCofiltered (simplicialUndercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B)) κ :=
  (isKappaFiltered_iff_of_iso
      (SSet.opFunctor.mapIso (simplicialUndercategoryIsoShared _)) κ).2
    ((isKappaFiltered_iff_shared _ κ).2
      (LeanFormalizations.Quasicategories.isKappaCofiltered_pointUndercategory hκ y))

/-- Dual of (1) ⇒ (2) in HTT Proposition 5.3.2.5 (Remark 5.3.2.10): if `G : A ⟶ B` is
`κ`-left exact, then `A ×_B B_{y/}` is `κ`-cofiltered for every vertex `y` of `B`. -/
theorem IsKappaLeftExact.isKappaCofiltered_pullback_simplicialUndercategoryProjection
    {A B : SSet.{u}} {κ : Cardinal.{v}} {G : A ⟶ B} (hG : IsKappaLeftExact G κ) (y : B _⦋0⦌) :
    IsKappaCofiltered
      (pullback G (simplicialUndercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B))) κ := by
  obtain ⟨_, hB, hκ, h⟩ := hG
  exact h _ (isLeftFibration_simplicialUndercategoryProjection _)
    (isKappaCofiltered_simplicialUndercategory_point hκ y)

private noncomputable def pointUndercategoryOpIso {B : SSet.{u}} (y : B _⦋0⦌) :
    (simplicialUndercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B)).op ≅
      simplicialOvercategory (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{u}) ⟶ B.op) := by
  let p : (Δ[0] : SSet.{u}) ⟶ B := SSet.const y
  let p' : (Δ[0] : SSet.{u}) ⟶ B.op := SSet.const (SSet.opObjEquiv.symm y)
  let j : (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u}).op := (stdSimplex.opIso.{u} ⦋0⦌).symm
  have hjp : j.hom ≫ SSet.opFunctor.map p = p' := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  have hjpInv : j.inv ≫ p' = SSet.opFunctor.map p := by
    rw [← hjp, Iso.inv_hom_id_assoc]
  let restrictIso : simplicialOvercategory (SSet.opFunctor.map p) ≅ simplicialOvercategory p' :=
    { hom := simplicialOvercategoryRestrict (p := SSet.opFunctor.map p) (r := p') j.hom hjp
      inv := simplicialOvercategoryRestrict (p := p') (r := SSet.opFunctor.map p) j.inv hjpInv
      hom_inv_id := by
        apply (simplicialOvercategoryHomEquiv (SSet.opFunctor.map p) _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_restrict,
          ← Category.id_comp (simplicialOvercategoryRestrict j.hom hjp),
          simplicialOvercategoryHomEquiv_restrict,
          ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
          j.inv_hom_id, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
      inv_hom_id := by
        apply (simplicialOvercategoryHomEquiv p' _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_restrict,
          ← Category.id_comp (simplicialOvercategoryRestrict j.inv hjpInv),
          simplicialOvercategoryHomEquiv_restrict,
          ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
          j.hom_inv_id, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] }
  exact simplicialUndercategoryOpIso p ≪≫ restrictIso

private theorem pointUndercategoryOpIso_projection {B : SSet.{u}} (y : B _⦋0⦌) :
    (pointUndercategoryOpIso y).hom ≫
        simplicialOvercategoryProjection
          (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{u}) ⟶ B.op) =
      SSet.opFunctor.map
        (simplicialUndercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B)) := by
  let p : (Δ[0] : SSet.{u}) ⟶ B := SSet.const y
  let p' : (Δ[0] : SSet.{u}) ⟶ B.op := SSet.const (SSet.opObjEquiv.symm y)
  have h1 : simplicialOvercategoryRestrict (p := SSet.opFunctor.map p) (r := p')
        (stdSimplex.opIso.{u} ⦋0⦌).inv (by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl) ≫
      simplicialOvercategoryProjection p' =
        simplicialOvercategoryProjection (SSet.opFunctor.map p) :=
    simplicialOvercategoryRestrict_projection _ _
  have h2 : (simplicialOvercategoryIsoShared (SSet.opFunctor.map p)).inv ≫
      simplicialOvercategoryProjection (SSet.opFunctor.map p) =
        LeanFormalizations.Quasicategories.leftJoinExtensionsProjection (SSet.opFunctor.map p) := by
    rw [Iso.inv_comp_eq, simplicialOvercategoryIsoShared_projection]
  change (SSet.opFunctor.map (simplicialUndercategoryIsoShared p).hom ≫
      (LeanFormalizations.Quasicategories.joinExtensionsOpIso p).hom ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map p)).inv ≫
          simplicialOvercategoryRestrict (p := SSet.opFunctor.map p) (r := p')
            (stdSimplex.opIso.{u} ⦋0⦌).inv _) ≫
      simplicialOvercategoryProjection p' =
    SSet.opFunctor.map (simplicialUndercategoryProjection p)
  rw [Category.assoc, Category.assoc, Category.assoc, h1, h2,
    LeanFormalizations.Quasicategories.joinExtensionsOpIso_projection,
    ← SSet.opFunctor.map_comp, simplicialUndercategoryIsoShared_projection]

/-- Dual of (2) ⇒ (1) in HTT Proposition 5.3.2.5 (Remark 5.3.2.10): `G : A ⟶ B` is `κ`-left exact
if its pullback along each Book point-undercategory projection `B_{y/} ⟶ B` is `κ`-cofiltered. -/
theorem isKappaLeftExact_of_isKappaCofiltered_pullback_simplicialUndercategoryProjection
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (G : A ⟶ B)
    (h : ∀ y : B _⦋0⦌, IsKappaCofiltered
      (pullback G (simplicialUndercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B))) κ) :
    IsKappaLeftExact G κ := by
  have : A.op.Quasicategory := quasicategory_op
  have : B.op.Quasicategory := quasicategory_op
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : PreservesLimits SSet.opFunctor.{u} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  apply (isKappaLeftExact_iff_op G κ).2
  apply isKappaRightExact_of_isKappaFiltered_pullback_simplicialOvercategoryProjection hκ
  intro y'
  let y : B _⦋0⦌ := SSet.opObjEquiv y'
  have hy : SSet.opObjEquiv.symm y = y' := SSet.opObjEquiv.symm_apply_apply y'
  let p : (Δ[0] : SSet.{u}) ⟶ B := SSet.const y
  let p' : (Δ[0] : SSet.{u}) ⟶ B.op := SSet.const (SSet.opObjEquiv.symm y)
  have hpb : IsPullback
      (pullback.fst (SSet.opFunctor.map G) (SSet.opFunctor.map (simplicialUndercategoryProjection p)))
      (pullback.snd (SSet.opFunctor.map G) (SSet.opFunctor.map (simplicialUndercategoryProjection p)) ≫
        (pointUndercategoryOpIso y).hom)
      (SSet.opFunctor.map G)
      (simplicialOvercategoryProjection p') :=
    (IsPullback.of_hasPullback (SSet.opFunctor.map G)
      (SSet.opFunctor.map (simplicialUndercategoryProjection p))).of_iso
      (Iso.refl _) (Iso.refl _) (pointUndercategoryOpIso y) (Iso.refl _)
      (by simp) (by simp) (by simp)
      (by rw [Iso.refl_hom, Category.comp_id]; exact (pointUndercategoryOpIso_projection y).symm)
  let e : (pullback G (simplicialUndercategoryProjection p)).op ≅
      pullback (SSet.opFunctor.map G) (simplicialOvercategoryProjection p') :=
    PreservesPullback.iso SSet.opFunctor G (simplicialUndercategoryProjection p) ≪≫ hpb.isoPullback
  have hFilt : IsKappaFiltered
      (pullback (SSet.opFunctor.map G)
        (simplicialOvercategoryProjection
          (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{u}) ⟶ B.op))) κ :=
    (isKappaFiltered_iff_of_iso e κ).1 (h y)
  rwa [hy] at hFilt

/-- Dual of HTT Proposition 5.3.2.5 (Remark 5.3.2.10): a functor `G : A ⟶ B` between
∞-categories is `κ`-left exact if and only if `A ×_B B_{y/}` is `κ`-cofiltered for every vertex
`y` of `B`. -/
theorem isKappaLeftExact_iff_isKappaCofiltered_pullback_simplicialUndercategoryProjection
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (G : A ⟶ B) :
    IsKappaLeftExact G κ ↔ ∀ y : B _⦋0⦌, IsKappaCofiltered
      (pullback G (simplicialUndercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B))) κ :=
  ⟨fun hG y ↦ hG.isKappaCofiltered_pullback_simplicialUndercategoryProjection y,
    isKappaLeftExact_of_isKappaCofiltered_pullback_simplicialUndercategoryProjection hκ G⟩

/-! ### Dual of Lemma 5.3.2.7: preservation of final objects -/

/-- Dual of HTT Lemma 5.3.2.7 for strongly final vertices (Definition 1.2.12.3, Remark 5.3.2.10):
a `κ`-left exact functor carries strongly final vertices to strongly final vertices. -/
theorem IsKappaLeftExact.isFinal_image {A B : SSet.{u}} {κ : Cardinal.{v}} {G : A ⟶ B}
    (hG : IsKappaLeftExact G κ) {x : A _⦋0⦌}
    (hx : LeanFormalizations.Quasicategories.IsFinal A x) :
    LeanFormalizations.Quasicategories.IsFinal B (G.app (op ⦋0⦌) x) :=
  ((isKappaLeftExact_iff_shared G κ).1 hG).isFinal_image hx

/-- Dual of HTT Lemma 5.3.2.7 in the printed sense of Definition 1.2.12.1 (Remark 5.3.2.10):
a `κ`-left exact functor `G : A ⟶ B` carries an H-final object of `A` to an H-final object of
`B`. -/
theorem IsKappaLeftExact.isHFinal_image {A B : SSet.{u}} {κ : Cardinal.{v}} {G : A ⟶ B}
    (hG : IsKappaLeftExact G κ) {x : A _⦋0⦌} (hx : SimplicialMap.IsHFinal x) :
    SimplicialMap.IsHFinal (G.app (op ⦋0⦌) x) := by
  have : A.Quasicategory := hG.1
  have : B.Quasicategory := hG.2.1
  rw [SimplicialMap.isHFinal_iff_isFinal] at hx ⊢
  exact hG.isFinal_image hx

/-! ### Dual of Lemma 5.3.2.8: overcategory postcomposition -/

private theorem joinExtensionsOpIso_postcomp_local {K C D : SSet.{u}} (q : K ⟶ C) (f : C ⟶ D) :
    SSet.opFunctor.map (LeanFormalizations.Quasicategories.joinExtensionsPostcomp q f) ≫
        (LeanFormalizations.Quasicategories.joinExtensionsOpIso (q ≫ f)).hom =
      (LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom ≫
        LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp
          (SSet.opFunctor.map q) (SSet.opFunctor.map f) ≫
        (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions
          (SSet.opFunctor.map_comp q f).symm)).hom := by
  have hcast_right : ∀ {g : K.op ⟶ D.op} (hg : SSet.opFunctor.map q ≫ SSet.opFunctor.map f = g)
      (d : SimplexCategoryᵒᵖ)
      (x : (LeanFormalizations.Quasicategories.leftJoinExtensions
        (SSet.opFunctor.map q ≫ SSet.opFunctor.map f)).obj d),
      ((eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hg)).hom.app d
        x).right = x.right := by
    rintro _ rfl _ _; rfl
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply Under.UnderMorphism.ext
  have hL : (((SSet.opFunctor.map (LeanFormalizations.Quasicategories.joinExtensionsPostcomp q f) ≫
      (LeanFormalizations.Quasicategories.joinExtensionsOpIso (q ≫ f)).hom).app d) s).right =
      (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K d.unop).inv ≫
        SSet.opFunctor.map ((SSet.opObjEquiv s).right ≫ f) :=
    LeanFormalizations.Quasicategories.joinExtensionsOpIso_hom_app_right (q ≫ f) d _
  have hR : (((LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom ≫
      LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp
        (SSet.opFunctor.map q) (SSet.opFunctor.map f) ≫
      (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions
        (SSet.opFunctor.map_comp q f).symm)).hom).app d s).right =
      ((LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K d.unop).inv ≫
        SSet.opFunctor.map (SSet.opObjEquiv s).right) ≫ SSet.opFunctor.map f := by
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [hcast_right (SSet.opFunctor.map_comp q f).symm d]
    change (((LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom.app d s).right) ≫
        SSet.opFunctor.map f = _
    rw [LeanFormalizations.Quasicategories.joinExtensionsOpIso_hom_app_right]
    rfl
  rw [hL, hR, Category.assoc]
  exact congrArg (_ ≫ ·) (SSet.opFunctor.map_comp _ _)

private theorem simplicialUndercategoryOpIso_postcomp_local {K C D : SSet.{u}}
    (q : K ⟶ C) (f : C ⟶ D) :
    SSet.opFunctor.map (simplicialUndercategoryPostcomp q f) ≫
        (simplicialUndercategoryOpIso (q ≫ f)).hom =
      (simplicialUndercategoryOpIso q).hom ≫
        simplicialOvercategoryPostcomp (SSet.opFunctor.map q) (SSet.opFunctor.map f) ≫
        (eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp q f).symm)).hom := by
  have hcast : ∀ {g : K.op ⟶ D.op} (hg : SSet.opFunctor.map q ≫ SSet.opFunctor.map f = g),
      (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hg)).hom ≫
        (simplicialOvercategoryIsoShared g).inv =
      (simplicialOvercategoryIsoShared (SSet.opFunctor.map q ≫ SSet.opFunctor.map f)).inv ≫
        (eqToIso (congrArg simplicialOvercategory hg)).hom := by
    rintro _ rfl; simp
  dsimp only [simplicialUndercategoryOpIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  calc SSet.opFunctor.map (simplicialUndercategoryPostcomp q f) ≫
        SSet.opFunctor.map (simplicialUndercategoryIsoShared (q ≫ f)).hom ≫
        (LeanFormalizations.Quasicategories.joinExtensionsOpIso (q ≫ f)).hom ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map (q ≫ f))).inv
      = (SSet.opFunctor.map (simplicialUndercategoryPostcomp q f ≫
            (simplicialUndercategoryIsoShared (q ≫ f)).hom) ≫
          (LeanFormalizations.Quasicategories.joinExtensionsOpIso (q ≫ f)).hom) ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map (q ≫ f))).inv := by
        simp only [SSet.opFunctor.map_comp, Category.assoc]
    _ = (SSet.opFunctor.map ((simplicialUndercategoryIsoShared q).hom ≫
            LeanFormalizations.Quasicategories.joinExtensionsPostcomp q f) ≫
          (LeanFormalizations.Quasicategories.joinExtensionsOpIso (q ≫ f)).hom) ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map (q ≫ f))).inv := by
        rw [← simplicialUndercategoryIsoShared_postcomp]
    _ = SSet.opFunctor.map (simplicialUndercategoryIsoShared q).hom ≫
        (LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom ≫
        LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp
          (SSet.opFunctor.map q) (SSet.opFunctor.map f) ≫
        (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions
          (SSet.opFunctor.map_comp q f).symm)).hom ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map (q ≫ f))).inv := by
        rw [SSet.opFunctor.map_comp (simplicialUndercategoryIsoShared q).hom]
        simp only [Category.assoc]
        rw [← Category.assoc
            (SSet.opFunctor.map (LeanFormalizations.Quasicategories.joinExtensionsPostcomp q f)),
          joinExtensionsOpIso_postcomp_local]
        simp only [Category.assoc]
    _ = SSet.opFunctor.map (simplicialUndercategoryIsoShared q).hom ≫
        (LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom ≫
        (LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp
          (SSet.opFunctor.map q) (SSet.opFunctor.map f) ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map q ≫ SSet.opFunctor.map f)).inv) ≫
        (eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp q f).symm)).hom := by
        rw [hcast (SSet.opFunctor.map_comp q f).symm]
        simp only [Category.assoc]
    _ = (SSet.opFunctor.map (simplicialUndercategoryIsoShared q).hom ≫
        (LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map q)).inv) ≫
        simplicialOvercategoryPostcomp (SSet.opFunctor.map q) (SSet.opFunctor.map f) ≫
        (eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp q f).symm)).hom := by
        have hOver : LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp
              (SSet.opFunctor.map q) (SSet.opFunctor.map f) ≫
            (simplicialOvercategoryIsoShared (SSet.opFunctor.map q ≫ SSet.opFunctor.map f)).inv =
            (simplicialOvercategoryIsoShared (SSet.opFunctor.map q)).inv ≫
              simplicialOvercategoryPostcomp (SSet.opFunctor.map q) (SSet.opFunctor.map f) := by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
            simplicialOvercategoryIsoShared_postcomp]
        rw [hOver]
        simp only [Category.assoc]

private noncomputable def overcategoryChangeIso {K K' X X' : SSet.{u}}
    (p : K ⟶ X) (p' : K' ⟶ X') (eK : K ≅ K') (eX : X ≅ X')
    (hp : eK.inv ≫ p ≫ eX.hom = p') :
    simplicialOvercategory p ≅ simplicialOvercategory p' where
  hom := simplicialOvercategoryChange p eK.inv eX.hom hp
  inv := simplicialOvercategoryChange p' eK.hom eX.inv (by
    rw [← hp]
    simp only [Category.assoc]
    rw [eK.hom_inv_id_assoc, eX.hom_inv_id, Category.comp_id])
  hom_inv_id := by
    have hMap : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory p) ×ₘ eK.hom) ≫
        simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory p) ×ₘ eK.inv) = 𝟙 _ := by
      rw [← Functor.map_comp, prod_comp, Category.id_comp, eK.hom_inv_id,
        ← prod_id, CategoryTheory.Functor.map_id]
    apply (simplicialOvercategoryHomEquiv p _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_change,
      ← Category.id_comp (simplicialOvercategoryChange p eK.inv eX.hom hp),
      simplicialOvercategoryHomEquiv_change]
    simp only [Category.assoc]
    rw [reassoc_of% hMap, eX.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    have hMap : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory p') ×ₘ eK.inv) ≫
        simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory p') ×ₘ eK.hom) = 𝟙 _ := by
      rw [← Functor.map_comp, prod_comp, Category.id_comp, eK.inv_hom_id,
        ← prod_id, CategoryTheory.Functor.map_id]
    apply (simplicialOvercategoryHomEquiv p' _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_change,
      ← Category.id_comp (simplicialOvercategoryChange p' eK.hom eX.inv _),
      simplicialOvercategoryHomEquiv_change]
    simp only [Category.assoc]
    rw [reassoc_of% hMap, eX.inv_hom_id, Category.comp_id]

/-- Dual of HTT Lemma 5.3.2.8 (Remark 5.3.2.10): a `κ`-left exact functor `G : A ⟶ B` induces a
`κ`-left exact functor `A_{/p} ⟶ B_{/(p ≫ G)}` on Book overcategories of any `κ`-small diagram
`p : K ⟶ A`. -/
theorem IsKappaLeftExact.simplicialOvercategoryPostcomp
    {K A B : SSet.{u}} {κ : Cardinal.{v}} {G : A ⟶ B}
    (hG : IsKappaLeftExact G κ) (hK : HasCardinalLT K.N κ) (p : K ⟶ A) :
    IsKappaLeftExact (HigherToposTheory.simplicialOvercategoryPostcomp p G) κ := by
  have : A.Quasicategory := hG.1
  have : B.Quasicategory := hG.2.1
  have : A.op.Quasicategory := quasicategory_op
  have : B.op.Quasicategory := quasicategory_op
  have : A.op.op.Quasicategory := quasicategory_op
  have : B.op.op.Quasicategory := quasicategory_op
  let q := SSet.opFunctor.map p
  let f := SSet.opFunctor.map G
  have hGop : IsKappaRightExact f κ := (isKappaLeftExact_iff_op G κ).1 hG
  have hKop : HasCardinalLT K.op.N κ := (hasCardinalLT_nondegenerate_op_iff K κ).2 hK
  have hUnder : IsKappaRightExact (simplicialUndercategoryPostcomp q f) κ :=
    hGop.simplicialUndercategoryPostcomp hKop q
  have : (simplicialUndercategory q).Quasicategory := hUnder.1
  have : (simplicialUndercategory (q ≫ f)).Quasicategory := hUnder.2.1
  have : (simplicialUndercategory q).op.Quasicategory := quasicategory_op
  have : (simplicialUndercategory (q ≫ f)).op.Quasicategory := quasicategory_op
  have : (simplicialUndercategory q).op.op.Quasicategory := quasicategory_op
  have : (simplicialUndercategory (q ≫ f)).op.op.Quasicategory := quasicategory_op
  have : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  have : (simplicialOvercategory (p ≫ G)).Quasicategory :=
    quasicategory_simplicialOvercategory (p ≫ G)
  have : (simplicialOvercategory (SSet.opFunctor.map q)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : (simplicialOvercategory (SSet.opFunctor.map q ≫ SSet.opFunctor.map f)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hOpLex : IsKappaLeftExact (SSet.opFunctor.map (simplicialUndercategoryPostcomp q f)) κ := by
    apply (isKappaLeftExact_iff_op _ κ).2
    let iL : (simplicialUndercategory q).op.op ≅ simplicialUndercategory q :=
      SSet.opFunctorCompOpFunctorIso.app (simplicialUndercategory q)
    let iR : (simplicialUndercategory (q ≫ f)).op.op ≅ simplicialUndercategory (q ≫ f) :=
      SSet.opFunctorCompOpFunctorIso.app (simplicialUndercategory (q ≫ f))
    have hNat0 : SSet.opFunctor.map (SSet.opFunctor.map (simplicialUndercategoryPostcomp q f)) ≫
        iR.hom = iL.hom ≫ simplicialUndercategoryPostcomp q f :=
      SSet.opFunctorCompOpFunctorIso.hom.naturality (simplicialUndercategoryPostcomp q f)
    have hNat : SSet.opFunctor.map (SSet.opFunctor.map (simplicialUndercategoryPostcomp q f)) =
        iL.hom ≫ simplicialUndercategoryPostcomp q f ≫ iR.inv := by
      rw [← Category.assoc, ← hNat0, Category.assoc, iR.hom_inv_id, Category.comp_id]
    rw [hNat]
    exact (isKappaRightExact_of_isIso hG.2.2.1 iL.hom).comp
      (hUnder.comp (isKappaRightExact_of_isIso hG.2.2.1 iR.inv))
  let u₁ := simplicialUndercategoryOpIso q
  let u₂ := simplicialUndercategoryOpIso (q ≫ f) ≪≫
    eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp q f))
  have hDouble : IsKappaLeftExact
      (HigherToposTheory.simplicialOvercategoryPostcomp
        (SSet.opFunctor.map q) (SSet.opFunctor.map f)) κ := by
    have hEq : HigherToposTheory.simplicialOvercategoryPostcomp
        (SSet.opFunctor.map q) (SSet.opFunctor.map f) =
      u₁.inv ≫ SSet.opFunctor.map (simplicialUndercategoryPostcomp q f) ≫ u₂.hom := by
      dsimp only [u₂, Iso.trans_hom]
      rw [← Category.assoc (SSet.opFunctor.map _), simplicialUndercategoryOpIso_postcomp_local]
      simp only [Category.assoc, eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.comp_id]
      exact (u₁.inv_hom_id_assoc _).symm
    rw [hEq]
    exact isKappaLeftExact_comp (isKappaLeftExact_of_isIso hG.2.2.1 u₁.inv)
      (isKappaLeftExact_comp hOpLex (isKappaLeftExact_of_isIso hG.2.2.1 u₂.hom))
  let eK : K.op.op ≅ K := SSet.opFunctorCompOpFunctorIso.app K
  let eA : A.op.op ≅ A := SSet.opFunctorCompOpFunctorIso.app A
  let eB : B.op.op ≅ B := SSet.opFunctorCompOpFunctorIso.app B
  have hNatP : SSet.opFunctor.map q ≫ eA.hom = eK.hom ≫ p :=
    SSet.opFunctorCompOpFunctorIso.hom.naturality p
  have hNatG : SSet.opFunctor.map f ≫ eB.hom = eA.hom ≫ G :=
    SSet.opFunctorCompOpFunctorIso.hom.naturality G
  have hp : eK.inv ≫ SSet.opFunctor.map q ≫ eA.hom = p := by
    rw [hNatP, eK.inv_hom_id_assoc]
  have hpG : eK.inv ≫ (SSet.opFunctor.map q ≫ SSet.opFunctor.map f) ≫ eB.hom = p ≫ G := by
    rw [Category.assoc, hNatG, ← Category.assoc (SSet.opFunctor.map q), hNatP,
      Category.assoc eK.hom, eK.inv_hom_id_assoc]
  let c₁ := overcategoryChangeIso (SSet.opFunctor.map q) p eK eA hp
  let c₂ := overcategoryChangeIso (SSet.opFunctor.map q ≫ SSet.opFunctor.map f) (p ≫ G) eK eB hpG
  have hConj : HigherToposTheory.simplicialOvercategoryPostcomp p G =
      c₁.inv ≫ HigherToposTheory.simplicialOvercategoryPostcomp
        (SSet.opFunctor.map q) (SSet.opFunctor.map f) ≫ c₂.hom := by
    have hMapK : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory p) ×ₘ eK.inv) ≫
        simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory p) ×ₘ eK.hom) = 𝟙 _ := by
      rw [← Functor.map_comp, prod_comp, Category.id_comp, eK.inv_hom_id,
        ← prod_id, CategoryTheory.Functor.map_id]
    apply (simplicialOvercategoryHomEquiv (p ≫ G) _).injective
    apply Subtype.ext
    rw [← Category.id_comp (HigherToposTheory.simplicialOvercategoryPostcomp p G),
      simplicialOvercategoryHomEquiv_postcomp]
    change _ = (simplicialOvercategoryHomEquiv (p ≫ G) _
      ((c₁.inv ≫ HigherToposTheory.simplicialOvercategoryPostcomp
        (SSet.opFunctor.map q) (SSet.opFunctor.map f)) ≫
        simplicialOvercategoryChange _ eK.inv eB.hom hpG)).val
    rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_postcomp]
    change _ = simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory p) ×ₘ eK.inv) ≫
      ((simplicialOvercategoryHomEquiv (SSet.opFunctor.map q) _
        (𝟙 _ ≫ simplicialOvercategoryChange p eK.hom eA.inv _)).val ≫
          SSet.opFunctor.map f) ≫ eB.hom
    rw [simplicialOvercategoryHomEquiv_change]
    simp only [Category.assoc]
    rw [reassoc_of% hMapK, hNatG, eA.inv_hom_id_assoc]
  rw [hConj]
  exact isKappaLeftExact_comp (isKappaLeftExact_of_isIso hG.2.2.1 c₁.inv)
    (isKappaLeftExact_comp hDouble (isKappaLeftExact_of_isIso hG.2.2.1 c₂.hom))

/-! ### Dual of Proposition 5.3.2.9 and Remark 5.3.2.10: preservation of κ-small limits -/

/-- Existence of limits in `A` for all diagrams indexed by `κ`-small simplicial sets in the ambient
universe `SSet.{u}`, matching the limit-existence clause of `SmallLimitsOpposite`. -/
abbrev HasKappaSmallLimits (A : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → ∀ p : K ⟶ A, ∃ c, IsInfinityLimit p c

/-- `HasKappaSmallLimits A κ` restated in terms of limit-cone extensions over `Δ[0] ⋆ K`. -/
theorem hasKappaSmallLimits_iff_exists_isLimitDiagram (A : SSet.{u}) (κ : Cardinal.{v}) :
    HasKappaSmallLimits A κ ↔
      ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → ∀ p : K ⟶ A,
        ∃ c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A,
          simplicialJoinInr Δ[0] K ≫ c = p ∧ IsLimitDiagram c := by
  constructor
  · intro h K hK p
    obtain ⟨c, hc⟩ := h hK p
    let f := simplicialOvercategoryVertexEquiv p c
    exact ⟨f.val, f.property, (isInfinityLimit_iff_isLimitDiagram p c).1 hc⟩
  · intro h K hK p
    obtain ⟨c, hcp, hc⟩ := h hK p
    refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hcp⟩, ?_⟩
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hc

/-- An ∞-category `A` has `κ`-closed opposite if and only if `κ` is regular and `A` admits
`κ`-small limits. -/
theorem isKappaClosed_op_iff_hasKappaSmallLimits (A : SSet.{u}) [A.Quasicategory]
    (κ : Cardinal.{v}) :
    IsKappaClosed A.op κ ↔ κ.IsRegular ∧ HasKappaSmallLimits A κ := by
  have : A.op.Quasicategory := quasicategory_op
  constructor
  · intro h
    exact ⟨h.isRegular,
      (hasKappaSmallLimits_iff_op_hasKappaSmallColimits A κ).2 fun _ hK p ↦ h.exists_colimit hK p⟩
  · rintro ⟨hκ, hA⟩
    exact ⟨inferInstance, hκ,
      fun {K} hK p ↦ (hasKappaSmallLimits_iff_op_hasKappaSmallColimits A κ).1 hA hK p⟩

private theorem overcategoryVertexEquiv_postcomp {B X S : SSet.{u}} (p : B ⟶ X) (q : X ⟶ S)
    (c : (simplicialOvercategory p) _⦋0⦌) :
    (simplicialOvercategoryVertexEquiv (p ≫ q)
        ((simplicialOvercategoryPostcomp p q).app (op ⦋0⦌) c)).val =
      (simplicialOvercategoryVertexEquiv p c).val ≫ q := by
  rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
    ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_postcomp]

/-- Dual of HTT Proposition 5.3.2.9(1) (Remark 5.3.2.10): a `κ`-left exact functor preserves each
existing limit of a `κ`-small diagram. -/
theorem IsKappaLeftExact.isInfinityLimit_postcomp
    {K A B : SSet.{u}} {κ : Cardinal.{v}} {G : A ⟶ B}
    (hG : IsKappaLeftExact G κ) (hK : HasCardinalLT K.N κ) {p : K ⟶ A}
    {c : (simplicialOvercategory p) _⦋0⦌} (hc : IsInfinityLimit p c) :
    IsInfinityLimit (p ≫ G)
      ((HigherToposTheory.simplicialOvercategoryPostcomp p G).app (op ⦋0⦌) c) :=
  (hG.simplicialOvercategoryPostcomp hK p).isFinal_image hc

/-- Cone-diagram form of the dual of HTT Proposition 5.3.2.9(1) (Remark 5.3.2.10): any `κ`-left exact
functor carries every limit cone of `κ`-small simplicial shape to a limit cone. -/
theorem IsKappaLeftExact.isLimitDiagram_postcomp
    {K A B : SSet.{u}} {κ : Cardinal.{v}} {G : A ⟶ B}
    (hG : IsKappaLeftExact G κ) (hK : HasCardinalLT K.N κ)
    {c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A} (hc : IsLimitDiagram c) :
    IsLimitDiagram (c ≫ G) := by
  let p := simplicialJoinInr Δ[0] K ≫ c
  let e := simplicialOvercategoryVertexEquiv p
  let z := e.symm ⟨c, rfl⟩
  have hz : (e z).val = c := congrArg Subtype.val (e.apply_symm_apply ⟨c, rfl⟩)
  have hzLimit : IsInfinityLimit p z := by
    apply (isInfinityLimit_iff_isLimitDiagram p z).2
    change IsLimitDiagram (e z).val
    rwa [hz]
  have hImage := (isInfinityLimit_iff_isLimitDiagram _ _).1
    (hG.isInfinityLimit_postcomp hK hzLimit)
  rw [overcategoryVertexEquiv_postcomp] at hImage
  change IsLimitDiagram ((e z).val ≫ G) at hImage
  rwa [hz] at hImage

private noncomputable def overcategoryPostcompIso {K X Y : SSet.{u}} (p : K ⟶ X) (e : X ≅ Y) :
    simplicialOvercategory p ≅ simplicialOvercategory (p ≫ e.hom) :=
  overcategoryChangeIso p (p ≫ e.hom) (Iso.refl K) e (by simp)

private theorem isLimitDiagram_iff_postcomp_iso_local {K X Y : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) (e : X ≅ Y) :
    IsLimitDiagram q ↔ IsLimitDiagram (q ≫ e.hom) := by
  let p := simplicialJoinInr Δ[0] K ≫ q
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have hBase : simplicialJoinInr Δ[0] K ≫ (q ≫ e.hom) = p ≫ e.hom :=
    (Category.assoc _ _ _).symm
  have hMap : (overcategoryPostcompIso p e).hom.app (op ⦋0⦌) c =
      (simplicialOvercategoryVertexEquiv (p ≫ e.hom)).symm ⟨q ≫ e.hom, hBase⟩ := by
    apply (simplicialOvercategoryVertexEquiv (p ≫ e.hom)).injective
    apply Subtype.ext
    change (simplicialOvercategoryVertexEquiv (p ≫ e.hom)
      ((simplicialOvercategoryPostcomp p e.hom).app (op ⦋0⦌) c)).val =
        ((simplicialOvercategoryVertexEquiv (p ≫ e.hom))
          ((simplicialOvercategoryVertexEquiv (p ≫ e.hom)).symm ⟨q ≫ e.hom, hBase⟩)).val
    rw [Equiv.apply_symm_apply, overcategoryVertexEquiv_postcomp]
    exact congrArg (· ≫ e.hom)
      (congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply ⟨q, rfl⟩))
  have hRhs : IsLimitDiagram (q ≫ e.hom) ↔
      LeanFormalizations.Quasicategories.IsFinal (simplicialOvercategory (p ≫ e.hom))
        ((simplicialOvercategoryVertexEquiv (p ≫ e.hom)).symm ⟨q ≫ e.hom, hBase⟩) := by
    rw [show LeanFormalizations.Quasicategories.IsFinal _ _ ↔ IsInfinityLimit (p ≫ e.hom) _
      from Iff.rfl, isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  rw [hRhs]
  change LeanFormalizations.Quasicategories.IsFinal (simplicialOvercategory p) c ↔ _
  rw [← hMap]
  refine ⟨fun h ↦ h.map_iso (overcategoryPostcompIso p e), fun h ↦ ?_⟩
  have h' := h.map_iso (overcategoryPostcompIso p e).symm
  have hInv : (overcategoryPostcompIso p e).inv.app (op ⦋0⦌)
      ((overcategoryPostcompIso p e).hom.app (op ⦋0⦌) c) = c := by
    change ((overcategoryPostcompIso p e).hom ≫ (overcategoryPostcompIso p e).inv).app (op ⦋0⦌) c = c
    rw [(overcategoryPostcompIso p e).hom_inv_id]
    rfl
  rwa [Iso.symm_hom, hInv] at h'

/-- Cone-diagram form of the dual of HTT Proposition 5.3.2.9(2) (Remark 5.3.2.10): when `A` admits
`κ`-small limits, any functor `G : A ⟶ B` preserving `κ`-small limit diagrams is `κ`-left exact. -/
theorem isKappaLeftExact_of_preservesKappaSmallLimitDiagrams
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hA : HasKappaSmallLimits A κ) {G : A ⟶ B}
    (hG : ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ →
      ∀ ⦃c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A⦄, IsLimitDiagram c →
        IsLimitDiagram (c ≫ G)) :
    IsKappaLeftExact G κ := by
  have : A.op.Quasicategory := quasicategory_op
  have : B.op.Quasicategory := quasicategory_op
  apply (isKappaLeftExact_iff_op G κ).2
  apply isKappaRightExact_of_preservesKappaSmallColimits hκ
    ((hasKappaSmallLimits_iff_op_hasKappaSmallColimits A κ).1 hA)
  intro K hK p c hc
  apply (isInfinityColimit_iff_isColimitDiagram (p ≫ SSet.opFunctor.map G) _).2
  rw [simplicialUndercategoryVertexEquiv_postcomp]
  let f := (simplicialUndercategoryVertexEquiv p c).val
  have hf : IsColimitDiagram f := (isInfinityColimit_iff_isColimitDiagram p c).1 hc
  let eA := SSet.opFunctorCompOpFunctorIso.app A
  let eB := SSet.opFunctorCompOpFunctorIso.app B
  have hKop : HasCardinalLT K.op.N κ := (hasCardinalLT_nondegenerate_op_iff K κ).2 hK
  have hLimA : IsLimitDiagram (oppositeCoconeDiagram f ≫ eA.hom) :=
    (isLimitDiagram_iff_postcomp_iso_local (oppositeCoconeDiagram f) eA).1
      ((isColimitDiagram_iff_isLimitDiagram_opposite f).1 hf)
  have hLimB : IsLimitDiagram ((oppositeCoconeDiagram f ≫ eA.hom) ≫ G) := hG hKop hLimA
  have hNat : (oppositeCoconeDiagram f ≫ eA.hom) ≫ G =
      oppositeCoconeDiagram (f ≫ SSet.opFunctor.map G) ≫ eB.hom := by
    rw [Category.assoc, show eA.hom ≫ G = SSet.opFunctor.map (SSet.opFunctor.map G) ≫ eB.hom
      from (SSet.opFunctorCompOpFunctorIso.hom.naturality G).symm,
      ← Category.assoc, ← oppositeCoconeDiagram_postcomp]
  rw [hNat] at hLimB
  exact (isColimitDiagram_iff_isLimitDiagram_opposite (f ≫ SSet.opFunctor.map G)).2
    ((isLimitDiagram_iff_postcomp_iso_local _ eB).2 hLimB)

/-- Dual of HTT Proposition 5.3.2.9(2) (Remark 5.3.2.10): a functor `G : A ⟶ B` that preserves
`κ`-small limits is `κ`-left exact when `A` admits all `κ`-small limits. -/
theorem isKappaLeftExact_of_preservesKappaSmallLimits
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hA : HasKappaSmallLimits A κ) {G : A ⟶ B}
    (hG : ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ →
      ∀ ⦃p : K ⟶ A⦄ ⦃c : (simplicialOvercategory p) _⦋0⦌⦄, IsInfinityLimit p c →
        IsInfinityLimit (p ≫ G) ((simplicialOvercategoryPostcomp p G).app (op ⦋0⦌) c)) :
    IsKappaLeftExact G κ := by
  apply isKappaLeftExact_of_preservesKappaSmallLimitDiagrams hκ hA
  intro K hK q hq
  let p := simplicialJoinInr Δ[0] K ≫ q
  let z := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have hz : IsInfinityLimit p z := by
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hq
  have hImg := (isInfinityLimit_iff_isLimitDiagram (p ≫ G) _).1 (hG hK hz)
  rw [overcategoryVertexEquiv_postcomp] at hImg
  have hVal : (simplicialOvercategoryVertexEquiv p z).val = q :=
    congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply ⟨q, rfl⟩)
  rwa [hVal] at hImg

/-- **HTT Remark 5.3.2.10.** When the source ∞-category `A` admits `κ`-small limits, a functor
`G : A ⟶ B` between ∞-categories is `κ`-left exact if and only if it preserves all `κ`-small
limits. -/
theorem isKappaLeftExact_iff_preservesKappaSmallLimits
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hA : HasKappaSmallLimits A κ) (G : A ⟶ B) :
    IsKappaLeftExact G κ ↔ ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ →
      ∀ ⦃p : K ⟶ A⦄ ⦃c : (simplicialOvercategory p) _⦋0⦌⦄, IsInfinityLimit p c →
        IsInfinityLimit (p ≫ G) ((simplicialOvercategoryPostcomp p G).app (op ⦋0⦌) c) :=
  ⟨fun h _ hK _ _ hc ↦ h.isInfinityLimit_postcomp hK hc,
    isKappaLeftExact_of_preservesKappaSmallLimits hκ hA⟩

/-- Cone-diagram form of HTT Remark 5.3.2.10: when `A` admits `κ`-small limits, a functor
`G : A ⟶ B` between ∞-categories is `κ`-left exact if and only if it preserves all `κ`-small
limit diagrams. -/
theorem isKappaLeftExact_iff_preservesKappaSmallLimitDiagrams
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hA : HasKappaSmallLimits A κ) (G : A ⟶ B) :
    IsKappaLeftExact G κ ↔ ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ →
      ∀ ⦃c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A⦄, IsLimitDiagram c →
        IsLimitDiagram (c ≫ G) :=
  ⟨fun h _ hK _ hc ↦ h.isLimitDiagram_postcomp hK hc,
    isKappaLeftExact_of_preservesKappaSmallLimitDiagrams hκ hA⟩

/-! ### Dual of Remark 5.3.2.3: finite limits at κ = ℵ₀ -/

/-- At `κ = ℵ₀`, `HasKappaSmallLimits A Cardinal.aleph0` is existence of limits for all finite
simplicial diagram shapes `K.Finite`. -/
theorem hasKappaSmallLimits_aleph0_iff (A : SSet.{u}) :
    HasKappaSmallLimits A Cardinal.aleph0.{u} ↔
      ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ p : K ⟶ A, ∃ c, IsInfinityLimit p c := by
  have small (K : SSet.{u}) : HasCardinalLT K.N Cardinal.aleph0.{u} ↔ K.Finite :=
    LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K
  exact ⟨fun h K hK p ↦ h ((small K).2 hK) p, fun h K hK p ↦ h ((small K).1 hK) p⟩

/-- Dual of HTT Remark 5.3.2.3 in slice form (Remark 5.3.2.10): when `A` admits finite limits, a
functor `G : A ⟶ B` between ∞-categories is left exact if and only if it preserves limits of all
finite simplicial diagrams. -/
theorem isLeftExact_iff_isInfinityLimit_postcomp
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (hA : HasKappaSmallLimits A Cardinal.aleph0.{u}) (G : A ⟶ B) :
    IsLeftExact G ↔ ∀ ⦃K : SSet.{u}⦄, K.Finite →
      ∀ ⦃p : K ⟶ A⦄ ⦃c : (simplicialOvercategory p) _⦋0⦌⦄, IsInfinityLimit p c →
        IsInfinityLimit (p ≫ G) ((simplicialOvercategoryPostcomp p G).app (op ⦋0⦌) c) := by
  have small (K : SSet.{u}) : HasCardinalLT K.N Cardinal.aleph0.{u} ↔ K.Finite :=
    LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K
  rw [IsLeftExact, isKappaLeftExact_iff_preservesKappaSmallLimits Cardinal.isRegular_aleph0 hA]
  exact ⟨fun h K hK _ _ hc ↦ h ((small K).2 hK) hc, fun h K hK _ _ hc ↦ h ((small K).1 hK) hc⟩

/-- Dual of HTT Remark 5.3.2.3 in cone-diagram form (Remark 5.3.2.10): when `A` admits finite
limits, a functor `G : A ⟶ B` between ∞-categories is left exact if and only if it preserves
every limit diagram of finite simplicial shape. -/
theorem isLeftExact_iff_isLimitDiagram_postcomp
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (hA : HasKappaSmallLimits A Cardinal.aleph0.{u}) (G : A ⟶ B) :
    IsLeftExact G ↔ ∀ ⦃K : SSet.{u}⦄, K.Finite →
      ∀ ⦃c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A⦄, IsLimitDiagram c →
        IsLimitDiagram (c ≫ G) := by
  have small (K : SSet.{u}) : HasCardinalLT K.N Cardinal.aleph0.{u} ↔ K.Finite :=
    LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K
  rw [IsLeftExact,
    isKappaLeftExact_iff_preservesKappaSmallLimitDiagrams Cardinal.isRegular_aleph0 hA]
  exact ⟨fun h K hK _ hc ↦ h ((small K).2 hK) hc, fun h K hK _ hc ↦ h ((small K).1 hK) hc⟩

/-- Dual of `isRightExact_iff_preservesFiniteColimits` phrased via `IsKappaClosed A.op ℵ₀`
(Remark 5.3.2.10). -/
theorem isLeftExact_iff_isLimitDiagram_postcomp_of_isKappaClosed_op
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (hA : IsKappaClosed A.op Cardinal.aleph0.{u}) (G : A ⟶ B) :
    IsLeftExact G ↔ ∀ ⦃K : SSet.{u}⦄, K.Finite →
      ∀ ⦃c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A⦄, IsLimitDiagram c →
        IsLimitDiagram (c ≫ G) :=
  isLeftExact_iff_isLimitDiagram_postcomp
    ((isKappaClosed_op_iff_hasKappaSmallLimits A Cardinal.aleph0.{u}).1 hA).2 G

end HigherToposTheory
