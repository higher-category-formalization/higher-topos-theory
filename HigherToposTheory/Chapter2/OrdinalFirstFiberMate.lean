module

public import HigherToposTheory.Chapter2.OrdinalStraightening
public import HigherToposTheory.Chapter2.CoherentFirstFiberComparison
public import HigherToposTheory.Chapter2.CoherentUnstraighteningRightFibration
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter2.RightMappingGeometricCounit
import all HigherToposTheory.Chapter2.OrdinalStraightening
import all HigherToposTheory.Chapter2.CoherentFirstFiberComparison
import all LeanFormalizations.Quasicategories.KanSequentialGluing

/-!
# The ordinal first-fiber comparison and its Q-adjunct

These are the marked comparison and the Q-adjunction step in
[HTT Lemma 2.2.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=101).
The first vertex of the original final face is the label `r`, or `n - r`
in the opposite ordinal indexing. The comparison in the Kan homotopy
category isolates the premise on the components of the diagram map.
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex homMap homMap_comp)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem isIso_kanClass_coherentRightMappingProjection (X : SSet.{u}) :
    IsIso (toKanHomotopyCategory.map (coherentRightMappingProjection.app X)) :=
  isIso_map_rightMappingRealizationProjection coherentRealizationObjectsIso
    coherentRealizationStdSimplexIso coherentRightMapping_preserves X

private theorem isIso_kanClass_coherentRightMappingCounit (X : SSet.{u}) [X.KanComplex] :
    IsIso (toKanHomotopyCategory.map (coherentRightMappingAdjunction.counit.app X)) :=
  isIso_map_rightMappingRealizationCounit coherentRealizationObjectsIso
    coherentRealizationStdSimplexIso coherentRightMapping_preserves X

/-- Across the actual Q-adjunction with a Kan target, a map and its mate have
    the same invertibility in the ordinary Kan homotopy category. -/
theorem coherentRightMappingAdjunction_isIso_kanClass_iff {A K : SSet.{u}} [K.KanComplex]
    (f : A ⟶ (rightMappingSingular coherentRealizationObjectsIso).obj K) :
    IsIso (toKanHomotopyCategory.map ((coherentRightMappingAdjunction.homEquiv A K).symm f)) ↔
      IsIso (toKanHomotopyCategory.map f) := by
  let p := coherentRightMappingProjection.{u}
  have := isIso_kanClass_coherentRightMappingCounit K
  have := isIso_kanClass_coherentRightMappingProjection A
  have := isIso_kanClass_coherentRightMappingProjection
    ((rightMappingSingular coherentRealizationObjectsIso).obj K)
  rw [Adjunction.homEquiv_counit, Functor.map_comp, isIso_comp_right_iff,
    ← isIso_comp_right_iff _ (toKanHomotopyCategory.map (p.app _)), ← Functor.map_comp, p.naturality,
    Functor.id_map, Functor.map_comp, isIso_comp_left_iff]

/-- In the actual Q-adjunction with a Kan target, a map and its mate are
    geometrically weak equivalences under the same condition. -/
theorem coherentRightMappingAdjunction_geometricWeakEquivalence_iff {A K : SSet.{u}}
    [K.KanComplex] (f : A ⟶ (rightMappingSingular coherentRealizationObjectsIso).obj K) :
    simplicialGeometricWeakEquivalences ((coherentRightMappingAdjunction.homEquiv A K).symm f) ↔
      simplicialGeometricWeakEquivalences f := by
  let p := coherentRightMappingProjection.{u}
  let qf := rightMappingRealization.map f
  let e := coherentRightMappingAdjunction.counit.app K
  have hE : IsWeakHomotopyEquivalence (toTop.map e).hom :=
    coherentRightMappingCounit_geometricWeakEquivalence K
  have hA : IsWeakHomotopyEquivalence (toTop.map (p.app A)).hom :=
    coherentRightMappingProjection_geometricWeakEquivalence A
  have hB : IsWeakHomotopyEquivalence (toTop.map (p.app _)).hom :=
    coherentRightMappingProjection_geometricWeakEquivalence
      ((rightMappingSingular coherentRealizationObjectsIso).obj K)
  change IsWeakHomotopyEquivalence (toTop.map ((coherentRightMappingAdjunction.homEquiv A K).symm f)).hom ↔
    IsWeakHomotopyEquivalence (toTop.map f).hom
  rw [Adjunction.homEquiv_counit]
  calc
    IsWeakHomotopyEquivalence (toTop.map (qf ≫ e)).hom ↔
        IsWeakHomotopyEquivalence (toTop.map qf).hom := by
      rw [Functor.map_comp, TopCat.hom_comp, hE.comp_left_iff]
    _ ↔ IsWeakHomotopyEquivalence (toTop.map (qf ≫ p.app _)).hom := by
      rw [Functor.map_comp, TopCat.hom_comp, hB.comp_left_iff]
    _ ↔ IsWeakHomotopyEquivalence (toTop.map f).hom := by
      rw [p.naturality f, Functor.id_map, Functor.map_comp, TopCat.hom_comp, hA.comp_right_iff]

/-- The original marked ordinal first-fiber comparison is invertible in the
ordinary Kan homotopy category. -/
theorem ordinalFiberToStraightening_isIso_kanClass {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (hp : rightFibrations p) (r : Fin (n + 1)) :
    IsIso (toKanHomotopyCategory.map (ordinalFiberToStraightening p r)) := by
  let s := ordinalFinalFace r
  let f := firstSimplexFiberInclusion p s
  let qf := rightMappingRealization.map f
  let π := coherentRightMappingProjection.{u}
  have : IsIso (toKanHomotopyCategory.map f) := inverted_of_homotopyInverse
    (firstSimplexFiberInclusion_hasSimplicialHomotopyInverse p hp s)
  have := isIso_kanClass_coherentRightMappingProjection (pullback p (simplexFirstVertex s))
  have := isIso_kanClass_coherentRightMappingProjection (pullback p s)
  have : IsIso (toKanHomotopyCategory.map qf) := by
    rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map (π.app (pullback p s))),
      ← Functor.map_comp, π.naturality, Functor.map_comp, Functor.id_map]
    infer_instance
  rw [← ordinalFiberToStraightening_eq, Functor.map_comp]
  exact IsIso.comp_isIso

private abbrev ordinalPoint {n : ℕ} (r : Fin (n + 1)) : (Δ[n] : SSet.{u}) _⦋0⦌ :=
  SSet.stdSimplex.obj₀Equiv.symm r

/-- The coherent augmentation labels the original ordinal vertex by its
actual ordinal object. -/
private theorem coherentUnstraighteningLabel_ordinal {n : ℕ} (r : Fin (n + 1)) :
    coherentUnstraighteningLabel (coherentRealizationOrdinalAugmentation n) (SSet.stdSimplex.obj₀Equiv.symm r) =
      (ULift.up r : discreteSimplicialCategory (Cat.of (ULift.{u} (Fin (n + 1))))) := by
  let R := coherentRealization.{u}
  let e := coherentRealizationObjectsIso.{u}
  let x := vertex R e (ordinalPoint.{u} r)
  have hx : e.hom.app (Δ[n] : SSet.{u}) x = ordinalPoint r := by
    change e.hom.app _ (e.inv.app _ _) = _
    exact (e.app _).inv_hom_id_apply _
  rw [coherentRealizationObjectsIso_stdSimplex] at hx
  change (thickeningToOrdinal _).obj ((coherentRealizationStdSimplexIso.app ⦋n⦌).hom.obj x) = _
  refine (thickeningToOrdinal_obj _ _).trans ?_
  exact ULift.ext (SSet.stdSimplex.obj₀Equiv.symm.injective hx)

private theorem ordinalConstantComparison {n : ℕ} (r : Fin (n + 1)) :
    ordinalPointFunctor 0 ≫ coherentRealization.map (SSet.const (ordinalPoint.{u} r)) ≫
        coherentRealizationOrdinalAugmentation n = discreteOrdinalMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ r) := by
  have hp : ordinalPointFunctor 0 ≫ coherentRealizationOrdinalAugmentation 0 = 𝟙 _ := by
    apply discreteOrdinal_hom_ext (J := ULift.{u} (Fin 1))
    intro x
    apply ULift.ext
    apply Fin.ext
    exact congrArg Fin.val (Subsingleton.elim (_ : Fin 1) _)
  rw [← stdSimplex_map_vertex, coherentRealizationOrdinalAugmentation_naturality,
    ← Category.assoc, hp, Category.id_comp]

private abbrev actualOrdinalFiber {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (r : Fin (n + 1)) := pullback p (SSet.const (ordinalPoint r) : Δ[0] ⟶ Δ[n])

private theorem actualOrdinalFiber_condition {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (r : Fin (n + 1)) :
    pullback.fst p (SSet.const (ordinalPoint r)) ≫ p =
      pullback.snd p (SSet.const (ordinalPoint r)) ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ r) := by
  rw [stdSimplex_map_vertex, pullback.condition]

set_option backward.isDefEq.respectTransparency false in
private theorem ordinalFirstFiberConeMap_eq {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (r : Fin (n + 1)) :
    ordinalPointCollapse (pullback.snd p (SSet.const (ordinalPoint r))) ≫
        coherentFirstFiberConeMap p (coherentRealizationOrdinalAugmentation n) (ordinalPoint r) =
      ordinalStraighteningInclusion (pullback.fst p (SSet.const (ordinalPoint r)))
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ r) (actualOrdinalFiber_condition p r) := by
  let φ := coherentRealizationOrdinalAugmentation.{u} n
  let s := ordinalPoint.{u} r
  let g := SimplexCategory.const ⦋0⦌ ⦋n⦌ r
  let f := pullback.fst p (SSet.const s : Δ[0] ⟶ Δ[n])
  apply pushout.hom_ext
  · rw [← Category.assoc, ordinalPointCollapse_inl]
    change coherentRealization.map (pushout.inl _ (fiberPoint p s)) ≫ coherentFirstFiberConeMap p φ s =
      pushout.inl _ _ ≫ ordinalStraighteningInclusion f g (actualOrdinalFiber_condition p r)
    exact (firstFiberCone_free p φ s).trans (ordinalStraighteningInclusion_inl f g _).symm
  · rw [← Category.assoc, ordinalPointCollapse_inr, Category.assoc, firstFiberCone_point,
      ordinalStraighteningInclusion_inr]
    change _ = discreteOrdinalMap g ≫ coherentRelativeConeBase p φ
    simpa only [Category.assoc] using congrArg (· ≫ coherentRelativeConeBase p φ) (ordinalConstantComparison r)

private theorem ordinalRelativeConeBase_vertex {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (r : Fin (n + 1)) :
    (coherentRelativeConeBase p (coherentRealizationOrdinalAugmentation n)).obj
        (coherentUnstraighteningLabel (coherentRealizationOrdinalAugmentation n) (ordinalPoint r)) =
      ordinalStraighteningVertex p r :=
  congrArg (coherentRelativeConeBase p (coherentRealizationOrdinalAugmentation n)).obj
    (coherentUnstraighteningLabel_ordinal r)

private theorem ordinalRelativeConeApex_eq {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :
    coherentRelativeConeApex p (coherentRealizationOrdinalAugmentation n) = ordinalStraighteningApex p := by
  let a := simplicialJoinInr X (Δ[0] : SSet.{u})
  let j := pushout.inl (coherentRealization.map (coneBaseInclusion X)) (ordinalBase p)
  change j.obj (vertex coherentRealization coherentRealizationObjectsIso (SSet.yonedaEquiv a)) =
    j.obj ((coherentRealization.map a).obj realizedPoint)
  exact congrArg j.obj (realizedPoint_map a).symm

/-- The straightening diagram value at the actual ordinal label is the
original marked forward Hom. -/
def coherentStraighteningOrdinalValueIso {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (r : Fin (n + 1)) :
    (coherentStraighteningPresheaf p (coherentRealizationOrdinalAugmentation n)).value
        (coherentUnstraighteningLabel (coherentRealizationOrdinalAugmentation n) (SSet.stdSimplex.obj₀Equiv.symm r)) ≅
      ordinalStraightening p r :=
  eqToIso (congrArg₂
    (fun (a b : coherentRelativeCone p (coherentRealizationOrdinalAugmentation n)) ↦ a ⟶[SSet.{u}] b)
    (ordinalRelativeConeBase_vertex p r) (ordinalRelativeConeApex_eq p))

private theorem homMap_comp_targetTransport {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B)
    {a b : A} {c d c' d' : B} (hc : F.obj a = c) (hd : F.obj b = d) (ec : c = c') (ed : d = d') :
    homMap F hc hd ≫ eqToHom (congrArg₂ (fun (v w : B) ↦ v ⟶[SSet.{u}] w) ec ed) =
      homMap F (hc.trans ec) (hd.trans ed) := by
  cases ec
  cases ed
  exact Category.comp_id _

private def ordinalMarkedAt {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (r : Fin (n + 1))
    (t : Δ[0] ⟶ Δ[n]) (ht : t = SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ r)) :
    rightMappingRealization.obj (pullback p t) ⟶ ordinalStraightening p r :=
  (ordinalInitialComparison (pullback.snd p t)).hom ≫
    ordinalStraighteningMarkedMap (pullback.fst p t) (SimplexCategory.const ⦋0⦌ ⦋n⦌ r)
      (pullback.condition.trans (congrArg (pullback.snd p t ≫ ·) ht)) 0

private theorem ordinalMarkedAt_transport {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (r : Fin (n + 1))
    {t t' : Δ[0] ⟶ Δ[n]} (e : t = t') (ht : t = SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ r)) :
    rightMappingRealization.map (pullback.congrHom (rfl : p = p) e).hom ≫
        ordinalMarkedAt p r t' (e.symm.trans ht) = ordinalMarkedAt p r t ht := by
  subst t'
  simp [pullback.congrHom_hom]

set_option backward.isDefEq.respectTransparency false in
private theorem coherentFirstFiberComparison_ordinalMarkedAt {n : ℕ} {X : SSet.{u}}
    (p : X ⟶ Δ[n]) (r : Fin (n + 1)) :
    coherentFirstFiberComparison p (coherentRealizationOrdinalAugmentation n) (ordinalPoint r) ≫
        (coherentStraighteningOrdinalValueIso p r).hom =
      ordinalMarkedAt p r (SSet.const (ordinalPoint r)) (stdSimplex_map_vertex r).symm := by
  let φ := coherentRealizationOrdinalAugmentation.{u} n
  let s := ordinalPoint.{u} r
  let q := pullback.snd p (SSet.const s : Δ[0] ⟶ Δ[n])
  let f := pullback.fst p (SSet.const s : Δ[0] ⟶ Δ[n])
  let g := SimplexCategory.const ⦋0⦌ ⦋n⦌ r
  let F := coherentFirstFiberConeMap p φ s
  let h := actualOrdinalFiber_condition p r
  let hc := firstFiberCone_source p φ s
  let hd := firstFiberCone_target p φ s
  let ec := ordinalRelativeConeBase_vertex p r
  let ed := ordinalRelativeConeApex_eq p
  have hMap : ordinalPointCollapseValue q ≫ homMap F (hc.trans ec) (hd.trans ed) =
      ordinalStraighteningMarkedMap f g h 0 :=
    homMap_comp (ordinalFirstFiberConeMap_eq p r) (ordinalPointCollapse_vertex q 0)
      (ordinalPointCollapse_apex q) (hc.trans ec) (hd.trans ed)
      (ordinalStraighteningInclusion_vertex f g h 0) (ordinalStraighteningInclusion_apex f g h)
  have := isIso_ordinalPointCollapseValue q
  have hTransport : homMap F hc hd ≫ (coherentStraighteningOrdinalValueIso p r).hom =
      homMap F (hc.trans ec) (hd.trans ed) := homMap_comp_targetTransport F hc hd ec ed
  change pointBaseStraighteningComparison (actualOrdinalFiber p r) ≫
      homMap F hc hd ≫ (coherentStraighteningOrdinalValueIso p r).hom =
    (ordinalInitialComparison q).hom ≫ ordinalStraighteningMarkedMap f g h 0
  rw [hTransport, ordinalInitialComparison, Iso.trans_hom, Iso.symm_hom, pointBaseStraighteningIso_hom,
    Category.assoc, ← hMap, asIso_inv, IsIso.inv_hom_id_assoc]

/-- The actual strict-fiber mate uses the previously verified marked ordinal
map. The two comparisons identify the same fiber projection and ordinal Hom. -/
theorem coherentFirstFiberComparison_ordinal {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (r : Fin (n + 1)) :
    rightMappingRealization.map (pullback.congrHom (rfl : p = p) (ordinalFinalFace_firstVertex r)).hom ≫
        coherentFirstFiberComparison p (coherentRealizationOrdinalAugmentation n) (SSet.stdSimplex.obj₀Equiv.symm r) ≫
          (coherentStraighteningOrdinalValueIso p r).hom =
      ordinalFiberToStraightening p r := by
  rw [coherentFirstFiberComparison_ordinalMarkedAt]
  exact ordinalMarkedAt_transport p r (ordinalFinalFace_firstVertex r)
    ((ordinalFinalFace_firstVertex r).trans (stdSimplex_map_vertex r).symm)

/-- The actual ordinal comparison is invertible in the ordinary Kan
homotopy category. -/
theorem coherentFirstFiberComparison_ordinal_isIso_kanClass {n : ℕ} {X : SSet.{u}}
    (p : X ⟶ Δ[n]) (hp : rightFibrations p) (r : Fin (n + 1)) :
    IsIso (toKanHomotopyCategory.map
      (coherentFirstFiberComparison p (coherentRealizationOrdinalAugmentation n) (SSet.stdSimplex.obj₀Equiv.symm r))) := by
  have h := ordinalFiberToStraightening_isIso_kanClass p hp r
  rw [← coherentFirstFiberComparison_ordinal p r, Functor.map_comp, Functor.map_comp,
    isIso_comp_left_iff, isIso_comp_right_iff] at h
  exact h

/-- The actual Q-to-straightening map at the original ordinal label is
geometrically a weak equivalence for a right fibration. -/
theorem coherentFirstFiberComparison_ordinal_geometricWeakEquivalence {n : ℕ} {X : SSet.{u}}
    (p : X ⟶ Δ[n]) (hp : rightFibrations p) (r : Fin (n + 1)) :
    simplicialGeometricWeakEquivalences
      (coherentFirstFiberComparison p (coherentRealizationOrdinalAugmentation n) (SSet.stdSimplex.obj₀Equiv.symm r)) := by
  exact simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _
    (coherentFirstFiberComparison_ordinal_isIso_kanClass p hp r)

/-- The strict fiber of the original ordinal adjoint is geometrically a weak
equivalence under the original geometric weak-equivalence hypothesis on the diagram component. -/
theorem ordinalAdjoint_firstFiber_geometricWeakEquivalence {n : ℕ} {X : SSet.{u}}
    (p : X ⟶ Δ[n]) (hp : rightFibrations p) (r : Fin (n + 1))
    (F : SimplicialPresheafDiagram (discreteSimplicialCategory (Cat.of (ULift.{u} (Fin (n + 1))))))
    [∀ b, (F.presheaf.value b).KanComplex]
    (α : (coherentStraighteningFunctor (coherentRealizationOrdinalAugmentation n)).obj (Over.mk p) ⟶ F)
    (hα : ∀ b, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component α b)) :
    simplicialGeometricWeakEquivalences (coherentFirstFiberMap (SSet.stdSimplex.obj₀Equiv.symm r)
      ((coherentStraighteningAdjunction (coherentRealizationOrdinalAugmentation n)).homEquiv (Over.mk p) F α)) := by
  let φ := coherentRealizationOrdinalAugmentation.{u} n
  let s := ordinalPoint.{u} r
  let m := (coherentStraighteningAdjunction φ).homEquiv (Over.mk p) F α
  let j := (coherentUnstraighteningFunctorFiberIso φ F s).hom
  let a : (coherentStraighteningPresheaf p φ).value (coherentUnstraighteningLabel φ s) ⟶
      F.presheaf.value (coherentUnstraighteningLabel φ s) :=
    SimplicialPresheafDiagram.component α (coherentUnstraighteningLabel φ s)
  have hA : IsWeakHomotopyEquivalence (toTop.map a).hom := hα (coherentUnstraighteningLabel φ s)
  have hTrans : simplicialGeometricWeakEquivalences
      ((coherentRightMappingAdjunction.homEquiv _ _).symm (coherentFirstFiberMap s m ≫ j)) := by
    change simplicialGeometricWeakEquivalences ((coherentRightMappingAdjunction.homEquiv _ _).symm
      (coherentFirstFiberMap s ((coherentStraighteningAdjunction φ).homEquiv (Over.mk p) F α) ≫ j))
    rw [coherentFirstFiberComparison_comp (p := p) (φ := φ) (s := s) F α]
    change IsWeakHomotopyEquivalence (toTop.map (coherentFirstFiberComparison p φ s ≫ a)).hom
    rw [Functor.map_comp, TopCat.hom_comp]
    exact hA.comp (coherentFirstFiberComparison_ordinal_geometricWeakEquivalence p hp r)
  have h := (coherentRightMappingAdjunction_geometricWeakEquivalence_iff _).mp hTrans
  change IsWeakHomotopyEquivalence (toTop.map (coherentFirstFiberMap s m ≫ j)).hom at h
  rw [Functor.map_comp, TopCat.hom_comp] at h
  exact ((isWeakHomotopyEquivalence_of_isIso (toTop.map j)).comp_left_iff _).mp h

private theorem coherentFirstFiberMap_eq_vertexFiberMap {S : SSet.{u}} {P Q : Over S}
    (s : S _⦋0⦌) (f : P ⟶ Q) :
    vertexFiberMap P.hom Q.hom f.left f.w (SSet.const s) = coherentFirstFiberMap s f := by
  apply pullback.hom_ext
  · rw [vertexFiberMap, pullback.lift_fst, firstFiberMap_fst]
  · rw [vertexFiberMap, pullback.lift_snd]
    exact (pullback.lift_snd _ _ _).symm

/-- The original ordinal adjoint is a pointwise equivalence when the original
diagram components are invertible in the ordinary Kan homotopy category. -/
theorem ordinalAdjoint_pointwiseEquivalence_of_components_isIso_kanClass {n : ℕ} {X : SSet.{u}}
    (p : X ⟶ Δ[n]) (hp : rightFibrations p)
    (F : SimplicialPresheafDiagram (discreteSimplicialCategory (Cat.of (ULift.{u} (Fin (n + 1))))))
    [∀ b, (F.presheaf.value b).KanComplex]
    (α : (coherentStraighteningFunctor (coherentRealizationOrdinalAugmentation n)).obj (Over.mk p) ⟶ F)
    (hα : ∀ b, IsIso (toKanHomotopyCategory.map (SimplicialPresheafDiagram.component α b))) :
    RightFibrationPointwiseEquivalence
      ((coherentStraighteningAdjunction (coherentRealizationOrdinalAugmentation n)).homEquiv (Over.mk p) F α) := by
  let φ := coherentRealizationOrdinalAugmentation.{u} n
  let m := (coherentStraighteningAdjunction φ).homEquiv (Over.mk p) F α
  let q := ((coherentUnstraighteningFunctor φ).obj F).hom
  have hq : rightFibrations q := (isRightFibration_iff_rightFibrations _).1
    (coherentUnstraighteningFunctor_isRightFibration φ F)
  intro v
  have hv : (SSet.const (SSet.yonedaEquiv v) : Δ[0] ⟶ Δ[n]) = v := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  rw [← hv, coherentFirstFiberMap_eq_vertexFiberMap]
  obtain ⟨r, hr⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective (SSet.yonedaEquiv v)
  rw [← hr]
  let s := ordinalPoint.{u} r
  let j := (coherentUnstraighteningFunctorFiberIso φ F s).hom
  let a : (coherentStraighteningPresheaf p φ).value (coherentUnstraighteningLabel φ s) ⟶
      F.presheaf.value (coherentUnstraighteningLabel φ s) :=
    SimplicialPresheafDiagram.component α (coherentUnstraighteningLabel φ s)
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : (pullback (Over.mk p).hom (SSet.const s : Δ[0] ⟶ Δ[n])).KanComplex :=
    kanComplex_pullback_of_rightFibrations p hp _
  have : (coherentUnstraighteningFunctorFiber φ F s).KanComplex :=
    kanComplex_pullback_of_rightFibrations q hq _
  have hTrans : IsIso (toKanHomotopyCategory.map
      ((coherentRightMappingAdjunction.homEquiv _ _).symm (coherentFirstFiberMap s m ≫ j))) := by
    change IsIso (toKanHomotopyCategory.map ((coherentRightMappingAdjunction.homEquiv _ _).symm
      (coherentFirstFiberMap s ((coherentStraighteningAdjunction φ).homEquiv (Over.mk p) F α) ≫ j)))
    rw [coherentFirstFiberComparison_comp (p := p) (φ := φ) (s := s) F α]
    change IsIso (toKanHomotopyCategory.map (coherentFirstFiberComparison p φ s ≫ a))
    rw [Functor.map_comp]
    have := coherentFirstFiberComparison_ordinal_isIso_kanClass p hp r
    have : IsIso (toKanHomotopyCategory.map a) := hα (coherentUnstraighteningLabel φ s)
    exact IsIso.comp_isIso
  have hFiber : IsIso (toKanHomotopyCategory.map (coherentFirstFiberMap s m ≫ j)) :=
    (coherentRightMappingAdjunction_isIso_kanClass_iff _).mp hTrans
  rw [Functor.map_comp, isIso_comp_right_iff] at hFiber
  change HasSimplicialHomotopyInverse (coherentFirstFiberMap s m)
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).mp hFiber

end

end HigherToposTheory
