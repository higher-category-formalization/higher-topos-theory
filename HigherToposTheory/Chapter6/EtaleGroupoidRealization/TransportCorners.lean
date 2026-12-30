module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftRestrict
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import all HigherToposTheory.Chapter5.PresentableFibrationClassifiers
import all HigherToposTheory.Chapter6.EtaleSliceFunctor
import HigherToposTheory.Chapter6.CartesianCylinderPullback
import all HigherToposTheory.Chapter5.CartesianSectionLimitCriteria
import all HigherToposTheory.Chapter6.UniversalFiberTransport
open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
universe u v
namespace HigherToposTheory.ShiftSection
open PointwiseKanExtension BicartesianDualClassification ProperGeometricMorphisms IntervalCorrespondence
noncomputable section

/- HTT 6.3.5.13 (b″), p. 625. Terminal shift and orientation following
Keima Akasaka, Hub #4060 comment 8021263839. Use one equivalence over the
base for all four edges, so adjacent comparisons share their corner maps. -/
section
variable {S Z : SSet.{v + 1}} (χ : S ⟶ ambientOppositeCatInfinity.{v})

private abbrev modelAt (x : S _⦋0⦌) :=
  (SSet.uliftFunctor.{v + 1, v}).obj (coherentNerveVertexEquiv ambientOppositeQuasicategories.{v}
    (SSet.yonedaEquiv (SSet.const (χ.app _ x) : Δ[0] ⟶ _))).unop.1

private def modelIn (x : S _⦋0⦌) : modelAt χ x ⟶ pullback ambientUniversalProjection.{v}.hom χ :=
  pullback.lift (universalFiberInclusion (SSet.const (χ.app _ x))) (SSet.const x)
    (by rw [universalFiberInclusion_comp, SSet.comp_const, SSet.const_comp])

private theorem modelEquiv (x : S _⦋0⦌) :
    ∃ d : modelAt χ x ⟶ pullback (pullback.snd ambientUniversalProjection.{v}.hom χ) (SSet.const x : Δ[0] ⟶ S),
      categoricalEquivalences d ∧ d ≫ pullback.fst _ _ = modelIn χ x := by
  have pb := (IsPullback.of_hasPullback (pullback.snd ambientUniversalProjection.{v}.hom χ) (SSet.const x : Δ[0] ⟶ S)).paste_horiz
    (IsPullback.of_hasPullback ambientUniversalProjection.{v}.hom χ)
  rw [SSet.const_comp] at pb
  let y := (SSet.const (χ.app _ x) : Δ[0] ⟶ ambientOppositeCatInfinity.{v})
  let a := pullback.lift _ _ (universalFiberInclusion_comp y)
  refine ⟨a ≫ pb.isoPullback.inv, categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_lift_universalFiberInclusion y) (categoricalEquivalences.of_isIso _), ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_inv_fst, modelIn,
      pullback.lift_fst]
    rw [pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, SSet.comp_const, modelIn, pullback.lift_snd, SSet.comp_const]

private theorem modelCylinder (b : Δ[1] ⟶ S) :
    ∃ K : (SSet.uliftFunctor.{v + 1, v}).obj (ambientOppositeEdgeTarget (b ≫ χ)).1 ⊗ Δ[1] ⟶ pullback ambientUniversalProjection.{v}.hom χ,
      K ≫ pullback.snd ambientUniversalProjection.{v}.hom χ = snd _ _ ≫ b ∧
      (∀ x, IsCartesianEdge (pullback.snd ambientUniversalProjection.{v}.hom χ) (intervalEdge x ≫ K)) ∧
      intervalFace _ 1 ≫ K = modelIn χ (b.app _ (stdSimplex.obj₀Equiv.symm 1)) ∧
      intervalFace _ 0 ≫ K = (SSet.uliftFunctor.{v + 1, v}).map (ambientOppositeEdgeFunctor (b ≫ χ)) ≫
        modelIn χ (b.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  obtain ⟨H, h, hc, h₁, h₀⟩ := exists_cartesianCylinder_universalFiberInclusion (b ≫ χ)
  let K := pullback.lift H (snd _ _ ≫ b) (h.trans (Category.assoc _ b χ).symm)
  have hk : K ≫ pullback.fst ambientUniversalProjection.{v}.hom χ = H := pullback.lift_fst _ _ _
  have hs : K ≫ pullback.snd ambientUniversalProjection.{v}.hom χ = snd _ _ ≫ b := pullback.lift_snd _ _ _
  refine ⟨K, hs, fun x ↦ ?_, ?_, ?_⟩
  · apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback ambientUniversalProjection.{v}.hom χ)
    rw [Category.assoc, hk]
    exact hc x
  · apply pullback.hom_ext
    · rw [Category.assoc, hk, h₁, modelIn, pullback.lift_fst]
      rfl
    · rw [Category.assoc, hs, intervalFace, lift_snd_assoc, SSet.const_comp, modelIn,
        pullback.lift_snd]
  · apply pullback.hom_ext
    · rw [Category.assoc, hk, h₀, Category.assoc, modelIn, pullback.lift_fst]
      rfl
    · rw [Category.assoc, hs, intervalFace, lift_snd_assoc, SSet.const_comp, Category.assoc,
        modelIn, pullback.lift_snd, SSet.comp_const]
variable {q : Z ⟶ S} {m : pullback ambientUniversalProjection.{v}.hom χ ⟶ Z}

private theorem actualCorner (hq : IsCartesianFibration q)
    (hm : m ≫ q = pullback.snd ambientUniversalProjection.{v}.hom χ) (he : SimplicialMap.IsCategoricalEquivalence m)
    (x : S _⦋0⦌) {A : SSet.{v + 1}} {j : A ⟶ Z} {t : A ⟶ Δ[0]}
    (pb : IsPullback j t q (SSet.const x)) :
    ∃ d : modelAt χ x ⟶ A, categoricalEquivalences d ∧ d ≫ j = modelIn χ x ≫ m := by
  obtain ⟨a, ha, hw⟩ := modelEquiv χ x
  have hp := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback ambientUniversalProjection.{v}.hom χ)
    isCartesianFibration_ambientUniversalProjection
  have hb := categoricalEquivalences_baseChangeMap_of_categoricalFibrations
    hp.categoricalFibrations_of_arbitrary_base hq.categoricalFibrations_of_arbitrary_base
    hm he.categoricalEquivalences (SSet.const x : Δ[0] ⟶ S)
  refine ⟨a ≫ baseChangeMap hm _ ≫ pb.isoPullback.inv, categoricalEquivalences.comp_mem _ _ ha
    (categoricalEquivalences.comp_mem _ _ hb (categoricalEquivalences.of_isIso _)), ?_⟩
  rw [Category.assoc, Category.assoc, pb.isoPullback_inv_fst, baseChangeMap_fst,
    ← Category.assoc, hw]

private theorem actualLeg (hq : IsCartesianFibration q)
    (hm : m ≫ q = pullback.snd ambientUniversalProjection.{v}.hom χ)
    (hc : ∀ a, IsCartesianEdge (pullback.snd ambientUniversalProjection.{v}.hom χ) a → IsCartesianEdge q (a ≫ m))
    (b : Δ[1] ⟶ S) {A B : SSet.{v + 1}} (M : IntervalCorrespondence A B)
    {s : M.total ⟶ Z} (pb : IsPullback s M.projection q b)
    {j : A ⟶ Z} {k : B ⟶ Z} {t : A ⟶ Δ[0]} {t' : B ⟶ Δ[0]}
    (pa : IsPullback j t q (edgeEndpointPoint b 0))
    (pc : IsPullback k t' q (edgeEndpointPoint b 1))
    (hj : M.sourceInclusion ≫ s = j) (hk : M.targetInclusion ≫ s = k)
    {g : B ⟶ A} (hg : M.IsAssociatedRight g)
    {a : (SSet.uliftFunctor.{v + 1, v}).obj (ambientOppositeEdgeSource (b ≫ χ)).1 ⟶ A}
    {c : (SSet.uliftFunctor.{v + 1, v}).obj (ambientOppositeEdgeTarget (b ≫ χ)).1 ⟶ B}
    (ha : a ≫ j = modelIn χ (b.app _ (stdSimplex.obj₀Equiv.symm 0)) ≫ m)
    (hd : c ≫ k = modelIn χ (b.app _ (stdSimplex.obj₀Equiv.symm 1)) ≫ m) :
    AreHomotopic (c ≫ g) ((SSet.uliftFunctor.{v + 1, v}).map (ambientOppositeEdgeFunctor (b ≫ χ)) ≫ a) := by
  have proj : pb.isoPullback.inv ≫ M.projection = pullback.snd q b := pb.isoPullback_inv_snd
  have side (i : Fin 2) {C : SSet.{v + 1}} (l : C ⟶ correspondenceFiber M.projection i)
      {z : C ⟶ Z} {r : C ⟶ Δ[0]} (p : IsPullback z r q (edgeEndpointPoint b i))
      (w : (l ≫ pullback.fst M.projection (pt i)) ≫ s = z) :
      p.isoPullback.inv ≫ (l ≫ pullback.fst M.projection (pt i)) =
        ((SimplicialCorrespondence.edgeEndpointFiberIso q b i).inv ≫ pullback.fst _ _) ≫
          pb.isoPullback.inv := by
    apply pb.hom_ext
    · rw [Category.assoc, w, p.isoPullback_inv_fst, Category.assoc, pb.isoPullback_inv_fst,
        Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
        Iso.inv_hom_id_assoc]
    · simp only [Category.assoc, proj, pullback.condition, pt, SSet.comp_const]
  have hr := isAssociatedRight_of_iso (M := IntervalCorrespondence.ofEdge q b) (N := M)
    pb.isoPullback.symm proj pa.isoPullback.symm pc.isoPullback.symm
    (side 0 M.source pa hj) (side 1 M.target pc hk) hg
  obtain ⟨K, hK, hcart, h₁, h₀⟩ := modelCylinder χ b
  let F := (SSet.uliftFunctor.{v + 1, v}).map (ambientOppositeEdgeFunctor (b ≫ χ))
  have h := areHomotopic_comp_of_cartesianCylinder hq b hr (K ≫ m)
    (by rw [Category.assoc, hm, hK])
    (fun x ↦ by rw [← Category.assoc]; exact hc _ (hcart x))
    (c ≫ pc.isoPullback.hom) ((F ≫ a) ≫ pa.isoPullback.hom)
    (by rw [Category.assoc, pc.isoPullback_hom_fst, hd, ← Category.assoc, h₁])
    (by rw [Category.assoc, pa.isoPullback_hom_fst, Category.assoc, ha, ← Category.assoc
          (intervalFace _ _), h₀, Category.assoc])
  simpa only [Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id] using h.comp_right pa.isoPullback.inv
end

section
variable (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})) (e : Δ[1] ⟶ Base.{u + 2})

/-- The ambient edge used for transport represents the very functor read
from the reversed classifier, with only endpoint equalities inserted. -/
private def ReadsShiftEdge (a : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1]) : Prop :=
    let E := (a ≫ square e) ≫ inverseImages X
    let F := catInfinityOneSimplexFunctor (SSet.yonedaEquiv (opEdgeMap a ≫ shiftDiagram X e))
    let y := SSet.yonedaEquiv (opEdgeMap a ≫ shiftDiagram X e)
    reverseLeg (C := catInfinity.{u + 1}) (a ≫ square e ≫ inverseImages X ≫
      catInfinity.oppositeIso.inv) = opEdgeMap a ≫ shiftDiagram X e ∧
    ∃ (h₀ : ambientOppositeEdgeSource E = catInfinity.vertexEquiv (catInfinity.δ 0 y))
      (h₁ : ambientOppositeEdgeTarget E = catInfinity.vertexEquiv (catInfinity.δ 1 y)),
      eqToHom (congrArg Subtype.val h₁.symm) ≫ ambientOppositeEdgeFunctor E ≫
        eqToHom (congrArg Subtype.val h₀) = F

private theorem reverseOpLeg {C : SSet.{v}} (l : Δ[1] ⟶ C) :
    reverseLeg (C := C) (opEdgeMap l) = l := by
  rw [reverseLeg, ← Category.assoc]
  exact opEdgeMap_opEdgeMap_hom l

private theorem modelEdgeOf {C D : SmallQuasicategory.{u + 1}} (F : C.1 ⟶ D.1)
    (E : Δ[1] ⟶ ambientOppositeCatInfinity.{u + 1})
    (h : E = opEdgeMap (catInfinityEdgeOf F) ≫ catInfinity.oppositeIso.hom) :
    ∃ (h₀ : ambientOppositeEdgeSource E = D) (h₁ : ambientOppositeEdgeTarget E = C),
      eqToHom (congrArg Subtype.val h₁.symm) ≫ ambientOppositeEdgeFunctor E ≫
        eqToHom (congrArg Subtype.val h₀) = F := by
  rw [opEdgeMap, Category.assoc] at h
  subst E
  exact EtaleSliceFunctor.ambientOppositeEdgeFunctor_eq_of_catInfinityEdgeOf F

private theorem shiftModelEdge (a : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1]) :
    ReadsShiftEdge X e a := by
  let E := (a ≫ square e) ≫ inverseImages X
  let y := SSet.yonedaEquiv (opEdgeMap a ≫ shiftDiagram X e)
  let F := catInfinityOneSimplexFunctor y
  dsimp only [ReadsShiftEdge]
  have hw : opEdgeMap a ≫ shiftDiagram X e = catInfinityEdgeOf F := by
    change opEdgeMap a ≫ shiftDiagram X e = ((catInfinity.edgeEquiv _ _).symm
      (catInfinity.edgeEquiv _ _ (coherentEdgeOfSimplex y))).val
    rw [Equiv.symm_apply_apply]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  have hE : E = opEdgeMap (catInfinityEdgeOf F) ≫ catInfinity.oppositeIso.hom := by
    unfold E
    rw [Category.assoc, ← shiftDiagram_op, ← hw]
    exact oppositeOfClassifier_edge (shiftDiagram X e) a
  constructor
  · have hrev : a ≫ square e ≫ inverseImages X ≫ catInfinity.oppositeIso.inv =
        opEdgeMap (opEdgeMap a ≫ shiftDiagram X e) := by
      rw [← Category.assoc a, ← Category.assoc (a ≫ square e)]
      change E ≫ catInfinity.oppositeIso.inv = _
      rw [hE, Category.assoc, Iso.hom_inv_id, Category.comp_id, hw]
    rw [hrev]
    exact reverseOpLeg (opEdgeMap a ≫ shiftDiagram X e)
  exact modelEdgeOf (C := catInfinity.vertexEquiv (catInfinity.δ 1 y))
    (D := catInfinity.vertexEquiv (catInfinity.δ 0 y)) F E hE
end

section
variable {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})

private abbrev node (k i : Fin 2) := (row e k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)

private abbrev timeSide (i : Fin 2) :=
  lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ square e

private abbrev readLeg (χ : Base.{u + 2} ⟶ ambientOppositeCatInfinity.{u + 1})
    (b : Δ[1] ⟶ Base.{u + 2}) :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map (ambientOppositeEdgeFunctor (b ≫ χ))

private abbrev intoTotal (k : Fin 2) (f : pullback q (row e k) ⟶ Δ[1]) (i : Fin 2) :=
  pullback.fst f (pt i) ≫ pullback.fst q (row e k)

private theorem rowPoint (k : Fin 2) (f : pullback q (row e k) ⟶ Δ[1])
    (w : f = pullback.snd q (row e k)) (i : Fin 2) :
    IsPullback (intoTotal q e k f i) (pullback.snd f (pt i)) q (SSet.const (node e k i)) := by
  subst f
  have pb := (IsPullback.of_hasPullback (pullback.snd q (row e k)) (pt i)).paste_horiz
    (IsPullback.of_hasPullback q (row e k))
  rw [pt, SSet.const_comp] at pb
  exact pb

variable (χ : Base.{u + 2} ⟶ ambientOppositeCatInfinity.{u + 1})
    {m : pullback ambientUniversalProjection.{u + 1}.hom χ ⟶ Z}
    (hq : IsBicartesianFibration q)
    (hm : m ≫ q = pullback.snd ambientUniversalProjection.{u + 1}.hom χ)
    (hc : ∀ a, IsCartesianEdge (pullback.snd ambientUniversalProjection.{u + 1}.hom χ) a →
      IsCartesianEdge q (a ≫ m))

include hq hm hc in
private theorem rowCharts (he : SimplicialMap.IsCategoricalEquivalence m)
    (k : Fin 2) (f : pullback q (row e k) ⟶ Δ[1]) (hf : IsCartesianFibration f)
    (w : f = pullback.snd q (row e k)) :
    ∃ d : ∀ i, modelAt χ (node e k i) ⟶ correspondenceFiber f i,
      (∀ i, categoricalEquivalences (d i)) ∧
      (∀ i, d i ≫ intoTotal q e k f i = modelIn χ (node e k i) ≫ m) ∧
      AreHomotopic (d 1 ≫ (rightTransport f hf).choose) (readLeg χ (row e k) ≫ d 0) := by
  choose d hd hw using fun i ↦ actualCorner χ hq.1 hm he _ (rowPoint q e k f w i)
  have pb : IsPullback (pullback.fst q (row e k)) f q (row e k) := by
    rw [w]
    exact IsPullback.of_hasPullback _ _
  refine ⟨d, hd, hw, actualLeg χ hq.1 hm hc (row e k) (strictIntervalCorrespondence f)
    pb (rowPoint q e k f w 0) (rowPoint q e k f w 1) ?_ ?_
      (rightTransport f hf).choose_spec (hw 0) (hw 1)⟩ <;>
    simp only [sourceInclusion, targetInclusion, strictIntervalCorrespondence,
      Category.id_comp, intoTotal, pt]

include hq hm hc in
private theorem columnCharts
    (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
    (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
    (hv : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H))
    (i : Fin 2) :
    let P := transport q e H h
    let f := pullback.snd q (row e 1)
    ∀ (a : modelAt χ (node e 0 i) ⟶ correspondenceFiber (P ≫ f) i)
      (c : modelAt χ (node e 1 i) ⟶ correspondenceFiber f i),
      a ≫ intoTotal q e 0 (P ≫ f) i = modelIn χ (node e 0 i) ≫ m →
      c ≫ intoTotal q e 1 f i = modelIn χ (node e 1 i) ≫ m →
      AreHomotopic (c ≫ (verticalAdjunction q e hq H h h₀ hv i).1)
        (readLeg χ (timeSide e i) ≫ a) := by
  intro P f a c ha hd
  let b := timeSide e i
  have pa := rowPoint q e 0 (P ≫ f) (transport_proj q e H h) i
  have pc := rowPoint q e 1 f rfl i
  have ep (r : Fin 2) : pt r ≫ b = edgeEndpointPoint b r :=
    SSet.const_comp (stdSimplex.obj₀Equiv.symm r) b
  have p₀ : IsPullback (intoTotal q e 0 (P ≫ f) i) (pullback.snd (P ≫ f) (pt i)) q
      (pt 0 ≫ b) := by rw [ep]; exact pa
  have p₁ : IsPullback (intoTotal q e 1 f i) (pullback.snd f (pt i)) q
      (pt 1 ≫ b) := by rw [ep]; exact pc
  let j := (columnEnd 0 p₀).choose
  let k := (columnEnd 1 p₁).choose
  let M : IntervalCorrespondence (correspondenceFiber (P ≫ f) i) (correspondenceFiber f i) :=
    ⟨_, pullback.snd q b, j.hom, k.hom, categoricalEquivalences.of_isIso _,
      categoricalEquivalences.of_isIso _⟩
  let : IsIso M.source := inferInstanceAs (IsIso j.hom)
  have hp : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q b) hq.1
  have hr : M.IsAssociatedRight (verticalAdjunction q e hq H h h₀ hv i).1 :=
    (M.exists_isAssociatedRight_of_isIso_source hp).choose_spec
  exact actualLeg χ hq.1 hm hc b M (IsPullback.of_hasPullback q b) pa pc
    ((Category.assoc _ _ _).trans (columnEnd 0 p₀).choose_spec)
    ((Category.assoc _ _ _).trans (columnEnd 1 p₁).choose_spec) hr ha hd
end

/-- HTT p. 625, on the actual correspondence used by EtaleTransportSquare.
The equivalences go from the lifted classifier values to the actual fibers.
In the order p', q', q, p the functors are α*, bₘ*, bₙ*, (Tα)*.
Both paths start at d 1 and end at d' 0. No replacement commutativity
isomorphism is chosen here. -/
private theorem transportCorners
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (hclass : IsCartesianClassifiedBy q (inverseImages X))
    (e : Δ[1] ⟶ Base.{u + 2})
    (he : IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι))))
    (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
    (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
    (hc : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H)) :
    let P := transport q e H h
    let f := pullback.snd q (row e 1)
    let hf : IsCartesianFibration f :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
    let hf' : IsCartesianFibration (P ≫ f) := by
      unfold P f
      rw [transport_proj]
      exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
    let a := verticalAdjunction q e hq H h h₀ hc
    let R := rightTransport f hf
    let R' := rightTransport (P ≫ f) hf'
    let χ := inverseImages X
    IsPushoutSquare (reverseShift (shiftOpSquare X e)) ∧
    reverseShift (shiftOpSquare X e) ≫ LTop.ι =
      reverseShift (C := catInfinity.{u + 1}) (square e ≫ χ ≫ catInfinity.oppositeIso.inv) ∧
    (∀ l, ReadsShiftEdge X e l) ∧
    ∃ (d : ∀ i, modelAt χ (node e 1 i) ⟶ correspondenceFiber f i)
      (d' : ∀ i, modelAt χ (node e 0 i) ⟶ correspondenceFiber (P ≫ f) i),
      (∀ i, categoricalEquivalences (d i)) ∧ (∀ i, categoricalEquivalences (d' i)) ∧
      AreHomotopic (d 1 ≫ R.choose) (readLeg χ (row e 1) ≫ d 0) ∧
      (∀ i, AreHomotopic (d i ≫ (a i).1) (readLeg χ (timeSide e i) ≫ d' i)) ∧
      AreHomotopic (d' 1 ≫ R'.choose) (readLeg χ (row e 0) ≫ d' 0) := by
  intro P f hf hf' a R R' χ
  have hχ := hclass.classifiesLargeCartesianFibration
  obtain ⟨m, hm, hcart, hme⟩ := hχ.2.symm hq.1
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ χ)
      isCartesianFibration_ambientUniversalProjection)
  obtain ⟨d, hd, wd, hr⟩ := rowCharts q e χ hq hm hcart hme 1 f hf rfl
  obtain ⟨d', hd', wd', hr'⟩ := rowCharts q e χ hq hm hcart hme 0 (P ≫ f) hf'
    (transport_proj q e H h)
  exact ⟨shiftPushout X e he, shiftPushout_classifier X e, shiftModelEdge X e,
    d, d', hd, hd', hr, fun i ↦ columnCharts q e χ hq hm hcart H h h₀ hc i
      (d' i) (d i) (wd' i) (wd i), hr'⟩

end
end HigherToposTheory.ShiftSection
