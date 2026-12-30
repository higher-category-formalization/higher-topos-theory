module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftMateClient
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter3.CocartesianSliceExponentials

/-!
HTT 6.3.5.13 (b″), p. 625. Terminal shift and mate orientation following
Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v
namespace HigherToposTheory.ShiftSection
open PointwiseKanExtension BicartesianDualClassification ProperGeometricMorphisms
open IntervalCorrespondence
noncomputable section

section
variable {M' M : SSet.{v}} (P : M' ⟶ M) (f : M ⟶ Δ[1])
    (hf : IsCartesianFibration f) (hf' : IsCartesianFibration (P ≫ f))
    {r : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    {r' : correspondenceFiber (P ≫ f) 1 ⟶ correspondenceFiber (P ≫ f) 0}
    (hr : (strictIntervalCorrespondence f).IsAssociatedRight r)
    (hr' : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedRight r')

private abbrev VerticalRight (i : Fin 2) :=
  correspondenceFiber f i ⟶ correspondenceFiber (P ≫ f) i

variable {b₀ : VerticalRight P f 0} {b₁ : VerticalRight P f 1}
    (a₀ : mapHomotopyCategory (correspondenceFiberMap P f 0) ⊣ mapHomotopyCategory b₀)
    (a₁ : mapHomotopyCategory (correspondenceFiberMap P f 1) ⊣ mapHomotopyCategory b₁)

/-- Transpose the actual comparison along the two columns. The direction
is first b_m^* then (Tα)^* to first α^* then b_n^*. -/
private def transportCell :
    mapHomotopyCategory b₁ ⋙ mapHomotopyCategory r' ⟶
      mapHomotopyCategory r ⋙ mapHomotopyCategory b₀ :=
  mateEquiv a₁ a₀ (TwoSquare.mk _ _ _ _ (correspondenceMate P f hf hf' hr hr'))

private theorem iso_of_transportSquare
    (hw : IsIso (transportCell P f hf hf' hr hr' a₀ a₁))
    (hs : IsLeftAdjointableSquare (p' := r) (q' := b₁) (p := r') (q := b₀)
      (asIso (transportCell P f hf hf' hr hr' a₀ a₁))) :
    IsIso (correspondenceMate P f hf hf' hr hr') := by
  have h := (isLeftAdjointable_iff_isIso_pushPullTransform a₀ a₁ _).1 hs
  rw [pushPullTransform_eq_mateEquiv_symm] at h
  simpa only [asIso_hom, transportCell, TwoSquare.mk, Equiv.symm_apply_apply] using h

end

private abbrev pt (i : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

section
variable {Z S C D : SSet.{v}} {q : Z ⟶ S} {b : Δ[1] ⟶ S}

private theorem columnEnd (i : Fin 2) {s : C ⟶ Z} {t : C ⟶ Δ[0]}
    (hs : IsPullback s t q (pt i ≫ b)) :
    ∃ j : C ≅ correspondenceFiber (pullback.snd q b) i,
      j.hom ≫ pullback.fst _ (pt i) ≫ pullback.fst q b = s := by
  have h := (IsPullback.of_hasPullback (pullback.snd q b) (pt i)).paste_horiz
    (IsPullback.of_hasPullback q b)
  refine ⟨hs.isoPullback ≪≫ h.isoPullback.symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, IsPullback.isoPullback_inv_fst,
    IsPullback.isoPullback_hom_fst]

/-- Read a coCartesian cylinder between the two specified fibers as a left
adjoint. Both endpoint identifications keep the original projection to Z. -/
private def columnAdjunction (hq : IsBicartesianFibration q)
    {s : C ⟶ Z} {t : C ⟶ Δ[0]} {s' : D ⟶ Z} {t' : D ⟶ Δ[0]}
    (hs : IsPullback s t q (pt 0 ≫ b)) (hs' : IsPullback s' t' q (pt 1 ≫ b))
    (F : C ⟶ D) (K : C ⊗ Δ[1] ⟶ Z)
    (hk : K ≫ q = snd C Δ[1] ≫ b)
    (h₀ : intervalFace C 0 ≫ K = s) (h₁ : intervalFace C 1 ≫ K = F ≫ s')
    (hc : ∀ x : C _⦋0⦌, IsCocartesianEdge q (intervalEdge x ≫ K)) :
    Σ G : D ⟶ C, mapHomotopyCategory F ⊣ mapHomotopyCategory G := by
  let j := (columnEnd 0 hs).choose
  let k := (columnEnd 1 hs').choose
  have hj := (columnEnd 0 hs).choose_spec
  have hk' := (columnEnd 1 hs').choose_spec
  let M : IntervalCorrespondence C D := ⟨_, pullback.snd q b, j.hom, k.hom,
    SSet.categoricalEquivalences.of_isIso _, SSet.categoricalEquivalences.of_isIso _⟩
  have pb := IsPullback.of_hasPullback q b
  have hm : IsCartesianFibration M.projection := isCartesianFibration_of_isPullback pb hq.1
  let : IsIso M.source := inferInstanceAs (IsIso j.hom)
  let : IsIso M.target := inferInstanceAs (IsIso k.hom)
  let : InnerFibration M.projection := hm.innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  let R := M.exists_isAssociatedRight_of_isIso_source hm
  let L := pullback.lift K (snd C Δ[1]) hk
  let A : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion) := by
    refine ⟨L, pullback.lift_snd _ _ _, ?_, ?_⟩
    · change _ = j.hom ≫ pullback.fst (pullback.snd q b) (pt 0)
      apply pullback.hom_ext
      · rw [Category.assoc, show L ≫ pullback.fst q b = K from pullback.lift_fst _ _ _,
          h₀, Category.assoc, hj]
      · rw [Category.assoc, show L ≫ pullback.snd q b = _ from pullback.lift_snd _ _ _,
          intervalFace, lift_snd, Category.assoc, pullback.condition, SSet.comp_const,
          SSet.comp_const]
    · change _ = F ≫ k.hom ≫ pullback.fst (pullback.snd q b) (pt 1)
      apply pullback.hom_ext
      · rw [Category.assoc, show L ≫ pullback.fst q b = K from pullback.lift_fst _ _ _,
          h₁, Category.assoc, Category.assoc, hk']
      · rw [Category.assoc, show L ≫ pullback.snd q b = _ from pullback.lift_snd _ _ _,
          intervalFace, lift_snd, Category.assoc, Category.assoc, pullback.condition,
          SSet.comp_const, SSet.comp_const, SSet.comp_const]
  have hA : ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (intervalEdge x ≫ A.hom) := by
    intro x
    apply (CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hq.2 pb
      (intervalEdge x ≫ L)).2
    rw [Category.assoc, show L ≫ pullback.fst q b = K from pullback.lift_fst _ _ _]
    exact hc x
  exact ⟨R.choose, homotopyAdjunction A hA R.choose_spec.choose R.choose_spec.choose_spec⟩
end

section
variable {Z : SSet.{v}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{v})

private abbrev column (i : Fin 2) :=
  lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ square e

private theorem corner (i k : Fin 2) : pt i ≫ row e k = pt k ≫ column e i := by
  unfold row column
  rw [← Category.assoc, ← Category.assoc (pt k)]
  congr 1

/-- Restrict H to column i. Its time-one map is the restriction of P on
this fiber, so the resulting adjunction uses exactly the given left transport. -/
private def verticalAdjunction (hq : IsBicartesianFibration q)
    (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
    (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
    (hc : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H))
    (i : Fin 2) :
    let P := transport q e H h
    let f := pullback.snd q (row e 1)
    Σ G : VerticalRight P f i,
      mapHomotopyCategory (correspondenceFiberMap P f i) ⊣ mapHomotopyCategory G := by
  intro P f
  have pe : P ≫ f = proj q e := transport_proj q e H h
  have pb : IsPullback (pullback.fst q (row e 0)) (P ≫ f) q (row e 0) := by
    rw [pe]
    exact IsPullback.of_hasPullback _ _
  have htop := (IsPullback.of_hasPullback (P ≫ f) (pt i)).paste_horiz pb
  have hbot := (IsPullback.of_hasPullback f (pt i)).paste_horiz
    (IsPullback.of_hasPullback q (row e 1))
  rw [corner] at htop hbot
  let A := correspondenceFiber (P ≫ f) i
  let j := pullback.fst (P ≫ f) (pt i)
  let a := lift (snd A Δ[1]) (fst A Δ[1] ≫ j)
  have face (k : Fin 2) : intervalFace A k ≫ a = j ≫ leftCylinderEndpoint k _ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [a, intervalFace, leftCylinderEndpoint]
  refine columnAdjunction hq htop hbot _ (a ≫ H) ?_ ?_ ?_ ?_
  · rw [Category.assoc, h, cylinder, column, ← Category.assoc, ← Category.assoc (snd A Δ[1])]
    congr 1
    have hj : j ≫ proj q e = pullback.snd (P ≫ f) (pt i) ≫ pt i :=
      (congrArg (j ≫ ·) pe.symm).trans pullback.condition
    apply CartesianMonoidalCategory.hom_ext <;> simp [a, hj, pt]
  · rw [← Category.assoc, face, Category.assoc, h₀]
  · rw [← Category.assoc, face, Category.assoc, ← Category.assoc (correspondenceFiberMap _ _ _),
      correspondenceFiberMap_fst, Category.assoc]
    exact congrArg (j ≫ ·) (pullback.lift_fst _ _ _).symm
  · intro x
    have he : intervalEdge x ≫ a = lift (𝟙 Δ[1]) (SSet.const (j.app _ x)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [a, intervalEdge, A, correspondenceFiber, pt]
    rw [← Category.assoc, he]
    exact hc _
end

/-- The geometric input for p. 625. The square has the two chosen vertical
right transports across the top and bottom and the unshifted and shifted
Cartesian transports down the sides. Its commutativity isomorphism must
have exactly the cell obtained from H as its forward transformation. -/
private def EtaleTransportSquare (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q) : Prop :=
  IsCartesianClassifiedBy q (inverseImages X) →
  ∀ e : Δ[1] ⟶ Base.{u + 2},
    IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι))) →
    ∀ (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
      (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
      (hc : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H)),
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
      let w := transportCell P f hf hf' R.choose_spec R'.choose_spec
        (a 0).2 (a 1).2
      ∃ hw : IsIso w, IsLeftAdjointableSquare (p' := R.choose) (p := R'.choose)
        (q' := (a 1).1) (q := (a 0).1) (asIso w)

private theorem comparisonOfTransportSquare
    {X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})}
    {Z : SSet.{u + 2}} {q : Z ⟶ Base} {hq : IsBicartesianFibration q}
    (hs : EtaleTransportSquare X q hq) : EtaleShiftComparison X q hq := by
  intro hclass e he H h h₀ hc
  obtain ⟨hw, ha⟩ := hs hclass e he H h h₀ hc
  exact iso_of_transportSquare _ _ _ _ _ _ _ _ hw ha

open AugmentedParallelPair

private theorem coequalizerOfTransportSquare
    (hs : ∀ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})),
      IsGroupoidObject (X ≫ rTopEt.{u}.ι) →
      ∀ {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q),
        EtaleTransportSquare X q hq)
    (hRes : ∀ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
      (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})),
      IsGeometricRealization (X ≫ rTopEt.{u}.ι) V → Nonempty (EtaleGroupoidResolution X V))
    {U : AugmentedParallelPair.index.{u + 2} ⟶ (rTop.{u} : SSet.{u + 2})}
    (hU : AugmentedParallelPair.IsCoequalizerDiagram U)
    (hEt : Subcomplex.range (nerveMap positiveInclusion.{u + 2} ≫ U) ≤ rTopEt.{u}) :
    SSet.yonedaEquiv (augmentationIndex.{u + 2} ≫ U) ∈ rTopEt.{u}.obj (op ⦋1⦌) :=
  coequalizerOfShiftMate (fun X hX {_} q hq ↦
    comparisonOfTransportSquare (hs X hX q hq)) hRes hU hEt

end
end HigherToposTheory.ShiftSection
