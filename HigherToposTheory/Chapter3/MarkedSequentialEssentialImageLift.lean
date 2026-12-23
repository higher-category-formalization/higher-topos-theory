module

public import HigherToposTheory.Chapter3.MarkedOriginalObjectModelData
public import HigherToposTheory.Chapter3.MarkedSequentialSliceMapGluing
public import HigherToposTheory.Chapter3.MarkedSharpSliceSuccessorLiftLocalized
import all HigherToposTheory.Chapter3.MarkedOriginalObjectModelData
import all HigherToposTheory.Chapter3.MarkedSequentialSliceMapGluing
import all HigherToposTheory.Chapter3.MarkedSharpSliceSuccessorLiftLocalized
import all HigherToposTheory.Chapter3.MarkedOriginalFibrantImage
import all HigherToposTheory.Chapter3.MarkedCanonicalCartesianPullbackPasting
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap
import all HigherToposTheory.Chapter3.MarkedSharpSliceAttachmentDetection
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet

universe u

namespace HigherToposTheory

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

private theorem localizedLift_after_pullback
    {A B : SSet.{u}} (i : A ⟶ B) [ModelCategory (MarkedSSetOver A)] [ModelCategory (MarkedSSetOver B)]
    (q : IsQuillenAdjunction (Over.mapPullbackAdj (sharp.map i)))
    {X Y Z : MarkedSSetOver B} [IsFibrant X] [IsFibrant Y] [IsFibrant Z]
    (a : X ⟶ Y) (b : Y ⟶ Z) (c : X ⟶ Z)
    (h : Q[MarkedSSetOver B].map a ≫ Q[MarkedSSetOver B].map b = Q[MarkedSSetOver B].map c) :
    Q[MarkedSSetOver A].map (sharpPullbackMap a i) ≫ Q[MarkedSSetOver A].map (sharpPullbackMap b i) =
      Q[MarkedSSetOver A].map (sharpPullbackMap c i) := by
  let Q := Q[MarkedSSetOver A]
  let P := markedCanonicalBaseChange_isQuillenAdjunction i q
  have hw := congrArg (fibrantLocalizedMap P) h
  rw [fibrantLocalizedMap_comp, fibrantLocalizedMap_map, fibrantLocalizedMap_map, fibrantLocalizedMap_map] at hw
  exact hw

private theorem exactLocalizedLift_match {C : Type*} [Category C] {W X Y Y' Z Z' : C}
    (eX : X ⟶ W) (eY : Y' ⟶ Y) (a : X ⟶ Y') (b : Y ⟶ Z) (d : Y' ⟶ Z')
    [Mono b] (p : Z' ⟶ Z) (f : X ⟶ Z') (g : W ⟶ Z) (k : W ⟶ Y)
    (hb : eY ≫ b = d ≫ p) (hf : a ≫ d = f) (hp : f ≫ p = eX ≫ g) (hk : k ≫ b = g) :
    a ≫ eY = eX ≫ k := by
  apply (cancel_mono b).1
  rw [Category.assoc, Category.assoc, hb, ← Category.assoc a, hf, hp, hk]

variable {E : ℕ ⥤ SSet.{u}} (c : Cocone E) (M : MarkedOriginalObjectModelData.{u})
  {X Y : MarkedSSetOver c.pt}
  (Z : ∀ n, MarkedSSetOver (E.obj n))
  (f : ∀ n, sequentialBaseStagePull c X n ⟶ Z n)
  (d : ∀ n, sequentialBaseStagePull c Y n ⟶ Z n)

private structure SequentialImageLiftStage (n : ℕ) where
  map : sequentialBaseStagePull c X n ⟶ sequentialBaseStagePull c Y n
  cartesianEquivalence : IsCartesianEquivalence map
  factor :
    letI := M.slice (E.obj n)
    Q[MarkedSSetOver (E.obj n)].map map ≫ Q[MarkedSSetOver (E.obj n)].map (d n) =
      Q[MarkedSSetOver (E.obj n)].map (f n)

private theorem nonempty_sequentialImageLiftStage (n : ℕ)
    (hY : letI := M.slice c.pt; IsFibrant Y)
    (hf : IsCartesianEquivalence (f n))
    (hd : letI := M.slice (E.obj n); trivialFibrations (MarkedSSetOver (E.obj n)) (d n)) :
    Nonempty (SequentialImageLiftStage c M Z f d n) := by
  let : ModelCategory (MarkedSSetOver (E.obj n)) := M.slice (E.obj n)
  let Q := Q[MarkedSSetOver (E.obj n)]
  let X' := sequentialBaseStagePull c X n
  let Y' := sequentialBaseStagePull c Y n
  let : IsCofibrant X' := M.slice_all_cofibrant _ X'
  let : IsFibrant Y' := M.pull_fibrant (sequentialBaseLeg c n) Y hY
  let : IsIso (Q.map (d n)) := Localization.inverts Q (weakEquivalences _) _ hd.2
  have hf' : WeakEquivalence (f n) := by
    apply (weakEquivalence_iff _).2
    rw [M.slice_weak _]
    exact hf
  let : IsIso (Q.map (f n)) := (weakEquivalence_iff_localization_isIso _).1 hf'
  let e := asIso (Q.map (f n)) ≪≫ (asIso (Q.map (d n))).symm
  obtain ⟨g, hg, he⟩ := exists_weakEquivalence_representingLocalizedIso e
  have hg' : IsCartesianEquivalence g := by
    change cartesianEquivalences (E.obj n) g
    exact M.slice_weak _ ▸ (weakEquivalence_iff _).1 hg
  refine ⟨⟨g, hg', ?_⟩⟩
  rw [he]
  change ((e ≪≫ asIso (Q.map (d n))).hom) = _
  simp only [e, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl, asIso_hom]
  rfl

private theorem nonempty_sequentialImageLiftSuccessor
    (n : ℕ) (a : SequentialImageLiftStage c M Z f d n)
    (t : sharpMappingPullback (Z (n + 1)) (sequentialBaseStep (E := E) n) ⟶ Z n)
    (hX : letI := M.slice c.pt; IsFibrant X) (hY : letI := M.slice c.pt; IsFibrant Y)
    (hZ : letI := M.slice (E.obj (n + 1)); IsFibrant (Z (n + 1)))
    (hmono : Mono (sequentialBaseStep (E := E) n))
    (hf : IsCartesianEquivalence (f (n + 1)))
    (hd : ∀ m, letI := M.slice (E.obj m); trivialFibrations (MarkedSSetOver (E.obj m)) (d m))
    (hp : (sequentialBaseStagePasting c X n).hom ≫
        sharpPullbackMap (f (n + 1)) (sequentialBaseStep (E := E) n) ≫ t = f n)
    (hq : (sequentialBaseStagePasting c Y n).hom ≫
        sharpPullbackMap (d (n + 1)) (sequentialBaseStep (E := E) n) ≫ t = d n) :
    ∃ b : SequentialImageLiftStage c M Z f d (n + 1),
      (sequentialBaseStagePasting c X n).hom ≫ sharpPullbackMap b.map (sequentialBaseStep (E := E) n) =
        a.map ≫ (sequentialBaseStagePasting c Y n).hom := by
  let (S : SSet.{u}) : ModelCategory (MarkedSSetOver S) := M.slice S
  let i := sequentialBaseStep (E := E) n
  let eX := sequentialBaseStagePasting c X n
  let eY := sequentialBaseStagePasting c Y n
  let Q := Q[MarkedSSetOver (E.obj n)]
  let Q' := Q[MarkedSSetOver (E.obj (n + 1))]
  let b := (nonempty_sequentialImageLiftStage c M Z f d (n + 1) hY hf (hd (n + 1))).some
  let : Mono i := hmono
  let : IsFibrant (sequentialBaseStagePull c X (n + 1)) := M.pull_fibrant (sequentialBaseLeg c (n + 1)) X hX
  let : IsFibrant (sequentialBaseStagePull c Y (n + 1)) := M.pull_fibrant (sequentialBaseLeg c (n + 1)) Y hY
  let : IsFibrant (sequentialBaseStagePull c Y n) := M.pull_fibrant (sequentialBaseLeg c n) Y hY
  let : IsFibrant (Z (n + 1)) := hZ
  let : IsIso (Q.map (d n)) := Localization.inverts Q (weakEquivalences _) _ (hd n).2
  have hpd : Q.map (sharpPullbackMap b.map i) ≫ Q.map (sharpPullbackMap (d (n + 1)) i) =
      Q.map (sharpPullbackMap (f (n + 1)) i) :=
    localizedLift_after_pullback i (M.pullQuillen i) _ _ _ b.factor
  have htY : eY.inv ≫ d n = sharpPullbackMap (d (n + 1)) i ≫ t :=
    (congrArg (eY.inv ≫ ·) hq).symm.trans (eY.inv_hom_id_assoc _)
  have htX : sharpPullbackMap (f (n + 1)) i ≫ t = eX.inv ≫ f n :=
    (eX.inv_hom_id_assoc _).symm.trans (congrArg (eX.inv ≫ ·) hp)
  have hMatch : Q.map (sharpPullbackMap b.map i ≫ eY.inv) = Q.map (eX.inv ≫ a.map) := by
    rw [Q.map_comp, Q.map_comp]
    apply exactLocalizedLift_match (b := Q.map (d n)) (p := Q.map t)
    · simpa only [Q.map_comp] using congrArg Q.map htY
    · exact hpd
    · simpa only [Q.map_comp] using congrArg Q.map htX
    · exact a.factor
  obtain ⟨k, hk, hkStrict, hkQ⟩ := exists_successor_compatibleCartesianMap_preservingLocalized i
    (M.slice_cofibrations _) (M.slice_cofibrations _) (M.slice_weak _) (M.slice_weak _)
    (M.slice_all_cofibrant _) (M.slice_all_cofibrant _)
    (M.slice_markedAnodyne (sequentialBaseStagePull c Y (n + 1)) inferInstance)
    eY.inv ((trivialFibrations (MarkedSSetOver (E.obj n))).of_isIso _) b.map b.cartesianEquivalence
    (eX.inv ≫ a.map) hMatch
  refine ⟨⟨k, hk, ?_⟩, ?_⟩
  · exact (congrArg (· ≫ Q'.map (d (n + 1))) hkQ).trans b.factor
  · have z := (eY.comp_inv_eq).1 hkStrict
    change eX.hom ≫ sharpPullbackMap k i = a.map ≫ eY.hom
    exact (congrArg (eX.hom ≫ ·) z).trans
      ((congrArg (eX.hom ≫ ·) (Category.assoc eX.inv a.map eY.hom)).trans
        (eX.hom_inv_id_assoc (a.map ≫ eY.hom)))

/-- The actual stage representatives can be chosen coherently,
with their prescribed localized factorizations through the original
image projections. -/
private theorem exists_cartesianEquivalence_of_sequentialImageLifts
    (hc : IsColimit c)
    (t : ∀ n, sharpMappingPullback (Z (n + 1)) (sequentialBaseStep (E := E) n) ⟶ Z n)
    (hX : letI := M.slice c.pt; IsFibrant X) (hY : letI := M.slice c.pt; IsFibrant Y)
    (hZ : ∀ n, letI := M.slice (E.obj n); IsFibrant (Z n))
    (hmono : ∀ n, Mono (sequentialBaseStep (E := E) n))
    (hf : ∀ n, IsCartesianEquivalence (f n))
    (hd : ∀ n, letI := M.slice (E.obj n); trivialFibrations (MarkedSSetOver (E.obj n)) (d n))
    (hp : ∀ n, (sequentialBaseStagePasting c X n).hom ≫
        sharpPullbackMap (f (n + 1)) (sequentialBaseStep (E := E) n) ≫ t n = f n)
    (hq : ∀ n, (sequentialBaseStagePasting c Y n).hom ≫
        sharpPullbackMap (d (n + 1)) (sequentialBaseStep (E := E) n) ≫ t n = d n) :
    ∃ k : X ⟶ Y, IsCartesianEquivalence k := by
  let first := (nonempty_sequentialImageLiftStage c M Z f d 0 hY (hf 0) (hd 0)).some
  let step (n : ℕ) (a : SequentialImageLiftStage c M Z f d n) :=
    nonempty_sequentialImageLiftSuccessor c M Z f d n a (t n) hX hY (hZ (n + 1))
      (hmono n) (hf (n + 1)) hd (hp n) (hq n)
  let F : ∀ n, SequentialImageLiftStage c M Z f d n := Nat.rec first (fun n a ↦ (step n a).choose)
  obtain ⟨k, hk, -⟩ := exists_cartesianEquivalence_of_sequentialPullbackMaps c hc hmono
    (fun n ↦ (F n).map) (fun n ↦ (F n).cartesianEquivalence) (fun n ↦ (step n (F n)).choose_spec)
  exact ⟨k, hk⟩

end
end HigherToposTheory
