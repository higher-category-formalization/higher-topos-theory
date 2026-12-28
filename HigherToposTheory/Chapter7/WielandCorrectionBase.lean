module
public import HigherToposTheory.Chapter7.WielandStageRead
import all HigherToposTheory.Chapter7.WielandResolutionTower
public import HigherToposTheory.Chapter7.WielandStageCoordinates
public import HigherToposTheory.Chapter7.WielandRelativeAttachment
public import HigherToposTheory.Chapter7.WielandRelativeLoopSum
public import HigherToposTheory.Chapter7.WielandRelativeSidesPoint
public import HigherToposTheory.Chapter7.WielandEMPositive
public import HigherToposTheory.Chapter7.WielandLoopReflection
public import HigherToposTheory.Chapter7.WielandCylinderAdd
/-!
# Corrected coordinates on the mapping fiber

Compare contractions modulo pullback from the base and realize every such
change. The degree-zero example detects a genuine dependence on the choice.
-/

public section
open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
namespace HigherToposTheory.WielandTower.AdditiveAttachment
open WielandUnstableSquares WielandUnstableSquares.TensorResolution SimplicialEilenbergMacLane
variable {X Y V : SSet.{0}} {m : ℕ}

/-- A specific contraction, keeping the cylinder lost by existential elimination. -/
@[expose] def Contracts (x : X _⦋0⦌) (a : X ⟶ EM m) (K : X ⊗ Δ[1] ⟶ EM m) : Prop :=
  ι₀ ≫ K = a ∧ ι₁ ≫ K = emZero m ∧
    lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ≫ K = emZero m

variable (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
local notation "P" => fiberProj f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf
local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)

/-- A null upper coordinate admits a contraction on the base whose pullback
agrees with evaluation on the entire mapping fiber, relative to all sides. -/
theorem compare_null_eval (g : Y ⟶ EM (m+1))
    (h : RelCylinder (.ofSimplex y) (emZero _) g) :
    ∃ L, Contracts x (f ≫ g) L ∧
      RelCylinder (loopSides v) (fiberEval f y ≫ g) (P ▷ Δ[1] ≫ L) := by
  obtain ⟨u, hu, rfl⟩ := (relCylinder_emZero_succ_iff _ _).mp h
  have hy : (SSet.const y : Δ[1] ⟶ Y) ≫ u = coZero m := by
    rw [Subcomplex.ofSimplex_ι] at hu
    exact congrArg ((SSet.const ⟨y, Subcomplex.mem_ofSimplex_obj y⟩ :
      Δ[1] ⟶ Subcomplex.ofSimplex y) ≫ ·) hu
  have hx : (Subcomplex.ofSimplex x).ι ≫ f ≫ u = coZero m := by
    rw [Subcomplex.ofSimplex_ι, ← Category.assoc, const_comp, hf]
    exact congrArg ((SSet.const (stdSimplex.obj₀Equiv.symm 0) :
      (Subcomplex.ofSimplex x : SSet) ⟶ Δ[1]) ≫ ·) hy
  obtain ⟨W, w₀, w₁, wx⟩ := (relCylinder_ofSimplex_iff x _ _).mp
    (relCylinder_cochains (.ofSimplex x) (f ≫ u) (coZero _) hx)
  have wz : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ≫ W = coZero m := by
    rw [wx]
    change SSet.const (u.app _ (f.app _ x)) = _
    rw [hf]
    rw [← const_comp]
    exact hy
  refine ⟨W ≫ coboundaryToCocycles (ZMod 2) m, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← Category.assoc, w₀, Category.assoc]
  · rw [← Category.assoc, w₁, coZero_comp_coboundary]
  · rw [← Category.assoc, wz, coZero_comp_coboundary]
  · rw [← Category.assoc, ← Category.assoc]
    apply RelCylinder.postcomp
    apply relCylinder_cochains
    refine (loopSides_eq_iff v _ _).2 ⟨?_, ?_, ?_⟩
    · rw [ι₀_fiberEval_assoc, ι₀_comp_assoc, w₀]
    · rw [ι₁_fiberEval_assoc, ι₁_comp_assoc, w₁]
      exact congrArg ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : F ⟶ Δ[1]) ≫ ·) hy
    · rw [fiberPoint_fiberEval_assoc, hy, lift_whiskerRight_assoc,
        const_comp, fiberProj_fiberPoint, wz]

/-- The loop of a null coordinate corrected using any contraction comes
from a pointed cocycle on the base. Its representative measures the
difference between that contraction and the primitive-induced one. -/
theorem corrected_from_base (g : Y ⟶ EM (m+1))
    (h : RelCylinder (.ofSimplex y) (emZero _) g)
    (K : X ⊗ Δ[1] ⟶ EM (m+1)) (hk : Contracts x (f ≫ g) K) :
    ∃ b : X ⟶ EM m, b.app _ x = zeroVertex (ZMod 2) m ∧
      RelCylinder (loopSides v) (emAdd (fiberEval f y ≫ g) (P ▷ Δ[1] ≫ K))
        (loopCoboundary (P ≫ b)) := by
  obtain ⟨L, hl, he⟩ := compare_null_eval f x y hf g h
  have hb : IsLoopAt x (zeroVertex (ZMod 2) (m+1)) (emAdd L K) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [comp_emAdd, hl.1, hk.1, emAdd_self]; rfl
    · rw [comp_emAdd, hl.2.1, hk.2.1, emAdd_self]; rfl
    · rw [comp_emAdd, hl.2.2, hk.2.2, emAdd_self]; rfl
  obtain ⟨b, hbx, hloop⟩ := exists_loopCoboundary x _ hb
  have hi := hloop.precomp_loopSides P (fiberProj_fiberPoint f x y hf)
  rw [comp_loopCoboundary, comp_emAdd] at hi
  exact ⟨b, hbx, (he.emAdd (.refl _ _)).trans_kan hi⟩

/-- The actual desuspension of a corrected loop. The contraction may
depend on the coordinate and need not preserve addition. -/
@[expose] def Corrected (g : Y ⟶ EM (m+1)) (c : F ⟶ EM m) : Prop :=
  c.app _ v = zeroVertex (ZMod 2) m ∧
  ∃ K, Contracts x (f ≫ g) K ∧
    RelCylinder (loopSides v) (emAdd (fiberEval f y ≫ g) (P ▷ Δ[1] ≫ K))
      (loopCoboundary c)

/-- A pointed null composite gives a corrected coordinate with its relative action. -/
theorem exists_corrected (g : Y ⟶ EM (m+1))
    (hg : g.app _ y = zeroVertex (ZMod 2) (m+1))
    (h : RelCylinder (.ofSimplex x) (f ≫ g) (emZero _)) :
    ∃ c, Corrected f x y hf g c ∧ RelativeAction f x y hf (m+1) g c := by
  obtain ⟨K, h₀, h₁, hx⟩ := (relCylinder_ofSimplex_iff x _ _).mp h
  change _ = SSet.const (g.app _ (f.app _ x)) at hx
  rw [hf, hg] at hx
  let H := emAdd (fiberEval f y ≫ g) (P ▷ Δ[1] ≫ K)
  have hH : IsLoopAt v (zeroVertex (ZMod 2) (m+1)) H := by
    unfold H
    refine ⟨?_, ?_, ?_⟩
    · rw [comp_emAdd, ι₀_fiberEval_assoc, ι₀_comp_assoc, h₀, emAdd_self]; rfl
    · rw [comp_emAdd, ι₁_fiberEval_assoc, const_comp, hg, ι₁_comp_assoc, h₁,
        comp_emZero, emAdd_emZero]
    · rw [comp_emAdd, fiberPoint_fiberEval_assoc, const_comp, hg,
        lift_whiskerRight_assoc, const_comp, fiberProj_fiberPoint, hx, emAdd_self]; rfl
  obtain ⟨c, hc, hd⟩ := exists_loopCoboundary v H hH
  refine ⟨c, ⟨hc, K, ⟨h₀, h₁, hx⟩, hd⟩,
    relativeAction_of_desuspends f x y hf g c hc H hd ?_⟩
  have e : (SSet.const x : loopFiber y ⟶ X) ▷ Δ[1] =
      snd _ _ ≫ lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) := by
    ext <;> simp
  unfold H
  rw [comp_emAdd, loopInclusion_fiberEval_assoc, ← Category.assoc,
    ← comp_whiskerRight, loopInclusion_proj, e, Category.assoc, hx, comp_const]
  exact emAdd_emZero _

private lemma interchange (a b c d : V ⟶ EM m) :
    emAdd (emAdd a b) (emAdd c d) = emAdd (emAdd a c) (emAdd b d) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun z =>
    Subtype.ext (Subtype.ext ?_))
  simp only [emAdd_app_val]
  exact add_add_add_comm _ _ _ _

variable {f x y hf}
theorem Corrected.add {g g' : Y ⟶ EM (m+1)} {c c' : F ⟶ EM m}
    (a : Corrected f x y hf g c) (b : Corrected f x y hf g' c') :
    Corrected f x y hf (emAdd g g') (emAdd c c') := by
  obtain ⟨ha, K, hk, h⟩ := a
  obtain ⟨hb, L, hl, i⟩ := b
  refine ⟨emAdd_point ha hb, emAdd K L, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [comp_emAdd, hk.1, hl.1, comp_emAdd]
  · rw [comp_emAdd, hk.2.1, hl.2.1, emAdd_self]
  · rw [comp_emAdd, hk.2.2, hl.2.2, emAdd_self]
  · have hs := relative_loopCoboundary_add (.ofSimplex v) c c'
      (by rw [Subcomplex.ofSimplex_ι, const_comp, ha]; rfl)
      (by rw [Subcomplex.ofSimplex_ι, const_comp, hb]; rfl)
    rw [relativeSides_ofSimplex] at hs
    rw [comp_emAdd, comp_emAdd, interchange]
    exact (h.emAdd i).trans_kan hs.symm_kan

/-- The class of a corrected coordinate with null input is a pullback. -/
theorem Corrected.pullback {g : Y ⟶ EM (m+1)} {c : F ⟶ EM m}
    (a : Corrected f x y hf g c) (hg : g.app _ y = zeroVertex (ZMod 2) (m+1))
    (h : pointRep y g hg = 0) :
    ∃ b : X ⟶ EM m, ∃ hb : b.app _ x = zeroVertex (ZMod 2) m,
      pointRep v c a.1 = pointRep v (P ≫ b)
        ((congrArg (b.app _) (fiberProj_fiberPoint f x y hf)).trans hb) := by
  obtain ⟨K, hk, hc⟩ := a.2
  obtain ⟨b, hb, hi⟩ := corrected_from_base f x y hf g
    ((pointRep_eq_zero_iff y g hg).mp h).symm_kan K hk
  have hp := (congrArg (b.app _) (fiberProj_fiberPoint f x y hf)).trans hb
  have he := relCylinder_of_loopCoboundary v c (P ≫ b) a.1 hp (hc.symm_trans_kan hi)
  obtain ⟨e⟩ := (RelCylinder.iff_homotopy
    (RelativeMorphism.ofSimplex₀ c v _ a.1)
    (RelativeMorphism.ofSimplex₀ (P ≫ b) v _ hp)).mp he
  exact ⟨b, hb, e.eq⟩

/-- The entire additivity defect on the total space is the pullback of
a base class. Vanishing is required only after pulling it back. -/
theorem attachment_defect {g₀ g₁ g₂ : Y ⟶ EM (m+1)} {c₀ c₁ c₂ : F ⟶ EM m}
    (a₀ : Corrected f x y hf g₀ c₀) (a₁ : Corrected f x y hf g₁ c₁)
    (a₂ : Corrected f x y hf g₂ c₂)
    (h₀ : g₀.app _ y = zeroVertex (ZMod 2) (m+1))
    (h₁ : g₁.app _ y = zeroVertex (ZMod 2) (m+1))
    (h₂ : g₂.app _ y = zeroVertex (ZMod 2) (m+1))
    (h : pointRep y g₀ h₀ = pointRep y g₁ h₁ + pointRep y g₂ h₂) :
    ∃ b : X ⟶ EM m, ∃ hb : b.app _ x = zeroVertex (ZMod 2) m,
      pointRep v c₀ a₀.1 - (pointRep v c₁ a₁.1 + pointRep v c₂ a₂.1) =
        pointRep v (P ≫ b) ((congrArg (b.app _) (fiberProj_fiberPoint f x y hf)).trans hb) ∧
      (pointRep v c₀ a₀.1 = pointRep v c₁ a₁.1 + pointRep v c₂ a₂.1 ↔
        RelCylinder (.ofSimplex v) (P ≫ b) (emZero _)) := by
  obtain ⟨b, hb, he⟩ := (a₀.add (a₁.add a₂)).pullback
    (emAdd_point h₀ (emAdd_point h₁ h₂)) (by
      rw [pointRep_add _ _ h₀ _ (emAdd_point h₁ h₂), pointRep_add _ _ h₁ _ h₂]
      exact sub_eq_zero.mpr h)
  rw [pointRep_add _ _ a₀.1 _ (a₁.add a₂).1, pointRep_add _ _ a₁.1 _ a₂.1] at he
  refine ⟨b, hb, he, ?_⟩
  rw [← pointRep_eq_zero_iff v (P ≫ b) ((congrArg (b.app _) (fiberProj_fiberPoint f x y hf)).trans hb),
    ← he]
  exact (sub_eq_zero (a := pointRep v c₀ a₀.1) (b := pointRep v c₁ a₁.1 + pointRep v c₂ a₂.1)).symm

/-- Any base cocycle can occur as the correction for a zero input. -/
theorem correction_zero (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (b : X ⟶ EM m) (hb : b.app _ x = zeroVertex (ZMod 2) m) :
    Corrected f x y hf (emZero (m+1)) (fiberProj f y (pathStart Y) (pathEnd Y) ≫ b) := by
  refine ⟨(congrArg (b.app _) (fiberProj_fiberPoint f x y hf)).trans hb, loopCoboundary b,
    isLoopAt_loopCoboundary x b hb, ?_⟩
  rw [comp_emZero, emZero_emAdd, comp_loopCoboundary]
  exact .refl _ _

/-- Changing the contraction allows an arbitrary pullback summand. -/
theorem Corrected.change {g : Y ⟶ EM (m+1)} {c : F ⟶ EM m}
    (a : Corrected f x y hf g c) (b : X ⟶ EM m) (hb : b.app _ x = zeroVertex (ZMod 2) m) :
    Corrected f x y hf g (emAdd c (P ≫ b)) := by
  have h := a.add (correction_zero f x y hf b hb)
  rwa [emAdd_emZero] at h

section
variable (M : UnstableModule) (s t : ℕ)
local notation "U" => syzygy M (s+1)
local notation "D" => generatorDegree M (s+1) (s+t)

/-- Test the actual additivity equation of StageCompatible, including the
degree-zero output when the label lies exactly at the shift. -/
theorem stage_attachment_defect (q : F ⟶ gem D) (hq : q.app _ v = gemPoint _)
    (k : ℕ) (hk : s+t ≤ k) (a b : (U).grade k)
    (g : (U).grade k → (Y ⟶ EM (k - (s+t) + 1)))
    (hg : ∀ z, (g z).app _ y = zeroVertex (ZMod 2) _)
    (hc : ∀ z, Corrected f x y hf (g z) (cast (congrArg (fun n => F ⟶ EM n)
      (generatorDegree_apply M (s+1) (s+t) ⟨k,z⟩)) (q ≫ gemProjection D ⟨k,z⟩)))
    (h : pointRep y (g (a+b)) (hg _) = pointRep y (g a) (hg _) + pointRep y (g b) (hg _)) :
    ∃ w : X ⟶ EM (k - (s+t)), w.app _ x = zeroVertex (ZMod 2) _ ∧
      (stageCoord M s t v q hq k (a+b) = stageCoord M s t v q hq k a +
        stageCoord M s t v q hq k b ↔ RelCylinder (.ofSimplex v) (P ≫ w) (emZero _)) := by
  obtain ⟨w, hw, _, he⟩ := attachment_defect (hc (a+b)) (hc a) (hc b) (hg _) (hg _) (hg _) h
  refine ⟨w, hw, Iff.trans ?_ he⟩
  have eval (z : (U).grade k) (hz : s+t ≤ k) :
      stageCoord M s t v q hq k z hz =
        pointRep v (q ≫ gemProjection D ⟨k,z⟩) (hc z).1 :=
    stageCoord_apply M s t v q hq k z hz
  constructor
  · intro e
    exact (eval _ hk).symm.trans ((congrFun e hk).trans (congrArg₂ (· + ·) (eval a hk) (eval b hk)))
  · intro e
    funext hz
    exact (eval _ hz).trans (e.trans (congrArg₂ (· + ·) (eval _ hz).symm (eval _ hz).symm))
end

open ClassifyingSteenrod

/-- The zero upper coordinate can produce a nonzero class. The base
projection splits, and the degree-zero identity sees both components. -/
theorem moving_correction :
    let z := zeroVertex (ZMod 2) 0
    let p : EM 0 ⟶ EM 0 := emZero 0
    let r := fiberProj p z (pathStart _) (pathEnd _)
    Corrected p z z rfl (emZero 1) r ∧
      ¬ RelCylinder (.ofSimplex (fiberPoint p z z rfl)) r (emZero 0) := by
  intro z p r
  refine ⟨correction_zero p z z rfl (𝟙 _) rfl, ?_⟩
  intro h
  have e := (relCylinder_em_zero_iff _ _ _).mp h
  let j := fiberLift p z (pathStart _) (pathEnd _) (barCocycle2 0)
    (SSet.const (constantPath z))
    (by rw [const_comp, pathStart_constantPath]; rfl)
    (by rw [const_comp, pathEnd_constantPath])
  have he : barCocycle2 0 = emZero 0 := congrArg (j ≫ ·) e
  apply barCocycle2_class_ne_zero 0
  exact congrArg (fun g => (Quotient.mk _ g : SimplicialSteenrod.Mod2Cohomology B2 0)) he

end HigherToposTheory.WielandTower.AdditiveAttachment
