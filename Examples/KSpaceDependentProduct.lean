import HigherToposTheory.Chapter7.KSpaceDependentProduct
import HigherToposTheory.Chapter7.CompactlyGeneratedBaseChange

/-!
# A concrete dependent product of k-spaces with a doubled point

Let `f : * → I = [0, 1]` be the inclusion of `0` and let `W = Bool` be the discrete two-point
space over `*`. The dependent product `Π_f W` of
`HigherToposTheory.KSpaceDependentProduct.piFunctor` is computed through its adjunction with
pullback:

* `sec false` and `sec true` are two sections `I → Π_f W` over `I`, transposed from the two
  points of `W` over the one-point fibre `f^* I`;
* they differ at `0` (`sec_ne`, `sec_zero_ne`) but agree at every `t ≠ 0` (`sec_eq_of_ne_zero`);
* the fibre over `t ≠ 0` is a single point: the empty partial map (`fibre_subsingleton`);
* so `Π_f W` is not weakly Hausdorff (`not_isWeakHausdorff_pi`), by the compact-domain
  equality test `CompactlyGeneratedBaseChange.eq_of_comp_puncturedIntervalIncl`;
* the counit over `0` evaluates the stored partial section (`counit_sec`).

The second part is the doubled-origin control: in `K/I` the pushout of the two inclusions
`I \ {0} → I` is the interval with two origins (`isPushout_doubled`), which is not weakly
Hausdorff (`not_isWeakHausdorff_doubled`). Pullback along `zero` preserves it
(`isPushout_pullback_doubled`); the pulled-back span has empty middle
(`isEmpty_pullback_U`) and the pulled-back pushout is the two-point fibre over `0`
(`pullback_doubled_points`).

This is why `piFunctor` cannot live in `CompactlyGeneratedWeakHausdorff`. It is the dependent
product counterpart of the punctured-interval obstruction in
`HigherToposTheory.CompactlyGeneratedBaseChange`.
-/

open CategoryTheory CategoryTheory.Limits unitInterval
open HigherToposTheory HigherToposTheory.KSpaceDependentProduct

namespace HigherToposTheory.Examples.KSpaceDependentProduct

noncomputable section

/-- The unit interval as a k-space. -/
abbrev KI : CompactlyGenerated.{0, 0} := CompactlyGenerated.of I

/-- The point as a k-space. -/
abbrev KPt : CompactlyGenerated.{0, 0} := CompactlyGenerated.of PUnit.{1}

/-- The discrete two-point space as a k-space. -/
abbrev KBool : CompactlyGenerated.{0, 0} := CompactlyGenerated.of Bool

/-- The endpoint `0 : * → I`. -/
def zero : KPt ⟶ KI := kHom ⟨fun _ => 0, continuous_const⟩

theorem hI : IsWeakHausdorff KI := isWeakHausdorff_of_t2 I

/-- The two-point space over the point. -/
def W : Over KPt := Over.mk (kHom ⟨fun _ => PUnit.unit, continuous_const⟩ : KBool ⟶ KPt)

/-- `I` over itself. -/
def baseI : Over KI := Over.mk (𝟙 KI)

/-- The point `0` of `I`, as a point of the total space of `baseI`. -/
def zeroI : baseI.left := (0 : I)

/-- The constant map `f^* I → W` with value `b`. -/
def leg (b : Bool) : (closedBaseChange hI zero).obj baseI ⟶ W :=
  Over.homMk (kHom (ContinuousMap.const _ b)) (kHom_ext fun _ => rfl)

/-- The section `I → Π_f W` transposed from `leg b`. -/
def sec (b : Bool) : baseI ⟶ (piFunctor hI zero).obj W :=
  piHomEquiv hI zero baseI W (leg b)

/-- The unique point of `f^* I`, over `0 ∈ I`. -/
def origin : closedPB hI zero (𝟙 KI) :=
  Subtype.mk ((PUnit.unit, (0 : I)) : PUnit × I) rfl

theorem leg_ne : leg false ≠ leg true := by
  intro h
  have := congrArg (fun g : (closedBaseChange hI zero).obj baseI ⟶ W => kMap g.left origin) h
  exact Bool.false_ne_true this

theorem sec_ne : sec false ≠ sec true := by
  intro h
  exact leg_ne ((piHomEquiv hI zero baseI W).injective h)

/-- The two sections differ at `0`. -/
theorem sec_zero_ne : kMap (sec false).left zeroI ≠ kMap (sec true).left zeroI := by
  intro h
  have h' := congrArg (fun p : piTotal hI zero W => toCM (kMap (piFn hI zero W) p) PUnit.unit) h
  have e0 := extendSection_in (leg false) PUnit.unit zeroI rfl
  have e1 := extendSection_in (leg true) PUnit.unit zeroI rfl
  exact Bool.false_ne_true (ClosedPartial.incl_injective (e0.symm.trans (h'.trans e1)))

/-- Every point of `Π_f W` over `t ≠ 0` stores the empty partial map. -/
theorem fn_eq_outside (p : piTotal hI zero W) (hp : kMap (piPr hI zero W) p ≠ 0) (a : PUnit) :
    toCM (kMap (piFn hI zero W) p) a = ClosedPartial.outside := by
  have h := piFn_spec hI zero W p a
  rw [lambda_out hI zero a _ (Ne.symm hp)] at h
  rcases ClosedPartial.cases_point (W := Bool) (toCM (kMap (piFn hI zero W) p) a) with
    ho | ⟨w, hw⟩
  · exact ho
  · rw [← hw] at h
    exact False.elim (ClosedPartial.incl_ne_outside _ h)

/-- The fibre of `Π_f W` over `t ≠ 0` has at most one point. -/
theorem fibre_subsingleton (p q : piTotal hI zero W)
    (hpq : kMap (piPr hI zero W) p = kMap (piPr hI zero W) q)
    (hp : kMap (piPr hI zero W) p ≠ 0) : p = q := by
  apply Subtype.ext
  apply Prod.ext hpq
  apply toCM_ext
  intro a
  exact (fn_eq_outside p hp a).trans (fn_eq_outside q (hpq ▸ hp) a).symm

/-- The two sections agree off `0`. -/
theorem sec_eq_of_ne_zero (t : I) (ht : t ≠ 0) :
    kMap (sec false).left t = kMap (sec true).left t :=
  fibre_subsingleton _ _ rfl ht

/-- The dependent product `Π_f W` is not weakly Hausdorff, although `I`, `*` and `W` are
compact Hausdorff. -/
theorem not_isWeakHausdorff_pi : ¬ IsWeakHausdorff ((piFunctor hI zero).obj W).left := by
  intro hX
  apply sec_ne
  apply Over.OverMorphism.ext
  apply kHom_ext
  have := CompactlyGeneratedBaseChange.eq_of_comp_puncturedIntervalIncl hX
    (f := kMap (sec false).left) (g := kMap (sec true).left)
    (ContinuousMap.ext fun t => sec_eq_of_ne_zero t.val t.property)
  exact fun t => congrArg (fun g => g t) this

/-- Over `0`, the counit evaluates the partial section stored in `sec b` at the point of `*`,
returning `b`. -/
theorem counit_sec (b : Bool) :
    ClosedPartial.incl
        (kMap ((explicitPiAdj hI zero).counit.app W).left
          (Subtype.mk ((PUnit.unit, kMap (sec b).left zeroI) : PUnit × piTotal hI zero W) rfl)) =
      ClosedPartial.incl b := by
  exact (explicitPiAdj_counit_apply _ _).trans (extendSection_in (leg b) PUnit.unit zeroI rfl)

/-! ### The doubled-origin pushout in `K/I`

Let `U = I \ {0}`. In `K/I` the pushout of the two inclusions `U → I` is the interval with a
doubled origin `Doubled = (I ⊔ I)/(inl t ∼ inr t for t ≠ 0)`, with its final topology. Its two
branches differ at `0`, so it is not weakly Hausdorff; in `CompactlyGeneratedWeakHausdorff`
the same pushout identifies the two origins (`CompactlyGeneratedBaseChange`). Since pullback
along `zero` is a left adjoint here, it carries this pushout to a pushout over the point, whose
legs are the empty pullback of `U` and the two points of the fibre of `Doubled` over `0`. -/

/-- The punctured interval `I \ {0}`. -/
abbrev Pos : Type := {t : I // t ≠ 0}

/-- The punctured interval as a k-space: an open subspace of a k-space. -/
abbrev KU : CompactlyGenerated.{0, 0} :=
  @CompactlyGenerated.of Pos _ (openSubtypeK (E := I) (isOpen_ne : IsOpen {t : I | t ≠ 0}))

/-- `U` over `I`. -/
def UOver : Over KI := Over.mk (kHom ⟨Subtype.val, continuous_subtype_val⟩ : KU ⟶ KI)

/-- The inclusion `U → I` over `I`. -/
def incl : UOver ⟶ baseI :=
  Over.homMk (kHom ⟨Subtype.val, continuous_subtype_val⟩) (kHom_ext fun _ => rfl)

/-- The gluing relation of the two copies of `I` along `U`. -/
inductive Glue : I ⊕ I → I ⊕ I → Prop
  | mk (t : I) (ht : t ≠ 0) : Glue (Sum.inl t) (Sum.inr t)

/-- The interval with a doubled origin. -/
abbrev Doubled : Type := Quot Glue

instance : UCompactlyGeneratedSpace.{0} Doubled :=
  uCompactlyGeneratedSpace_of_coinduced continuous_quot_mk rfl

/-- The doubled-origin interval as a k-space. -/
abbrev KD : CompactlyGenerated.{0, 0} := CompactlyGenerated.of Doubled

/-- The projection `Doubled → I`. -/
def dProj : KD ⟶ KI :=
  kHom ⟨Quot.lift (Sum.elim id id) (by rintro _ _ ⟨t, _⟩; rfl),
    continuous_quot_lift _ (continuous_id.sumElim continuous_id)⟩

/-- `Doubled` over `I`. -/
def DOver : Over KI := Over.mk dProj

/-- The left branch `I → Doubled`. -/
def branchL : baseI ⟶ DOver :=
  Over.homMk (kHom ⟨fun t => Quot.mk _ (Sum.inl t), continuous_quot_mk.comp continuous_inl⟩)
    (kHom_ext fun _ => rfl)

/-- The right branch `I → Doubled`. -/
def branchR : baseI ⟶ DOver :=
  Over.homMk (kHom ⟨fun t => Quot.mk _ (Sum.inr t), continuous_quot_mk.comp continuous_inr⟩)
    (kHom_ext fun _ => rfl)

theorem branch_condition : incl ≫ branchL = incl ≫ branchR :=
  Over.OverMorphism.ext (kHom_ext fun u => Quot.sound (Glue.mk u.val u.property))

/-- The two branches exhibit `Doubled` as the pushout of `I ← U → I` in `K/I`. -/
def doubledIsColimit : IsColimit (PushoutCocone.mk branchL branchR branch_condition) :=
  PushoutCocone.IsColimit.mk branch_condition
    (fun s => Over.homMk
      (kHom ⟨Quot.lift (Sum.elim (kMap s.inl.left) (kMap s.inr.left)) (by
          rintro _ _ ⟨t, ht⟩
          exact ConcreteCategory.congr_hom (congrArg Over.Hom.left s.condition)
            (show UOver.left from ⟨t, ht⟩)),
        continuous_quot_lift _ ((kMap s.inl.left).continuous.sumElim
          (kMap s.inr.left).continuous)⟩)
      (by
        apply kHom_ext
        rintro ⟨x | x⟩
        · exact ConcreteCategory.congr_hom (Over.w s.inl) x
        · exact ConcreteCategory.congr_hom (Over.w s.inr) x))
    (fun _ => Over.OverMorphism.ext (kHom_ext fun _ => rfl))
    (fun _ => Over.OverMorphism.ext (kHom_ext fun _ => rfl))
    (by
      intro s m h₁ h₂
      apply Over.OverMorphism.ext
      apply kHom_ext
      rintro ⟨x | x⟩
      · exact ConcreteCategory.congr_hom (congrArg Over.Hom.left h₁) x
      · exact ConcreteCategory.congr_hom (congrArg Over.Hom.left h₂) x)

theorem isPushout_doubled : IsPushout incl incl branchL branchR :=
  IsPushout.of_isColimit doubledIsColimit

/-- The two origins of `Doubled` are distinct. -/
theorem origins_ne :
    (Quot.mk Glue (Sum.inl 0) : Doubled) ≠ Quot.mk Glue (Sum.inr 0) := by
  classical
  intro h
  let g : I ⊕ I → Bool := Sum.elim (fun _ => true) (fun t => if t = 0 then false else true)
  have hg : ∀ a b, Glue a b → g a = g b := by
    rintro _ _ ⟨t, ht⟩
    simp [g, ht]
  have := congrArg (Quot.lift g hg) h
  simp [g] at this

theorem branchL_ne_branchR : branchL ≠ branchR := by
  intro h
  exact origins_ne (ConcreteCategory.congr_hom (congrArg Over.Hom.left h) zeroI)

/-- The doubled-origin pushout is not weakly Hausdorff. -/
theorem not_isWeakHausdorff_doubled : ¬ IsWeakHausdorff Doubled := by
  intro hX
  apply origins_ne
  have := CompactlyGeneratedBaseChange.eq_of_comp_puncturedIntervalIncl hX
    (f := ⟨fun t => Quot.mk Glue (Sum.inl t), continuous_quot_mk.comp continuous_inl⟩)
    (g := ⟨fun t => Quot.mk Glue (Sum.inr t), continuous_quot_mk.comp continuous_inr⟩)
    (ContinuousMap.ext fun t => Quot.sound (Glue.mk t.val t.property))
  exact congrArg (fun g => g 0) this

open scoped KSpaceDependentProduct in
/-- Pullback along `0 : * → I` carries the doubled-origin pushout to a pushout in `K/*`. -/
theorem isPushout_pullback_doubled :
    IsPushout ((Over.pullback zero).map incl) ((Over.pullback zero).map incl)
      ((Over.pullback zero).map branchL) ((Over.pullback zero).map branchR) :=
  have := preservesColimits_pullback hI zero
  isPushout_doubled.map (Over.pullback zero)

/-- The pullback of `U` to `0` is empty. -/
theorem isEmpty_pullback_U : IsEmpty (closedPB hI zero UOver.hom) :=
  ⟨fun p => (p.val : PUnit × Pos).2.property p.property.symm⟩

/-- The left origin, as a point of the pullback of `Doubled` to `0`. -/
def originL : closedPB hI zero DOver.hom :=
  Subtype.mk ((PUnit.unit, Quot.mk Glue (Sum.inl 0)) : PUnit × Doubled) rfl

/-- The right origin, as a point of the pullback of `Doubled` to `0`. -/
def originR : closedPB hI zero DOver.hom :=
  Subtype.mk ((PUnit.unit, Quot.mk Glue (Sum.inr 0)) : PUnit × Doubled) rfl

/-- The fibre of `Doubled` over `0` consists of exactly the two distinct origins. -/
theorem pullback_doubled_points (p : closedPB hI zero DOver.hom) :
    (p = originL ∨ p = originR) ∧ originL ≠ originR := by
  refine ⟨?_, fun h => origins_ne (congrArg (fun p : closedPB hI zero DOver.hom =>
    (p.val : PUnit × Doubled).2) h)⟩
  obtain ⟨⟨a, x⟩, hp⟩ := p
  induction x using Quot.ind with
  | mk x =>
    rcases x with t | t
    · have ht : (0 : I) = t := hp
      subst ht
      exact Or.inl rfl
    · have ht : (0 : I) = t := hp
      subst ht
      exact Or.inr rfl

end

end HigherToposTheory.Examples.KSpaceDependentProduct
