module

public import HigherToposTheory.Chapter1.HomotopyPushout
public import HigherToposTheory.Chapter1.HomotopyLimitRestriction

/-!
# Homotopy pullbacks in model categories

[HTT Remark A.2.4.5, p. 816](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=834)
dualizes the preceding definition and criterion for homotopy pushouts. The
comparison starts at the original cone point and uses the two original legs.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite

namespace HigherToposTheory

universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]
variable {P X B Y : C} {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}

private theorem isCofibrant_op_iff_isFibrant (T : C) : IsCofibrant (op T) ↔ IsFibrant T :=
  (isCofibrant_iff_of_isInitial (terminal.from T).op terminalIsTerminal.op).trans
    (cofibration_op_iff (terminal.from T))

/-- A map of cospans by weak equivalences into a cospan with fibrant base and
two fibration legs. -/
structure FibrantCospanResolution (p : X ⟶ Y) (q : B ⟶ Y) where
  base : C
  left : C
  right : C
  f : left ⟶ base
  g : right ⟶ base
  k : Y ⟶ base
  i : X ⟶ left
  j : B ⟶ right
  i_f : i ≫ f = p ≫ k
  j_g : j ≫ g = q ≫ k
  fibrant_base : IsFibrant base
  fibration_f : Fibration f
  fibration_g : Fibration g
  weakEquivalence_k : WeakEquivalence k
  weakEquivalence_i : WeakEquivalence i
  weakEquivalence_j : WeakEquivalence j

namespace FibrantCospanResolution

private abbrev toOpposite (R : FibrantCospanResolution p q) :
    CofibrantSpanResolution q.op p.op where
  apex := op R.base
  left := op R.right
  right := op R.left
  i := R.g.op
  j := R.f.op
  π := R.k.op
  π₀ := R.j.op
  π₁ := R.i.op
  i_π₀ := by rw [← op_comp, R.j_g, op_comp]
  j_π₁ := by rw [← op_comp, R.i_f, op_comp]
  cofibrant_apex := (isCofibrant_op_iff_isFibrant _).2 R.fibrant_base
  cofibration_i := (cofibration_op_iff _).2 R.fibration_g
  cofibration_j := (cofibration_op_iff _).2 R.fibration_f
  weakEquivalence_π := (weakEquivalences_op_iff _).2 R.weakEquivalence_k
  weakEquivalence_π₀ := (weakEquivalences_op_iff _).2 R.weakEquivalence_j
  weakEquivalence_π₁ := (weakEquivalences_op_iff _).2 R.weakEquivalence_i

/-- Resolve the base and factor the two resulting maps into trivial cofibrations
followed by fibrations. -/
noncomputable def ofCospan (p : X ⟶ Y) (q : B ⟶ Y) : FibrantCospanResolution p q :=
  let R := CofibrantSpanResolution.ofSpan q.op p.op
  { base := unop R.apex
    left := unop R.right
    right := unop R.left
    f := R.j.unop
    g := R.i.unop
    k := R.π.unop
    i := R.π₁.unop
    j := R.π₀.unop
    i_f := congrArg Quiver.Hom.unop R.j_π₁
    j_g := congrArg Quiver.Hom.unop R.i_π₀
    fibrant_base := (isCofibrant_op_iff_isFibrant _).1 R.cofibrant_apex
    fibration_f := (cofibration_op_iff _).1 R.cofibration_j
    fibration_g := (cofibration_op_iff _).1 R.cofibration_i
    weakEquivalence_k := (weakEquivalences_op_iff _).1 R.weakEquivalence_π
    weakEquivalence_i := (weakEquivalences_op_iff _).1 R.weakEquivalence_π₁
    weakEquivalence_j := (weakEquivalences_op_iff _).1 R.weakEquivalence_π₀ }

/-- The gap from the original square to the strict pullback of the resolution. -/
noncomputable def comparison (R : FibrantCospanResolution p q) (sq : CommSq a b p q) :
    P ⟶ pullback R.f R.g :=
  pullback.lift (a ≫ R.i) (b ≫ R.j) (by
    rw [Category.assoc, Category.assoc, R.i_f, R.j_g, sq.w_assoc])

@[reassoc (attr := simp)]
theorem comparison_fst (R : FibrantCospanResolution p q) (sq : CommSq a b p q) :
    R.comparison sq ≫ pullback.fst R.f R.g = a ≫ R.i :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem comparison_snd (R : FibrantCospanResolution p q) (sq : CommSq a b p q) :
    R.comparison sq ≫ pullback.snd R.f R.g = b ≫ R.j :=
  pullback.lift_snd _ _ _

private theorem weakEquivalence_comparison_op_iff
    (R : FibrantCospanResolution p q) (sq : CommSq a b p q) :
    WeakEquivalence (R.toOpposite.comparison sq.op) ↔ WeakEquivalence (R.comparison sq) := by
  let s := (IsPullback.of_hasPullback R.f R.g).op
  have h : R.toOpposite.comparison sq.op = s.isoPushout.inv ≫ (R.comparison sq).op := by
    apply pushout.hom_ext
    · rw [CofibrantSpanResolution.inl_comparison, ← Category.assoc, s.inl_isoPushout_inv]
      exact Quiver.Hom.unop_inj (R.comparison_snd sq).symm
    · rw [CofibrantSpanResolution.inr_comparison, ← Category.assoc, s.inr_isoPushout_inv]
      exact Quiver.Hom.unop_inj (R.comparison_fst sq).symm
  rw [h, weakEquivalence_precomp_iff]
  exact weakEquivalences_op_iff _

end FibrantCospanResolution

/-- A homotopy pullback is a homotopy pushout of the opposite square. -/
def IsHomotopyPullback (sq : CommSq a b p q) : Prop :=
  IsHomotopyPushout sq.op

/-- Any one fibrant cospan resolution computes the homotopy pullback condition. -/
theorem isHomotopyPullback_iff (sq : CommSq a b p q) (R : FibrantCospanResolution p q) :
    IsHomotopyPullback sq ↔ WeakEquivalence (R.comparison sq) :=
  (isHomotopyPushout_iff sq.op R.toOpposite).trans (R.weakEquivalence_comparison_op_iff sq)

/-- The homotopy pullback condition holds exactly when every fibrant resolution
gives a weak equivalence from the original cone point. -/
theorem isHomotopyPullback_iff_forall (sq : CommSq a b p q) :
    IsHomotopyPullback sq ↔ ∀ R : FibrantCospanResolution p q, WeakEquivalence (R.comparison sq) :=
  ⟨fun h R ↦ (isHomotopyPullback_iff sq R).1 h,
    fun h ↦ (isHomotopyPullback_iff sq _).2 (h (FibrantCospanResolution.ofCospan p q))⟩

/-- **HTT Remark A.2.4.5.** A pullback along the first leg `p` is a homotopy
pullback if the base and the other endpoint are fibrant or the model category
is right proper. -/
theorem isHomotopyPullback_of_isPullback (sq : IsPullback a b p q) [Fibration p]
    (h : (IsFibrant Y ∧ IsFibrant B) ∨ IsRightProper C) :
    IsHomotopyPullback sq.toCommSq := by
  let : Cofibration p.op := (cofibration_op_iff p).2 inferInstance
  exact isHomotopyPushout_of_isPushout sq.op
    (h.imp (fun ⟨hY, hB⟩ ↦
      ⟨(isCofibrant_op_iff_isFibrant Y).2 hY, (isCofibrant_op_iff_isFibrant B).2 hB⟩)
      ((isLeftProper_op_iff C).2))

/-- A cospan with fibrant base and two fibration legs is injectively fibrant.
Lift first at the base, and then lift each endpoint into its given leg. -/
theorem isInjectivelyFibrant_cospan [Fibration p] [Fibration q] [IsFibrant Y] :
    IsInjectivelyFibrant (cospan p q) := by
  let G := cospan p q
  intro U V m hm
  constructor
  intro l r sq
  have h (d : WalkingCospan) : trivialCofibrations C (m.app d) := ⟨hm.1 d, hm.2 d⟩
  have liftProp {T Z : C} (k : T ⟶ Z) [Fibration k] (d : WalkingCospan) :
      HasLiftingProperty (m.app d) k := by
    have hk := (fibration_iff k).1 inferInstance
    rw [← trivialCofibrations_rlp] at hk
    exact hk _ (h d)
  let t := terminal.from Y
  let : HasLiftingProperty (m.app WalkingCospan.one) t := liftProp t WalkingCospan.one
  let s₀ : CommSq (l.app WalkingCospan.one) (m.app WalkingCospan.one) t
      (terminal.from (V.obj WalkingCospan.one)) := ⟨terminalIsTerminal.hom_ext _ _⟩
  let z := s₀.lift
  let hl : CommSq (l.app WalkingCospan.left) (m.app WalkingCospan.left) p
      (V.map WalkingCospan.Hom.inl ≫ z) := ⟨by
    rw [← Category.assoc, ← m.naturality, Category.assoc, s₀.fac_left]
    exact (l.naturality WalkingCospan.Hom.inl).symm⟩
  let hr : CommSq (l.app WalkingCospan.right) (m.app WalkingCospan.right) q
      (V.map WalkingCospan.Hom.inr ≫ z) := ⟨by
    rw [← Category.assoc, ← m.naturality, Category.assoc, s₀.fac_left]
    exact (l.naturality WalkingCospan.Hom.inr).symm⟩
  let : HasLiftingProperty (m.app WalkingCospan.left) p := liftProp p WalkingCospan.left
  let : HasLiftingProperty (m.app WalkingCospan.right) q := liftProp q WalkingCospan.right
  let t' : V ⟶ G := cospanHomMk z hl.lift hr.lift hl.fac_right.symm hr.fac_right.symm
  refine ⟨⟨t', ?_, ?_⟩⟩
  · apply NatTrans.ext
    funext j
    rcases j with (_ | _ | _)
    · exact s₀.fac_left
    · exact hl.fac_left
    · exact hr.fac_left
  · exact (Functor.isTerminalConst WalkingCospan terminalIsTerminal).hom_ext _ _

/-- A strict fibrant cospan resolution supplies the corresponding injectively fibrant
replacement of the original cospan, retaining the two maps of the resolution. -/
def FibrantCospanResolution.injectiveReplacement (R : FibrantCospanResolution p q) :
    InjectiveFibrantReplacement (cospan p q) := by
  let : Fibration R.f := R.fibration_f
  let : Fibration R.g := R.fibration_g
  let : IsFibrant R.base := R.fibrant_base
  exact {
    diagram := cospan R.f R.g
    hom := cospanHomMk R.k R.i R.j R.i_f.symm R.j_g.symm
    weakEquivalence := by
      rintro (_ | _ | _)
      · exact (weakEquivalence_iff R.k).1 R.weakEquivalence_k
      · exact (weakEquivalence_iff R.i).1 R.weakEquivalence_i
      · exact (weakEquivalence_iff R.j).1 R.weakEquivalence_j
    fibrant := isInjectivelyFibrant_cospan }

/-- The homotopy pullback criterion gives a homotopy limit of the original cospan.
The two comparisons out of the original apex agree. -/
theorem isHomotopyLimit_cospan_of_isHomotopyPullback (sq : CommSq a b p q)
    (h : IsHomotopyPullback sq) : IsHomotopyLimit (PullbackCone.mk a b sq.w) := by
  let R := FibrantCospanResolution.ofCospan p q
  let c := PullbackCone.mk a b sq.w
  have hc : R.injectiveReplacement.comparison c = R.comparison sq := by
    apply pullback.hom_ext
    · rw [R.comparison_fst]
      exact limit.lift_π _ WalkingCospan.left
    · rw [R.comparison_snd]
      exact limit.lift_π _ WalkingCospan.right
  exact ⟨R.injectiveReplacement,
    hc.symm ▸ (isHomotopyPullback_iff sq R).1 h⟩

end HigherToposTheory
