module

public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.CompactOpen

/-!
# Homotopy invariance of topological cell attachments

For any continuous map `i : A → B` with the homotopy extension property,
attaching along homotopic maps `f ≃ g : A → X` yields homotopy equivalent
`TopCat` pushouts relative to `X` (Hatcher, Proposition 0.18). Replacing
the old space `X` along an arbitrary homotopy equivalence `p : X → Y`
likewise induces a homotopy equivalence of pushouts restricting to `p` on `X`.

This supplies the topological gluing step for the converse direction of
[HTT Example 1.2.14.2, p. 49](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=67).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped unitInterval

universe u

namespace HigherToposTheory
namespace AttachmentHomotopy

noncomputable section

variable {A B X Y Z W : Type u} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

/-- The `TopCat` pushout attaching `B` to `X` along `f : A → X` and `i : A → B`. -/
abbrev PO (i : C(A, B)) (f : C(A, X)) : TopCat.{u} :=
  pushout (TopCat.ofHom f) (TopCat.ofHom i)

/-- The inclusion of the old space `X` into the attachment pushout. -/
abbrev left (i : C(A, B)) (f : C(A, X)) : C(X, PO i f) :=
  (pushout.inl (TopCat.ofHom f) (TopCat.ofHom i)).hom

/-- The characteristic map of `B` into the attachment pushout. -/
abbrev right (i : C(A, B)) (f : C(A, X)) : C(B, PO i f) :=
  (pushout.inr (TopCat.ofHom f) (TopCat.ofHom i)).hom

theorem seam (i : C(A, B)) (f : C(A, X)) (a : A) :
    left i f (f a) = right i f (i a) :=
  ConcreteCategory.congr_hom (pushout.condition (f := TopCat.ofHom f) (g := TopCat.ofHom i)) a

/-- Universal map out of an attachment pushout. -/
def glue {i : C(A, B)} {f : C(A, X)} (l : C(X, Y)) (r : C(B, Y))
    (h : ∀ a, l (f a) = r (i a)) : C(PO i f, Y) :=
  (pushout.desc (TopCat.ofHom l) (TopCat.ofHom r) (by ext a; exact h a)).hom

@[simp]
theorem glue_l {i : C(A, B)} {f : C(A, X)} (l : C(X, Y)) (r : C(B, Y)) (h) (x : X) :
    glue l r h (left i f x) = l x :=
  ConcreteCategory.congr_hom (pushout.inl_desc (TopCat.ofHom l) (TopCat.ofHom r) _) x

@[simp]
theorem glue_r {i : C(A, B)} {f : C(A, X)} (l : C(X, Y)) (r : C(B, Y)) (h) (b : B) :
    glue l r h (right i f b) = r b :=
  ConcreteCategory.congr_hom (pushout.inr_desc (TopCat.ofHom l) (TopCat.ofHom r) _) b

theorem glue_ext {i : C(A, B)} {f : C(A, X)} (g h : C(PO i f, Y))
    (hl : ∀ x, g (left i f x) = h (left i f x))
    (hr : ∀ b, g (right i f b) = h (right i f b)) : g = h := by
  have hh : (TopCat.ofHom g : PO i f ⟶ TopCat.of Y) = TopCat.ofHom h := by
    apply pushout.hom_ext
    · ext x; exact hl x
    · ext b; exact hr b
  exact congrArg (fun k => TopCat.Hom.hom k) hh

abbrev axis (A : Type u) [TopologicalSpace A] (t : I) : C(A, I × A) :=
  ⟨fun a => (t, a), by fun_prop⟩

abbrev across (i : C(A, B)) : C(I × A, I × B) :=
  ⟨fun z => (z.1, i z.2), by fun_prop⟩

abbrev U (i : C(A, B)) := PO (axis A 0) i

def incU (i : C(A, B)) : C(U i, I × B) :=
  glue (axis B 0) (across i) (fun _ => rfl)

/-- The homotopy extension property for a continuous map `i : A → B`. -/
def HEP (i : C(A, B)) : Prop :=
  ∀ (Y : TopCat.{u}) (b : C(B, Y)) (h : C(I × A, Y)),
    (∀ a, h (0, a) = b (i a)) →
      ∃ g : C(I × B, Y), (∀ x, g (0, x) = b x) ∧ ∀ t a, g (t, i a) = h (t, a)

theorem cylinderRetract (i : C(A, B)) (hi : HEP i) :
    ∃ r : C(I × B, U i), (∀ b, r (0, b) = left (axis A 0) i b) ∧
      (∀ t a, r (t, i a) = right (axis A 0) i (t, a)) := by
  apply hi
  intro a
  exact (seam (axis A 0) i a).symm

def mixI (s t u : I) : I :=
  ⟨(1 - (s : ℝ)) * t + s * u, by
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) t.2.1) (mul_nonneg s.2.1 u.2.1), ?_⟩
    calc
      _ ≤ (1 - (s : ℝ)) * 1 + s * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left t.2.2 (sub_nonneg.mpr s.2.2))
          (mul_le_mul_of_nonneg_left u.2.2 s.2.1)
      _ = _ := by ring⟩

@[simp] theorem mixI_zero (t u : I) : mixI 0 t u = t := Subtype.ext (by simp [mixI])
@[simp] theorem mixI_one (t u : I) : mixI 1 t u = u := Subtype.ext (by simp [mixI])
@[simp] theorem mixI_same (s t : I) : mixI s t t = t := Subtype.ext (by dsimp [mixI]; ring)

section IntervalPushout

variable (i : C(A, B)) (H : C(I × A, X))

abbrev atT (t : I) : C(A, X) := H.comp (axis A t)
abbrev Whole := PO (across i) H
abbrev EndSpace (t : I) := PO i (atT H t)

def includeEnd (t : I) : C(EndSpace i H t, Whole i H) :=
  glue (left (across i) H) ((right (across i) H).comp (axis _ t))
    (fun a => seam (across i) H (t, a))

abbrev flipT {T : Type u} [TopologicalSpace T] (e : I ≃ₜ I) : C(I × T, I × T) :=
  ⟨fun z => (e z.1, z.2), by fun_prop⟩

variable (e : I ≃ₜ I)

def dropU : C(U i, EndSpace i H (e 0)) :=
  glue (right i (atT H (e 0))) ((left i (atT H (e 0))).comp (H.comp (flipT e)))
    (fun a => (seam i (atT H (e 0)) a).symm)

theorem include_drop (u : U i) :
    includeEnd i H (e 0) (dropU i H e u) = right (across i) H (flipT e (incU i u)) := by
  have eq : (includeEnd i H (e 0)).comp (dropU i H e) =
      (right (across i) H).comp ((flipT e).comp (incU i)) := by
    apply glue_ext
    · intro b; simp [dropU, includeEnd, incU]
    · intro z; simp [dropU, includeEnd, incU]
      exact seam (across i) H (flipT e z)
  exact DFunLike.congr_fun eq u

variable (r : C(I × B, U i))
variable (r0 : ∀ b, r (0, b) = left (axis A 0) i b)
variable (ra : ∀ t a, r (t, i a) = right (axis A 0) i (t, a))

def retEnd : C(Whole i H, EndSpace i H (e 0)) :=
  glue (left i (atT H (e 0))) ((dropU i H e).comp (r.comp (flipT e.symm))) (by
    rintro ⟨t, a⟩
    change left i _ (H (t, a)) = dropU i H e (r (e.symm t, i a))
    rw [ra]; simp [dropU])

include r0 in
theorem ret_include :
    (retEnd i H e r ra).comp (includeEnd i H (e 0)) = ContinuousMap.id _ := by
  apply glue_ext
  · intro x; simp [retEnd, includeEnd]
  · intro b; simp [retEnd, includeEnd, flipT, axis, r0, dropU]

def R : C(I × B, I × B) := (flipT e).comp ((incU i).comp (r.comp (flipT e.symm)))

include r0 in
theorem R0 (b : B) : R i e r (e 0, b) = (e 0, b) := by
  simp [R, flipT, incU, r0, axis]

include ra in
theorem RA (t : I) (a : A) : R i e r (t, i a) = (t, i a) := by
  simp [R, flipT, incU, ra, across]

def slide : C(I × (I × B), I × B) where
  toFun z := (mixI z.1 z.2.1 ((R i e r z.2).1),
    (R i e r (e (z.1 * e.symm z.2.1), z.2.2)).2)
  continuous_toFun := by
    apply Continuous.prodMk
    · dsimp only [mixI]; apply Continuous.subtype_mk
      have hv : Continuous (fun z : I × (I × B) => ((R i e r z.2).1 : ℝ)) :=
        continuous_subtype_val.comp (((R i e r).continuous.comp continuous_snd).fst)
      fun_prop
    · apply Continuous.snd
      apply (R i e r).continuous.comp
      apply Continuous.prodMk
      · apply e.continuous.comp
        apply Continuous.subtype_mk
        change Continuous (fun z : I × (I × B) => (z.1 : ℝ) * (e.symm z.2.1 : ℝ))
        exact (continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (e.symm.continuous.comp (continuous_fst.comp continuous_snd)))
      · exact continuous_snd.comp continuous_snd

include r0 in
theorem slide_zero (z : I × B) : slide i e r (0, z) = z := by
  rcases z with ⟨t, b⟩
  simp [slide, R0 i e r r0]

theorem slide_one (z : I × B) : slide i e r (1, z) = R i e r z := by
  rcases z with ⟨t, b⟩; simp [slide]

include ra in
theorem slide_side (s t : I) (a : A) : slide i e r (s, t, i a) = (t, i a) := by
  simp [slide, RA i e r ra]

def sidePath : C(I × B, C(I, Whole i H)) := ContinuousMap.curry
  ⟨fun z => right (across i) H (slide i e r (z.2, z.1)),
   (right (across i) H).continuous.comp ((slide i e r).continuous.comp continuous_swap)⟩

def fixedPath : C(X, C(I, Whole i H)) := ContinuousMap.curry
  ⟨fun z => left (across i) H z.1, (left (across i) H).continuous.comp continuous_fst⟩

def deform : C(Whole i H, C(I, Whole i H)) :=
  glue (fixedPath i H) (sidePath i H e r) (by
    rintro ⟨t, a⟩
    ext s
    change left (across i) H (H (t, a)) = right (across i) H (slide i e r (s, t, i a))
    rw [slide_side i e r ra]
    exact seam (across i) H (t, a))

def atTime (s : I) : C(Whole i H, Whole i H) :=
  ⟨fun z => deform i H e r ra z s,
   (continuous_eval_const _).comp (deform i H e r ra).continuous⟩

theorem atTime_left (s : I) (x : X) :
    atTime i H e r ra s (left (across i) H x) = left (across i) H x := by
  simp [atTime, deform, fixedPath]

theorem atTime_right (s : I) (z : I × B) :
    atTime i H e r ra s (right (across i) H z) = right (across i) H (slide i e r (s, z)) := by
  simp [atTime, deform, sidePath]

include r0 in
theorem atZero : atTime i H e r ra 0 = ContinuousMap.id _ := by
  apply glue_ext
  · intro x; exact atTime_left ..
  · intro z; rw [atTime_right, slide_zero i e r r0]; rfl

theorem atOne : atTime i H e r ra 1 = (includeEnd i H (e 0)).comp (retEnd i H e r ra) := by
  apply glue_ext
  · intro x; simp [atTime_left, includeEnd, retEnd]
  · intro z; rw [atTime_right, slide_one]
    simp only [retEnd, ContinuousMap.comp_apply, glue_r]
    exact (include_drop i H e _).symm

include r0 in
def sdr : (ContinuousMap.id _).HomotopyRel ((includeEnd i H (e 0)).comp (retEnd i H e r ra))
    (Set.range (left (across i) H)) where
  toFun z := deform i H e r ra z.2 z.1
  continuous_toFun := (deform i H e r ra).uncurry.continuous.comp continuous_swap
  map_zero_left z := DFunLike.congr_fun (atZero i H e r r0 ra) z
  map_one_left z := DFunLike.congr_fun (atOne i H e r ra) z
  prop' s _ := fun ⟨x, h⟩ => h ▸ atTime_left i H e r ra s x

abbrev fromTo (e' : I ≃ₜ I) := (retEnd i H e' r ra).comp (includeEnd i H (e 0))

include r0 in
def round (e' : I ≃ₜ I) :
    (ContinuousMap.id _).HomotopyRel
      ((fromTo i H e' r ra e).comp (fromTo i H e r ra e'))
      (Set.range (left i (atT H (e 0)))) where
  toFun z := retEnd i H e r ra (sdr i H e' r r0 ra (z.1, includeEnd i H (e 0) z.2))
  continuous_toFun := (retEnd i H e r ra).continuous.comp
    ((sdr i H e' r r0 ra).continuous.comp
      (continuous_fst.prodMk ((includeEnd i H (e 0)).continuous.comp continuous_snd)))
  map_zero_left z := by
    rw [ContinuousMap.HomotopyWith.apply_zero]
    exact DFunLike.congr_fun (ret_include i H e r r0 ra) z
  map_one_left z := by rw [ContinuousMap.HomotopyWith.apply_one]; rfl
  prop' t _ := by
    rintro ⟨x, rfl⟩
    change retEnd i H e r ra (sdr i H e' r r0 ra (t, includeEnd i H (e 0) (left i _ x))) = _
    simp only [includeEnd, glue_l]
    change retEnd i H e r ra (atTime i H e' r ra t (left (across i) H x)) = left i (atT H (e 0)) x
    rw [atTime_left]; simp [retEnd]

/-- Relative homotopy equivalence fixing the image of `X` pointwise. -/
def RelEq {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
    (j : C(X, P)) (k : C(X, Q)) : Prop :=
  ∃ (f : C(P, Q)) (g : C(Q, P)), (∀ x, f (j x) = k x) ∧ (∀ x, g (k x) = j x) ∧
    (g.comp f).HomotopicRel (ContinuousMap.id _) (Set.range j) ∧
    (f.comp g).HomotopicRel (ContinuousMap.id _) (Set.range k)

include r0 ra in
theorem compareEnds (e' : I ≃ₜ I) :
    RelEq (left i (atT H (e 0))) (left i (atT H (e' 0))) := by
  refine ⟨fromTo i H e r ra e', fromTo i H e' r ra e, ?_, ?_,
    ⟨(round i H e r r0 ra e').symm⟩, ⟨(round i H e' r r0 ra e).symm⟩⟩
  · intro x; simp [fromTo, includeEnd, retEnd]
  · intro x; simp [fromTo, includeEnd, retEnd]

end IntervalPushout

/-- Homotopic attaching maps along a cofibration yield homotopy equivalent pushouts
relative to the old space (Hatcher, Proposition 0.18). -/
theorem homotopic_attachment (i : C(A, B)) {f g : C(A, X)} (F : f.Homotopy g) (hi : HEP i) :
    RelEq (left i f) (left i g) := by
  obtain ⟨r, r0, ra⟩ := cylinderRetract i hi
  have h := compareEnds i F.toContinuousMap (Homeomorph.refl I) r r0 ra unitInterval.symmHomeomorph
  have h0 : atT F.toContinuousMap ((Homeomorph.refl I) 0) = f := by ext a; exact F.apply_zero a
  have h1 : atT F.toContinuousMap (unitInterval.symmHomeomorph 0) = g := by
    ext a; change F (unitInterval.symm 0, a) = _; rw [unitInterval.symm_zero, F.apply_one]
  rwa [h0, h1] at h

/-- Continuous map having a two-sided homotopy inverse. -/
def HE (f : C(X, Y)) : Prop :=
  ∃ g : C(Y, X), (g.comp f).Homotopic (ContinuousMap.id _) ∧
    (f.comp g).Homotopic (ContinuousMap.id _)

theorem he_iff_nonempty_homotopyEquiv (f : C(X, Y)) :
    HE f ↔ ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f := by
  constructor
  · rintro ⟨g, hl, hr⟩
    exact ⟨⟨f, g, hl, hr⟩, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e.invFun, e.left_inv, e.right_inv⟩

theorem he_id (X : Type u) [TopologicalSpace X] : HE (ContinuousMap.id X) :=
  ⟨ContinuousMap.id X, ContinuousMap.Homotopic.refl _, ContinuousMap.Homotopic.refl _⟩

theorem he_symm {f : C(X, Y)} {g : C(Y, X)}
    (h : (g.comp f).Homotopic (ContinuousMap.id _))
    (k : (f.comp g).Homotopic (ContinuousMap.id _)) : HE g :=
  ⟨f, k, h⟩

theorem he_of_htpy {f f' : C(X, Y)} (h : f.Homotopic f') (hf : HE f) : HE f' := by
  obtain ⟨g, hg, hg'⟩ := hf
  exact ⟨g, ((ContinuousMap.Homotopic.refl g).comp h.symm).trans hg,
    (h.symm.comp (ContinuousMap.Homotopic.refl g)).trans hg'⟩

theorem he_comp {f : C(X, Y)} {g : C(Y, Z)} (hf : HE f) (hg : HE g) : HE (g.comp f) := by
  obtain ⟨l, hl, hl'⟩ := hf
  obtain ⟨r, hr, hr'⟩ := hg
  exact ⟨l.comp r, ((ContinuousMap.Homotopic.refl l).comp (hr.comp (.refl f))).trans hl,
    ((ContinuousMap.Homotopic.refl g).comp (hl'.comp (.refl r))).trans hr'⟩

theorem he_cancel {f : C(X, Y)} {g : C(Y, Z)} (hg : HE g) (hgf : HE (g.comp f)) : HE f := by
  obtain ⟨l, hl, hl'⟩ := hg
  have hh : HE (l.comp (g.comp f)) := he_comp hgf (he_symm (f := g) hl hl')
  exact he_of_htpy (f := l.comp (g.comp f)) (f' := f) (hl.comp (.refl f)) hh

theorem he_two_six {f : C(X, Y)} {g : C(Y, Z)} {h : C(Z, W)}
    (hgf : HE (g.comp f)) (hhg : HE (h.comp g)) : HE f := by
  obtain ⟨l, hl, hl'⟩ := hgf
  obtain ⟨r, hr, _⟩ := hhg
  let L := r.comp h
  let R := f.comp l
  have hL : (L.comp g).Homotopic (ContinuousMap.id _) := hr
  have hR : (g.comp R).Homotopic (ContinuousMap.id _) := hl'
  have hLR : L.Homotopic R := ((ContinuousMap.Homotopic.refl L).comp hR.symm).trans
    (hL.comp (.refl R))
  have hg : HE g := ⟨L, hL, ((ContinuousMap.Homotopic.refl g).comp hLR).trans hR⟩
  exact he_cancel hg ⟨l, hl, hl'⟩

section BaseChange

variable (i : C(A, B)) (f : C(A, X))

/-- Pushout comparison map induced by a map `p : X → Y` on the old space. -/
def base (p : C(X, Y)) : C(PO i f, PO i (p.comp f)) :=
  glue ((left i (p.comp f)).comp p) (right i (p.comp f)) (fun a => seam i (p.comp f) a)

theorem base_id : base i f (ContinuousMap.id X) = ContinuousMap.id _ := by
  apply glue_ext
  · intro x; simp [base]; rfl
  · intro b; simp [base]; rfl

theorem base_comp (p : C(X, Y)) (q : C(Y, Z)) :
    base i f (q.comp p) = (base i (p.comp f) q).comp (base i f p) := by
  apply glue_ext
  · intro x; simp [base]
  · intro b; simp [base]

variable (K : C(I × X, Y))

abbrev along : C(I × A, Y) := K.comp (across f)

def travel : C(PO i f, C(I, Whole i (along f K))) :=
  glue (ContinuousMap.curry ⟨fun z : X × I => left (across i) (along f K) (K (z.2, z.1)),
          (left (across i) (along f K)).continuous.comp (K.continuous.comp continuous_swap)⟩)
       (ContinuousMap.curry ⟨fun z : B × I => right (across i) (along f K) (z.2, z.1),
          (right (across i) (along f K)).continuous.comp continuous_swap⟩) (by
         intro a; ext t
         exact seam (across i) (along f K) (t, a))

def travelTime (t : I) : C(PO i f, Whole i (along f K)) :=
  ⟨fun z => travel i f K z t, (continuous_eval_const _).comp (travel i f K).continuous⟩

theorem travel_at (t : I) :
    travelTime i f K t = (includeEnd i (along f K) t).comp (base i f (atT K t)) := by
  apply glue_ext
  · intro x; simp [travelTime, travel, includeEnd, base, atT]
  · intro b; simp [travelTime, travel, includeEnd, base, axis]

theorem travel_h : (travelTime i f K 0).Homotopic (travelTime i f K 1) :=
  ⟨{ toFun := fun z => travel i f K z.2 z.1
     continuous_toFun := (travel i f K).uncurry.continuous.comp continuous_swap
     map_zero_left := fun _ => rfl
     map_one_left := fun _ => rfl }⟩

theorem include_he (L : C(I × A, X)) (e : I ≃ₜ I) (hi : HEP i) :
    HE (includeEnd i L (e 0)) := by
  obtain ⟨r, r0, ra⟩ := cylinderRetract i hi
  refine ⟨retEnd i L e r ra, ?_, ⟨(sdr i L e r r0 ra).symm.toHomotopy⟩⟩
  rw [ret_include i L e r r0 ra]

theorem base_times (hi : HEP i) (h1 : HE (base i f (atT K 1))) :
    HE (base i f (atT K 0)) := by
  have h := travel_h i f K
  rw [travel_at, travel_at] at h
  have h0 : HE (includeEnd i (along f K) 0) := include_he i _ (Homeomorph.refl I) hi
  have he : HE (includeEnd i (along f K) 1) := by
    have hh := include_he i (along f K) unitInterval.symmHomeomorph hi
    rw [show unitInterval.symmHomeomorph 0 = 1 from unitInterval.symm_zero] at hh
    exact hh
  exact he_cancel h0 (he_of_htpy h.symm (he_comp h1 he))

theorem base_hid (u : C(X, X)) (F : u.Homotopy (ContinuousMap.id X)) (hi : HEP i) :
    HE (base i f u) := by
  have h0 : atT F.toContinuousMap 0 = u := by ext x; exact F.apply_zero x
  have h1 : atT F.toContinuousMap 1 = ContinuousMap.id X := by ext x; exact F.apply_one x
  have h := base_times i f F.toContinuousMap hi
  rw [h0, h1, base_id] at h; exact h (he_id _)

/-- Replacing the old space by a homotopy equivalent space induces a homotopy equivalence
of attachment pushouts. -/
theorem changeSkeleton (p : C(X, Y)) (hp : HE p) (hi : HEP i) : HE (base i f p) := by
  obtain ⟨q, ⟨F⟩, ⟨G⟩⟩ := hp
  have h1 := base_hid i f _ F hi
  have h2 := base_hid i (p.comp f) _ G hi
  rw [base_comp] at h1 h2
  exact he_two_six h1 h2

/-- Simultaneous replacement of the old space and homotopic adjustment of the attaching map,
retaining the original comparison map on the old space. -/
theorem replace_cell (hi : HEP i) (p : C(X, Y)) (hp : HE p) (g : C(A, Y))
    (H : (p.comp f).Homotopy g) :
    ∃ k : C(PO i f, PO i g), HE k ∧ ∀ x, k (left i f x) = left i g (p x) := by
  obtain ⟨j, l, hj, _, ⟨L⟩, ⟨R⟩⟩ := homotopic_attachment i H hi
  refine ⟨j.comp (base i f p), he_comp (changeSkeleton i f p hp hi)
    ⟨l, ⟨L.toHomotopy⟩, ⟨R.toHomotopy⟩⟩, ?_⟩
  intro x; simpa [base] using hj (p x)

end BaseChange

/-- Radial retraction criterion for the homotopy extension property of a closed subspace. -/
theorem hep_of_radial {T : Type u} [TopologicalSpace T] (S : Set T) (hc : IsClosed S)
    (q : C(I × T, I × T)) (q0 : ∀ b, q (0, b) = (0, b))
    (qa : ∀ t (a : S), q (t, a.val) = (t, a.val))
    (qU : ∀ z, (q z).1 = 0 ∨ (q z).2 ∈ S) : HEP (ContinuousMap.subtypeVal S) := by
  classical
  intro Y b h h0
  let top : Set (I × T) := {z | (q z).2 ∈ S}
  let bot : Set (I × T) := {z | (q z).1 = 0}
  let k (z : I × T) : Y := if hz : z ∈ top then h ((q z).1, ⟨(q z).2, hz⟩) else b (q z).2
  have kb (z : I × T) (hz : z ∈ bot) : k z = b (q z).2 := by
    dsimp only [k]; split_ifs with hh
    · change (q z).1 = 0 at hz
      rw [hz]; exact h0 ⟨(q z).2, hh⟩
    · rfl
  have hg : Continuous k := by
    have cover : bot ∪ top = Set.univ := Set.eq_univ_of_forall qU
    have hb : IsClosed bot := isClosed_eq q.continuous.fst continuous_const
    have ht : IsClosed top := hc.preimage q.continuous.snd
    rw [← continuousOn_univ, ← cover, continuousOn_union_iff_of_isClosed hb ht]
    constructor
    · exact ((b.continuous.comp q.continuous.snd).continuousOn).congr (fun z hz => kb z hz)
    · rw [continuousOn_iff_continuous_domRestrict]
      have he : top.domRestrict k = fun z : top => h ((q z.val).1, ⟨(q z.val).2, z.property⟩) := by
        funext z; exact dite_eq_left z.property
      rw [he]
      exact h.continuous.comp (((q.continuous.comp continuous_subtype_val).fst).prodMk
        (Continuous.subtype_mk (q.continuous.comp continuous_subtype_val).snd _))
  refine ⟨⟨k, hg⟩, ?_, ?_⟩
  · intro x; change k (0, x) = _
    have hh : (0, x) ∈ bot := congrArg Prod.fst (q0 x)
    rw [kb _ hh, q0]
  · intro t a; change k (t, a.val) = _
    have hh : (t, a.val) ∈ top := by change (q _).2 ∈ S; rw [qa]; exact a.property
    dsimp only [k]; rw [dite_eq_left hh]
    apply congrArg h
    exact Prod.ext (congrArg (fun v : I × T => v.1) (qa t a))
      (Subtype.ext (congrArg (fun v : I × T => v.2) (qa t a)))

end

end AttachmentHomotopy
end HigherToposTheory
