module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.PosetIndex
public import HigherToposTheory.Chapter4.Necklaces
public import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import LeanFormalizations.Quasicategories.CofinalComposition

/-!
# Cofinality of the twisted spine

In the right-fibration convention, `Tw(Δ[n])` is ordered by reverse inclusion
of intervals. The twisted spine consists of the intervals of length at most one.
The comma category at `[a,b]` is the subdivided path from `a` to `b`.
We contract it by truncating both endpoints at successive cuts, interpolating
between two cuts by truncating the endpoints at *different* heights.

For the mapping end used in HTT A.3.6.15, the conclusion needed is about the map
of section spaces itself. The final theorem allows an explicit identification of
the restricted base diagram, as in `comparisonEndRestrictTo`.
-/

public section

set_option autoImplicit false

open CategoryTheory Limits Opposite OrderDual SSet AugmentedSimplexCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

namespace TwistedSpine

private abbrev Ord (n : ℕ) := ULift.{u} (Fin (n + 1))
private abbrev Interval (n : ℕ) := Index (Ord.{u} n)ᵒᵈ
variable {n : ℕ}

private def lo (i : Interval n) : ℕ := (ofDual (ofDual i.val.1)).down.val
private def hi (i : Interval n) : ℕ := (ofDual i.val.2).down.val
private theorem valid (i : Interval n) : lo i ≤ hi i := i.property
private theorem bound (i : Interval n) : hi i ≤ n := Nat.le_of_lt_succ (ofDual i.val.2).down.isLt
private theorem sub (i j : Interval n) : i ≤ j ↔ lo i ≤ lo j ∧ hi j ≤ hi i := Iff.rfl

private abbrev Short (n : ℕ) := {i : Interval.{u} n // hi i ≤ lo i + 1}
private def incl (n : ℕ) : Short.{u} n ⥤ Interval n :=
  (show Monotone (Subtype.val : Short n → Interval n) from fun _ _ h ↦ h).functor

private abbrev Path (d : Interval n) := StructuredArrow d (incl n)

private def point (d : Interval n) (l r : ℕ) (hl : lo d ≤ l) (hr : r ≤ hi d)
    (h : l ≤ r) (hw : r ≤ l + 1) : Path d :=
  let i : Interval n := ⟨(toDual (toDual (ULift.up ⟨l, by have := bound d; omega⟩)),
    toDual (ULift.up ⟨r, by have := bound d; omega⟩)), h⟩
  StructuredArrow.mk (Y := (⟨i, hw⟩ : Short n)) (homOfLE ((sub d i).2 ⟨hl, hr⟩))

private def cut (d : Interval n) (k : ℕ) (i : ℕ) := min i (max (lo d) k)

private def truncate (d : Interval n) (k m : ℕ) (h : k ≤ m) (h' : m ≤ k + 1) : Path d ⥤ Path d where
  obj x := by
    have hx := (sub d x.right.val).1 (leOfHom x.hom)
    have hv := valid x.right.val
    have hw := x.right.property
    exact point d (cut d k (lo x.right.val)) (cut d m (hi x.right.val))
      (by unfold cut; omega) (by unfold cut; omega) (by unfold cut; omega) (by unfold cut; omega)
  map {x y} f := by
    have hf := (sub x.right.val y.right.val).1 (leOfHom f.right)
    refine StructuredArrow.homMk (homOfLE ?_) (Subsingleton.elim _ _)
    exact (sub _ _).2 ⟨min_le_min_right _ hf.1, min_le_min_right _ hf.2⟩

private theorem step (d : Interval n) (F G : Path d ⥤ Path d)
    (h : ∀ x : Path d, lo (F.obj x).right.val ≤ lo (G.obj x).right.val ∧
      hi (G.obj x).right.val ≤ hi (F.obj x).right.val) : Zigzag F G :=
  Zigzag.of_hom (show F ⟶ G from
    { app := fun x ↦ StructuredArrow.homMk (homOfLE ((sub _ _).2 (h x))) (Subsingleton.elim _ _) })

private theorem contract (d : Interval n) (k : ℕ) :
    Zigzag (truncate d k k le_rfl (by omega)) (truncate d 0 0 le_rfl (by omega)) := by
  induction k with
  | zero => exact Zigzag.of_hom (𝟙 _)
  | succ k ih =>
    let F := truncate d k (k + 1) (by omega) le_rfl
    refine (step d F _ ?_).symm.trans ((step d F _ ?_).trans ih)
    · intro x
      change cut d k (lo x.right.val) ≤ cut d (k+1) (lo x.right.val) ∧ _
      exact ⟨by unfold cut; omega, le_rfl⟩
    · intro x
      change _ ∧ cut d k (hi x.right.val) ≤ cut d (k+1) (hi x.right.val)
      exact ⟨le_rfl, by unfold cut; omega⟩

private theorem cofinal (n : ℕ) : IsRightCofinal (nerveMap (incl.{u} n)) := by
  apply (isCofinal_iff_isRightCofinal _).1
  apply (isCofinal_nerveMap_iff _).2
  intro i
  let c := point i (lo i) (lo i) le_rfl (valid i) le_rfl (by omega)
  apply isWeaklyContractible_nerve_of_zigzag_const c
  refine (step i _ _ ?_).trans ((contract i n).trans (step i _ _ ?_))
  · intro x
    change lo x.right.val ≤ cut i n (lo x.right.val) ∧ cut i n (hi x.right.val) ≤ hi x.right.val
    have := valid x.right.val
    have := bound x.right.val
    unfold cut
    omega
  · intro x
    change cut i 0 (lo x.right.val) ≤ lo i ∧ lo i ≤ cut i 0 (hi x.right.val)
    have := (sub i x.right.val).1 (leOfHom x.hom)
    have := valid x.right.val
    unfold cut
    omega

private theorem mem_spine (k : ℕ) {r : ℕ}
    (x : (Δ[(List.replicate k 1).sum] : SSet.{u}) _⦋r⦌) :
    x ∈ (necklaceSubcomplex (List.replicate k 1)).obj _ ↔
      (x (Fin.last r) : ℕ) ≤ x 0 + 1 := by
  induction k with
  | zero =>
    have h : (x (Fin.last r) : ℕ) < 0 + 1 := (x (Fin.last r)).isLt
    exact iff_of_true (show x ∈ (⊤ : (Δ[0] : SSet.{u}).Subcomplex).obj _ from trivial) (by omega)
  | succ k ih =>
    let N := (List.replicate k 1).sum
    change (Δ[1 + N] : SSet.{u}) _⦋r⦌ at x
    change x ∈ (segmentFace 0 1 (1 + N)).obj _ ∨
      x ∈ ((necklaceSubcomplex (List.replicate k 1)).image
        (stdSimplex.map (SimplexCategory.subinterval 1 N le_rfl))).obj _ ↔ (x (Fin.last r) : ℕ) ≤ x 0 + 1
    rw [mem_segmentFace_iff, Subcomplex.image_obj]
    constructor
    · rintro (h | ⟨y, hy, rfl⟩)
      · have := h (Fin.last r)
        omega
      · rw [stdSimplex_map_subinterval_app_apply, stdSimplex_map_subinterval_app_apply]
        have := (ih y).1 hy
        omega
    · intro h
      by_cases h₀ : (x 0 : ℕ) = 0
      · left
        intro i
        have : (x i : ℕ) ≤ x (Fin.last r) := stdSimplex.monotone_apply x (Fin.le_last i)
        omega
      · right
        have hx : x ∈ (segmentFace 1 N (1 + N)).obj _ := by
          rw [mem_segmentFace_iff]
          intro i
          have : (x 0 : ℕ) ≤ x i := stdSimplex.monotone_apply x (Fin.zero_le i)
          have : (x i : ℕ) < 1 + N + 1 := (x i).isLt
          omega
        rw [← range_subinterval _ _ _ le_rfl] at hx
        obtain ⟨y, rfl⟩ := hx
        refine ⟨y, (ih y).2 ?_, rfl⟩
        rw [stdSimplex_map_subinterval_app_apply, stdSimplex_map_subinterval_app_apply] at h
        omega

private def ordIso (n : ℕ) : (Δ[n] : SSet.{u}) ≅ nerve (Ord.{u} n)ᵒᵈᵒᵖ :=
  stdSimplex.isoNerve n ≪≫ nerveFunctor.mapIso
    (Cat.isoOfEquiv (C := Cat.of (Ord n)) (D := Cat.of (Ord n)ᵒᵈᵒᵖ)
      ((OrderIso.dualDual (Ord n)).equivalence.trans (orderDualEquivalence (Ord n)ᵒᵈ))
      (fun _ ↦ rfl) (fun _ ↦ rfl))

private def chart (n : ℕ) : twistedArrow (Δ[n] : SSet.{u}) ≅ nerve (Interval n) :=
  Functor.isoWhiskerLeft twistedArrowOrdinal.op (ordIso n) ≪≫ twistedIndexIso (Ord n)ᵒᵈ

private theorem mem_chart (k : ℕ) (d : SimplexCategory)
    (x : (twistedArrow (Δ[(List.replicate k 1).sum] : SSet.{u})).obj (op d)) :
    x ∈ (necklaceSubcomplex (List.replicate k 1)).obj (op (twistedArrowOrdinal.obj d)) ↔
      hi (((chart _).hom.app (op d) x).obj 0) ≤ lo (((chart _).hom.app (op d) x).obj 0) + 1 := by
  let r := (twistedArrowOrdinal.obj d).len
  let y : (Δ[(List.replicate k 1).sum] : SSet.{u}) _⦋r⦌ := x
  refine (mem_spine k y).trans ?_
  let z := (ordIso _).hom.app (op (twistedArrowOrdinal.obj d)) y
  change _ ↔ hi (((twistedIndexIso _).hom.app (op d) z).obj 0) ≤
    lo (((twistedIndexIso _).hom.app (op d) z).obj 0) + 1
  unfold hi lo
  rw [twistedIndexIso_hom_app_obj]
  change _ ↔ (y ((inr' d d).toOrderHom (0 : Fin (d.len+1)).rev) : ℕ) ≤
    y ((inl' d d).toOrderHom 0) + 1
  have h₀ : (inl' d d).toOrderHom 0 = 0 := by rw [inl'_eval]; rfl
  have h₁ : (inr' d d).toOrderHom (0 : Fin (d.len+1)).rev = Fin.last r := by
    apply Fin.ext
    rw [inr'_eval]
    change d.len + 1 + (0 : Fin (d.len+1)).rev.val = (twistedArrowOrdinal.obj d).len
    simp [twistedArrowOrdinal, tensorObjOf, Nat.add_assoc, Nat.add_comm]
  rw [h₀, h₁]

private theorem mono_incl (n : ℕ) : Mono (nerveMap (incl.{u} n)) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨d⟩
  rw [mono_iff_injective]
  intro x y e
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro i
  exact Subtype.ext (congrArg (fun z : ComposableArrows (Interval n) d.len ↦ z.obj i) e)

private theorem mem_range_incl {d : SimplexCategory}
    (x : (nerve (Interval.{u} n)).obj (op d)) :
    x ∈ (Subcomplex.range (nerveMap (incl n))).obj _ ↔ hi (x.obj 0) ≤ lo (x.obj 0) + 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact (y.obj 0).property
  · intro h
    have hx (i : Fin (d.len + 1)) : hi (x.obj i) ≤ lo (x.obj i) + 1 := by
      have := (sub (x.obj 0) (x.obj i)).1 (leOfHom (x.map (homOfLE (Fin.zero_le i))))
      omega
    refine ⟨(show Monotone (fun i ↦ (⟨x.obj i, hx i⟩ : Short n)) from
      fun _ _ hij ↦ leOfHom (x.map (homOfLE hij))).functor, ?_⟩
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

private theorem eqToIso_hom_ι {Z : SSet.{u}} {A B : Z.Subcomplex} (h : A = B) :
    (Subcomplex.eqToIso h).hom ≫ B.ι = A.ι := by
  subst B
  rfl

private theorem cofinal_of_range {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [Mono f] [Mono g] (h : Subcomplex.range f = Subcomplex.range g) (hg : IsRightCofinal g) :
    IsRightCofinal f := by
  have h₁ : IsIso (Subcomplex.toRange f) := isIso_of_mono_of_epi _
  have h₂ : IsIso (Subcomplex.toRange g) := isIso_of_mono_of_epi _
  let e := asIso (Subcomplex.toRange f) ≪≫ Subcomplex.eqToIso h ≪≫ (asIso (Subcomplex.toRange g)).symm
  have he : e.hom ≫ g = f := by
    change (Subcomplex.toRange f ≫ (Subcomplex.eqToIso h).hom ≫ inv (Subcomplex.toRange g)) ≫ g = f
    rw [Category.assoc, Category.assoc, (IsIso.inv_comp_eq _).mpr (Subcomplex.toRange_ι g).symm,
      eqToIso_hom_ι h, Subcomplex.toRange_ι]
  rw [← he]
  exact ((isCofinal_iff_isRightCofinal _).1 (isCofinal_of_isIso e.hom)).comp hg

private theorem mono_twistedSpine (k : ℕ) :
    Mono (Functor.whiskerLeft twistedArrowOrdinal.op
      (necklaceSubcomplex.{u} (List.replicate k 1)).ι) := by
  rw [NatTrans.mono_iff_mono_app]
  exact fun i ↦ (NatTrans.mono_iff_mono_app _).1
    (inferInstance : Mono (necklaceSubcomplex.{u} (List.replicate k 1)).ι)
    (twistedArrowOrdinal.op.obj i)

end TwistedSpine

/-- A twisted simplex belongs to the image of the spine exactly when its outermost
interval has length at most one. The endpoints are taken in the original simplex. -/
theorem mem_range_twistedSpine (k : ℕ) (d : SimplexCategory)
    (x : (Δ[(List.replicate k 1).sum] : SSet.{u}) _⦋(twistedArrowOrdinal.obj d).len⦌) :
    x ∈ (Subcomplex.range (Functor.whiskerLeft twistedArrowOrdinal.op
      (necklaceSubcomplex (List.replicate k 1)).ι)).obj (op d) ↔
      (x (Fin.last _) : ℕ) ≤ x 0 + 1 := by
  rw [← TwistedSpine.mem_spine k x]
  exact ⟨fun ⟨y, h⟩ ↦ h ▸ y.property, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩

open TwistedSpine in
/-- Twisting the inclusion of the spine is right cofinal, including in dimensions zero and one. -/
theorem isRightCofinal_twistedSpine (k : ℕ) :
    IsRightCofinal (Functor.whiskerLeft twistedArrowOrdinal.op
      (necklaceSubcomplex.{u} (List.replicate k 1)).ι) := by
  let N := (List.replicate k 1).sum
  let f : twistedArrow (necklaceSubcomplex.{u} (List.replicate k 1) : SSet) ⟶
      twistedArrow (Δ[N] : SSet.{u}) := Functor.whiskerLeft twistedArrowOrdinal.op
        (necklaceSubcomplex (List.replicate k 1)).ι
  have hf : Mono f := mono_twistedSpine k
  let e := chart.{u} N
  have h : IsRightCofinal (f ≫ e.hom) := by
    have := mono_incl.{u} N
    refine cofinal_of_range _ _ ?_ (cofinal N)
    ext ⟨d⟩ x
    obtain ⟨y, rfl⟩ := (asIso (e.hom.app (op d))).toEquiv.surjective x
    change e.hom.app (op d) y ∈ _ ↔ e.hom.app (op d) y ∈ _
    rw [mem_range_incl, ← mem_chart k d y, Subcomplex.range_comp, Subcomplex.image_obj]
    constructor
    · rintro ⟨z, ⟨a, rfl⟩, h⟩
      rw [← (asIso (e.hom.app (op d))).toEquiv.injective h]
      exact a.property
    · intro hy
      exact ⟨y, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
  have hc := h.comp ((isCofinal_iff_isRightCofinal _).1 (isCofinal_of_isIso e.inv))
  simpa only [Category.assoc, e.hom_inv_id, Category.comp_id] using hc

/-- Restriction to the twisted spine is a trivial Kan fibration on sections of any
right fibration. In particular, families of sections on the spine extend strictly,
relative to any subcomplex of the parameter space. -/
theorem rlp_monomorphisms_sectionSpaceRestrictTo_twistedSpine (k : ℕ)
    {X Y : SSet.{u}} {p : X ⟶ Y} (hp : rightFibrations p)
    {g : twistedArrow (Δ[(List.replicate k 1).sum] : SSet.{u}) ⟶ Y}
    {g' : twistedArrow (necklaceSubcomplex (List.replicate k 1) : SSet.{u}) ⟶ Y}
    (h : Functor.whiskerLeft twistedArrowOrdinal.op (necklaceSubcomplex (List.replicate k 1)).ι ≫
      g = g') :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (sectionSpaceRestrictTo p _ h) := by
  have hm := TwistedSpine.mono_twistedSpine.{u} k
  have hf := fibration_sectionSpaceRestrictTo hp _ h
  have hk : (sectionSpace p g).KanComplex := kanComplex_sectionSpace_right hp g
  obtain ⟨t, ⟨H⟩, ⟨K⟩⟩ := (hasSimplicialHomotopyInverse_sectionSpaceRestrictTo_iff p _ h).2
    ((isRightCofinal_twistedSpine k).hasSimplicialHomotopyInverse_restriction hp g)
  exact @rlp_monomorphisms_of_fibration_of_homotopyInverse _ _ hk _ hf t H K

end

end HigherToposTheory.WeakExponentialLimit
