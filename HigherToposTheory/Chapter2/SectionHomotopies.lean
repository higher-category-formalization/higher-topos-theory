module

public import HigherToposTheory.Chapter2.LeftAnodynePrism
public import HigherToposTheory.Chapter2.OneSidedFibrationDuality

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Products.Basic

/-!
# Homotopies fixing a section

HTT Proposition 2.1.2.11 (April 9, 2017, printed p. 65, PDF p. 83) uses
a section and a simplicial homotopy in its lifting argument. Agreement
on the section cylinder requires the homotopy to fix the section at
every time. The endpoint equations together with this fixed-section
equation suffice for the left-anodyne conclusion, and dually for the
right-anodyne conclusion (used in HTT Theorem 4.1.3.1 and Lemma 6.1.2.6)
when the homotopy runs from the identity to the retraction composite.

The literal fiberwise statement fails over the standard point (both for
left anodyne maps and dually for right anodyne maps). In the nerve of a
one-object category with an absorbing endomorphism, that endomorphism
can give a homotopy from the constant map to the identity. The nerve of
the ordinary undercategory projection then supplies a left fibration
that detects failure of lifting. This formalizes the obstruction
recorded in [HCF #355](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/355)
using the multiplicative monoid of natural numbers.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

open Opposite

universe u

namespace HigherToposTheory

noncomputable section

private theorem whiskerLeft_initialEndpoint {X : SSet.{u}} :
    X ◁ initialEndpoint.ι =
      fst X (initialEndpoint : SSet.{u}) ≫ (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerLeft_fst, Category.assoc, SSet.ι₀_fst, Category.comp_id]
  · rw [whiskerLeft_snd, Category.assoc, SSet.ι₀_snd]
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    apply SSet.stdSimplex.ext
    intro j
    change z.2.val j = 0
    have hz := z.2.property
    change z.2.val ∈ (stdSimplex.face {0}).obj (Opposite.op ⦋n⦌) at hz
    rw [stdSimplex.mem_face_iff] at hz
    exact Finset.mem_singleton.mp (hz j)

/-- A simplicial homotopy from `p ≫ s` to the identity that fixes the section
throughout the interval makes the section left anodyne. The section-cylinder
equality is the extra hypothesis needed by the argument of HTT 2.1.2.11. -/
theorem isLeftAnodyne_of_section_fixedHomotopy {S X : SSet.{u}}
    (p : X ⟶ S) (s : S ⟶ X) (hs : s ≫ p = 𝟙 S)
    (h : X ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (h₀ : SSet.ι₀ ≫ h = p ≫ s) (h₁ : SSet.ι₁ ≫ h = 𝟙 X)
    (hfix : (s ▷ (Δ[1] : SSet.{u})) ≫ h = fst S (Δ[1] : SSet.{u}) ≫ s) :
    IsLeftAnodyne s := by
  intro Y Z q hq
  constructor
  intro g k sq
  let : Mono s := mono_of_mono_fac hs
  let E := (initialEndpoint : SSet.{u})
  let D := (Δ[1] : SSet.{u})
  let P := CategoryTheory.Functor.PushoutObjObj.ofHasPushout
    (curriedTensor SSet.{u}) s initialEndpoint.ι
  -- The top map on the pushout is prescribed on the initial end and on the section cylinder.
  let a := fst X E ≫ p ≫ g
  let b := fst S D ≫ g
  have hab : (s ▷ E) ≫ a = (S ◁ initialEndpoint.ι) ≫ b := by
    dsimp only [a, b]
    rw [← Category.assoc, whiskerRight_fst, Category.assoc, ← Category.assoc s p,
      hs, Category.id_comp, ← Category.assoc, whiskerLeft_fst]
  let t := P.isPushout.desc a b hab
  let v := h ≫ k
  have hv : t ≫ q = P.ι ≫ v := by
    apply P.isPushout.hom_ext
    · rw [← Category.assoc, P.isPushout.inl_desc, ← Category.assoc, P.inl_ι]
      change a ≫ q = (X ◁ initialEndpoint.ι) ≫ h ≫ k
      dsimp only [a]
      simp only [E, whiskerLeft_initialEndpoint, Category.assoc, reassoc_of% h₀, sq.w]
    · rw [← Category.assoc, P.isPushout.inr_desc, ← Category.assoc, P.inr_ι]
      change b ≫ q = (s ▷ D) ≫ h ≫ k
      rw [← Category.assoc, hfix]
      dsimp only [b]
      simp only [D, Category.assoc, sq.w]
  let cylSq : CommSq t P.ι q v := ⟨hv⟩
  let : HasLiftingProperty P.ι q :=
    (isLeftFibration_iff_initialEndpoint_pushoutProduct q).1 hq s
  let : cylSq.HasLift := HasLiftingProperty.sq_hasLift cylSq
  have comp_inr : (s ▷ D) ≫ cylSq.lift = b := by
    change ((curriedTensor SSet.{u}).map s).app (Δ[1] : SSet.{u}) ≫ cylSq.lift = b
    rw [← P.inr_ι, Category.assoc, cylSq.fac_left]
    exact P.isPushout.inr_desc _ _ _
  refine CommSq.HasLift.mk' ⟨SSet.ι₁ ≫ cylSq.lift, ?_, ?_⟩
  · rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, comp_inr]
    dsimp only [b]
    rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp]
  · rw [Category.assoc, cylSq.fac_right]
    change SSet.ι₁ ≫ h ≫ k = k
    rw [← Category.assoc, h₁, Category.id_comp]

section OppositeDual

private def opProdHom (X Y : SSet.{u}) : X.op ⊗ Y.op ⟶ (X ⊗ Y).op where
  app _ := ↾fun z => SSet.opObjEquiv.symm (SSet.opObjEquiv z.1, SSet.opObjEquiv z.2)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro z
    apply SSet.opObjEquiv.injective
    simp only [types_comp_apply, Equiv.apply_symm_apply, SSet.op_map]
    rfl

private theorem opProdHom_fst (X Y : SSet.{u}) :
    opProdHom X Y ≫ SSet.opFunctor.map (fst X Y) = fst X.op Y.op := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  rfl

private theorem whiskerRight_opProdHom {X X' Y : SSet.{u}} (f : X ⟶ X') :
    (SSet.opFunctor.map f ▷ Y.op) ≫ opProdHom X' Y =
      opProdHom X Y ≫ SSet.opFunctor.map (f ▷ Y) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  rfl

private def opHomotopy {X Y : SSet.{u}} (h : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y) :
    X.op ⊗ (Δ[1] : SSet.{u}) ⟶ Y.op :=
  (X.op ◁ (SSet.stdSimplex.opIso ⦋1⦌).inv) ≫ opProdHom X Δ[1] ≫ SSet.opFunctor.map h

private theorem ι₀_opHomotopy {X Y : SSet.{u}} (h : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y) :
    SSet.ι₀ ≫ opHomotopy h = SSet.opFunctor.map (SSet.ι₁ ≫ h) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.opObjEquiv.injective
  refine congrArg (h.app (op ⦋n⦌)) (Prod.ext rfl ?_)
  apply SSet.stdSimplex.ext
  intro i
  change ((0 : Fin 2).rev) = 1
  rfl

private theorem ι₁_opHomotopy {X Y : SSet.{u}} (h : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y) :
    SSet.ι₁ ≫ opHomotopy h = SSet.opFunctor.map (SSet.ι₀ ≫ h) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.opObjEquiv.injective
  refine congrArg (h.app (op ⦋n⦌)) (Prod.ext rfl ?_)
  apply SSet.stdSimplex.ext
  intro i
  change ((1 : Fin 2).rev) = 0
  rfl

private theorem whiskerRight_opHomotopy {S X Y : SSet.{u}} (s : S ⟶ X)
    (h : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y) :
    (SSet.opFunctor.map s ▷ (Δ[1] : SSet.{u})) ≫ opHomotopy h =
      opHomotopy ((s ▷ (Δ[1] : SSet.{u})) ≫ h) := by
  unfold opHomotopy
  rw [← Category.assoc, ← Category.assoc, ← whisker_exchange, Category.assoc, Category.assoc,
    ← Category.assoc (SSet.opFunctor.map s ▷ (Δ[1] : SSet.{u}).op), whiskerRight_opProdHom,
    Category.assoc, CategoryTheory.Functor.map_comp]

private theorem opHomotopy_fst_comp {S Y : SSet.{u}} (f : S ⟶ Y) :
    opHomotopy (fst S (Δ[1] : SSet.{u}) ≫ f) = fst S.op (Δ[1] : SSet.{u}) ≫ SSet.opFunctor.map f := by
  unfold opHomotopy
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc (opProdHom S Δ[1]), opProdHom_fst,
    ← Category.assoc, whiskerLeft_fst]

private theorem isRightAnodyne_iff_op_isLeftAnodyne {A B : SSet.{u}} (f : A ⟶ B) :
    IsRightAnodyne f ↔ IsLeftAnodyne (SSet.opFunctor.map f) := by
  rw [isLeftAnodyne_iff_op_isRightAnodyne]
  let e : Arrow.mk (SSet.opFunctor.map (SSet.opFunctor.map f)) ≅ Arrow.mk f :=
    Arrow.isoMk (SSet.opFunctorCompOpFunctorIso.app A) (SSet.opFunctorCompOpFunctorIso.app B)
      (SSet.opFunctorCompOpFunctorIso.hom.naturality f).symm
  constructor
  · intro hf X Y p hp
    exact (HasLiftingProperty.iff_of_arrow_iso_left e p).2 (hf p hp)
  · intro hf X Y p hp
    exact (HasLiftingProperty.iff_of_arrow_iso_left e p).1 (hf p hp)

/-- Dual to `isLeftAnodyne_of_section_fixedHomotopy`: a simplicial homotopy from
the identity to `p ≫ s` that fixes the section throughout the interval makes
the section right anodyne. This is the right-anodyne form of the corrected
HTT Proposition 2.1.2.11 used in HTT Theorem 4.1.3.1 and Lemma 6.1.2.6. -/
theorem isRightAnodyne_of_section_fixedHomotopy {S X : SSet.{u}}
    (p : X ⟶ S) (s : S ⟶ X) (hs : s ≫ p = 𝟙 S)
    (h : X ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (h₀ : SSet.ι₀ ≫ h = 𝟙 X) (h₁ : SSet.ι₁ ≫ h = p ≫ s)
    (hfix : (s ▷ (Δ[1] : SSet.{u})) ≫ h = fst S (Δ[1] : SSet.{u}) ≫ s) :
    IsRightAnodyne s := by
  rw [isRightAnodyne_iff_op_isLeftAnodyne]
  refine isLeftAnodyne_of_section_fixedHomotopy (SSet.opFunctor.map p) (SSet.opFunctor.map s)
    (by rw [← CategoryTheory.Functor.map_comp, hs, CategoryTheory.Functor.map_id])
    (opHomotopy h) ?_ ?_ ?_
  · rw [ι₀_opHomotopy, h₁, CategoryTheory.Functor.map_comp]
  · rw [ι₁_opHomotopy, h₀, CategoryTheory.Functor.map_id]
  · rw [whiskerRight_opHomotopy, hfix, opHomotopy_fst_comp]

end OppositeDual

section Counterexample

private abbrev M := SingleObj ℕ
private abbrev base : M := SingleObj.star ℕ
private def zeroEnd : base ⟶ base := (0 : ℕ)
private abbrev star₁ : Under base := Under.mk (𝟙 base)
private abbrev Q := Under.forget base
private abbrev X : SSet := nerve M
private abbrev Y : SSet := nerve (Under base)
private abbrev S : SSet := Δ[0]
private abbrev p : X ⟶ S := SSet.stdSimplex.isTerminalObj₀.from X
private abbrev s : S ⟶ X := SSet.const (nerveEquiv.symm base)
private abbrev q : Y ⟶ X := nerveMap Q
private abbrev g : S ⟶ Y := SSet.const (nerveEquiv.symm star₁)

private theorem cofibered : CofiberedInGroupoids Q := by
  constructor
  · intro x y f
    refine ⟨Under.mk (x.hom ≫ f), Under.homMk f rfl, rfl, ?_⟩
    exact Category.comp_id f
  · intro u v f w
    constructor
    · intro g h he
      apply Under.UnderMorphism.ext
      exact congrArg (fun z => z.val.2) he
    · rintro ⟨⟨g, k⟩, e⟩
      change f.right ≫ k = g.right at e
      have hk : v.hom ≫ k = w.hom := by
        rw [← Under.w f, Category.assoc, e, Under.w g]
      refine ⟨Under.homMk k hk, Subtype.ext (Prod.ext ?_ rfl)⟩
      apply Under.UnderMorphism.ext
      exact e

private theorem q_left : IsLeftFibration q :=
  (cofiberedInGroupoids_iff_isLeftFibration_nerveMap Q).1 cofibered

private theorem chosenSquare : CommSq g s q (𝟙 X) := by
  constructor
  have h : q.app (Opposite.op ⦋0⦌) (nerveEquiv.symm star₁) = nerveEquiv.symm base :=
    nerveMap_app_mk₀ Q star₁
  exact (SSet.const_comp (nerveEquiv.symm star₁) q).trans
    ((congrArg (fun v => (SSet.const v : S ⟶ X)) h).trans (Category.comp_id s).symm)

private theorem s_notLeftAnodyne : ¬ IsLeftAnodyne s := by
  intro hs
  let : HasLiftingProperty s q := hs q q_left
  let l := chosenSquare.lift
  let φ : (Δ[1] : SSet) ⟶ X :=
    SSet.yonedaEquiv.symm (nerve.edgeMk zeroEnd).edge
  let x := SSet.yonedaEquiv (φ ≫ l)
  have baseAt (i : Fin 2) : SSet.stdSimplex.δ i ≫ φ = s := by
    fin_cases i
    · apply (SSet.yonedaEquiv (n := ⦋0⦌)).injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
      exact (congrArg (fun (z : X _⦋1⦌) => X.δ 0 z)
        (Equiv.apply_symm_apply SSet.yonedaEquiv (nerve.edgeMk zeroEnd).edge)).trans
        (nerve.edgeMk zeroEnd).tgt_eq
    · apply (SSet.yonedaEquiv (n := ⦋0⦌)).injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
      exact (congrArg (fun (z : X _⦋1⦌) => X.δ 1 z)
        (Equiv.apply_symm_apply SSet.yonedaEquiv (nerve.edgeMk zeroEnd).edge)).trans
        (nerve.edgeMk zeroEnd).src_eq
  have hsrc : Y.δ 1 x = nerveEquiv.symm star₁ := by
    change Y.δ 1 (SSet.yonedaEquiv (φ ≫ l)) = _
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, baseAt, chosenSquare.fac_left]
    exact SSet.yonedaEquiv_const _
  have htgt : Y.δ 0 x = nerveEquiv.symm star₁ := by
    change Y.δ 0 (SSet.yonedaEquiv (φ ≫ l)) = _
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, baseAt, chosenSquare.fac_left]
    exact SSet.yonedaEquiv_const _
  let e : Y.Edge (nerveEquiv.symm star₁) (nerveEquiv.symm star₁) := SSet.Edge.mk x hsrc htgt
  let e' : star₁ ⟶ star₁ := nerve.homEquiv e
  have hx : q.app _ e.edge = (nerve.edgeMk zeroEnd).edge := by
    change q.app _ (SSet.yonedaEquiv (φ ≫ l)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, chosenSquare.fac_right, Category.comp_id]
    exact Equiv.apply_symm_apply _ _
  have hm : nerve.edgeMk e' = e := by
    apply nerve.homEquiv.injective
    exact nerve.homEquiv_edgeMk e'
  have he : (nerve.edgeMk e').map q = nerve.edgeMk zeroEnd := by
    apply SSet.Edge.ext
    change q.app _ (nerve.edgeMk e').edge = _
    exact (congrArg (fun edge => q.app _ edge.edge) hm).trans hx
  have he' : e'.right = zeroEnd := by
    have h := congrArg (fun edge => nerve.homEquiv edge) he
    exact (nerve.homEquiv_edgeMk_map_nerveMap e' Q).symm.trans
      (h.trans (nerve.homEquiv_edgeMk zeroEnd))
  let r : ℕ := e'.right
  have hr : r = 0 := he'
  have hw : r * 1 = 1 := Under.w e'
  have h1 : r = 1 := (Nat.mul_one r).symm.trans hw
  exact Nat.zero_ne_one (hr.symm.trans h1)

private abbrev I := ULift.{0} (Fin 2)

private def contractAt {a b : M × I} (f : a ⟶ b) : ℕ :=
  if b.2.down = 0 then 1 else if a.2.down = 0 then 0 else f.1

/-- At time zero the functor is constant. An arrow crossing to time one
maps to the absorbing endomorphism. At time one the functor is the identity. -/
private def intervalFunctor : M × I ⥤ M where
  obj _ := base
  map f := contractAt f
  map_id a := by
    change contractAt (𝟙 a) = (1 : ℕ)
    unfold contractAt
    by_cases h : a.2.down = 0 <;> simp [h, SingleObj.id_as_one]
  map_comp {a b c} f g := by
    change contractAt (f ≫ g) = contractAt g * contractAt f
    let ha : a.2.down ≤ b.2.down := leOfHom f.2
    let hb : b.2.down ≤ c.2.down := leOfHom g.2
    by_cases hC : c.2.down = 0
    · have hB : b.2.down = 0 := Fin.le_zero_iff.mp (hC ▸ hb)
      simp [contractAt, hC, hB]
    · by_cases hA : a.2.down = 0
      · by_cases hB : b.2.down = 0 <;> simp [contractAt, hA, hB, hC]
      · have hB : b.2.down ≠ 0 := fun h => hA (Fin.le_zero_iff.mp (h ▸ ha))
        simp [contractAt, hA, hB, hC, SingleObj.comp_as_mul]

private def nerveProduct : (nerve M ⊗ nerve I) ⟶ nerve (M × I) where
  app _ := ↾fun x => x.1.prod' x.2
  naturality _ _ _ := rfl

private def cylinderHomotopy : (X ⊗ (Δ[1] : SSet)) ⟶ X :=
  (X ◁ (SSet.stdSimplex.isoNerve 1).hom) ≫ nerveProduct ≫ nerveMap intervalFunctor


private theorem cylinderHomotopy_zero :
    (SSet.ι₀ : X ⟶ X ⊗ (Δ[1] : SSet)) ≫ cylinderHomotopy = p ≫ s := by
  have hr : (p ≫ s) = SSet.const (nerveEquiv.symm base) := SSet.comp_const _ _
  rw [hr]
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
  intro a ha
  rfl

private theorem eqToHom_as_one {a b : M} (h : a = b) : (eqToHom h : ℕ) = (1 : ℕ) := by
  cases h
  rfl

private theorem cylinderHomotopy_one :
    (SSet.ι₁ : X ⟶ X ⊗ (Δ[1] : SSet)) ≫ cylinderHomotopy = 𝟙 X := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
  intro a ha
  simp only [SingleObj.comp_as_mul, eqToHom_as_one]
  let m : ℕ := x.map' a (a + 1) (hij := by omega) (hjn := ha)
  change m = (1 : ℕ) * m * 1
  exact ((Nat.mul_one (1 * m)).trans (Nat.one_mul m)).symm

/-- The fiberwise homotopy and its two endpoints alone do not force a left-anodyne section. -/
theorem exists_fiberwiseHomotopy_section_not_leftAnodyne :
    ∃ (X : SSet.{0}) (p : X ⟶ Δ[0]) (s : Δ[0] ⟶ X)
      (h : X ⊗ (Δ[1] : SSet.{0}) ⟶ X),
      s ≫ p = 𝟙 (Δ[0] : SSet.{0}) ∧ h ≫ p = fst X Δ[1] ≫ p ∧
        SSet.ι₀ ≫ h = p ≫ s ∧ SSet.ι₁ ≫ h = 𝟙 X ∧ ¬ IsLeftAnodyne s :=
  ⟨X, p, s, cylinderHomotopy, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, cylinderHomotopy_zero,
    cylinderHomotopy_one, s_notLeftAnodyne⟩

/-- Dually, a fiberwise homotopy from the identity to `p ≫ s` and its two endpoints
alone do not force a right-anodyne section. -/
theorem exists_fiberwiseHomotopy_section_not_rightAnodyne :
    ∃ (X : SSet.{0}) (p : X ⟶ Δ[0]) (s : Δ[0] ⟶ X)
      (h : X ⊗ (Δ[1] : SSet.{0}) ⟶ X),
      s ≫ p = 𝟙 (Δ[0] : SSet.{0}) ∧ h ≫ p = fst X Δ[1] ≫ p ∧
        SSet.ι₀ ≫ h = 𝟙 X ∧ SSet.ι₁ ≫ h = p ≫ s ∧ ¬ IsRightAnodyne s := by
  let e : (Δ[0] : SSet.{0}).op ≅ Δ[0] := SSet.stdSimplex.opIso ⦋0⦌
  let p' : X.op ⟶ (Δ[0] : SSet.{0}) := SSet.opFunctor.map p ≫ e.hom
  let s' : (Δ[0] : SSet.{0}) ⟶ X.op := e.inv ≫ SSet.opFunctor.map s
  refine ⟨X.op, p', s', opHomotopy cylinderHomotopy,
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, ?_, ?_, ?_⟩
  · rw [ι₀_opHomotopy, cylinderHomotopy_one, CategoryTheory.Functor.map_id]
  · rw [ι₁_opHomotopy, cylinderHomotopy_zero, CategoryTheory.Functor.map_comp]
    dsimp only [p', s']
    rw [Category.assoc, ← Category.assoc e.hom e.inv, e.hom_inv_id, Category.id_comp]
  · intro hs'
    apply s_notLeftAnodyne
    rw [isLeftAnodyne_iff_op_isRightAnodyne]
    let arrIso : Arrow.mk s' ≅ Arrow.mk (SSet.opFunctor.map s) :=
      Arrow.isoMk e.symm (Iso.refl _) (by simp [s'])
    intro A B q hq
    exact (HasLiftingProperty.iff_of_arrow_iso_left arrIso q).1 (hs' q hq)

end Counterexample

end

end HigherToposTheory
