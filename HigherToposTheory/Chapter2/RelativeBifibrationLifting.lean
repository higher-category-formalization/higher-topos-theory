module

public import HigherToposTheory.Chapter2.BifibrationFiberwiseEquivalence
public import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction

import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.EquivalenceCylinderExtension
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Relative lifting for fiberwise equivalences of bifibrations

HTT Lemma 2.4.7.8 and Proposition 2.4.7.9, April 2017, printed pp. 141–142
([PDF pp. 159–160](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=159)).

Let `p : X ⟶ Y` and `q : Y ⟶ S ⊗ T` be maps of simplicial sets such that `q` and `p ≫ q` are
bifibrations and `p` is a homotopy equivalence on the strict fiber over each vertex `(s, t)`. The
simplicial sets `S` and `T` are arbitrary.

* Lemma 2.4.7.8 (`exists_bifibration_relativeHomotopyExtension`). Let `i : A ⟶ B` be a
  monomorphism over `S ⊗ T`. Given `f₀ : A ⟶ X`, `g : B ⟶ Y` and a homotopy `H₀` over `S ⊗ T`
  from `i ≫ g` to `f₀ ≫ p`, there are an extension `f : B ⟶ X` of `f₀` and a homotopy
  `H : B ⊗ Δ[1] ⟶ Y` over `S ⊗ T` from `g` to `f ≫ p` that extends `H₀`. The source prints `T` for
  the target of `H`. It has to be `Y`, the common target of `g` and `f ≫ p` (hub issue #2123).
* Proposition 2.4.7.9 (`exists_retraction_of_bifibration_vertexFibers`). If `p` is a monomorphism,
  it has a retraction over `S ⊗ T`. The lemma gives more: `X` is a deformation retract of `Y` over
  `S ⊗ T`, by a homotopy that is constant on `X`
  (`exists_deformationRetraction_of_bifibration_vertexFibers`).

## Proof

A pair `(f, H)` as in the lemma is a map from `B` to the pullback of `X` and `Fun(Δ¹, Y)` that
classifies vertical edges of `Y` with a lift of the target to `X`. So the lemma is a lifting
property of the source evaluation from this pullback to `Y`, and it is enough to treat
`∂Δⁿ ⊆ Δⁿ`. As in the source, we pull back along `Δⁿ × Δⁿ ⟶ S × T`. Then `Y` is an ∞-category and
`p` is a categorical equivalence by Proposition 2.4.7.6. Each edge `{a} × Δ¹` of `H₀` lies in a
fiber, which is a Kan complex, so `H₀` is an equivalence cylinder
(`IsBifibration.isEquivalenceCylinder`). Lemma 2.4.6.3 extends it. The extension lies over the base
because maps to `Δⁿ × Δⁿ` are determined by their values on vertices, which all belong to `∂Δⁿ`
if `n ≥ 1`. For `n = 0` the base is a point, so this case needs no separate argument.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
open Opposite SSet SSet.HomotopyCategory
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ### Reduction to boundary inclusions -/

section Reduction

variable {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)

/-- The extension property of HTT Lemma 2.4.7.8 for a fixed map `i`. -/
private def HasRelativeHomotopyExtension {A B : SSet.{u}} (i : A ⟶ B) : Prop :=
  ∀ (f₀ : A ⟶ X) (g : B ⟶ Y) (H₀ : A ⊗ Δ[1] ⟶ Y),
    H₀ ≫ q = fst A Δ[1] ≫ i ≫ g ≫ q → ι₀ ≫ H₀ = i ≫ g → ι₁ ≫ H₀ = f₀ ≫ p →
    ∃ (f : B ⟶ X) (H : B ⊗ Δ[1] ⟶ Y), H ≫ q = fst B Δ[1] ≫ g ≫ q ∧
      ι₀ ≫ H = g ∧ ι₁ ≫ H = f ≫ p ∧ i ≫ f = f₀ ∧ (i ▷ Δ[1]) ≫ H = H₀

/-- The object that classifies the pairs `(f, H)`. A vertex consists of a vertex `x` of `X` and an
edge of `Y` with target `p x` in the fiber of `q` over `q (p x)`. -/
private noncomputable abbrev verticalArrows : SSet.{u} :=
  pullback (lift ((ihom (Δ[1] : SSet.{u})).map q) (arrowEndpoint Y 1))
    (lift (p ≫ q ≫ curry (snd Δ[1] Z)) p)

private noncomputable abbrev verticalArrowSource : verticalArrows p q ⟶ Y :=
  pullback.fst _ _ ≫ arrowEndpoint Y 0

variable {p q}

private theorem verticalArrows_condition {T : SSet.{u}} (H : T ⊗ Δ[1] ⟶ Y) (f : T ⟶ X) :
    curry ((β_ Δ[1] T).hom ≫ H) ≫ lift ((ihom (Δ[1] : SSet.{u})).map q) (arrowEndpoint Y 1) =
        f ≫ lift (p ≫ q ≫ curry (snd Δ[1] Z)) p ↔
      H ≫ q = fst T Δ[1] ≫ f ≫ p ≫ q ∧ ι₁ ≫ H = f ≫ p := by
  have hTarget : curry ((β_ Δ[1] T).hom ≫ H) ≫ arrowEndpoint Y 1 = ι₁ ≫ H := by
    rw [curry_arrowEndpoint, ← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc,
      SymmetricCategory.symmetry_assoc]
  have hBase : curry ((β_ Δ[1] T).hom ≫ H) ≫ (ihom (Δ[1] : SSet.{u})).map q =
      f ≫ p ≫ q ≫ curry (snd Δ[1] Z) ↔ H ≫ q = fst T Δ[1] ≫ f ≫ p ≫ q := by
    have h : f ≫ p ≫ q ≫ curry (snd Δ[1] Z) =
        curry ((β_ Δ[1] T).hom ≫ fst T Δ[1] ≫ f ≫ p ≫ q) := by
      rw [← Category.assoc p, ← Category.assoc f, ← curry_natural_left, whiskerLeft_snd,
        braiding_hom_fst_assoc]
    rw [← curry_natural_right, h, curry_injective.eq_iff, Category.assoc, cancel_epi]
  rw [comp_lift, comp_lift, hTarget]
  constructor
  · intro h
    exact ⟨hBase.1 (by simpa only [lift_fst] using congrArg (· ≫ fst _ _) h),
      by simpa only [lift_snd] using congrArg (· ≫ snd _ _) h⟩
  · rintro ⟨h₁, h₂⟩
    rw [hBase.2 h₁, h₂]

private theorem exists_cylinder_eq_curry {T : SSet.{u}} (k : T ⟶ (ihom (Δ[1] : SSet.{u})).obj Y) :
    ∃ H : T ⊗ Δ[1] ⟶ Y, k = curry ((β_ Δ[1] T).hom ≫ H) :=
  ⟨(β_ Δ[1] T).inv ≫ uncurry k, by rw [Iso.hom_inv_id_assoc, curry_uncurry]⟩

private theorem curry_arrowEndpoint_zero {T : SSet.{u}} (H : T ⊗ Δ[1] ⟶ Y) :
    curry ((β_ Δ[1] T).hom ≫ H) ≫ arrowEndpoint Y 0 = ι₀ ≫ H := by
  rw [curry_arrowEndpoint, ← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc,
    SymmetricCategory.symmetry_assoc]

private theorem comp_curry_braiding {A B : SSet.{u}} (i : A ⟶ B) (H : B ⊗ Δ[1] ⟶ Y) :
    i ≫ curry ((β_ Δ[1] B).hom ≫ H) = curry ((β_ Δ[1] A).hom ≫ (i ▷ Δ[1]) ≫ H) := by
  rw [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc]

private theorem hasRelativeHomotopyExtension_iff {A B : SSet.{u}} (i : A ⟶ B) :
    HasRelativeHomotopyExtension p q i ↔ HasLiftingProperty i (verticalArrowSource p q) := by
  constructor
  · refine fun hext ↦ ⟨fun {a g} sq ↦ ?_⟩
    obtain ⟨H₀, hH₀⟩ := exists_cylinder_eq_curry (a ≫ pullback.fst _ _)
    obtain ⟨hBase, hTarget⟩ := (verticalArrows_condition H₀ (a ≫ pullback.snd _ _)).1 (by
      rw [← hH₀, Category.assoc, pullback.condition, Category.assoc])
    have hSource : ι₀ ≫ H₀ = i ≫ g := by
      rw [← curry_arrowEndpoint_zero, ← hH₀, Category.assoc]
      exact sq.w
    have hi : i ≫ g ≫ q = (a ≫ pullback.snd _ _) ≫ p ≫ q := by
      rw [← Category.assoc, ← hSource, Category.assoc, hBase, SSet.ι₀_fst_assoc]
    obtain ⟨f, H, hH, hs, ht, hf, hr⟩ := hext _ g H₀ (by rw [hBase, hi]) hSource hTarget
    have hfg : f ≫ p ≫ q = g ≫ q := by
      rw [← Category.assoc, ← ht, Category.assoc, hH, SSet.ι₁_fst_assoc]
    refine ⟨⟨{
      l := pullback.lift _ f ((verticalArrows_condition H f).2 ⟨by rw [hH, hfg], ht⟩)
      fac_left := ?_
      fac_right := ?_ }⟩⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, comp_curry_braiding, hr, hH₀]
      · rw [Category.assoc, pullback.lift_snd, hf]
    · rw [pullback.lift_fst_assoc, curry_arrowEndpoint_zero, hs]
  · intro hlift f₀ g H₀ hBase hSource hTarget
    have hi : i ≫ g ≫ q = f₀ ≫ p ≫ q := by
      rw [← Category.assoc f₀, ← hTarget, Category.assoc, hBase, SSet.ι₁_fst_assoc]
    let a : A ⟶ verticalArrows p q := pullback.lift _ f₀
      ((verticalArrows_condition H₀ f₀).2 ⟨by rw [hBase, hi], hTarget⟩)
    have sq : CommSq a i (verticalArrowSource p q) g :=
      ⟨by rw [pullback.lift_fst_assoc, curry_arrowEndpoint_zero, hSource]⟩
    obtain ⟨H, hH⟩ := exists_cylinder_eq_curry (sq.lift ≫ pullback.fst _ _)
    obtain ⟨hb, ht⟩ := (verticalArrows_condition H (sq.lift ≫ pullback.snd _ _)).1 (by
      rw [← hH, Category.assoc, pullback.condition, Category.assoc])
    have hs : ι₀ ≫ H = g := by
      rw [← curry_arrowEndpoint_zero, ← hH, Category.assoc]
      exact sq.fac_right
    refine ⟨sq.lift ≫ pullback.snd _ _, H, ?_, hs, ht, ?_, ?_⟩
    · have hg := congrArg (ι₀ ≫ ·) hb
      rw [SSet.ι₀_fst_assoc, ← Category.assoc, hs] at hg
      rw [hb, hg]
    · rw [sq.fac_left_assoc, pullback.lift_snd]
    · have h : curry ((β_ Δ[1] A).hom ≫ (i ▷ Δ[1]) ≫ H) = curry ((β_ Δ[1] A).hom ≫ H₀) := by
        rw [← comp_curry_braiding, ← hH, sq.fac_left_assoc, pullback.lift_fst]
      simpa using curry_injective h

private theorem hasRelativeHomotopyExtension_of_boundaries {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (h : ∀ n : ℕ, HasRelativeHomotopyExtension p q (boundary.{u} n).ι) :
    HasRelativeHomotopyExtension p q i := by
  apply (hasRelativeHomotopyExtension_iff i).2
  have hr : (MorphismProperty.monomorphisms SSet.{u}).rlp (verticalArrowSource p q) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact (hasRelativeHomotopyExtension_iff _).1 (h n)
  exact hr i inferInstance

end Reduction

/-! ### Homotopies over the base of a bifibration -/

/-- The class of an edge is an isomorphism or not independently of the names of its endpoints. -/
private theorem isIso_homMk_mk'_edge_iff {Z : SSet.{u}} {x y : Z _⦋0⦌} (e : Edge x y)
    {s : Z _⦋1⦌} (h : e.edge = s) : IsIso (homMk (Edge.mk' s)) ↔ IsIso (homMk e) := by
  subst h
  obtain ⟨e, rfl, rfl⟩ := e
  rfl

/-- Let `q : Y ⟶ S ⊗ T` be a bifibration whose total space is an ∞-category. A homotopy of maps to
`Y` that is constant in `S ⊗ T` is an equivalence cylinder: its edge at each vertex lies in a
fiber of `q`, which is a Kan complex. -/
theorem IsBifibration.isEquivalenceCylinder {Y S T A : SSet.{u}} [Y.Quasicategory]
    {q : Y ⟶ S ⊗ T} (hq : IsBifibration q) {b : A ⟶ S ⊗ T} {H : A ⊗ Δ[1] ⟶ Y}
    (hH : H ≫ q = fst A Δ[1] ≫ b) : IsEquivalenceCylinder H := by
  rw [isEquivalenceCylinder_iff]
  intro a
  let s : S _⦋0⦌ := (b ≫ fst S T).app (op ⦋0⦌) a
  let t : T _⦋0⦌ := (b ≫ snd S T).app (op ⦋0⦌) a
  let v : (Δ[0] : SSet.{u}) ⟶ S ⊗ T := lift (SSet.const s) (SSet.const t)
  let e : (Δ[1] : SSet.{u}) ⟶ Y := lift (SSet.const a) (𝟙 _) ≫ H
  have he : e ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ v := by
    rw [Category.assoc, hH, lift_fst_assoc]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, SSet.const_comp, Category.assoc, lift_fst, SSet.comp_const]
    · rw [Category.assoc, SSet.const_comp, Category.assoc, lift_snd, SSet.comp_const]
  let : (pullback q v).KanComplex := hq.kanComplex_vertexFiber s t
  let l : (Δ[1] : SSet.{u}) ⟶ pullback q v := pullback.lift e _ he
  have := ((kanComplex_iff_quasicategory_and_isGroupoid (pullback q v)).1 inferInstance).2
  have : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv l))) := IsGroupoid.all_isIso _
  have hl : IsIso ((mapHomotopyCategory (pullback.fst q v)).map
      (homMk (Edge.mk' (SSet.yonedaEquiv l)))) := inferInstance
  rw [mapHomotopyCategory_map_homMk] at hl
  refine (isIso_homMk_mk'_edge_iff _ ?_).2 hl
  rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, pullback.lift_fst]
  rfl

/-- On the strict fibers of a map of bifibrations over a vertex `(s, t)`, a simplicial homotopy
equivalence is the same as a geometric weak homotopy equivalence, because the fibers are Kan
complexes. So the results below also apply to fiberwise weak homotopy equivalences. -/
theorem hasSimplicialHomotopyInverse_bifibrationVertexFiberMap_iff {X Y S T : SSet.{u}}
    (p : X ⟶ Y) (q : Y ⟶ S ⊗ T) (hpq : IsBifibration (p ≫ q)) (hq : IsBifibration q)
    (s : S _⦋0⦌) (t : T _⦋0⦌) :
    HasSimplicialHomotopyInverse
        (baseChangeMap (r := p) (q := q) (p := p ≫ q) rfl
          (lift (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (SSet.const t))) ↔
      simplicialGeometricWeakEquivalences
        (baseChangeMap (r := p) (q := q) (p := p ≫ q) rfl
          (lift (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (SSet.const t))) := by
  let v : (Δ[0] : SSet.{u}) ⟶ S ⊗ T := lift (SSet.const s) (SSet.const t)
  let : (pullback (p ≫ q) v).KanComplex := hpq.kanComplex_vertexFiber s t
  let : (pullback q v).KanComplex := hq.kanComplex_vertexFiber s t
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).symm.trans
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).symm

/-! ### HTT Lemma 2.4.7.8 -/

section Lifting

variable {X Y S T : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ S ⊗ T)
  (hpq : IsBifibration (p ≫ q)) (hq : IsBifibration q)
  (hFiber : ∀ (s : S _⦋0⦌) (t : T _⦋0⦌),
    HasSimplicialHomotopyInverse
      (baseChangeMap (r := p) (q := q) (p := p ≫ q) rfl
        (lift (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (SSet.const t))))

/-- Two maps from `Δⁿ × Δ¹` to `Δⁿ` that agree on `∂Δⁿ × Δ¹` are equal. For `n ≥ 1` the boundary
contains all vertices, and for `n = 0` the target is a point. -/
private theorem hom_ext_boundary_cylinder {n : ℕ} {a b : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n]}
    (h : ((boundary.{u} n).ι ▷ Δ[1]) ≫ a = ((boundary.{u} n).ι ▷ Δ[1]) ≫ b) : a = b := by
  cases n with
  | zero => exact stdSimplex.isTerminalObj₀.hom_ext _ _
  | succ n =>
    refine stdSimplex_hom_ext_of_surjective_vertices _ ?_ h
    rintro ⟨x, y⟩
    obtain ⟨x', rfl⟩ := surjective_vertices_boundary_ι (Nat.succ_pos n) x
    exact ⟨(x', y), rfl⟩

include hpq hq hFiber

private theorem hasRelativeHomotopyExtension_boundary (n : ℕ) :
    HasRelativeHomotopyExtension p q (boundary.{u} n).ι := by
  intro f₀ g H₀ hBase hSource hTarget
  let c : (Δ[n] : SSet.{u}) ⊗ Δ[n] ⟶ S ⊗ T := (g ≫ q ≫ fst S T) ⊗ₘ (g ≫ q ≫ snd S T)
  let d : (Δ[n] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[n] := lift (𝟙 _) (𝟙 _)
  have hd : d ≫ c = g ≫ q := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [c, d]
  let p' : pullback (p ≫ q) c ⟶ pullback q c := baseChangeMap rfl c
  let q' : pullback q c ⟶ Δ[n] ⊗ Δ[n] := pullback.snd q c
  have hq' : IsBifibration q' := hq.of_isPullback (IsPullback.of_hasPullback q c)
  have hpq' : IsBifibration (pullback.snd (p ≫ q) c) :=
    hpq.of_isPullback (IsPullback.of_hasPullback (p ≫ q) c)
  have hp' : SimplicialMap.IsCategoricalEquivalence p' :=
    categoricalEquivalence_baseChangeMap_of_bifibration_vertexFibers p q _ _ hpq hq hFiber
  have := hq'.innerFibration
  have := hpq'.innerFibration
  let : ((Δ[n] : SSet.{u}) ⊗ Δ[n]).Quasicategory :=
    quasicategory_of_innerFibration (snd _ _)
  let : (pullback q c).Quasicategory := quasicategory_of_innerFibration q'
  let : (pullback (p ≫ q) c).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (p ≫ q) c)
  let f₀' : (∂Δ[n] : SSet.{u}) ⟶ pullback (p ≫ q) c :=
    pullback.lift f₀ ((boundary n).ι ≫ d) (by
      rw [Category.assoc, hd, ← Category.assoc, ← hTarget, Category.assoc, hBase]
      simp)
  let g' : (Δ[n] : SSet.{u}) ⟶ pullback q c := pullback.lift g d hd.symm
  let H₀' : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ pullback q c :=
    pullback.lift H₀ (fst _ _ ≫ (boundary n).ι ≫ d) (by
      rw [hBase, Category.assoc, Category.assoc, hd])
  have hH₀' : H₀' ≫ q' = fst _ _ ≫ (boundary n).ι ≫ d := pullback.lift_snd _ _ _
  obtain ⟨f, H, -, hs, ht, hf, hH⟩ :=
    hasEquivalenceCylinderExtension p' hp' (boundary n).ι f₀' g' H₀'
      (hq'.isEquivalenceCylinder hH₀')
      (by
        apply pullback.hom_ext
        · simp [H₀', g', hSource]
        · simp [H₀', g'])
      (by
        apply pullback.hom_ext
        · simp [H₀', f₀', p', baseChangeMap_fst, hTarget]
        · simp [H₀', f₀', p', baseChangeMap_snd])
  have hHq : H ≫ q' = fst _ _ ≫ d := by
    have h : ((boundary n).ι ▷ Δ[1]) ≫ H ≫ q' = ((boundary n).ι ▷ Δ[1]) ≫ fst _ _ ≫ d := by
      rw [← Category.assoc, hH, hH₀', whiskerRight_fst_assoc]
    apply CartesianMonoidalCategory.hom_ext <;> apply hom_ext_boundary_cylinder
    · simpa only [Category.assoc] using congrArg (· ≫ fst _ _) h
    · simpa only [Category.assoc] using congrArg (· ≫ snd _ _) h
  refine ⟨f ≫ pullback.fst _ _, H ≫ pullback.fst _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hHq, Category.assoc, hd]
  · rw [← Category.assoc, hs, pullback.lift_fst]
  · rw [← Category.assoc, ht, Category.assoc, Category.assoc, baseChangeMap_fst]
  · rw [← Category.assoc, hf, pullback.lift_fst]
  · rw [← Category.assoc, hH, pullback.lift_fst]

/-- **HTT Lemma 2.4.7.8.** Let `q : Y ⟶ S ⊗ T` and `p ≫ q` be bifibrations such that `p : X ⟶ Y`
is a homotopy equivalence on the strict fiber over each vertex of `S ⊗ T`. Let `i : A ⟶ B` be a
monomorphism, `f₀ : A ⟶ X` and `g : B ⟶ Y`, and let `H₀` be a homotopy from `i ≫ g` to `f₀ ≫ p`
over `S ⊗ T`. Here `B` lies over `S ⊗ T` by `g ≫ q`. Then `f₀` extends to `f : B ⟶ X` over
`S ⊗ T`, and `H₀` extends to a homotopy `H` from `g` to `f ≫ p` over `S ⊗ T`.

`hBase` and `hTarget` force `f₀` to lie over `S ⊗ T`. The target of `H` is `Y`;
the source prints `T`. -/
theorem exists_bifibration_relativeHomotopyExtension {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (f₀ : A ⟶ X) (g : B ⟶ Y) (H₀ : A ⊗ Δ[1] ⟶ Y)
    (hBase : H₀ ≫ q = fst A Δ[1] ≫ i ≫ g ≫ q)
    (hSource : ι₀ ≫ H₀ = i ≫ g) (hTarget : ι₁ ≫ H₀ = f₀ ≫ p) :
    ∃ (f : B ⟶ X) (H : B ⊗ Δ[1] ⟶ Y),
      f ≫ p ≫ q = g ≫ q ∧ H ≫ q = fst B Δ[1] ≫ g ≫ q ∧
      ι₀ ≫ H = g ∧ ι₁ ≫ H = f ≫ p ∧ i ≫ f = f₀ ∧ (i ▷ Δ[1]) ≫ H = H₀ := by
  obtain ⟨f, H, hH, hs, ht, hf, hi⟩ := hasRelativeHomotopyExtension_of_boundaries i
    (hasRelativeHomotopyExtension_boundary p q hpq hq hFiber) f₀ g H₀ hBase hSource hTarget
  refine ⟨f, H, ?_, hH, hs, ht, hf, hi⟩
  rw [← Category.assoc, ← ht, Category.assoc, hH, SSet.ι₁_fst_assoc]

/-! ### HTT Proposition 2.4.7.9 -/

/-- Under the hypotheses of HTT Proposition 2.4.7.6, a monomorphism `p : X ⟶ Y` is the inclusion of
a deformation retract over `S ⊗ T`: there are a retraction `r` over `S ⊗ T` and a homotopy from
`𝟙 Y` to `r ≫ p` over `S ⊗ T` that is constant on `X`. -/
theorem exists_deformationRetraction_of_bifibration_vertexFibers [Mono p] :
    ∃ (r : Y ⟶ X) (H : Y ⊗ Δ[1] ⟶ Y),
      p ≫ r = 𝟙 X ∧ r ≫ p ≫ q = q ∧ ι₀ ≫ H = 𝟙 Y ∧ ι₁ ≫ H = r ≫ p ∧
      H ≫ q = fst Y Δ[1] ≫ q ∧ (p ▷ Δ[1]) ≫ H = fst X Δ[1] ≫ p := by
  obtain ⟨r, H, hr, hH, hs, ht, hp, hi⟩ :=
    exists_bifibration_relativeHomotopyExtension p q hpq hq hFiber p (𝟙 X) (𝟙 Y)
      (fst X Δ[1] ≫ p) (by simp) (by simp) (by simp)
  rw [Category.id_comp] at hr hH
  exact ⟨r, H, hp, hr, hs, ht, hH, hi⟩

/-- **HTT Proposition 2.4.7.9.** Under the hypotheses of HTT Proposition 2.4.7.6, a monomorphism
`p : X ⟶ Y` has a retraction over `S ⊗ T`. -/
theorem exists_retraction_of_bifibration_vertexFibers [Mono p] :
    ∃ r : Y ⟶ X, r ≫ p ≫ q = q ∧ p ≫ r = 𝟙 X := by
  obtain ⟨r, _, hp, hr, -⟩ :=
    exists_deformationRetraction_of_bifibration_vertexFibers p q hpq hq hFiber
  exact ⟨r, hr, hp⟩

end Lifting

end HigherToposTheory
