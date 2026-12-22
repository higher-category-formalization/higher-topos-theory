module

import HigherToposTheory.Chapter3.UnmarkedCartesianEquivalence
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter2.PosetNerveFibers
import HigherToposTheory.Chapter2.NerveCartesianFibrations
import HigherToposTheory.Chapter2.CartesianFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder

/-!
# Moving non-constant examples for HTT Proposition 3.1.3.5

1. Over the 1-simplex `nerve (Fin 2)`, consider `qOrd : Fin 3 →o Fin 2`
   sending `0 ↦ 0` and `1, 2 ↦ 1`. Its nerve `q : nerve (Fin 3) ⟶ nerve (Fin 2)`
   is a non-constant Cartesian fibration: the strict fiber over `0` is a point,
   the strict fiber over `1` is the walking arrow `Δ¹` (two distinct objects
   with a non-invertible edge `1 → 2` that fails to be Cartesian), and `q` is
   not a right fibration. Taking `X = nerve (Fin 3) ⊗ coherentIso` with the
   first projection `f : X ⟶ nerve (Fin 3)` gives an unmarked strong homotopy
   equivalence with `f ≫ r ≠ 𝟙 X`. `unmarkedCartesianEquivalence_tfae` deduces
   Cartesian-edge preservation, the marked Cartesian equivalence `X♮ ⟶ Y♮`,
   the marked strong inverse, and strict vertex-fiber equivalences automatically.

2. Over the nontrivial Kan complex `coherentIso` (with distinct vertices
   `x₀ ≠ x₁`), `Y = coherentIso ⊗ nerve (Fin 2) ⟶ coherentIso` is a Cartesian
   fibration whose fiber `nerve (Fin 2)` is not a Kan complex.
   `cartesianEquivalence_tfae_of_kanBase` upgrades fiberwise equivalences of
   `Y ⊗ coherentIso ⟶ Y` directly to a marked Cartesian equivalence and an
   unmarked strong homotopy inverse without an edge-preservation hypothesis.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace UnmarkedCartesianEquivalenceExamples

noncomputable section

/-! ### 1. Non-constant Cartesian fibration over `nerve (Fin 2)` with non-Cartesian edges -/

private def qOrd : Fin 3 →o Fin 2 where
  toFun
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 1
  monotone' := by decide

private theorem qOrd_fibered : qOrd.monotone.functor.IsFibered := by
  apply isFibered_orderHom_of_exists_greatest
  intro b k hk
  fin_cases b <;> fin_cases k
  · exact ⟨0, by decide, rfl, fun _ hx _ ↦ hx⟩
  · exact absurd hk (by decide)
  · exact ⟨0, by decide, rfl, fun x _ hx ↦ by
      fin_cases x <;> first | decide | exact absurd hx (by decide)⟩
  · exact ⟨1, by decide, rfl, fun _ hx _ ↦ hx⟩
  · exact ⟨0, by decide, rfl, fun x _ hx ↦ by
      fin_cases x <;> first | decide | exact absurd hx (by decide)⟩
  · exact ⟨2, by decide, rfl, fun _ hx _ ↦ hx⟩

private abbrev base : SSet.{0} := nerve (Fin 2)
private abbrev Y : SSet.{0} := nerve (Fin 3)
private abbrev walk : SSet.{0} := coherentIso.{0}
private abbrev X : SSet.{0} := Y ⊗ walk
private abbrev q : Y ⟶ base := nerveMap qOrd.monotone.functor
private abbrev f : X ⟶ Y := fst Y walk
private abbrev p : X ⟶ base := f ≫ q

private theorem q_cartesian : IsCartesianFibration q :=
  (isCartesianFibration_nerveMap_iff_isFibered _).2 qOrd_fibered

private theorem f_right : IsRightFibration f := by
  intro n i hi
  exact coherentIso.rlp_cylinder_fst Y _ (monomorphisms.infer_property _)

private theorem f_cartesian : IsCartesianFibration f :=
  ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge f).1 f_right).1

private theorem p_cartesian : IsCartesianFibration p :=
  isCartesianFibration_comp f_cartesian q_cartesian

-- The strict fibers of `q` over `0` and `1` have different sizes (1 vs 2 vertices),
-- so `q` is a genuinely non-constant Cartesian fibration.
example :
    (∀ x y : OrderHomFiber qOrd 0, x = y) ∧
    ∃ x y : OrderHomFiber qOrd 1, x ≠ y := by
  refine ⟨fun x y ↦ Subtype.ext ?_, ⟨1, rfl⟩, ⟨2, rfl⟩, by decide⟩
  rcases x with ⟨vx, hx⟩
  rcases y with ⟨vy, hy⟩
  fin_cases vx <;> fin_cases vy <;> first | rfl | (exfalso; revert hx hy; decide)

-- The vertical edge `1 → 2` in `nerve (Fin 3)` is NOT `q`-Cartesian,
-- so `q` is not a right fibration.
private def verticalEdge : (Δ[1] : SSet.{0}) ⟶ Y :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (by decide : (1 : Fin 3) ≤ 2)))

private theorem verticalEdge_not_cartesian : ¬ IsCartesianEdge q verticalEdge := by
  intro h
  have h' := (isCartesianEdge_nerveMap_iff_isStronglyCartesian_hom _ verticalEdge).1 h
  change qOrd.monotone.functor.IsStronglyCartesian
    (qOrd.monotone.functor.map (SSet.yonedaEquiv verticalEdge).hom)
    (SSet.yonedaEquiv verticalEdge).hom at h'
  have hy : SSet.yonedaEquiv verticalEdge =
      ComposableArrows.mk₁ (homOfLE (by decide : (1 : Fin 3) ≤ 2)) :=
    Equiv.apply_symm_apply _ _
  rw [hy] at h'
  have hle := (isStronglyCartesian_orderHom_iff qOrd (by decide : (1 : Fin 3) ≤ 2)).1 h'
    (2 : Fin 3) (by decide) (by decide)
  exact (by decide : ¬ (2 : Fin 3) ≤ 1) hle

example : ¬ IsRightFibration q := fun hR ↦
  verticalEdge_not_cartesian
    (((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge q).1 hR).2 verticalEdge)

-- The edge `0 → 1` over the nondegenerate base edge IS `q`-Cartesian.
private def cartesianEdge : (Δ[1] : SSet.{0}) ⟶ Y :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 3) ≤ 1)))

example : IsCartesianEdge q cartesianEdge := by
  apply (isCartesianEdge_nerveMap_iff_isStronglyCartesian_hom _ cartesianEdge).2
  change qOrd.monotone.functor.IsStronglyCartesian
    (qOrd.monotone.functor.map (SSet.yonedaEquiv cartesianEdge).hom)
    (SSet.yonedaEquiv cartesianEdge).hom
  have hy : SSet.yonedaEquiv cartesianEdge =
      ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 3) ≤ 1)) :=
    Equiv.apply_symm_apply _ _
  rw [hy]
  refine (isStronglyCartesian_orderHom_iff qOrd (by decide : (0 : Fin 3) ≤ 1)).2 ?_
  intro x _ hx
  fin_cases x <;> first | decide | exact absurd hx (by decide)

-- Unmarked strong homotopy inverse `r : Over.mk q ⟶ Over.mk p` over `base`.
private def sectionMap (v : walk _⦋0⦌) : Y ⟶ X := lift (𝟙 Y) (SSet.const v)

private def fOver : Over.mk p ⟶ Over.mk q := Over.homMk f rfl

private def rOver : Over.mk q ⟶ Over.mk p :=
  Over.homMk (sectionMap coherentIso.x₀) (by
    change lift (𝟙 Y) (SSet.const coherentIso.x₀) ≫ fst Y walk ≫ q = q
    rw [← Category.assoc, lift_fst, Category.id_comp])

private def cylinder : X ⊗ walk ⟶ X :=
  lift (fst _ _ ≫ f) (lift (fst _ _ ≫ snd Y walk) (snd X walk) ≫ coherentIso.sourceContraction)

private theorem unmarked_left_homotopy :
    StronglyHomotopic ((flatOver base).map (fOver ≫ rOver)) (𝟙 _) := by
  rw [show (𝟙 ((flatOver base).obj (Over.mk p))) = (flatOver base).map (𝟙 (Over.mk p)) from
    ((flatOver base).map_id _).symm]
  apply (stronglyHomotopic_flatOver_iff_coherentCylinder (fOver ≫ rOver) (𝟙 (Over.mk p))).2
  refine ⟨cylinder, ?_, ?_, ?_⟩
  · change cylinder ≫ f ≫ q = fst X walk ≫ f ≫ q
    rw [← Category.assoc, show cylinder ≫ f = fst X walk ≫ f from lift_fst _ _]
    rw [Category.assoc]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [cylinder, fOver, rOver, sectionMap]
    · simp only [cylinder, Category.assoc, lift_snd]
      have hArg : lift (𝟙 (Over.mk p).left) (SSet.const coherentIso.x₀) ≫
          lift (fst X walk ≫ snd Y walk) (snd X walk) =
          snd Y walk ≫ lift (𝟙 walk) (SSet.const coherentIso.x₀) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [← Category.assoc, hArg, Category.assoc, coherentIso.sourceContraction_equations.1]
      simp [fOver, rOver, sectionMap, SSet.comp_const]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [cylinder]
    · simp only [cylinder, Category.assoc, lift_snd]
      have hArg : lift (𝟙 (Over.mk p).left) (SSet.const coherentIso.x₁) ≫
          lift (fst X walk ≫ snd Y walk) (snd X walk) =
          snd Y walk ≫ lift (𝟙 walk) (SSet.const coherentIso.x₁) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [← Category.assoc, hArg, Category.assoc, coherentIso.sourceContraction_equations.2.1]
      simp

private theorem unmarked_right_homotopy :
    StronglyHomotopic ((flatOver base).map (rOver ≫ fOver)) (𝟙 _) := by
  have hId : rOver ≫ fOver = 𝟙 (Over.mk q) := Over.OverMorphism.ext (lift_fst _ _)
  rw [hId, (flatOver base).map_id]
  apply (stronglyHomotopic_flatOver_iff_coherentCylinder (𝟙 (Over.mk q)) (𝟙 (Over.mk q))).2
  exact ⟨fst Y walk, rfl, by simp, by simp⟩

-- The unmarked strong homotopy inverse is genuinely non-strict.
example : f ≫ rOver.left ≠ 𝟙 X := by
  intro h
  have hh := congrArg (fun k : X ⟶ X ↦ sectionMap coherentIso.x₁ ≫ k ≫ snd Y walk) h
  change sectionMap coherentIso.x₁ ≫ (f ≫ sectionMap coherentIso.x₀) ≫ snd Y walk =
    sectionMap coherentIso.x₁ ≫ 𝟙 X ≫ snd Y walk at hh
  simp only [sectionMap, Category.assoc, lift_fst_assoc, Category.id_comp, lift_snd] at hh
  have hv := congrArg (fun k : Y ⟶ walk ↦
    WalkingIso.equivBool ((k.app (op ⦋0⦌) (ComposableArrows.mk₀ (0 : Fin 3))).obj 0)) hh
  exact Bool.false_ne_true hv

-- Applying `unmarkedCartesianEquivalence_tfae` to the unmarked strong homotopy inverse
-- automatically deduces Cartesian-edge preservation, the marked Cartesian equivalence,
-- a marked strong inverse, and strict vertex-fiber equivalences over both vertices.
example :
    (∀ e : (Δ[1] : SSet.{0}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f)) ∧
    (∃ m : MarkedSSetOver.mk (natural p p_cartesian) p ⟶ MarkedSSetOver.mk (natural q q_cartesian) q,
      m.left.hom = f ∧ IsCartesianEquivalence m) ∧
    (∀ s : (Δ[0] : SSet.{0}) ⟶ base,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap (p := p) (q := q) (r := f) rfl s)) := by
  have hTfae := unmarkedCartesianEquivalence_tfae p_cartesian q_cartesian f rfl
  have hUnmarked : ∃ r : Over.mk q ⟶ Over.mk p,
      StronglyHomotopic ((flatOver base).map (fOver ≫ r)) (𝟙 _) ∧
      StronglyHomotopic ((flatOver base).map (r ≫ fOver)) (𝟙 _) :=
    ⟨rOver, unmarked_left_homotopy, unmarked_right_homotopy⟩
  have h34 := (hTfae.out 3 4).1 hUnmarked
  have h31 := (hTfae.out 3 1).1 hUnmarked
  exact ⟨h34.1, h31, h34.2⟩

/-! ### 2. Unconditional printed 3.1.3.5 over the nontrivial Kan base `coherentIso` -/

private theorem walk_kan : walk.KanComplex := by
  let : coherentIso.{0}.KanComplex := (HomotopicalAlgebra.isFibrant_iff _).2
    ((SSet.modelCategoryQuillen.fibration_iff _).2
      (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
        coherentIso.rlp_terminal_from))
  exact inferInstance

private abbrev YKan : SSet.{0} := walk ⊗ base
private abbrev XKan : SSet.{0} := YKan ⊗ walk
private abbrev qKan : YKan ⟶ walk := fst walk base
private abbrev fKan : XKan ⟶ YKan := fst YKan walk
private abbrev pKan : XKan ⟶ walk := fKan ≫ qKan

private theorem qKan_cartesian : IsCartesianFibration qKan := by
  have hBase : IsCartesianFibration (stdSimplex.isTerminalObj₀.from base) :=
    isCartesianFibration_toPoint base
  have pb : IsPullback (snd walk base) qKan
      (stdSimplex.isTerminalObj₀.from base) (stdSimplex.isTerminalObj₀.from walk) :=
    { w := stdSimplex.isTerminalObj₀.hom_ext _ _
      isLimit' := ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ lift s.snd s.fst)
        (fun _ ↦ lift_snd _ _)
        (fun _ ↦ lift_fst _ _)
        (fun _ _ hm₁ hm₂ ↦ by
          apply CartesianMonoidalCategory.hom_ext
          · exact hm₂.trans (lift_fst _ _).symm
          · exact hm₁.trans (lift_snd _ _).symm)⟩ }
  exact isCartesianFibration_of_isPullback pb hBase

private theorem pKan_cartesian : IsCartesianFibration pKan := by
  have hfR : IsRightFibration fKan := fun _ _ _ ↦
    coherentIso.rlp_cylinder_fst YKan _ (monomorphisms.infer_property _)
  exact isCartesianFibration_comp
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge fKan).1 hfR).1
    qKan_cartesian

example :
    (∃ m : MarkedSSetOver.mk (natural pKan pKan_cartesian) pKan ⟶
        MarkedSSetOver.mk (natural qKan qKan_cartesian) qKan,
      m.left.hom = fKan ∧ IsCartesianEquivalence m) ∧
    (∃ r : Over.mk qKan ⟶ Over.mk pKan,
      StronglyHomotopic ((flatOver walk).map ((Over.homMk (V := Over.mk qKan) fKan rfl) ≫ r)) (𝟙 _) ∧
      StronglyHomotopic ((flatOver walk).map (r ≫ (Over.homMk (V := Over.mk qKan) fKan rfl))) (𝟙 _)) := by
  let : walk.KanComplex := walk_kan
  have hTfae := cartesianEquivalence_tfae_of_kanBase pKan_cartesian qKan_cartesian fKan rfl
  have hFib : ∀ s : (Δ[0] : SSet.{0}) ⟶ walk,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap (p := pKan) (q := qKan) (r := fKan) rfl s) :=
    fun s ↦ by
      apply SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms
      exact (monomorphisms SSet.{0}).rlp.of_isPullback
        (isPullback_baseChangeMap (p := pKan) (q := qKan) (r := fKan) rfl s)
        (coherentIso.rlp_cylinder_fst YKan)
  have h31 := (hTfae.out 3 1).1 hFib
  have h32 := (hTfae.out 3 2).1 hFib
  exact ⟨h31, h32⟩

/-! ### 3. Refutation of literal `(3) ⇒ (1)` and `(3) ⇒ (2)` without preservation -/

example :
    ∃ (X Y S : SSet.{0}) (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) (w : f ≫ q = p)
      (hp : IsCartesianFibration p) (hq : IsCartesianFibration q),
      (∀ s : (Δ[0] : SSet.{0}) ⟶ S, SimplicialMap.IsCategoricalEquivalence (baseChangeMap w s)) ∧
      (¬ ∃ m : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q,
        m.left.hom = f ∧ IsCartesianEquivalence m) ∧
      (¬ ∃ r : Over.mk q ⟶ Over.mk p,
        StronglyHomotopic ((flatOver S).map ((Over.homMk (V := Over.mk q) f w) ≫ r)) (𝟙 _) ∧
        StronglyHomotopic ((flatOver S).map (r ≫ (Over.homMk (V := Over.mk q) f w))) (𝟙 _)) :=
  exists_fiberwiseEquiv_not_unmarkedStrongInverse

end

end UnmarkedCartesianEquivalenceExamples
