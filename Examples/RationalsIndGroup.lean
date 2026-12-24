module

import HigherToposTheory.Chapter5.EquationalTheoryIndCategories
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# The rational numbers as an Ind-object of finitely presented groups

The additive group of rational numbers is the colimit of the sequence `ℤ → ℤ → ℤ → ⋯` whose `n`-th
map is multiplication by `n + 1`; the `n`-th copy of `ℤ` maps to the multiples of `1 / n!`. So
under the equivalence of HTT Example 5.3.0.1 it corresponds to the Ind-object given by this sequence
of infinite cyclic groups. This Ind-object is not representable: the group is not finitely
presented and not a finitely presentable object of the category of groups.
-/

open CategoryTheory Limits HigherToposTheory

namespace RationalsIndGroup

noncomputable section

/-- The additive group of rational numbers. -/
abbrev rationals : GrpCat.{0} := GrpCat.of (Multiplicative ℚ)

/-- The infinite cyclic group, which is finitely presented. -/
abbrev cyclic : FinitelyPresentedGroups.{0} := ⟨GrpCat.of (Multiplicative ℤ), inferInstance⟩

/-- Multiplication by an integer on the infinite cyclic group. -/
def mulBy (m : ℤ) : cyclic ⟶ cyclic :=
  ObjectProperty.homMk (GrpCat.ofHom (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft m)))

/-- The sequence `ℤ → ℤ → ℤ → ⋯` with multiplication by `n + 1` as the `n`-th map. -/
def sequence : ℕ ⥤ FinitelyPresentedGroups.{0} :=
  Functor.ofSequence (X := fun _ ↦ cyclic) fun n ↦ mulBy (n + 1)

/-- The homomorphism from the integers to the rationals with value `1 / n!` at `1`. -/
def stage (n : ℕ) : cyclic.obj ⟶ rationals :=
  GrpCat.ofHom (AddMonoidHom.toMultiplicative
    ((AddMonoidHom.mulRight (1 / (n.factorial : ℚ))).comp (Int.castAddHom ℚ)))

theorem stage_apply (n : ℕ) (k : ℤ) :
    stage n (Multiplicative.ofAdd k) = Multiplicative.ofAdd ((k : ℚ) * (1 / n.factorial)) := rfl

/-- The cocone of the maps `1 / n!`. -/
def cocone : sequence ⋙ finitelyPresentedGroupsInclusion ⟶
    (Functor.const ℕ).obj rationals :=
  NatTrans.ofSequence stage fun n ↦ by
    have h : (sequence ⋙ finitelyPresentedGroupsInclusion).map (homOfLE n.le_succ) =
        finitelyPresentedGroupsInclusion.map (mulBy (n + 1)) :=
      congrArg finitelyPresentedGroupsInclusion.map
        (Functor.ofSequence_map_homOfLE_succ (X := fun _ ↦ cyclic) (fun n ↦ mulBy (n + 1)) n)
    rw [h]
    refine GrpCat.ext fun k ↦ ?_
    let k' : ℤ := Multiplicative.toAdd (α := ℤ) k
    change (((n + 1 : ℤ) * k' : ℤ) : ℚ) * (1 / (n + 1).factorial) = (k' : ℚ) * (1 / n.factorial)
    rw [Nat.factorial_succ]
    push_cast
    field_simp

/-- The rational numbers are the colimit of the sequence. -/
theorem nonempty_isColimit : Nonempty (IsColimit (Cocone.mk rationals cocone)) := by
  have : ReflectsColimit (sequence ⋙ finitelyPresentedGroupsInclusion) (forget GrpCat.{0}) := by
    have : HasColimit (sequence ⋙ finitelyPresentedGroupsInclusion) :=
      ⟨_, GrpCat.FilteredColimits.colimitCoconeIsColimit _⟩
    exact reflectsColimit_of_reflectsIsomorphisms _ _
  refine ⟨isColimitOfReflects (forget GrpCat.{0}) (Types.FilteredColimit.isColimitOf' _ _
    (fun q ↦ ?_) fun n a b h ↦ ⟨n, 𝟙 n, ?_⟩)⟩
  · change Multiplicative ℚ at q
    obtain ⟨c, hc⟩ := Nat.dvd_factorial q.toAdd.den_pos le_rfl
    refine ⟨q.toAdd.den, Multiplicative.ofAdd (q.toAdd.num * (c : ℤ)), ?_⟩
    change q.toAdd = ((q.toAdd.num * (c : ℤ) : ℤ) : ℚ) * (1 / q.toAdd.den.factorial)
    have hd : (q.toAdd.den : ℚ) ≠ 0 := by exact_mod_cast q.toAdd.den_nz
    have hc' : (c : ℚ) ≠ 0 := by
      rintro h0
      have : c = 0 := by exact_mod_cast h0
      exact q.toAdd.den.factorial_ne_zero (by rw [hc, this, mul_zero])
    rw [hc]
    push_cast
    nth_rewrite 1 [← Rat.num_div_den q.toAdd]
    field_simp
  · change Multiplicative ℤ at a b
    have h' : (a.toAdd : ℚ) * (1 / n.factorial) = (b.toAdd : ℚ) * (1 / n.factorial) := h
    have hn : (1 / n.factorial : ℚ) ≠ 0 :=
      one_div_ne_zero (by exact_mod_cast n.factorial_ne_zero)
    have : a = b := Int.cast_injective (α := ℚ) (mul_right_cancel₀ hn h')
    rw [this]

/-- In the Ind-category the rational numbers are the colimit of the sequence of representable
objects. -/
theorem nonempty_iso_colimit_yoneda :
    Nonempty (groupsEquivIndFinitelyPresented.functor.obj rationals ≅
      colimit (sequence ⋙ Ind.yoneda)) := by
  obtain ⟨h⟩ := nonempty_isColimit
  let E := groupsEquivIndFinitelyPresented.{0}
  let e : (sequence ⋙ finitelyPresentedGroupsInclusion) ⋙ E.functor ≅ sequence ⋙ Ind.yoneda :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft sequence finitelyPresentedGroupsInclusion_comp_groupsEquivInd
  exact ⟨(isColimitOfPreserves E.functor h).coconePointsIsoOfNatIso (colimit.isColimit _) e⟩

/-- There is no injective homomorphism from the rational numbers to the integers. -/
theorem not_injective (f : ℚ →+ ℤ) : ¬ Function.Injective f := by
  intro hf
  have h : f 1 = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (m := |f 1| + 1) ⟨f (1 / (|f 1| + 1 : ℤ)), ?_⟩
      (lt_add_one _)
    rw [← smul_eq_mul, ← map_zsmul]
    congr 1
    have : ((|f 1| + 1 : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℤ) < |f 1| + 1).ne'
    rw [zsmul_eq_mul, mul_one_div_cancel this]
  exact one_ne_zero (hf (h.trans (map_zero f).symm))

/-- The additive group of rational numbers is not a finitely presentable object: otherwise the
identity would factor through a stage of the sequence. -/
theorem not_isFinitelyPresentable : ¬ IsFinitelyPresentable.{0} rationals := by
  intro _
  obtain ⟨h⟩ := nonempty_isColimit
  obtain ⟨n, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit h (𝟙 rationals)
  let f : Multiplicative ℚ →* Multiplicative ℤ := p.hom
  refine not_injective (AddMonoidHom.toMultiplicative.symm f) ?_
  exact Function.LeftInverse.injective (g := stage n) fun q ↦ ConcreteCategory.congr_hom hp q

theorem not_isFinitelyPresented : ¬ Group.IsFinitelyPresented (Multiplicative ℚ) := fun h ↦
  not_isFinitelyPresentable ((isFinitelyPresentable_iff_finitelyPresentedGroup rationals).2 h)

/-- The Ind-object of the rational numbers is not in the image of the Yoneda embedding. -/
theorem not_mem_essImage_yoneda :
    ¬ (Ind.yoneda (C := FinitelyPresentedGroups.{0})).essImage
      (groupsEquivIndFinitelyPresented.functor.obj rationals) := by
  rintro ⟨G, ⟨e⟩⟩
  let e' : G.obj ≅ rationals := groupsEquivIndFinitelyPresented.functor.preimageIso
    (finitelyPresentedGroupsInclusion_comp_groupsEquivInd.app G ≪≫ e)
  have := G.property
  exact not_isFinitelyPresented (Group.IsFinitelyPresented.equiv e'.groupIsoToMulEquiv)

end

end RationalsIndGroup
