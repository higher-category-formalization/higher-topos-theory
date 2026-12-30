module

import HigherToposTheory.Chapter5.AccessibleIntersections
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Infinite descending intersection of accessible subcategories of `N(WithTop ℕ)`

A moving, completely unconditional witness to HTT Proposition 5.4.7.10
(`isIndAccessibleSubcategory_iInter`):

* Ambient accessible ∞-category: `C = nerve (ULift.{1} (WithTop ℕ))` in `SSet.{1}` (`IsIndAccessible.{0}`).
* Countably infinite family indexed by `n : ℕ`: `D_n` is the replete full subcategory spanned by
  the upper tail `{a : WithTop ℕ | (n : WithTop ℕ) ≤ a}`. Each `D_n` is equivalent to `C` and
  closed under all nonempty (hence all `ℵ₀`-filtered) colimits in `C`, so each `D_n` is an
  accessible subcategory of `C` (`IsIndAccessibleSubcategory.{0}`).
* The intersection `⋂_{n : ℕ} D_n` is strictly smaller than every `D_n` (it contains `⊤` and
  omits every finite `n : ℕ`, whereas `n ∈ D_n \ D_{n + 1}`), and is proved to be an accessible
  subcategory of `C` unconditionally by `isIndAccessibleSubcategory_iInter`.
-/

open CategoryTheory Limits Opposite Order SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.AccessibleIntersections

noncomputable section

/-- The ambient accessible ∞-category `N(ULift (WithTop ℕ))`. -/
abbrev ambient : SSet.{1} := nerve (ULift.{1} (WithTop ℕ))

/-- The comparison from the homotopy category of `ambient` to `ULift (WithTop ℕ)`. -/
abbrev label : ambient.HomotopyCategory ⥤ ULift.{1} (WithTop ℕ) :=
  Truncated.HomotopyCategory.descOfTruncation (𝟙 ((truncation 2).obj ambient))

/-- The vertex of `ambient` corresponding to `a : WithTop ℕ`. -/
def vertex (a : WithTop ℕ) : ambient _⦋0⦌ := ComposableArrows.mk₀ (ULift.up a)

theorem label_vertex (a : WithTop ℕ) : (label.obj (HomotopyCategory.mk (vertex a))).down = a := rfl

theorem isIndAccessible_ambient : IsIndAccessible.{0} ambient :=
  ((isIndAccessible_and_admitsSmallColimits_nerve_iff_isLUB (WithTop ℕ)).2
    fun s ↦ ⟨sSup s, isLUB_sSup s⟩).1

/-- The `n`-th tail predicate `{(n : WithTop ℕ) ≤ a}` on objects of `ambient`. -/
def tailProp (n : ℕ) : ObjectProperty ambient.HomotopyCategory :=
  fun x ↦ (n : WithTop ℕ) ≤ (label.obj x).down

instance (n : ℕ) : (tailProp n).IsClosedUnderIsomorphisms where
  of_iso {x y} e hx := by
    have h : label.obj x = label.obj y :=
      le_antisymm (leOfHom (label.map e.hom)) (leOfHom (label.map e.inv))
    simpa only [tailProp, h] using hx

/-- The subtype `{a : WithTop ℕ // n ≤ a}` of the `n`-th upper tail. -/
abbrev Tail (n : ℕ) : Type := {a : WithTop ℕ // (n : WithTop ℕ) ≤ a}

/-- Every subset of `Tail n` has a least upper bound (its `sSup` in `WithTop ℕ` when nonempty,
and `n` when empty). -/
theorem exists_isLUB_tail (n : ℕ) (s : Set (Tail n)) : ∃ a : Tail n, IsLUB s a := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hs
    have hle : (n : WithTop ℕ) ≤ sSup (Subtype.val '' s) :=
      x₀.property.trans (le_sSup (s := Subtype.val '' s) ⟨x₀, hx₀, rfl⟩)
    refine ⟨⟨sSup (Subtype.val '' s), hle⟩, ?_, ?_⟩
    · intro x hx
      exact le_sSup (s := Subtype.val '' s) ⟨x, hx, rfl⟩
    · intro b hb
      exact sSup_le (s := Subtype.val '' s) fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hb hx
  · refine ⟨⟨(n : WithTop ℕ), le_rfl⟩, ?_, ?_⟩
    · intro x hx
      exact (hs ⟨x, hx⟩).elim
    · intro b _
      exact b.property

/-- The canonical isomorphism between `nerve (ULift (Tail n))` and `fullSubcategory ambient (tailProp n)`. -/
def tailIso (n : ℕ) :
    nerve (ULift.{1} (Tail n)) ≅ (fullSubcategory ambient (tailProp n) : SSet.{1}) := by
  let emb : ULift.{1} (Tail n) ⥤ ULift.{1} (WithTop ℕ) :=
    (show Monotone (fun t : ULift.{1} (Tail n) ↦ ULift.up t.down.val) from
      fun _ _ h ↦ h).functor
  have hRange : Subcomplex.range (nerveMap emb) ≤ fullSubcategory ambient (tailProp n) := by
    apply range_le_fullSubcategory_of_vertices (tailProp n)
    intro v
    exact (nerveEquiv v).down.property
  let hom : nerve (ULift.{1} (Tail n)) ⟶ (fullSubcategory ambient (tailProp n) : SSet.{1}) :=
    Subcomplex.lift (nerveMap emb) hRange
  let inv : (fullSubcategory ambient (tailProp n) : SSet.{1}) ⟶ nerve (ULift.{1} (Tail n)) :=
    { app d := TypeCat.ofHom fun x ↦
        (show Monotone (fun i ↦ ULift.up (⟨(x.val.obj i).down, by
            have hv := (mem_fullSubcategory_obj (tailProp n) x.val).1 x.property
              (SimplexCategory.const ⦋0⦌ d.unop i)
            exact hv⟩ : Tail n)) from
          fun _ _ h ↦ leOfHom (x.val.map (homOfLE h))).functor
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext
        intro x
        exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton) }
  exact
    { hom := hom
      inv := inv
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)
      inv_hom_id := by
        apply (cancel_mono (fullSubcategory ambient (tailProp n)).ι).1
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton) }

theorem tailIso_hom_ι (n : ℕ) :
    (tailIso n).hom ≫ (fullSubcategory ambient (tailProp n)).ι =
      nerveMap (show Monotone (fun t : ULift.{1} (Tail n) ↦ ULift.up t.down.val) from
        fun _ _ h ↦ h).functor := by
  dsimp only [tailIso]
  exact Subcomplex.lift_ι _ _

set_option backward.isDefEq.respectTransparency false in
/-- Each tail `D_n` is an accessible subcategory of `ambient` (`IsIndAccessibleSubcategory.{0}`). -/
theorem isIndAccessibleSubcategory_tailProp (n : ℕ) :
    IsIndAccessibleSubcategory.{0} ambient (tailProp n) := by
  let : (fullSubcategory ambient (tailProp n) : SSet.{1}).Quasicategory :=
    fullSubcategory_quasicategory (tailProp n)
  have hTailInd : IsIndAccessible.{0} (nerve (ULift.{1} (Tail n))) :=
    ((isIndAccessible_and_admitsSmallColimits_nerve_iff_isLUB (Tail n)).2
      (exists_isLUB_tail n)).1
  have hInd : IsIndAccessible.{0} (fullSubcategory ambient (tailProp n) : SSet.{1}) :=
    isIndAccessible_iff.2 ((isIndAccessible_iff.1 hTailInd).of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (tailIso n).hom))
  have hCol : HasSmallKappaFilteredColimits.{1, 0, 0}
      (fullSubcategory ambient (tailProp n) : SSet.{1}) Cardinal.aleph0.{0} := by
    have hAdm : PresheafAmbient.AdmitsSmallColimits.{0, 1} (nerve (ULift.{1} (Tail n))) :=
      ((isIndAccessible_and_admitsSmallColimits_nerve_iff_isLUB (Tail n)).2
        (exists_isLUB_tail n)).2
    refine ⟨inferInstance, Cardinal.isRegular_aleph0, fun {K} _ _ d ↦ ?_⟩
    obtain ⟨c, hcbase, hc⟩ := hAdm (d ≫ (tailIso n).inv)
    refine ⟨c ≫ (tailIso n).hom, ?_, ?_⟩
    · rw [← Category.assoc, hcbase, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso (tailIso n).hom) c).2 hc
  refine IsIndAccessibleSubcategory.of_isAccessible_and_isSmallKappaContinuous hInd
    (κ := Cardinal.aleph0.{0}) ⟨hCol, inferInstance, fun {K} _ hK c hc ↦ ?_⟩
  -- Pull back `c` across `tailIso n` and use the poset-nerve colimit criterion.
  have hKne : Nonempty (K _⦋0⦌) :=
    (IsKappaFiltered.isWeaklyContractible hK).nonempty
  let cT : simplicialRightCone K ⟶ nerve (ULift.{1} (Tail n)) := c ≫ (tailIso n).inv
  have hcT : IsColimitDiagram cT :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (tailIso n).inv) c).2 hc
  have hLUB_T : IsLUB (Set.range (posetNerveEval (simplicialJoinInl K Δ[0] ≫ cT)))
      (rightConeApex cT) := (isColimitDiagram_nerve_iff cT).1 hcT
  have hcEq : c ≫ (fullSubcategory ambient (tailProp n)).ι =
      cT ≫ nerveMap (show Monotone (fun t : ULift.{1} (Tail n) ↦ ULift.up t.down.val) from
        fun _ _ h ↦ h).functor := by
    dsimp only [cT]
    rw [Category.assoc, ← tailIso_hom_ι, Iso.inv_hom_id_assoc]
  rw [hcEq, isColimitDiagram_nerve_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact hLUB_T.1 ⟨k, rfl⟩
  · intro b hb
    obtain ⟨k₀⟩ := hKne
    have hbn : (n : WithTop ℕ) ≤ b.down := by
      have h1 : (posetNerveEval (simplicialJoinInl K Δ[0] ≫ cT) k₀).down.val ≤ b.down :=
        hb ⟨k₀, rfl⟩
      exact (posetNerveEval (simplicialJoinInl K Δ[0] ≫ cT) k₀).down.property.trans h1
    exact hLUB_T.2 (show ULift.up (⟨b.down, hbn⟩ : Tail n) ∈
      upperBounds (Set.range (posetNerveEval (simplicialJoinInl K Δ[0] ≫ cT))) by
        rintro _ ⟨k, rfl⟩
        exact hb ⟨k, rfl⟩)

/-- **Unconditional HTT Proposition 5.4.7.10** applied to the infinite descending family
`{D_n}_{n ∈ ℕ}` of upper tails in `N(ULift (WithTop ℕ))`. -/
example : IsIndAccessibleSubcategory.{0} ambient (fun x ↦ ∀ n : ℕ, tailProp n x) :=
  isIndAccessibleSubcategory_iInter isIndAccessible_ambient tailProp
    isIndAccessibleSubcategory_tailProp

/-- `⊤` lies in the intersection `⋂_{n : ℕ} D_n`. -/
example : vertex ⊤ ∈ (intersectionSubcategory tailProp).obj (op ⦋0⦌) := by
  rw [mem_fullSubcategory_obj_zero]
  intro n
  change (n : WithTop ℕ) ≤ ⊤
  exact le_top

/-- Every finite `n : ℕ` lies in `D_n`, does not lie in `D_{n + 1}`, and does not lie in the
intersection `⋂_{k : ℕ} D_k`. -/
example (n : ℕ) :
    vertex (n : WithTop ℕ) ∈ (fullSubcategory ambient (tailProp n)).obj (op ⦋0⦌) ∧
    vertex (n : WithTop ℕ) ∉ (fullSubcategory ambient (tailProp (n + 1))).obj (op ⦋0⦌) ∧
    vertex (n : WithTop ℕ) ∉ (intersectionSubcategory tailProp).obj (op ⦋0⦌) := by
  rw [mem_fullSubcategory_obj_zero, mem_fullSubcategory_obj_zero, mem_fullSubcategory_obj_zero]
  refine ⟨le_rfl, ?_, ?_⟩
  · intro h
    change (((n + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ)) at h
    exact Nat.not_succ_le_self n (WithTop.coe_le_coe.1 h)
  · intro h
    have h1 := h (n + 1)
    change (((n + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ)) at h1
    exact Nat.not_succ_le_self n (WithTop.coe_le_coe.1 h1)

end

end HigherToposTheory.Examples.AccessibleIntersections
