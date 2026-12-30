module

public import HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
import all HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
public import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
public import HigherToposTheory.Chapter5.PresheafSimplicialResolutionIndex
public import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter4.CofinalComposition
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.Data.Finset.Max
import all HigherToposTheory.Chapter1.AugmentedOrdinalCuts

/-!
# The two-endpoint comma index

The ordinary indexing calculation for the left Kan extension in the proof of
[HTT 6.3.5.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=642),
April 2017, printed p. 624.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.AugmentedParallelPair

noncomputable section

/-- Degree zero of the original positive index. -/
abbrev zero : PositiveIndex.{u} := ⟨op ⟨.degreeZero⟩, by
  nofun⟩

/-- Degree one of the original positive index. -/
abbrev one : PositiveIndex.{u} := ⟨op ⟨.degreeOne⟩, by
  nofun⟩

/-- The original endpoint arrow indexed by its image in `[1]`. -/
@[expose] def endpoint (e : Fin 2) : one.{u} ⟶ zero.{u} :=
  ⟨(AsSmall.up.map ((augmentationHomEquiv 0 .degreeOne).symm
    (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)))).op⟩

/-- The object `[n]` in the actual target of the ordinary inclusion. -/
abbrev endpointDegree (n : ℕ) : (AsSmall.{u} SimplexCategory)ᵒᵖ := op ⟨⦋n⦌⟩

/-- The ordinary comma category over degree `n` of the two-endpoint inclusion. -/
abbrev EndpointComma (n : ℕ) :=
  CostructuredArrow positiveToSimplex (endpointDegree.{u} n)

/-- The degree-zero object in the comma category. -/
@[expose] def commaZero (n : ℕ) : EndpointComma.{u} n :=
  CostructuredArrow.mk (Y := zero) (AsSmall.up.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).op

/-- The degree-one comma object with structure map `c` in the simplex category. -/
@[expose] def commaOne {n : ℕ} (c : ⦋n⦌ ⟶ ⦋1⦌) : EndpointComma.{u} n :=
  CostructuredArrow.mk (Y := one) (AsSmall.up.map c).op

@[simp] theorem commaZero_left (n : ℕ) : (commaZero.{u} n).left = zero := rfl

@[simp] theorem commaOne_left {n : ℕ} (c : ⦋n⦌ ⟶ ⦋1⦌) : (commaOne.{u} c).left = one := rfl

/-- The original endpoint arrow is the comma morphism from the matching constant. -/
@[expose] def commaCollapse (n : ℕ) (e : Fin 2) :
    commaOne.{u} (SimplexCategory.const ⦋n⦌ ⦋1⦌ e) ⟶ commaZero n :=
  CostructuredArrow.homMk (endpoint e) (by
    apply Quiver.Hom.unop_inj
    exact congrArg AsSmall.up.map (SimplexCategory.const_fac_thru_zero _ _ e).symm)

@[simp] theorem commaCollapse_left (n : ℕ) (e : Fin 2) :
    (commaCollapse.{u} n e).left = endpoint e := rfl

/-- The actual comma transition induced by a simplex morphism. -/
abbrev commaTransition {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    EndpointComma.{u} n ⥤ EndpointComma.{u} m :=
  CostructuredArrow.map (AsSmall.up.map α).op

@[simp] theorem commaTransition_zero {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    (commaTransition.{u} α).obj (commaZero n) = commaZero m := by
  have h : α ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 = SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 :=
    SimplexCategory.eq_const_to_zero _
  exact congrArg (fun f => CostructuredArrow.mk (S := positiveToSimplex) (Y := zero)
    (AsSmall.up.map f).op) h

@[simp] theorem commaTransition_one {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (c : ⦋n⦌ ⟶ ⦋1⦌) :
    (commaTransition.{u} α).obj (commaOne c) = commaOne (α ≫ c) := rfl

/-- If the composite is constant, the image of the original comma leg factors through the
zero summand by the original endpoint with that value. -/
def commaTransition_collapse {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (c : ⦋n⦌ ⟶ ⦋1⦌)
    (e : Fin 2) (h : α ≫ c = SimplexCategory.const ⦋m⦌ ⦋1⦌ e) :
    (commaTransition.{u} α).obj (commaOne c) ⟶ commaZero m :=
  CostructuredArrow.homMk (endpoint e) (by
    apply Quiver.Hom.unop_inj
    exact congrArg AsSmall.up.map ((SimplexCategory.const_fac_thru_zero _ _ e).symm.trans h.symm))

@[simp] theorem commaTransition_collapse_left {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (c : ⦋n⦌ ⟶ ⦋1⦌) (e : Fin 2) (h : α ≫ c = SimplexCategory.const ⦋m⦌ ⦋1⦌ e) :
    (commaTransition_collapse.{u} α c e h).left = endpoint e := by
  unfold commaTransition_collapse
  rfl

/-- The cut with last zero at `j`. -/
@[expose] def cut {n : ℕ} (j : Fin n) : ⦋n⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom
    ⟨fun i => if i.val ≤ j.val then 0 else 1, by
      intro a b hab
      change a.val ≤ b.val at hab
      change (if a.val ≤ j.val then (0 : Fin 2) else 1) ≤ (if b.val ≤ j.val then 0 else 1)
      split_ifs <;> first | decide | omega⟩

private theorem cut_apply {n : ℕ} (j : Fin n) (i : Fin (n + 1)) :
    (cut j).toOrderHom i = if i.val ≤ j.val then 0 else 1 := rfl

/-- Every cut takes both values in `[1]`. -/
theorem cut_ne_const {n : ℕ} (j : Fin n) (e : Fin 2) :
    cut j ≠ SimplexCategory.const ⦋n⦌ ⦋1⦌ e := by
  intro h
  have h₀ := SimplexCategory.congr_toOrderHom_apply h (j.castSucc)
  have h₁ := SimplexCategory.congr_toOrderHom_apply h (j.succ)
  rw [cut_apply, ite_eq_left (show j.castSucc.val ≤ j.val from Nat.le_refl _)] at h₀
  rw [cut_apply, ite_eq_right (show ¬j.succ.val ≤ j.val from Nat.not_succ_le_self _)] at h₁
  exact (by decide : (0 : Fin 2) ≠ 1) (h₀.trans h₁.symm)

/-- A monotone map to `[1]` is either constant or a cut. -/
theorem eq_const_or_cut {n : ℕ} (c : ⦋n⦌ ⟶ ⦋1⦌) :
    (∃ e, c = SimplexCategory.const ⦋n⦌ ⦋1⦌ e) ∨ ∃ j, c = cut j := by
  classical
  let zeros : Finset (Fin (n + 1)) := Finset.univ.filter fun i => c.toOrderHom i = 0
  by_cases h : zeros.Nonempty
  · let i := zeros.max' h
    have memZeros (k : Fin (n + 1)) : k ∈ zeros ↔ c.toOrderHom k = 0 := by
      simp [zeros]
    have hi : c.toOrderHom i = 0 := (memZeros i).1 (zeros.max'_mem h)
    have isZero (k : Fin (n + 1)) : c.toOrderHom k = 0 ↔ k ≤ i := by
      constructor
      · intro hk
        exact Finset.le_max' _ _ ((memZeros k).2 hk)
      · intro hk
        have hle := c.toOrderHom.monotone hk
        rw [hi] at hle
        exact le_antisymm hle (Fin.zero_le _)
    by_cases hlast : i.val < n
    · right
      refine ⟨⟨i, hlast⟩, ?_⟩
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext k
      rw [cut_apply]
      by_cases hk : k.val ≤ i.val
      · rw [ite_eq_left hk]
        exact (isZero k).2 hk
      · rw [ite_eq_right hk]
        have hne : c.toOrderHom k ≠ 0 := fun e => hk ((isZero k).1 e)
        exact Fin.eq_one_of_ne_zero _ hne
    · left
      refine ⟨0, ?_⟩
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext k
      have hklt : k.val < n + 1 := k.isLt
      exact (isZero k).2 (show k.val ≤ i.val by omega)
  · left
    refine ⟨1, ?_⟩
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext k
    change c.toOrderHom k = 1
    have hne : c.toOrderHom k ≠ 0 := fun e =>
      h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩⟩
    exact Fin.eq_one_of_ne_zero _ hne

/-- The last-zero index of a cut is unique. -/
theorem cut_injective {n : ℕ} : Function.Injective (cut (n := n)) := by
  intro i j h
  have le_of_eq {a b : Fin n} (hab : cut a = cut b) : a ≤ b := by
    have h' := SimplexCategory.congr_toOrderHom_apply hab a.castSucc
    rw [cut_apply, cut_apply, ite_eq_left (show a.castSucc.val ≤ a.val from Nat.le_refl _)] at h'
    by_contra hn
    rw [ite_eq_right (show ¬a.castSucc.val ≤ b.val from hn)] at h'
    exact (by decide : (0 : Fin 2) ≠ 1) h'
  exact le_antisymm (le_of_eq h) (le_of_eq h.symm)

private theorem positiveIndex_cases (a : PositiveIndex.{u}) : a = zero ∨ a = one := by
  obtain ⟨⟨⟨a⟩⟩, ha⟩ := a
  cases a with
  | minusOne => exact (ha rfl).elim
  | degreeZero => exact Or.inl rfl
  | degreeOne => exact Or.inr rfl

/-- Every comma object has one of the two original degrees. -/
theorem endpointComma_cases {n : ℕ} (x : EndpointComma.{u} n) :
    x = commaZero n ∨ ∃ c, x = commaOne c := by
  obtain ⟨a, ⟨⟨⟩⟩, f⟩ := x
  rcases positiveIndex_cases a with rfl | rfl
  · left
    exact congrArg (fun c : ⦋n⦌ ⟶ ⦋0⦌ => CostructuredArrow.mk (S := positiveToSimplex) (Y := zero)
      (AsSmall.up.map c).op) (SimplexCategory.eq_const_to_zero f.unop.down)
  · exact Or.inr ⟨f.unop.down, rfl⟩

private theorem zero_to_one_false (f : zero.{u} ⟶ one.{u}) : False := by
  have hinj := f.hom.unop.down.property
  change Function.Injective (WithInitial.down f.hom.unop.down.val).toOrderHom at hinj
  exact (by decide : (0 : Fin 2) ≠ 1) (hinj (show (_ : Fin 1) = _ from Subsingleton.elim _ _))

private theorem one_to_one_eq_id (f : one.{u} ⟶ one.{u}) : f = 𝟙 _ := by
  let g : ⦋1⦌ ⟶ ⦋1⦌ := WithInitial.down f.hom.unop.down.val
  rcases SimplexCategory.eq_of_one_to_one g with ⟨e, he⟩ | hid
  · have hinj := f.hom.unop.down.property
    change Function.Injective g.toOrderHom at hinj
    rw [he] at hinj
    exact ((by decide : (0 : Fin 2) ≠ 1) (hinj rfl)).elim
  · exact InducedCategory.hom_ext (Quiver.Hom.unop_inj (ULift.ext (Subtype.ext hid)))

private theorem maps_eq_of_commaOne_hom {n : ℕ} {c d : ⦋n⦌ ⟶ ⦋1⦌}
    (f : commaOne.{u} c ⟶ commaOne d) : c = d := by
  have h := f.w
  rw [one_to_one_eq_id f.left] at h
  have h' : d ≫ 𝟙 ⦋1⦌ = c := congrArg (fun k => k.unop.down) h
  exact h'.symm.trans (Category.comp_id d)

private theorem const_of_commaOne_to_zero {n : ℕ} {c : ⦋n⦌ ⟶ ⦋1⦌}
    (f : commaOne.{u} c ⟶ commaZero n) :
    c = SimplexCategory.const ⦋n⦌ ⦋1⦌
      ((WithInitial.down f.left.hom.unop.down.val).toOrderHom 0) := by
  have h := congrArg (fun k => k.unop.down) f.w
  exact h.symm.trans (SimplexCategory.const_comp _ _ _)

private theorem comma_hom_subsingleton {n : ℕ} (x y : EndpointComma.{u} n) :
    Subsingleton (x ⟶ y) := by
  refine ⟨fun f g => CostructuredArrow.hom_ext _ _ ?_⟩
  rcases endpointComma_cases x with rfl | ⟨c, rfl⟩ <;>
    rcases endpointComma_cases y with rfl | ⟨d, rfl⟩
  · apply InducedCategory.hom_ext
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply Subtype.ext
    exact (SimplexCategory.hom_zero_zero _).trans (SimplexCategory.hom_zero_zero _).symm
  · exact (zero_to_one_false f.left).elim
  · apply InducedCategory.hom_ext
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply Subtype.ext
    apply SimplexCategory.Hom.ext_zero_left
    exact SimplexCategory.congr_toOrderHom_apply
      ((const_of_commaOne_to_zero f).symm.trans (const_of_commaOne_to_zero g)) 0
  · exact (one_to_one_eq_id f.left).trans (one_to_one_eq_id g.left).symm

/-- The discrete family consists of the zero summand and the `n` cuts. -/
@[expose] def commaFamily (n : ℕ) : Discrete (ULift.{u} (Option (Fin n))) ⥤ EndpointComma.{u} n :=
  Discrete.functor fun a => match a.down with
    | none => commaZero n
    | some j => commaOne (cut j)

private theorem unique_commaFamily_target {n : ℕ} (x : EndpointComma.{u} n) :
    ∃ a : Discrete (ULift.{u} (Option (Fin n))),
      Nonempty (x ⟶ (commaFamily n).obj a) ∧
      ∀ b, (x ⟶ (commaFamily n).obj b) → a = b := by
  have atZero {b : Discrete (ULift.{u} (Option (Fin n)))}
      (f : x ⟶ (commaFamily n).obj b) (hx : x = commaZero n ∨
        ∃ e, x = commaOne (SimplexCategory.const ⦋n⦌ ⦋1⦌ e)) :
      Discrete.mk (ULift.up none) = b := by
    obtain ⟨⟨b⟩⟩ := b
    cases b with
    | none => rfl
    | some j =>
      rcases hx with rfl | ⟨e, rfl⟩
      · exact (zero_to_one_false f.left).elim
      · exact (cut_ne_const j e (maps_eq_of_commaOne_hom f).symm).elim
  rcases endpointComma_cases x with rfl | ⟨c, rfl⟩
  · exact ⟨⟨⟨none⟩⟩, ⟨𝟙 _⟩, fun _ f => atZero f (Or.inl rfl)⟩
  · rcases eq_const_or_cut c with ⟨e, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨⟨⟨none⟩⟩, ⟨commaCollapse n e⟩, fun _ f => atZero f (Or.inr ⟨e, rfl⟩)⟩
    · refine ⟨⟨⟨some j⟩⟩, ⟨𝟙 _⟩, ?_⟩
      rintro ⟨⟨_ | k⟩⟩ f
      · have hf := const_of_commaOne_to_zero f
        exact (cut_ne_const j _ hf).elim
      · obtain rfl := cut_injective (maps_eq_of_commaOne_hom f)
        rfl

private theorem commaFamily_hasInitial {n : ℕ} (x : EndpointComma.{u} n) :
    ∃ a : StructuredArrow x (commaFamily n), Nonempty (IsInitial a) := by
  obtain ⟨a, ⟨f⟩, h⟩ := unique_commaFamily_target x
  refine ⟨StructuredArrow.mk f, ⟨IsInitial.ofUniqueHom ?_ ?_⟩⟩
  · intro b
    exact StructuredArrow.homMk (eqToHom (h b.right b.hom))
      ((comma_hom_subsingleton x _).elim _ _)
  · intro b g
    exact StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)

instance commaFamily_final (n : ℕ) : (commaFamily.{u} n).Final where
  out x := by
    obtain ⟨_, ⟨h⟩⟩ := commaFamily_hasInitial x
    exact isConnected_of_isInitial _ h

/-- The nerve of the discrete family is cofinal in the nerve of the ordinary comma. -/
theorem isCofinal_commaFamily (n : ℕ) : IsCofinal (nerveMap (commaFamily.{u} n)) := by
  apply (isCofinal_nerveMap_iff _).2
  intro x
  obtain ⟨_, ⟨h⟩⟩ := commaFamily_hasInitial x
  exact isWeaklyContractible_nerve_of_isInitial h

section OrdinaryExtension

variable {D : Type v} [Category.{w} D] {F : PositiveIndex.{u} ⥤ D}
  (E : CategoryTheory.Functor.LeftExtension positiveToSimplex F)

/-- The specified comma cocone restricted to its zero summand and cut summands. -/
abbrev commaCoproductCocone (n : ℕ) :=
  (E.coconeAt (endpointDegree n)).whisker (commaFamily n)

/-- A pointwise left Kan extension makes its specified restricted cocone a coproduct. -/
def isColimit_commaCoproductCocone (n : ℕ)
    (h : E.IsPointwiseLeftKanExtensionAt (endpointDegree n)) :
    IsColimit (commaCoproductCocone E n) :=
  (CategoryTheory.Functor.Final.isColimitWhiskerEquiv (commaFamily n) _).symm h

/-- The original zero leg, with source the original degree-zero object. -/
abbrev commaZeroLeg (n : ℕ) : F.obj zero ⟶ E.right.obj (endpointDegree n) :=
  (E.coconeAt (endpointDegree n)).ι.app (commaZero n)

/-- The original degree-one leg indexed by a map into `[1]`. -/
abbrev commaOneLeg {n : ℕ} (c : ⦋n⦌ ⟶ ⦋1⦌) :
    F.obj one ⟶ E.right.obj (endpointDegree n) :=
  (E.coconeAt (endpointDegree n)).ι.app (commaOne c)

/-- The extension's actual map on an opposite-simplex arrow. -/
abbrev extensionTransition {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    E.right.obj (endpointDegree n) ⟶ E.right.obj (endpointDegree m) :=
  E.right.map (AsSmall.up.map α).op

/-- The actual transition carries the original zero leg to the target zero leg. -/
@[reassoc] theorem commaZeroLeg_transition {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    commaZeroLeg E n ≫ extensionTransition E α = commaZeroLeg E m := by
  change (E.hom.app zero ≫ E.right.map _) ≫ E.right.map _ = E.hom.app zero ≫ E.right.map _
  rw [Category.assoc]
  refine (congrArg (E.hom.app zero ≫ ·) (E.right.map_comp _ _).symm).trans ?_
  exact congrArg (fun k => E.hom.app zero ≫ E.right.map (AsSmall.up.map k).op)
    (SimplexCategory.eq_const_to_zero (α ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0))

/-- On the original degree-one leg the actual transition precomposes the cut. -/
@[reassoc] theorem commaOneLeg_transition {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (c : ⦋n⦌ ⟶ ⦋1⦌) :
    commaOneLeg E c ≫ extensionTransition E α = commaOneLeg E (α ≫ c) := by
  change (E.hom.app one ≫ E.right.map _) ≫ E.right.map _ = E.hom.app one ≫ E.right.map _
  rw [Category.assoc]
  exact congrArg (E.hom.app one ≫ ·) (E.right.map_comp _ _).symm

/-- The constant leg is the composite prescribed by the original comma morphism. -/
@[reassoc] theorem commaOneLeg_const (n : ℕ) (e : Fin 2) :
    commaOneLeg E (SimplexCategory.const ⦋n⦌ ⦋1⦌ e) =
      F.map (endpoint e) ≫ commaZeroLeg E n :=
  ((E.coconeAt (endpointDegree n)).w (commaCollapse n e)).symm

/-- A transition whose composite is constant uses the original endpoint with that value. -/
@[reassoc] theorem commaOneLeg_transition_const {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (c : ⦋n⦌ ⟶ ⦋1⦌)
    (e : Fin 2) (h : α ≫ c = SimplexCategory.const ⦋m⦌ ⦋1⦌ e) :
    commaOneLeg E c ≫ extensionTransition E α = F.map (endpoint e) ≫ commaZeroLeg E m := by
  rw [commaOneLeg_transition, h, commaOneLeg_const]

end OrdinaryExtension

section SimplicialComma

open PointwiseKanExtension (relativeLink linkProjection)

/-- The actual simplicial comma of the nerve of the two-endpoint inclusion. -/
abbrev endpointLink (n : ℕ) : SSet.{u} :=
  relativeLink (nerveMap positiveToSimplex) (nervePoint (endpointDegree.{u} n))

/-- Read the actual simplicial comma using the original ordinary comma. -/
abbrev endpointCommaToLink (n : ℕ) : nerve (EndpointComma.{u} n) ⟶ endpointLink n :=
  PresheafSimplicialResolution.nerveToLink positiveToSimplex (endpointDegree n)

/-- The cofinal discrete family in the actual simplicial comma. -/
abbrev commaFamilyToLink (n : ℕ) :
    nerve (Discrete (ULift.{u} (Option (Fin n)))) ⟶ endpointLink.{u} n :=
  nerveMap (commaFamily n) ≫ endpointCommaToLink n

/-- The relative-link projection retains the original positive-index objects and arrows. -/
@[reassoc]
theorem commaFamilyToLink_projection (n : ℕ) :
    commaFamilyToLink.{u} n ≫
      linkProjection (nerveMap positiveToSimplex.{u}) (nervePoint (endpointDegree.{u} n)) =
      nerveMap (commaFamily n ⋙ CostructuredArrow.proj positiveToSimplex (endpointDegree n)) := by
  rw [Category.assoc, PresheafSimplicialResolution.nerveToLink_projection]
  rfl

/-- The discrete family is cofinal in the literal relative link. -/
theorem isCofinal_commaFamilyToLink (n : ℕ) : IsCofinal (commaFamilyToLink.{u} n) :=
  (isCofinal_commaFamily n).comp (isCofinal_of_isIso _)

/-- The coproduct cocone obtained by restricting a specified simplicial comma cocone. -/
abbrev restrictEndpointCocone {n : ℕ} {C : SSet.{u}}
    (q : simplicialJoin (endpointLink n) (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialJoin (nerve (Discrete (ULift.{u} (Option (Fin n))))) (Δ[0] : SSet.{u}) ⟶ C :=
  simplicialJoinBifunctor.map (commaFamilyToLink n ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q

/-- Restriction of the specified cone detects the colimit by the coproduct property. -/
theorem isCoproductDiagram_restrictEndpointCocone_iff {n : ℕ} {C : SSet.{u}} [C.Quasicategory]
    (q : simplicialJoin (endpointLink n) (Δ[0] : SSet.{u}) ⟶ C) :
    IsCoproductDiagram (restrictEndpointCocone q) ↔ IsColimitDiagram q :=
  (isColimitDiagram_restrict_iff (isCofinal_commaFamilyToLink n) q).symm

/-- The restriction keeps the specified cone point. -/
theorem restrictEndpointCocone_apex {n : ℕ} {C : SSet.{u}}
    (q : simplicialJoin (endpointLink n) (Δ[0] : SSet.{u}) ⟶ C) :
    colimitConeApex (restrictEndpointCocone q) = colimitConeApex q := by
  unfold colimitConeApex restrictEndpointCocone
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Each restricted leg is the original comma leg as a simplex. -/
theorem restrictEndpointCocone_leg {n : ℕ} {C : SSet.{u}}
    (q : simplicialJoin (endpointLink n) (Δ[0] : SSet.{u}) ⟶ C)
    (a : Discrete (ULift.{u} (Option (Fin n)))) :
    (colimitConeLeg (restrictEndpointCocone q) (nerveVertex a)).edge =
      (colimitConeLeg q ((endpointCommaToLink n).app (op ⦋0⦌)
        (nerveVertex ((commaFamily n).obj a)))).edge := by
  rw [colimitConeLeg_edge, colimitConeLeg_edge]
  simp only [restrictEndpointCocone, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    prod_comp, Category.id_comp, SSet.const_comp]
  exact congrArg (fun k : (nerve (EndpointComma.{u} n)) _⦋0⦌ =>
    SSet.yonedaEquiv (((simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map
      (SSet.const ((endpointCommaToLink n).app (op ⦋0⦌) k) ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ q))
    (nerveMap_app_mk₀ (commaFamily n) a)

/-- The collapse of a constant composite as an edge of the actual simplicial comma. -/
def commaLinkCollapse {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (c : ⦋n⦌ ⟶ ⦋1⦌)
    (e : Fin 2) (h : α ≫ c = SimplexCategory.const ⦋m⦌ ⦋1⦌ e) :
    (endpointLink.{u} m).Edge
      ((endpointCommaToLink m).app (op ⦋0⦌)
        (nerveVertex ((commaTransition α).obj (commaOne c))))
      ((endpointCommaToLink m).app (op ⦋0⦌) (nerveVertex (commaZero m))) :=
  (Edge.mk (ComposableArrows.mk₁ (commaTransition_collapse α c e h))
    (ComposableArrows.ext (fun i => by fin_cases i; rfl) (fun _ hi => by simp at hi))
    (ComposableArrows.ext (fun i => by fin_cases i; rfl) (fun _ hi => by simp at hi))).map
      (endpointCommaToLink m)

/-- The simplicial collapse projects to the original endpoint edge. -/
theorem commaLinkCollapse_projection {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (c : ⦋n⦌ ⟶ ⦋1⦌)
    (e : Fin 2) (h : α ≫ c = SimplexCategory.const ⦋m⦌ ⦋1⦌ e) :
    ((commaLinkCollapse.{u} α c e h).map
        (linkProjection (nerveMap positiveToSimplex.{u})
          (nervePoint (endpointDegree.{u} m)))).edge =
      ComposableArrows.mk₁ (endpoint.{u} e) := by
  change ((endpointCommaToLink m ≫ linkProjection (nerveMap positiveToSimplex.{u}) _).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (commaTransition_collapse α c e h))) = _
  rw [PresheafSimplicialResolution.nerveToLink_projection, nerveMap_app_mk₁]
  rfl

/-- The actual simplicial comma cone supplies the endpoint triangle for a constant composite. -/
theorem commaLinkCollapse_leg {m n : ℕ} {C : SSet.{u}} [C.Quasicategory]
    (q : simplicialJoin (endpointLink m) (Δ[0] : SSet.{u}) ⟶ C)
    (α : ⦋m⦌ ⟶ ⦋n⦌) (c : ⦋n⦌ ⟶ ⦋1⦌) (e : Fin 2)
    (h : α ≫ c = SimplexCategory.const ⦋m⦌ ⦋1⦌ e) :
    HomotopyCategory.homMk ((commaLinkCollapse α c e h).map (colimitConeDiagram q)) ≫
      HomotopyCategory.homMk (colimitConeLeg q ((endpointCommaToLink m).app (op ⦋0⦌)
        (nerveVertex (commaZero m)))) =
      HomotopyCategory.homMk (colimitConeLeg q ((endpointCommaToLink m).app (op ⦋0⦌)
        (nerveVertex ((commaTransition α).obj (commaOne c))))) :=
  homMk_map_comp_homMk_colimitConeLeg q (commaLinkCollapse α c e h)

open PointwiseKanExtension (linkEvaluation linkEvaluation_inl linkPostcomp linkPostcomp_projection
  linkPostcomp_evaluation_assoc categoricalEquivalences_linkPostcomp)

/-- The vertex of the printed opposite simplex nerve corresponding to degree `n`. -/
abbrev positiveIndexPoint (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ (simplexCategoryNerve.{u}).op :=
  SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm
    (nerveVertex (AsSmall.up.obj ⦋n⦌ : AsSmall.{u} SimplexCategory)))

set_option backward.isDefEq.respectTransparency false in
private theorem endpointPoint_nerveOpIso (n : ℕ) :
    nervePoint (endpointDegree.{u} n) ≫ (nerveOpIso.{u, u} (AsSmall.{u} SimplexCategory)).hom =
      positiveIndexPoint.{u} n := by
  apply SSet.yonedaEquiv.injective
  simp only [nervePoint, positiveIndexPoint, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  apply SSet.opObjEquiv.injective
  apply ComposableArrows.ext₀
  exact nerveOpIso_hom_app_obj _ _ 0

private theorem positiveIndex_square :
    nerveMap positiveToSimplex.{u} ≫ (nerveOpIso.{u, u} (AsSmall.{u} SimplexCategory)).hom =
      𝟙 (nerve PositiveIndex.{u}) ≫ positiveIndexMap.{u} :=
  positiveIndexMap_eq.symm.trans (Category.id_comp _).symm

/-- The canonical link comparison to the comma of the printed positive-index map. -/
def endpointLinkToPositiveIndex (n : ℕ) :
    endpointLink.{u} n ⟶ relativeLink positiveIndexMap (positiveIndexPoint n) :=
  linkPostcomp positiveIndex_square (endpointPoint_nerveOpIso n)

/-- The specified cone at degree `n`, evaluated on the literal printed relative link. -/
abbrev positiveIndexCocone {C : SSet.{u}} (X : SimplicialObjectIn C) (n : ℕ) :
    simplicialJoin (relativeLink positiveIndexMap (positiveIndexPoint n)) (Δ[0] : SSet.{u}) ⟶ C :=
  linkEvaluation positiveIndexMap (positiveIndexPoint n) ≫ X

/-- Pullback of the evaluated printed cone is the original ordinary-nerve evaluation. -/
theorem positiveIndexCocone_compare {C : SSet.{u}} (X : SimplicialObjectIn C) (n : ℕ) :
    simplicialJoinBifunctor.map (endpointLinkToPositiveIndex n ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      positiveIndexCocone X n =
    linkEvaluation (nerveMap positiveToSimplex.{u}) (nervePoint (endpointDegree.{u} n)) ≫
      (nerveOpIso.{u, u} (AsSmall.{u} SimplexCategory)).hom ≫ X := by
  unfold endpointLinkToPositiveIndex
  exact linkPostcomp_evaluation_assoc positiveIndex_square (endpointPoint_nerveOpIso n) X

/-- The ordinary family restricts the actual printed colimit cone to a coproduct cone. -/
theorem isColimitDiagram_positiveIndexCocone_iff {C : SSet.{u}} [C.Quasicategory]
    (X : SimplicialObjectIn C) (n : ℕ) :
    IsColimitDiagram (positiveIndexCocone X n) ↔ IsCoproductDiagram
      (restrictEndpointCocone
        (linkEvaluation (nerveMap positiveToSimplex.{u}) (nervePoint (endpointDegree.{u} n)) ≫
          (nerveOpIso.{u, u} (AsSmall.{u} SimplexCategory)).hom ≫ X)) := by
  have h : IsCofinal (endpointLinkToPositiveIndex.{u} n) := by
    let e := nerveOpIso.{u, u} (AsSmall.{u} SimplexCategory)
    let : ((nerve (AsSmall.{u} SimplexCategory)).op).Quasicategory :=
      (innerFibration_nerve_iff_quasicategory e.inv).1 ⟨innerFibrations.of_isIso e.inv⟩
    exact isCofinal_of_isCategoricalEquivalence (.of_categoricalEquivalences _
      (categoricalEquivalences_linkPostcomp positiveIndex_square (endpointPoint_nerveOpIso n)
        (MorphismProperty.id_mem _ _) (SSet.categoricalEquivalences.of_isIso _)))
  have hc := isColimitDiagram_restrict_iff h (positiveIndexCocone X n)
  rw [positiveIndexCocone_compare X n] at hc
  exact hc.trans (isCoproductDiagram_restrictEndpointCocone_iff _).symm

/-- The evaluated leg of the printed cone at the specified ordinary comma object. -/
abbrev positiveIndexCoconeLeg {C : SSet.{u}} (X : SimplicialObjectIn C) {n : ℕ}
    (x : EndpointComma.{u} n) :=
  colimitConeLeg (positiveIndexCocone X n)
    ((endpointCommaToLink n ≫ endpointLinkToPositiveIndex n).app (op ⦋0⦌) (nerveVertex x))

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the cone along the comparison preserves its original leg simplices. -/
theorem positiveIndexCoconeLeg_compare {C : SSet.{u}} (X : SimplicialObjectIn C)
    {n : ℕ} (x : EndpointComma.{u} n) :
    (positiveIndexCoconeLeg X x).edge =
      (colimitConeLeg
        (linkEvaluation (nerveMap positiveToSimplex.{u}) (nervePoint (endpointDegree.{u} n)) ≫
          (nerveOpIso.{u, u} (AsSmall.{u} SimplexCategory)).hom ≫ X)
        ((endpointCommaToLink n).app (op ⦋0⦌) (nerveVertex x))).edge := by
  rw [← positiveIndexCocone_compare X n, colimitConeLeg_edge, colimitConeLeg_edge]
  simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
    SSet.const_comp]
  rfl

/-- A collapsed cut gives the corresponding edge of the printed relative link. -/
abbrev positiveIndexCollapse {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (c : ⦋n⦌ ⟶ ⦋1⦌) (e : Fin 2)
    (h : α ≫ c = SimplexCategory.const ⦋m⦌ ⦋1⦌ e) :=
  (commaLinkCollapse.{u} α c e h).map (endpointLinkToPositiveIndex m)

/-- The collapse in the evaluated printed cone reads back the original endpoint edge. -/
theorem positiveIndexCollapse_evaluation {C : SSet.{u}} (X : SimplicialObjectIn C)
    {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (c : ⦋n⦌ ⟶ ⦋1⦌) (e : Fin 2)
    (h : α ≫ c = SimplexCategory.const ⦋m⦌ ⦋1⦌ e) :
    ((positiveIndexCollapse α c e h).map (colimitConeDiagram (positiveIndexCocone X m))).edge =
      (positiveIndexMap ≫ X).app (op ⦋1⦌) (ComposableArrows.mk₁ (endpoint e)) := by
  have hproj : endpointLinkToPositiveIndex.{u} m ≫
      linkProjection positiveIndexMap (positiveIndexPoint m) =
      linkProjection (nerveMap positiveToSimplex.{u}) (nervePoint (endpointDegree.{u} m)) := by
    unfold endpointLinkToPositiveIndex
    exact (linkPostcomp_projection positiveIndex_square (endpointPoint_nerveOpIso m)).trans
      (Category.comp_id _)
  have hdiag : endpointLinkToPositiveIndex m ≫ colimitConeDiagram (positiveIndexCocone X m) =
      linkProjection (nerveMap positiveToSimplex.{u}) (nervePoint (endpointDegree.{u} m)) ≫
        positiveIndexMap ≫ X := by
    simp only [colimitConeDiagram, positiveIndexCocone, ← Category.assoc, linkEvaluation_inl, hproj]
  change ((endpointLinkToPositiveIndex m ≫ colimitConeDiagram (positiveIndexCocone X m)).app
    (op ⦋1⦌)) (commaLinkCollapse α c e h).edge = _
  rw [hdiag]
  exact congrArg ((positiveIndexMap ≫ X).app (op ⦋1⦌)) (commaLinkCollapse_projection.{u} α c e h)

/-- The matching endpoint and the original zero leg form the collapse triangle in the
evaluated printed cone. -/
theorem positiveIndexCollapse_leg {C : SSet.{u}} [C.Quasicategory] (X : SimplicialObjectIn C)
    {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (c : ⦋n⦌ ⟶ ⦋1⦌) (e : Fin 2)
    (h : α ≫ c = SimplexCategory.const ⦋m⦌ ⦋1⦌ e) :
    HomotopyCategory.homMk ((positiveIndexCollapse α c e h).map
        (colimitConeDiagram (positiveIndexCocone X m))) ≫
      HomotopyCategory.homMk (positiveIndexCoconeLeg X (commaZero m)) =
    HomotopyCategory.homMk
      (positiveIndexCoconeLeg X ((commaTransition α).obj (commaOne c))) :=
  homMk_map_comp_homMk_colimitConeLeg (positiveIndexCocone X m) (positiveIndexCollapse α c e h)

end SimplicialComma

end

end HigherToposTheory.AugmentedParallelPair
