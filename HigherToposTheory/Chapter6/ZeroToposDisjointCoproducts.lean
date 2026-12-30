module

public import HigherToposTheory.Chapter6.DisjointCoproductPullback
public import HigherToposTheory.Chapter6.EffectiveGroupoidEfficiency
public import HigherToposTheory.Chapter6.InitialSheaves
public import HigherToposTheory.Chapter6.NTopoi
public import HigherToposTheory.Chapter6.ZeroToposClassification

import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.TruncatedPresheafColimits

/-!
# Disjoint coproducts in 0-topoi (HTT Remark 6.4.3.7)

Formalization of [HTT Remark 6.4.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=666)
(April 9, 2017, printed p. 648):

> *Proposition 6.4.3.6 is valid also for `n = 0` but is almost vacuous: coproducts in a `0`-topos
> `X` are never disjoint unless `X` is trivial (equivalent to the final ∞-category `∗`).*

## Proof overview

1. **Equivalence invariance**: Initial objects, final objects, and `HasDisjointCoproducts` are
   invariant under categorical equivalences between quasicategories.
2. **Poset nerves**: Let `P` be a partial order whose nerve has an initial object `⊥` (a least
   element `∀ a : P, ⊥ ≤ a`) and disjoint coproducts (`HasDisjointCoproducts (nerve P)`). For any
   `a : P`, the square `σ : Δ[1] ⊗ Δ[1] ⟶ nerve P` with corners `(0,0) ↦ ⊥` and
   `(1,0), (0,1), (1,1) ↦ a` has initial upper-left corner and is a pushout square
   (`IsLUB {a, a} a`). Disjointness forces `σ` to be a pullback square (`IsGLB {a, a} ⊥`), so
   `a ≤ ⊥` and hence `a = ⊥`. Thus `P` is a singleton and `nerve P ≅ Δ[0]`. Conversely, every
   square in `Δ[0]` is a pullback square, so `Δ[0]` (and any quasicategory equivalent to `Δ[0]`)
   has disjoint coproducts.
3. **`0`-topoi**: Every `0`-topos (`IsNTopos 0 X`) is a left exact localization of the
   `(-1)`-truncated presheaves on a small ∞-category `C`, which is equivalent to the sieve poset
   nerve and therefore has an initial object. Left adjoints preserve colimits, so `HasInitialObject X`
   holds unconditionally, and `IsNTopos.exists_isNCategory` identifies `X` up to categorical
   equivalence with a `0`-category (hence a poset nerve). Combining these yields the unconditional
   biconditional `HasDisjointCoproducts X ↔ categoricalEquivalences (stdSimplex.isTerminalObj₀.from X)`
   (and similarly for `IsLiteralZeroTopos` and `IsZeroTopos`), together with the almost vacuous
   `n = 0` case of Proposition 6.4.3.6 — including the literal sheaf-category conclusion
   `X ≃ Shv_{≤-1}(Δ[0], J)` for the chaotic topology `J` on the small `0`-category `Δ[0]` (which
   admits finite limits). (Note: `not_disjoint_coproducts_of_nontrivial_locale` in
   `HigherToposTheory.Chapter6.ZeroToposClassification` gives the locale special case of
   `selfCoproductSquare`.)
-/

public section

open CategoryTheory Limits Opposite Order SSet
open HigherToposTheory.DisjointCoproductPullback
open HigherToposTheory.SiteSheaves
open scoped MonoidalCategory Simplicial

universe u v w

namespace HigherToposTheory.ZeroToposDisjointCoproducts

noncomputable section

/-! ### Section 1: Invariance under categorical equivalences -/

/-- A categorical equivalence between quasicategories preserves and reflects strongly initial
objects. -/
theorem isInitial_iff_of_categoricalEquivalences {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : categoricalEquivalences f)
    (x : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial X x ↔
      LeanFormalizations.Quasicategories.IsInitial Y (f.app (op ⦋0⦌) x) := by
  let c : simplicialJoin (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  have hL : IsColimitDiagram c ↔ LeanFormalizations.Quasicategories.IsInitial X x := by
    have h := isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u})) c
    simpa only [c, SSet.comp_const, SSet.yonedaEquiv_const] using h
  have hR : IsColimitDiagram (c ≫ f) ↔
      LeanFormalizations.Quasicategories.IsInitial Y (f.app (op ⦋0⦌) x) := by
    have h := isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u})) (c ≫ f)
    simpa only [c, SSet.const_comp, SSet.comp_const, SSet.yonedaEquiv_const] using h
  exact hL.symm.trans ((isColimitDiagram_comp_iff_of_categoricalEquivalences hf c).symm.trans hR)

/-- A categorical equivalence between quasicategories preserves and reflects strongly final
objects. -/
theorem isFinal_iff_of_categoricalEquivalences {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : categoricalEquivalences f)
    (x : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsFinal X x ↔
      LeanFormalizations.Quasicategories.IsFinal Y (f.app (op ⦋0⦌) x) := by
  rw [← SimplicialMap.isHFinal_iff_isFinal x,
    ← SimplicialMap.isHFinal_iff_isFinal (f.app (op ⦋0⦌) x)]
  exact (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf) x).symm

/-- Existence of an initial object is invariant under categorical equivalences between
quasicategories. -/
theorem hasInitialObject_iff_of_categoricalEquivalences {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : categoricalEquivalences f) :
    HasInitialObject X ↔ HasInitialObject Y := by
  obtain ⟨g, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have hg : categoricalEquivalences g := (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h₂, h₁⟩
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨f.app (op ⦋0⦌) x, (isInitial_iff_of_categoricalEquivalences hf x).1 hx⟩
  · rintro ⟨y, hy⟩
    exact ⟨g.app (op ⦋0⦌) y, (isInitial_iff_of_categoricalEquivalences hg y).1 hy⟩

set_option backward.isDefEq.respectTransparency false in
/-- Disjointness of coproducts pulls back along a categorical equivalence between
quasicategories. -/
theorem hasDisjointCoproducts_of_categoricalEquivalences {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : categoricalEquivalences f)
    (hY : HasDisjointCoproducts Y) : HasDisjointCoproducts X := by
  intro σ hInit hPush
  have hCorner : upperLeftCorner (σ ≫ f) = f.app (op ⦋0⦌) (upperLeftCorner σ) := by
    dsimp only [upperLeftCorner]
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  have hInitY : LeanFormalizations.Quasicategories.IsInitial Y (upperLeftCorner (σ ≫ f)) := by
    rw [hCorner]
    exact (isInitial_iff_of_categoricalEquivalences hf _).1 hInit
  have hPushY : IsPushoutSquare (σ ≫ f) := by
    change IsColimitDiagram (horn20RightConeIsoSquare.hom ≫ (σ ≫ f))
    rw [← Category.assoc]
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences hf _).2 hPush
  have hPbY : IsPullbackSquare (σ ≫ f) := hY (σ ≫ f) hInitY hPushY
  rw [isPullbackSquare_iff_isLimitDiagram_cospan] at hPbY ⊢
  rw [← Category.assoc] at hPbY
  exact (isLimitDiagram_comp_iff_of_categoricalEquivalences hf _).1 hPbY

/-- Disjointness of coproducts is invariant under categorical equivalences between
quasicategories. -/
theorem hasDisjointCoproducts_iff_of_categoricalEquivalences {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : categoricalEquivalences f) :
    HasDisjointCoproducts X ↔ HasDisjointCoproducts Y := by
  obtain ⟨g, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have hg : categoricalEquivalences g := (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h₂, h₁⟩
  exact ⟨hasDisjointCoproducts_of_categoricalEquivalences hg,
    hasDisjointCoproducts_of_categoricalEquivalences hf⟩

/-! ### Section 2: Poset nerves and the final ∞-category `Δ[0]` -/

/-- For any partial order `P` with a unique element, the unique map `nerve P ⟶ Δ[0]` is an
isomorphism of simplicial sets. -/
theorem isIso_toPoint_nerve_of_unique {P : Type u} [PartialOrder P]
    [Subsingleton P] [Nonempty P] :
    IsIso (stdSimplex.isTerminalObj₀.from (nerve P)) := by
  let p₀ : P := Classical.arbitrary P
  apply (NatTrans.isIso_iff_isIso_app _).2
  rintro ⟨d⟩
  apply (isIso_iff_bijective _).2
  constructor
  · intro x y _
    exact CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ Subsingleton.elim _ _)
  · intro y
    refine ⟨{ obj := fun _ ↦ p₀, map := fun _ ↦ homOfLE le_rfl }, ?_⟩
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)

/-- Every square in the nerve of a subsingleton partial order is a pullback square, so its
coproducts are vacuously disjoint. -/
theorem hasDisjointCoproducts_nerve_of_subsingleton {P : Type u} [PartialOrder P]
    [Subsingleton P] :
    HasDisjointCoproducts (nerve P) := by
  intro σ _ _
  rw [isPullbackSquare_nerve_iff]
  exact ⟨fun _ _ ↦ le_of_eq (Subsingleton.elim _ _), fun _ _ ↦ le_of_eq (Subsingleton.elim _ _)⟩

/-- The final ∞-category `Δ[0]` has disjoint coproducts. -/
theorem hasDisjointCoproducts_stdSimplexZero :
    HasDisjointCoproducts (Δ[0] : SSet.{u}) := by
  have : IsIso (stdSimplex.isTerminalObj₀.from (nerve PUnit.{u + 1})) :=
    isIso_toPoint_nerve_of_unique
  exact (hasDisjointCoproducts_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso (stdSimplex.isTerminalObj₀.from (nerve PUnit.{u + 1})))).1
      hasDisjointCoproducts_nerve_of_subsingleton

/-- Every trivial ∞-category (categorically equivalent to `Δ[0]`) has disjoint coproducts. -/
theorem hasDisjointCoproducts_of_categoricalEquivalences_toPoint {X : SSet.{u}} [X.Quasicategory]
    (h : categoricalEquivalences (stdSimplex.isTerminalObj₀.from X)) :
    HasDisjointCoproducts X :=
  hasDisjointCoproducts_of_categoricalEquivalences h hasDisjointCoproducts_stdSimplexZero

/-- Every object of a trivial ∞-category is strongly initial. -/
theorem forall_isInitial_of_categoricalEquivalences_toPoint {X : SSet.{u}} [X.Quasicategory]
    (h : categoricalEquivalences (stdSimplex.isTerminalObj₀.from X)) (x : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial X x := by
  have hIso : IsIso (stdSimplex.isTerminalObj₀.from (nerve PUnit.{u + 1})) :=
    isIso_toPoint_nerve_of_unique
  let e : (Δ[0] : SSet.{u}) ≅ nerve PUnit.{u + 1} :=
    (asIso (stdSimplex.isTerminalObj₀.from (nerve PUnit.{u + 1}))).symm
  have hf : categoricalEquivalences (stdSimplex.isTerminalObj₀.from X ≫ e.hom) :=
    categoricalEquivalences.comp_mem _ _ h (categoricalEquivalences.of_isIso e.hom)
  rw [isInitial_iff_of_categoricalEquivalences hf x]
  have hv : (stdSimplex.isTerminalObj₀.from X ≫ e.hom).app (op ⦋0⦌) x =
      nerveEquiv.symm PUnit.unit :=
    CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [hv, isInitial_nerve_iff_nonempty_isInitial]
  exact ⟨Limits.IsInitial.ofUniqueHom (fun _ ↦ homOfLE le_rfl) (fun _ _ ↦ Subsingleton.elim _ _)⟩

/-- Every object of a trivial ∞-category is strongly final. -/
theorem forall_isFinal_of_categoricalEquivalences_toPoint {X : SSet.{u}} [X.Quasicategory]
    (h : categoricalEquivalences (stdSimplex.isTerminalObj₀.from X)) (x : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsFinal X x := by
  have hIso : IsIso (stdSimplex.isTerminalObj₀.from (nerve PUnit.{u + 1})) :=
    isIso_toPoint_nerve_of_unique
  let e : (Δ[0] : SSet.{u}) ≅ nerve PUnit.{u + 1} :=
    (asIso (stdSimplex.isTerminalObj₀.from (nerve PUnit.{u + 1}))).symm
  have hf : categoricalEquivalences (stdSimplex.isTerminalObj₀.from X ≫ e.hom) :=
    categoricalEquivalences.comp_mem _ _ h (categoricalEquivalences.of_isIso e.hom)
  rw [isFinal_iff_of_categoricalEquivalences hf x]
  have hv : (stdSimplex.isTerminalObj₀.from X ≫ e.hom).app (op ⦋0⦌) x =
      nerveEquiv.symm PUnit.unit :=
    CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [hv, isFinal_nerve_iff_nonempty_isTerminal]
  exact ⟨Limits.IsTerminal.ofUniqueHom (fun _ ↦ homOfLE le_rfl) (fun _ _ ↦ Subsingleton.elim _ _)⟩

/-- The pushout test square `Δ[1] ⊗ Δ[1] ⟶ nerve P` with upper-left corner `b` and the other
three corners equal to `a`, given `b ≤ a`. -/
@[expose]
def selfCoproductSquare {P : Type u} [PartialOrder P] {b a : P} (hba : b ≤ a) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve P :=
  (nervePosetHomEquiv _ P).symm
    ⟨fun p ↦ if stdSimplex.obj₀Equiv p.1 = 0 ∧ stdSimplex.obj₀Equiv p.2 = 0 then b else a,
     fun ⟨e₁, e₂⟩ ↦ by
       have hOrd₁ : stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 1 e₁) ≤
           stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 0 e₁) :=
         (SSet.stdSimplex.objEquiv e₁).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
       have hOrd₂ : stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 1 e₂) ≤
           stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 0 e₂) :=
         (SSet.stdSimplex.objEquiv e₂).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
       change (if stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 1 e₁) = 0 ∧
           stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 1 e₂) = 0 then b else a) ≤
         (if stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 0 e₁) = 0 ∧
           stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 0 e₂) = 0 then b else a)
       split_ifs with h1 h2 h2
       · exact le_rfl
       · exact hba
       · exfalso
         exact h1 ⟨Fin.le_zero_iff.mp (h2.1 ▸ hOrd₁), Fin.le_zero_iff.mp (h2.2 ▸ hOrd₂)⟩
       · exact le_rfl⟩

/-- Corner evaluation of `selfCoproductSquare`. -/
theorem squareCorner_selfCoproductSquare {P : Type u} [PartialOrder P] {b a : P}
    (hba : b ≤ a) (i j : Fin 2) :
    squareCorner (selfCoproductSquare hba) i j = if i = 0 ∧ j = 0 then b else a := by
  change (nervePosetHomEquiv _ P (selfCoproductSquare hba)).1
    (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) = _
  rw [selfCoproductSquare, Equiv.apply_symm_apply]
  simp only [Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The upper-left corner of `selfCoproductSquare hba` is `nerveEquiv.symm b`. -/
theorem upperLeftCorner_selfCoproductSquare {P : Type u} [PartialOrder P] {b a : P}
    (hba : b ≤ a) :
    upperLeftCorner (selfCoproductSquare hba) = nerveEquiv.symm b := by
  apply nerveEquiv.injective
  rw [Equiv.apply_symm_apply]
  have hEq : upperLeftCorner (selfCoproductSquare hba) =
      (selfCoproductSquare hba).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
    dsimp only [upperLeftCorner]
    rw [SSet.yonedaEquiv_comp]
    congr 1
    apply Prod.ext <;>
    · apply SSet.stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl
  rw [hEq]
  exact squareCorner_selfCoproductSquare hba 0 0

/-- `selfCoproductSquare hba` is always a pushout square in `nerve P` (witnessing `a ⊔ a = a`). -/
theorem isPushoutSquare_selfCoproductSquare {P : Type u} [PartialOrder P] {b a : P}
    (hba : b ≤ a) :
    IsPushoutSquare (selfCoproductSquare hba) := by
  rw [isPushoutSquare_nerve_iff, squareCorner_selfCoproductSquare,
    squareCorner_selfCoproductSquare, squareCorner_selfCoproductSquare]
  change IsLUB ({a, a} : Set P) a
  exact ⟨by rintro x (rfl | rfl) <;> exact le_rfl, fun w hw ↦ hw (by simp)⟩

/-- `selfCoproductSquare hba` is a pullback square if and only if `a = b`. -/
theorem isPullbackSquare_selfCoproductSquare_iff {P : Type u} [PartialOrder P] {b a : P}
    (hba : b ≤ a) :
    IsPullbackSquare (selfCoproductSquare hba) ↔ a = b := by
  rw [isPullbackSquare_nerve_iff, squareCorner_selfCoproductSquare,
    squareCorner_selfCoproductSquare, squareCorner_selfCoproductSquare]
  change IsGLB ({a, a} : Set P) b ↔ a = b
  constructor
  · intro hGLB
    have hab : a ≤ b := hGLB.2 (by rintro x (rfl | rfl) <;> exact le_rfl)
    exact le_antisymm hab hba
  · rintro rfl
    exact ⟨by rintro x (rfl | rfl) <;> exact le_rfl, fun w hw ↦ hw (by simp)⟩

/-- If `nerve P` has a least element `b` and disjoint coproducts, then every element of `P`
equals `b`. -/
theorem eq_of_isLeast_of_hasDisjointCoproducts_nerve {P : Type u} [PartialOrder P] {b : P}
    (hb : ∀ a : P, b ≤ a) (hDis : HasDisjointCoproducts (nerve P)) (a : P) : a = b := by
  have hInit : LeanFormalizations.Quasicategories.IsInitial (nerve P)
      (upperLeftCorner (selfCoproductSquare (hb a))) := by
    rw [upperLeftCorner_selfCoproductSquare, isInitial_nerve_iff_nonempty_isInitial]
    exact ⟨Limits.IsInitial.ofUniqueHom (fun x ↦ homOfLE (hb x)) (fun _ _ ↦ Subsingleton.elim _ _)⟩
  have hPb : IsPullbackSquare (selfCoproductSquare (hb a)) :=
    hDis (selfCoproductSquare (hb a)) hInit (isPushoutSquare_selfCoproductSquare (hb a))
  exact (isPullbackSquare_selfCoproductSquare_iff (hb a)).1 hPb

/-- If a poset nerve `nerve P` has an initial object and disjoint coproducts, then `P` is a
nonempty subsingleton (singleton) and `nerve P ⟶ Δ[0]` is an isomorphism. -/
theorem isIso_toPoint_nerve_of_hasInitialObject_of_hasDisjointCoproducts {P : Type u}
    [PartialOrder P] (hInit : HasInitialObject (nerve P))
    (hDis : HasDisjointCoproducts (nerve P)) :
    IsIso (stdSimplex.isTerminalObj₀.from (nerve P)) := by
  obtain ⟨x₀, hx₀⟩ := hInit
  let b : P := nerveEquiv x₀
  have hx₀' : LeanFormalizations.Quasicategories.IsInitial (nerve P) (nerveEquiv.symm b) := by
    have heq : nerveEquiv.symm b = x₀ := Equiv.symm_apply_apply nerveEquiv x₀
    rwa [heq]
  obtain ⟨hBot⟩ := (isInitial_nerve_iff_nonempty_isInitial b).1 hx₀'
  have hb : ∀ a : P, b ≤ a := fun a ↦ leOfHom (hBot.to a)
  have : Nonempty P := ⟨b⟩
  have : Subsingleton P := ⟨fun x y ↦
    (eq_of_isLeast_of_hasDisjointCoproducts_nerve hb hDis x).trans
      (eq_of_isLeast_of_hasDisjointCoproducts_nerve hb hDis y).symm⟩
  exact isIso_toPoint_nerve_of_unique

/-- General `0`-category version of HTT Remark 6.4.3.7: for any quasicategory `X` equivalent to a
`0`-category and admitting an initial object, coproducts in `X` are disjoint if and only if `X` is
categorically equivalent to `Δ[0]`. -/
theorem hasDisjointCoproducts_iff_categoricalEquivalences_toPoint_of_exists_isNCategory_zero
    {X : SSet.{u}} [X.Quasicategory]
    (h0 : ∃ (D : SSet.{u}) (f : D ⟶ X), IsNCategory 0 D ∧ SimplicialMap.IsCategoricalEquivalence f)
    (hInit : HasInitialObject X) :
    HasDisjointCoproducts X ↔ categoricalEquivalences (stdSimplex.isTerminalObj₀.from X) := by
  constructor
  · intro hDis
    obtain ⟨D, f, hD, hf⟩ := h0
    let : D.Quasicategory := hD.quasicategory
    obtain ⟨P, _, ⟨eDP⟩⟩ := hD.exists_iso_nerve_partialOrder
    let g : nerve P ⟶ X := eDP.inv ≫ f
    have hg : categoricalEquivalences g :=
      categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eDP.inv)
        hf.categoricalEquivalences
    have hInitP : HasInitialObject (nerve P) :=
      (hasInitialObject_iff_of_categoricalEquivalences hg).2 hInit
    have hDisP : HasDisjointCoproducts (nerve P) :=
      hasDisjointCoproducts_of_categoricalEquivalences hg hDis
    have hIso : IsIso (stdSimplex.isTerminalObj₀.from (nerve P)) :=
      isIso_toPoint_nerve_of_hasInitialObject_of_hasDisjointCoproducts hInitP hDisP
    obtain ⟨gInv, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse g).1 hg
    have hgInv : categoricalEquivalences gInv :=
      (categoricalEquivalences_iff_exists_inverse gInv).2 ⟨g, h₂, h₁⟩
    have hEq : stdSimplex.isTerminalObj₀.from X =
        gInv ≫ stdSimplex.isTerminalObj₀.from (nerve P) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hEq]
    exact categoricalEquivalences.comp_mem _ _ hgInv (categoricalEquivalences.of_isIso _)
  · exact hasDisjointCoproducts_of_categoricalEquivalences_toPoint

/-- Mapping-space truncation version: for any quasicategory `X` whose mapping spaces are
`(-1)`-truncated and which admits an initial object, `HasDisjointCoproducts X` holds if and only
if `X` is equivalent to `Δ[0]`. -/
theorem hasDisjointCoproducts_iff_categoricalEquivalences_toPoint_of_truncated
    {X : SSet.{u}} [X.Quasicategory]
    (hTr : ∀ x y : X _⦋0⦌, IsHomotopyTruncated (-1) (HigherToposTheory.rightMappingSpace x y))
    (hInit : HasInitialObject X) :
    HasDisjointCoproducts X ↔ categoricalEquivalences (stdSimplex.isTerminalObj₀.from X) := by
  have h0 : ∃ (D : SSet.{u}) (f : D ⟶ X),
      IsNCategory 0 D ∧ SimplicialMap.IsCategoricalEquivalence f :=
    ((tfae_categoricalEquivalence_isNCategory (C := X) (n := 0) (by omega)).out 3 2).1 hTr
  exact hasDisjointCoproducts_iff_categoricalEquivalences_toPoint_of_exists_isNCategory_zero h0 hInit

/-! ### Section 3: Unconditional application to `0`-topoi (HTT Remark 6.4.3.7) -/

private def isInitial_uliftFunctor_bot :
    Limits.IsInitial ((SSet.uliftFunctor.{v, u}).obj (⊥_ SSet.{u})) := by
  have hEmpty : IsEmpty ((⊥_ SSet.{u}) _⦋0⦌) :=
    nonempty_isInitial_iff_isEmpty.1 ⟨Limits.initialIsInitial (C := SSet.{u})⟩
  refine Limits.IsInitial.ofUniqueHom (fun Y ↦
    { app := fun d ↦ ↾fun x ↦
        (hEmpty.false ((⊥_ SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ d.unop (0 : Fin (d.unop.len + 1))).op x.down)).elim
      naturality := fun d₁ d₂ α ↦ by
        ext x
        exact (hEmpty.false ((⊥_ SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ d₁.unop (0 : Fin (d₁.unop.len + 1))).op x.down)).elim })
    (fun Y f ↦ by
      apply NatTrans.ext
      funext d
      ext x
      exact (hEmpty.false ((⊥_ SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ d.unop (0 : Fin (d.unop.len + 1))).op x.down)).elim)

set_option backward.isDefEq.respectTransparency false in
private theorem isInitial_uliftFunctor {A : SSet.{u}} [A.Quasicategory] {x : A _⦋0⦌}
    (hx : LeanFormalizations.Quasicategories.IsInitial A x) :
    LeanFormalizations.Quasicategories.IsInitial ((SSet.uliftFunctor.{v, u}).obj A) (ULift.up x) := by
  let c : simplicialRightCone (⊥_ SSet.{u}) ⟶ A := SSet.const x
  have hc : IsColimitDiagram c := by
    rw [isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u}))]
    simpa only [c, SSet.comp_const, SSet.yonedaEquiv_const] using hx
  have hLift : IsColimitDiagram (IndAmbient.liftCone.{u, v} c) :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u, v} c).2 hc
  have hInit := (isColimitDiagram_iff_isInitial_of_isInitial
    (isInitial_uliftFunctor_bot.{u, v}) (IndAmbient.liftCone.{u, v} c)).1 hLift
  have hApex : SSet.yonedaEquiv (simplicialJoinInr ((SSet.uliftFunctor.{v, u}).obj (⊥_ SSet.{u}))
      (Δ[0] : SSet.{max u v}) ≫ IndAmbient.liftCone.{u, v} c) = ULift.up.{v} x := by
    refine (congrArg SSet.yonedaEquiv (IndAmbient.liftCone_point.{u, v} c)).trans ?_
    have hcPoint : simplicialJoinInr (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ≫ c = SSet.const x :=
      SSet.comp_const _ _
    rw [hcPoint, SSet.yonedaEquiv_comp]
    exact ULift.ext (const_app_zero x _)
  rwa [hApex] at hInit

set_option backward.isDefEq.respectTransparency false in
private def subterminalPresheavesULiftIso (C : SSet.{u}) :
    (SSet.uliftFunctor.{v, u + 1}).obj (SubterminalPresheaves C).toSSet ≅
      (truncatedObjects (-1) (PresheafAmbient.presheaves.{u, v} C)).toSSet := by
  let P := printedPresheaves C
  let Q := PresheafAmbient.presheaves.{u, v} C
  have hMem (d : SimplexCategoryᵒᵖ) (x : P.obj d) :
      x ∈ (SubterminalPresheaves C).obj d ↔
        ULift.up.{v} x ∈ (truncatedObjects (-1) Q).obj d := by
    rw [mem_fullSubcategory_obj, mem_fullSubcategory_obj]
    refine forall_congr' fun a ↦ ?_
    exact (isTruncatedObject_uliftFunctor_iff.{u + 1, v} (C := P) (k := -1) _).symm
  exact NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val, (hMem d _).1 x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨x.val.down, (hMem d _).2 x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

/-- The ∞-category of `(-1)`-truncated presheaves on any small simplicial set `C` admits an
initial object. -/
theorem hasInitialObject_truncatedPresheaves_negOne (C : SSet.{u}) :
    HasInitialObject (truncatedObjects (-1) (PresheafAmbient.presheaves.{u, v} C)).toSSet := by
  let botSieve : ULift.{u + 1} (InfinitySieve C) :=
    ULift.up ⟨fun _ ↦ False, fun {_ _} _ h ↦ h.elim⟩
  have hNerve : HasInitialObject (nerve (ULift.{u + 1} (InfinitySieve C))) := by
    refine ⟨nerveEquiv.symm botSieve, (isInitial_nerve_iff_nonempty_isInitial botSieve).2 ?_⟩
    exact ⟨Limits.IsInitial.ofUniqueHom
      (fun S ↦ homOfLE (fun _ h ↦ h.elim)) (fun _ _ ↦ Subsingleton.elim _ _)⟩
  have hSub : HasInitialObject (SubterminalPresheaves C).toSSet :=
    (exists_isInitial_iff_of_trivialKanFibrations
      (presheaves.subterminalSupportMap_trivialKanFibrations C)).2 hNerve
  obtain ⟨x₀, hx₀⟩ := hSub
  have hLift : HasInitialObject
      ((SSet.uliftFunctor.{v, u + 1}).obj (SubterminalPresheaves C).toSSet) :=
    ⟨ULift.up x₀, isInitial_uliftFunctor hx₀⟩
  let e := subterminalPresheavesULiftIso.{u, v} C
  let : ((SSet.uliftFunctor.{v, u + 1}).obj (SubterminalPresheaves C).toSSet).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  exact (hasInitialObject_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso e.hom)).1 hLift

/-- Every `0`-topos admits an initial object. -/
theorem hasInitialObject_of_isNTopos_zero {X : SSet.{max (u + 1) v}} (h : IsNTopos.{u, v} 0 X) :
    HasInitialObject X := by
  obtain ⟨C, _, L, R, hAdj, _, _, _⟩ := h
  have hEq : ((0 : ℕ) : ℤ) - 1 = -1 := by norm_num
  have hInitP : HasInitialObject
      (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet :=
    hEq.symm ▸ hasInitialObject_truncatedPresheaves_negOne.{u, v} C
  obtain ⟨x₀, hx₀⟩ := hInitP
  let c : simplicialJoin (⊥_ SSet.{max (u + 1) v}) (Δ[0] : SSet.{max (u + 1) v}) ⟶
      (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet :=
    SSet.const x₀
  have hc : IsColimitDiagram c := by
    rw [isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{max (u + 1) v}))]
    simpa only [c, SSet.comp_const, SSet.yonedaEquiv_const] using hx₀
  have hcL : IsColimitDiagram (c ≫ L) := hAdj.isColimitDiagram_comp c hc
  refine ⟨L.app (op ⦋0⦌) x₀, ?_⟩
  have h := (isColimitDiagram_iff_isInitial_of_isInitial
    (initialIsInitial (C := SSet.{max (u + 1) v})) (c ≫ L)).1 hcL
  simpa only [c, SSet.const_comp, SSet.comp_const, SSet.yonedaEquiv_const] using h

/-- **HTT Remark 6.4.3.7 (main characterization).** Coproducts in a `0`-topos `X` are disjoint if
and only if `X` is trivial (categorically equivalent to the final ∞-category `Δ[0]`). -/
theorem hasDisjointCoproducts_iff_categoricalEquivalences_toPoint
    {X : SSet.{max (u + 1) v}} (h : IsNTopos.{u, v} 0 X) :
    HasDisjointCoproducts X ↔ categoricalEquivalences (stdSimplex.isTerminalObj₀.from X) := by
  have : X.Quasicategory := h.quasicategory
  exact hasDisjointCoproducts_iff_categoricalEquivalences_toPoint_of_exists_isNCategory_zero
    h.exists_isNCategory (hasInitialObject_of_isNTopos_zero h)

/-- **HTT Remark 6.4.3.7 (Book `IsCategoricalEquivalence` form).** Coproducts in a `0`-topos `X`
are disjoint if and only if the unique map `X ⟶ Δ[0]` is a categorical equivalence. -/
theorem hasDisjointCoproducts_iff_isCategoricalEquivalence_toPoint
    {X : SSet.{max (u + 1) v}} (h : IsNTopos.{u, v} 0 X) :
    HasDisjointCoproducts X ↔
      SimplicialMap.IsCategoricalEquivalence (stdSimplex.isTerminalObj₀.from X) := by
  have : X.Quasicategory := h.quasicategory
  exact (hasDisjointCoproducts_iff_categoricalEquivalences_toPoint h).trans
    ⟨SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _,
     SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences⟩

/-- If a `0`-topos `X` has disjoint coproducts, then every object of `X` is strongly initial. -/
theorem forall_isInitial_of_isNTopos_zero_of_hasDisjointCoproducts
    {X : SSet.{max (u + 1) v}} (h : IsNTopos.{u, v} 0 X) (hDis : HasDisjointCoproducts X)
    (x : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial X x := by
  have : X.Quasicategory := h.quasicategory
  exact forall_isInitial_of_categoricalEquivalences_toPoint
    ((hasDisjointCoproducts_iff_categoricalEquivalences_toPoint h).1 hDis) x

/-- If a `0`-topos `X` has disjoint coproducts, then every object of `X` is strongly final. -/
theorem forall_isFinal_of_isNTopos_zero_of_hasDisjointCoproducts
    {X : SSet.{max (u + 1) v}} (h : IsNTopos.{u, v} 0 X) (hDis : HasDisjointCoproducts X)
    (x : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsFinal X x := by
  have : X.Quasicategory := h.quasicategory
  exact forall_isFinal_of_categoricalEquivalences_toPoint
    ((hasDisjointCoproducts_iff_categoricalEquivalences_toPoint h).1 hDis) x

/-- **HTT Remark 6.4.3.7 (contrapositive).** Coproducts in a nontrivial `0`-topos are never
disjoint. -/
theorem not_hasDisjointCoproducts_of_isNTopos_zero_of_nontrivial
    {X : SSet.{max (u + 1) v}} (h : IsNTopos.{u, v} 0 X)
    (hnt : ¬ categoricalEquivalences (stdSimplex.isTerminalObj₀.from X)) :
    ¬ HasDisjointCoproducts X :=
  fun hDis ↦ hnt ((hasDisjointCoproducts_iff_categoricalEquivalences_toPoint h).1 hDis)

/-- **HTT Remark 6.4.3.7** for `IsLiteralZeroTopos`. -/
theorem hasDisjointCoproducts_iff_categoricalEquivalences_toPoint_of_isLiteralZeroTopos
    {X : SSet.{u + 1}} (h : IsLiteralZeroTopos X) :
    HasDisjointCoproducts X ↔ categoricalEquivalences (stdSimplex.isTerminalObj₀.from X) :=
  hasDisjointCoproducts_iff_categoricalEquivalences_toPoint
    (isNTopos_zero_iff_isLiteralZeroTopos.2 h)

/-- **HTT Remark 6.4.3.7** for `IsZeroTopos`. -/
theorem hasDisjointCoproducts_iff_categoricalEquivalences_toPoint_of_isZeroTopos
    {X : SSet.{u}} [X.Quasicategory] (h : IsZeroTopos X) :
    HasDisjointCoproducts X ↔ categoricalEquivalences (stdSimplex.isTerminalObj₀.from X) := by
  obtain ⟨P, _, hLoc, e, he⟩ := isZeroTopos_iff_exists_locale.1 h
  obtain ⟨frame, hFrame⟩ := hLoc.exists_frame
  subst hFrame
  have hInitP : HasInitialObject (nerve P) := by
    refine ⟨nerveEquiv.symm (⊥ : P), (isInitial_nerve_iff_nonempty_isInitial (⊥ : P)).2 ?_⟩
    exact ⟨Limits.IsInitial.ofUniqueHom (fun x ↦ homOfLE bot_le) (fun _ _ ↦ Subsingleton.elim _ _)⟩
  have hInitX : HasInitialObject X :=
    (hasInitialObject_iff_of_categoricalEquivalences he).2 hInitP
  obtain ⟨eInv, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have heInv : categoricalEquivalences eInv :=
    (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨e, h₂, h₁⟩
  exact hasDisjointCoproducts_iff_categoricalEquivalences_toPoint_of_exists_isNCategory_zero
    ⟨nerve P, eInv, isNCategory_zero_nerve P,
      SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ heInv⟩ hInitX

/-! ### Section 4: Trivial and nontrivial `0`-topos witnesses, and Proposition 6.4.3.6 for `n = 0` -/

private theorem quasicategory_initial : (⊥_ SSet.{u}).Quasicategory := by
  refine ⟨fun n i f _ _ ↦ ?_⟩
  have hEmpty : IsEmpty ((⊥_ SSet.{u}) _⦋0⦌) :=
    nonempty_isInitial_iff_isEmpty.1 ⟨Limits.initialIsInitial (C := SSet.{u})⟩
  let v : (Λ[n + 2, i] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm 0, by
      rw [SSet.horn_obj_zero]
      exact Set.mem_univ _⟩
  exact (hEmpty.false (f.app (op ⦋0⦌) v)).elim

/-- The final ∞-category `Δ[0]` is a `0`-topos in every ambient universe `max (u + 1) v`
(presented as the `(-1)`-truncated presheaves on the empty ∞-category `⊥_ SSet.{u}`). -/
theorem isNTopos_zero_stdSimplexZero :
    IsNTopos.{u, v} 0 (Δ[0] : SSet.{max (u + 1) v}) := by
  have : (⊥_ SSet.{u}).Quasicategory := quasicategory_initial
  have hTop := isNTopos_truncatedPresheaves.{u, v} (⊥_ SSet.{u}) 0
  have hEq : ((0 : ℕ) : ℤ) - 1 = -1 := by norm_num
  have hEmpty : IsEmpty ((⊥_ SSet.{u}) _⦋0⦌) :=
    nonempty_isInitial_iff_isEmpty.1 ⟨Limits.initialIsInitial (C := SSet.{u})⟩
  have : Subsingleton (ULift.{u + 1} (InfinitySieve (⊥_ SSet.{u}))) := by
    refine ⟨fun a b ↦ ULift.ext (InfinitySieve.ext fun c ↦ ?_)⟩
    exact (hEmpty.false (SSet.HomotopyCategory.objEquiv c)).elim
  have : Nonempty (ULift.{u + 1} (InfinitySieve (⊥_ SSet.{u}))) :=
    ⟨ULift.up ⟨fun _ ↦ False, fun {_ _} _ h ↦ h.elim⟩⟩
  have hIsoNerve : IsIso (stdSimplex.isTerminalObj₀.from
      (nerve (ULift.{u + 1} (InfinitySieve (⊥_ SSet.{u}))))) :=
    isIso_toPoint_nerve_of_unique
  have hSup : categoricalEquivalences
      (presheaves.subterminalSupportMap (⊥_ SSet.{u}) ≫
        stdSimplex.isTerminalObj₀.from (nerve (ULift.{u + 1} (InfinitySieve (⊥_ SSet.{u}))))) :=
    categoricalEquivalences.comp_mem _ _
      (presheaves.subterminalSupportMap_categoricalEquivalence (⊥_ SSet.{u}))
      (categoricalEquivalences.of_isIso _)
  have hLift : categoricalEquivalences
      ((SSet.uliftFunctor.{v, u + 1}).map
        (presheaves.subterminalSupportMap (⊥_ SSet.{u}) ≫
          stdSimplex.isTerminalObj₀.from (nerve (ULift.{u + 1} (InfinitySieve (⊥_ SSet.{u}))))) ≫
        (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, v} ⦋0⦌).hom) :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map hSup)
      (categoricalEquivalences.of_isIso _)
  let e := subterminalPresheavesULiftIso.{u, v} (⊥_ SSet.{u})
  have hEquiv : categoricalEquivalences
      (e.inv ≫
        (SSet.uliftFunctor.{v, u + 1}).map
          (presheaves.subterminalSupportMap (⊥_ SSet.{u}) ≫
            stdSimplex.isTerminalObj₀.from (nerve (ULift.{u + 1} (InfinitySieve (⊥_ SSet.{u}))))) ≫
          (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, v} ⦋0⦌).hom) :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso e.inv) hLift
  have hTop' : IsNTopos.{u, v} 0
      (truncatedObjects (-1) (PresheafAmbient.presheaves.{u, v} (⊥_ SSet.{u}))).toSSet :=
    hEq ▸ hTop
  exact hTop'.of_categoricalEquivalences hEquiv

/-- Every trivial ∞-category (categorically equivalent to `Δ[0]`) is a `0`-topos. -/
theorem isNTopos_zero_of_categoricalEquivalences_toPoint {X : SSet.{max (u + 1) v}}
    [X.Quasicategory] (h : categoricalEquivalences (stdSimplex.isTerminalObj₀.from X)) :
    IsNTopos.{u, v} 0 X :=
  (isNTopos_iff_of_categoricalEquivalences h).2 isNTopos_zero_stdSimplexZero

/-- **HTT Remark 6.4.3.7 (Proposition 6.4.3.6 for `n = 0`).** Any quasicategory `X` admitting an
initial object whose coproducts are disjoint and whose effective groupoid objects are `0`-efficient
(conditions (iii) and (iv) of Proposition 6.4.3.6 at `n = 0`, together with the empty colimit from
presentability (i)) is automatically trivial (categorically equivalent to `Δ[0]`) and hence is a
`0`-topos. -/
theorem isNTopos_zero_and_trivial_of_effectiveGroupoidsAreZeroEfficient
    {X : SSet.{max (u + 1) v}} [X.Quasicategory]
    (hInit : HasInitialObject X) (hDis : HasDisjointCoproducts X)
    (hEff : EffectiveGroupoidsAreNEfficient X 0) :
    categoricalEquivalences (stdSimplex.isTerminalObj₀.from X) ∧ IsNTopos.{u, v} 0 X := by
  have h0 : ∃ (D : SSet.{max (u + 1) v}) (f : D ⟶ X),
      IsNCategory (0 : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f :=
    (categoricallyEquivalentToNCategory_iff_effectiveGroupoidsAreNEfficient 0).2 hEff
  have hTriv : categoricalEquivalences (stdSimplex.isTerminalObj₀.from X) :=
    (hasDisjointCoproducts_iff_categoricalEquivalences_toPoint_of_exists_isNCategory_zero
      h0 hInit).1 hDis
  exact ⟨hTriv, isNTopos_zero_of_categoricalEquivalences_toPoint hTriv⟩

/-- The chaotic (indiscrete) Grothendieck topology on the small `0`-category `Δ[0]`, in which
every sieve (in particular the empty sieve) covers. -/
@[expose]
def chaoticTopologyPoint : InfinityGrothendieckTopology (Δ[0] : SSet.{u}) where
  sieves _ := Set.univ
  top_mem' _ := trivial
  pullback_stable' _ _ _ := trivial
  transitive' _ _ _ _ _ := trivial

/-- Under the chaotic topology on `Δ[0]`, every sheaf in `sheavesOnSite chaoticTopologyPoint` is
strongly initial (since the empty sieve covers the unique vertex of `Δ[0]`). -/
theorem isInitial_sheavesOnSite_chaoticTopologyPoint
    (F : (sheavesOnSite chaoticTopologyPoint.{u} : SSet.{u + 1}) _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial
      (sheavesOnSite chaoticTopologyPoint.{u} : SSet.{u + 1}) F := by
  refine (isInitial_sheavesOnSite_iff F).2 ⟨fun c _ ↦ ?_, fun c hc ↦ ?_⟩
  · exact isWeaklyContractible_kanValue_of_isLocal (J := chaoticTopologyPoint.{u})
      (fun d _ ↦ by
        obtain ⟨w, hm, hw⟩ := exists_correspondsToSieve_bot d
        exact ⟨w, ⟨hm, d, ⊥, trivial, hw⟩, hw⟩)
      ((mem_sheavesOnSite_iff _ _).1 F.property) trivial
  · exact absurd (show (⊥ : ObjectSieve c) ∈ chaoticTopologyPoint.{u}.sieves c from trivial) hc

/-- The `(-1)`-truncated sheaves on `Δ[0]` for the chaotic topology are categorically equivalent
to `Δ[0]`. -/
theorem categoricalEquivalences_toPoint_truncatedSheaves_chaoticTopologyPoint :
    categoricalEquivalences (stdSimplex.isTerminalObj₀.from
      (truncatedObjects (-1) (sheavesOnSite chaoticTopologyPoint.{u} : SSet.{u + 1}) :
        SSet.{u + 1})) := by
  let S : SSet.{u + 1} := (sheavesOnSite chaoticTopologyPoint.{u} : SSet.{u + 1})
  let : S.Quasicategory := fullSubcategory_quasicategory _
  have hAllInit : ∀ F : S _⦋0⦌, LeanFormalizations.Quasicategories.IsInitial S F :=
    isInitial_sheavesOnSite_chaoticTopologyPoint
  have hTr : ∀ F G : S _⦋0⦌, IsHomotopyTruncated (-1) (HigherToposTheory.rightMappingSpace F G) := by
    intro F G
    have hL : IsWeaklyContractible (LeanFormalizations.Quasicategories.leftMappingSpace F G) :=
      (isInitial_iff_isWeaklyContractible_leftMappingSpace F).1 (hAllInit F) G
    obtain ⟨fRL, hfRL⟩ :=
      exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace F G
    have hR : IsWeaklyContractible (HigherToposTheory.rightMappingSpace F G) :=
      (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (simplicialGeometricWeakEquivalences_of_homotopyInverse hfRL)).2 hL
    have : (HigherToposTheory.rightMappingSpace F G).KanComplex := rightMappingSpace_kanComplex F G
    have hNeg2 : IsHomotopyTruncated (-2) (HigherToposTheory.rightMappingSpace F G) := by
      simpa [IsHomotopyTruncated] using hR
    exact hNeg2.mono (by omega)
  have h0 : ∃ (D : SSet.{u + 1}) (f : D ⟶ S),
      IsNCategory 0 D ∧ SimplicialMap.IsCategoricalEquivalence f :=
    ((tfae_categoricalEquivalence_isNCategory (C := S) (n := 0) (by omega)).out 3 2).1 hTr
  obtain ⟨D, f, hD, hf⟩ := h0
  let : D.Quasicategory := hD.quasicategory
  obtain ⟨P, _, ⟨eDP⟩⟩ := hD.exists_iso_nerve_partialOrder
  let g : nerve P ⟶ S := eDP.inv ≫ f
  have hg : categoricalEquivalences g :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eDP.inv)
      hf.categoricalEquivalences
  obtain ⟨gInv, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse g).1 hg
  have hgInv : categoricalEquivalences gInv :=
    (categoricalEquivalences_iff_exists_inverse gInv).2 ⟨g, h₂, h₁⟩
  have hNonemptyP : Nonempty P :=
    ⟨nerveEquiv (gInv.app (op ⦋0⦌) (emptyCoverSheaf chaoticTopologyPoint.{u}))⟩
  have hSubP : Subsingleton P := ⟨fun a b ↦ by
    have haInit : LeanFormalizations.Quasicategories.IsInitial (nerve P) (nerveEquiv.symm a) :=
      (isInitial_iff_of_categoricalEquivalences hg _).2 (hAllInit _)
    have hbInit : LeanFormalizations.Quasicategories.IsInitial (nerve P) (nerveEquiv.symm b) :=
      (isInitial_iff_of_categoricalEquivalences hg _).2 (hAllInit _)
    obtain ⟨ha⟩ := (isInitial_nerve_iff_nonempty_isInitial a).1 haInit
    obtain ⟨hb⟩ := (isInitial_nerve_iff_nonempty_isInitial b).1 hbInit
    exact le_antisymm (leOfHom (ha.to b)) (leOfHom (hb.to a))⟩
  have hIsoP : IsIso (stdSimplex.isTerminalObj₀.from (nerve P)) :=
    isIso_toPoint_nerve_of_unique
  have hToPointS : categoricalEquivalences (stdSimplex.isTerminalObj₀.from S) := by
    have hEq : stdSimplex.isTerminalObj₀.from S =
        gInv ≫ stdSimplex.isTerminalObj₀.from (nerve P) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hEq]
    exact categoricalEquivalences.comp_mem _ _ hgInv (categoricalEquivalences.of_isIso _)
  have hIsoι : IsIso (truncatedObjects (-1) S).ι := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    rintro ⟨d⟩
    rw [isIso_iff_bijective]
    refine ⟨fun x y h ↦ Subtype.ext h, fun x ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
    rw [mem_fullSubcategory_obj]
    intro a G
    exact hTr G _
  have hEqT : stdSimplex.isTerminalObj₀.from (truncatedObjects (-1) S : SSet.{u + 1}) =
      (truncatedObjects (-1) S).ι ≫ stdSimplex.isTerminalObj₀.from S :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hEqT]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hToPointS

/-- **HTT Remark 6.4.3.7 (literal sheaf-category conclusion of Proposition 6.4.3.6 for `n = 0`).**
Any quasicategory `X : SSet.{u + 1}` admitting an initial object, disjoint coproducts, and
`0`-efficient effective groupoid objects admits a Grothendieck topology `J` on the small
`0`-category `Δ[0] : SSet.{u}` (which admits all finite limits) and a categorical equivalence
`X ⟶ Shv_{≤-1}(Δ[0], J)`. -/
theorem exists_sheafEquivalence_of_effectiveGroupoidsAreZeroEfficient
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hInit : HasInitialObject X) (hDis : HasDisjointCoproducts X)
    (hEff : EffectiveGroupoidsAreNEfficient X 0) :
    ∃ (J : InfinityGrothendieckTopology (Δ[0] : SSet.{u}))
      (f : X ⟶ (truncatedObjects (-1) (sheavesOnSite J : SSet.{u + 1}) : SSet.{u + 1})),
      categoricalEquivalences f := by
  have hTriv : categoricalEquivalences (stdSimplex.isTerminalObj₀.from X) :=
    (isNTopos_zero_and_trivial_of_effectiveGroupoidsAreZeroEfficient.{u, u + 1}
      hInit hDis hEff).1
  have hShv := categoricalEquivalences_toPoint_truncatedSheaves_chaoticTopologyPoint.{u}
  let : (sheavesOnSite chaoticTopologyPoint.{u} : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (truncatedObjects (-1) (sheavesOnSite chaoticTopologyPoint.{u} : SSet.{u + 1}) :
      SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨invShv, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hShv
  have hInv : categoricalEquivalences invShv :=
    (categoricalEquivalences_iff_exists_inverse invShv).2 ⟨_, h₂, h₁⟩
  exact ⟨chaoticTopologyPoint.{u}, stdSimplex.isTerminalObj₀.from X ≫ invShv,
    categoricalEquivalences.comp_mem _ _ hTriv hInv⟩

/-- Canonical isomorphism `Δ[1] ≅ nerve (ULift (Fin 2))`. -/
@[expose]
def stdSimplexOneIsoNerveFinTwo :
    (Δ[1] : SSet.{u}) ≅ nerve (ULift.{u} (Fin 2)) :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun s ↦
        let f := SSet.stdSimplex.objEquiv s
        { obj := fun i ↦ ULift.up (f.toOrderHom i)
          map := fun {i j} hij ↦ homOfLE (f.toOrderHom.monotone (leOfHom hij)) }
      invFun := fun F ↦ SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk ⟨fun i ↦ (F.obj i).down, fun _ _ h ↦
          leOfHom (X := ULift.{u} (Fin 2)) (F.map (homOfLE h))⟩)
      left_inv := fun s ↦ by
        apply SSet.stdSimplex.objEquiv.injective
        rw [Equiv.apply_symm_apply]
        ext i
        rfl
      right_inv := fun F ↦
        CategoryTheory.Functor.ext (fun i ↦ by
          change ULift.up ((SSet.stdSimplex.objEquiv
            (SSet.stdSimplex.objEquiv.symm _)).toOrderHom i) = F.obj i
          rw [Equiv.apply_symm_apply]
          rfl)
          (fun _ _ _ ↦ Subsingleton.elim _ _) })
    (fun {d₁ d₂} α ↦ by
      apply ConcreteCategory.hom_ext
      intro s
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _))

/-- The interval `Δ[1]` (the 2-element locale `0 < 1`) is a `0`-topos in every ambient universe
`max (u + 1) v` (presented as the `(-1)`-truncated presheaves on `Δ[0]`). -/
theorem isNTopos_zero_stdSimplexOne :
    IsNTopos.{u, v} 0 (Δ[1] : SSet.{max (u + 1) v}) := by
  have hTop := isNTopos_truncatedPresheaves.{u, v} (Δ[0] : SSet.{u}) 0
  have hEq : ((0 : ℕ) : ℤ) - 1 = -1 := by norm_num
  have hTop' : IsNTopos.{u, v} 0
      (truncatedObjects (-1) (PresheafAmbient.presheaves.{u, v} (Δ[0] : SSet.{u}))).toSSet :=
    hEq ▸ hTop
  -- `InfinitySieve Δ[0]` is order-isomorphic to `ULift (Fin 2)` (empty sieve `0`, full sieve `1`).
  let v₀ : (Δ[0] : SSet.{u}).HomotopyCategory :=
    SSet.HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0)
  have hv₀ : ∀ c : (Δ[0] : SSet.{u}).HomotopyCategory, c = v₀ := fun c ↦ by
    apply SSet.HomotopyCategory.objEquiv.injective
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  let eOrd : ULift.{u + 1} (InfinitySieve (Δ[0] : SSet.{u})) ≃o ULift.{u + 1} (Fin 2) := by
    classical
    refine
      { toFun := fun S ↦ ULift.up (if S.down.obj v₀ then 1 else 0)
        invFun := fun k ↦ ULift.up ⟨fun _ ↦ k.down = 1, fun {_ _} _ h ↦ h⟩
        left_inv := fun S ↦ ULift.ext (InfinitySieve.ext fun c ↦ by
          rw [hv₀ c]
          by_cases h : S.down.obj v₀ <;> simp [h])
        right_inv := fun ⟨k⟩ ↦ ULift.ext (by
          fin_cases k <;> simp)
        map_rel_iff' := fun {S T} ↦ by
          change (if S.down.obj v₀ then (1 : Fin 2) else 0) ≤
              (if T.down.obj v₀ then (1 : Fin 2) else 0) ↔
            ∀ c, S.down.obj c → T.down.obj c
          constructor
          · intro h c hc
            rw [hv₀ c] at hc ⊢
            by_cases hT : T.down.obj v₀
            · exact hT
            · simp [hc, hT] at h
          · intro h
            by_cases hS : S.down.obj v₀
            · simp [hS, h v₀ hS]
            · simp [hS] }
  let eNerve : nerve (ULift.{u + 1} (InfinitySieve (Δ[0] : SSet.{u}))) ≅
      nerve (ULift.{u + 1} (Fin 2)) :=
    { hom := nerveMap eOrd.monotone.functor
      inv := nerveMap eOrd.symm.monotone.functor
      hom_inv_id := nerve_poset_hom_ext fun x ↦
        nerveEquiv.injective (eOrd.symm_apply_apply (nerveEquiv x))
      inv_hom_id := nerve_poset_hom_ext fun x ↦
        nerveEquiv.injective (eOrd.apply_symm_apply (nerveEquiv x)) }
  have : IsIso eNerve.hom := Iso.isIso_hom eNerve
  have hSup : categoricalEquivalences
      (presheaves.subterminalSupportMap (Δ[0] : SSet.{u}) ≫
        eNerve.hom ≫ stdSimplexOneIsoNerveFinTwo.inv) :=
    categoricalEquivalences.comp_mem _ _
      (presheaves.subterminalSupportMap_categoricalEquivalence (Δ[0] : SSet.{u}))
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eNerve.hom)
        (categoricalEquivalences.of_isIso stdSimplexOneIsoNerveFinTwo.inv))
  let e := subterminalPresheavesULiftIso.{u, v} (Δ[0] : SSet.{u})
  have hEquiv : categoricalEquivalences
      (e.inv ≫
        (SSet.uliftFunctor.{v, u + 1}).map
          (presheaves.subterminalSupportMap (Δ[0] : SSet.{u}) ≫
            eNerve.hom ≫ stdSimplexOneIsoNerveFinTwo.inv) ≫
        (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, v} ⦋1⦌).hom) :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso e.inv)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map hSup)
        (categoricalEquivalences.of_isIso _))
  exact hTop'.of_categoricalEquivalences hEquiv

/-- The interval `Δ[1]` fails disjoint coproducts: `1 ⨿ 1 ≃ 1`, yet `1 ×_{1 ⨿ 1} 1 ≃ 1 ≄ 0`. -/
theorem not_hasDisjointCoproducts_stdSimplexOne :
    ¬ HasDisjointCoproducts (Δ[1] : SSet.{u}) := by
  intro hDis
  have hDisP : HasDisjointCoproducts (nerve (ULift.{u} (Fin 2))) :=
    (hasDisjointCoproducts_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso stdSimplexOneIsoNerveFinTwo.hom)).1 hDis
  have hEq : (ULift.up (1 : Fin 2) : ULift.{u} (Fin 2)) = ULift.up (0 : Fin 2) :=
    eq_of_isLeast_of_hasDisjointCoproducts_nerve (b := ULift.up (0 : Fin 2))
      (fun a ↦ Fin.zero_le a.down) hDisP (ULift.up (1 : Fin 2))
  have h10 : (1 : Fin 2) = 0 := congrArg ULift.down hEq
  exact absurd h10 (by decide)

/-- The interval `Δ[1]` is not categorically equivalent to `Δ[0]`. -/
theorem not_categoricalEquivalences_toPoint_stdSimplexOne :
    ¬ categoricalEquivalences (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) :=
  fun h ↦ not_hasDisjointCoproducts_stdSimplexOne
    (hasDisjointCoproducts_of_categoricalEquivalences_toPoint h)

end

end HigherToposTheory.ZeroToposDisjointCoproducts
