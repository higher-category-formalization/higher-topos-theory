module

import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter5.StronglySaturatedPreimages
import all HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.OrdinaryEfficientGroupoids
import HigherToposTheory.Chapter6.TopologicalLocalizationAccessibility
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
# Example for unconditional HTT Corollary 6.2.1.6 without universal colimits

The 5-element pentagon lattice `PentagonN5 = {bot, a, b, c, top}` (with `bot < a < b < top`,
`bot < c < top`, `a ⊓ c = b ⊓ c = bot`, `a ⊔ c = b ⊔ c = top`) is a finite complete lattice, so
`X := nerve (ULift.{1} PentagonN5)` is a presentable quasicategory (`IsPresentableQuasicategory`).

Because `PentagonN5` is non-distributive (`b ⊓ (a ⊔ c) = b ≠ a = (b ⊓ a) ⊔ (b ⊓ c)`), small
colimits in `X` are **not** universal (`¬ HasSmallUniversalColimits X`). Thus the earlier form of
HTT Corollary 6.2.1.6 requiring universal colimits cannot apply to `X`.

The reflection `reflectN5 : PentagonN5 → Quad4` onto the 4-element Boolean sublattice
`Quad4 = {bot, b, c, top}` (sending `a ↦ b` and fixing all other elements) preserves arbitrary
suprema and finite infima. Its nerve `L : X ⟶ Y` is a **nontrivial, nonconstant, non-equivalence
topological localization** of `X`:
* it inverts the non-invertible monomorphism `a ≤ b`;
* it does not invert `bot ≤ c` (and has 4 non-isomorphic objects in its image).

Our unconditional HTT Corollary 6.2.1.6
(`IsPresentableQuasicategory.isAccessible_and_isLeftExact_topologicalLocalization` and
`isAccessibleOfSize_and_isLeftExact_topologicalLocalization`) applies directly to `L` and shows
that `L` is both left exact and accessible.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Order SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheory
open scoped Simplicial

namespace HigherToposTheoryExamples.TopologicalLocalizationAccessibility

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### 1. The pentagon lattice `PentagonN5` and its 4-element reflection `Quad4` -/

/-- The 5-element non-distributive pentagon lattice `N₅ = {bot, a, b, c, top}`. -/
inductive PentagonN5 : Type where
  | bot
  | a
  | b
  | c
  | top
  deriving DecidableEq

namespace PentagonN5

def le (x y : PentagonN5) : Prop :=
  match x, y with
  | bot, _ => True
  | _, top => True
  | a, a => True
  | a, b => True
  | b, b => True
  | c, c => True
  | _, _ => False

local instance : DecidableRel le := fun x y ↦ by cases x <;> cases y <;> unfold le <;> infer_instance

def supFn (x y : PentagonN5) : PentagonN5 :=
  match x, y with
  | bot, y => y
  | x, bot => x
  | a, a => a
  | a, b => b
  | b, a => b
  | b, b => b
  | c, c => c
  | _, _ => top

def infFn (x y : PentagonN5) : PentagonN5 :=
  match x, y with
  | top, y => y
  | x, top => x
  | a, a => a
  | a, b => a
  | b, a => a
  | b, b => b
  | c, c => c
  | _, _ => bot

def sSupFn (s : Set PentagonN5) : PentagonN5 :=
  open scoped Classical in
  if top ∈ s then top
  else if (a ∈ s ∨ b ∈ s) ∧ c ∈ s then top
  else if b ∈ s then b
  else if a ∈ s then a
  else if c ∈ s then c
  else bot

def sInfFn (s : Set PentagonN5) : PentagonN5 :=
  open scoped Classical in
  if bot ∈ s then bot
  else if (a ∈ s ∨ b ∈ s) ∧ c ∈ s then bot
  else if a ∈ s then a
  else if b ∈ s then b
  else if c ∈ s then c
  else top

local instance instCompleteLattice : CompleteLattice PentagonN5 where
  le := le
  le_refl x := by cases x <;> decide
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp [le] at hxy hyz ⊢
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp [le] at hxy hyx ⊢
  sup := supFn
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z hxz hyz := by cases x <;> cases y <;> cases z <;> simp [le, supFn] at hxz hyz ⊢
  inf := infFn
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z hxy hxz := by cases x <;> cases y <;> cases z <;> simp [le, infFn] at hxy hxz ⊢
  top := top
  le_top x := by cases x <;> decide
  bot := bot
  bot_le x := by cases x <;> decide
  sSup := sSupFn
  isLUB_sSup s := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · cases x <;> dsimp only [sSupFn] <;> split_ifs <;> simp_all [le]
    · cases y <;> dsimp only [sSupFn] <;> split_ifs <;>
        first
        | decide
        | (have h1 := hy ‹_›; simp [le] at h1)
        | (rcases ‹(_ ∨ _) ∧ _› with ⟨h1 | h1, h2⟩ <;>
            have h1' := hy h1 <;> have h2' := hy h2 <;> simp [le] at h1' h2')
  sInf := sInfFn
  isGLB_sInf s := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · cases x <;> dsimp only [sInfFn] <;> split_ifs <;> simp_all [le]
    · cases y <;> dsimp only [sInfFn] <;> split_ifs <;>
        first
        | decide
        | (have h1 := hy ‹_›; simp [le] at h1)
        | (rcases ‹(_ ∨ _) ∧ _› with ⟨h1 | h1, h2⟩ <;>
            have h1' := hy h1 <;> have h2' := hy h2 <;> simp [le] at h1' h2')

end PentagonN5

/-- The 4-element Boolean sublattice `{bot, b, c, top}` of `PentagonN5`. -/
inductive Quad4 : Type where
  | bot
  | b
  | c
  | top
  deriving DecidableEq

namespace Quad4

def le (x y : Quad4) : Prop :=
  match x, y with
  | bot, _ => True
  | _, top => True
  | b, b => True
  | c, c => True
  | _, _ => False

local instance : DecidableRel le := fun x y ↦ by cases x <;> cases y <;> unfold le <;> infer_instance

def supFn (x y : Quad4) : Quad4 :=
  match x, y with
  | bot, y => y
  | x, bot => x
  | b, b => b
  | c, c => c
  | _, _ => top

def infFn (x y : Quad4) : Quad4 :=
  match x, y with
  | top, y => y
  | x, top => x
  | b, b => b
  | c, c => c
  | _, _ => bot

def sSupFn (s : Set Quad4) : Quad4 :=
  open scoped Classical in
  if top ∈ s then top
  else if b ∈ s ∧ c ∈ s then top
  else if b ∈ s then b
  else if c ∈ s then c
  else bot

def sInfFn (s : Set Quad4) : Quad4 :=
  open scoped Classical in
  if bot ∈ s then bot
  else if b ∈ s ∧ c ∈ s then bot
  else if b ∈ s then b
  else if c ∈ s then c
  else top

local instance instCompleteLattice : CompleteLattice Quad4 where
  le := le
  le_refl x := by cases x <;> decide
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp [le] at hxy hyz ⊢
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp [le] at hxy hyx ⊢
  sup := supFn
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z hxz hyz := by cases x <;> cases y <;> cases z <;> simp [le, supFn] at hxz hyz ⊢
  inf := infFn
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z hxy hxz := by cases x <;> cases y <;> cases z <;> simp [le, infFn] at hxy hxz ⊢
  top := top
  le_top x := by cases x <;> decide
  bot := bot
  bot_le x := by cases x <;> decide
  sSup := sSupFn
  isLUB_sSup s := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · cases x <;> dsimp only [sSupFn] <;> split_ifs <;> simp_all [le]
    · cases y <;> dsimp only [sSupFn] <;> split_ifs <;>
        first
        | decide
        | (have h1 := hy ‹_›; simp [le] at h1)
        | (rcases ‹_ ∧ _› with ⟨h1, h2⟩; have h1' := hy h1; have h2' := hy h2; simp [le] at h1' h2')
  sInf := sInfFn
  isGLB_sInf s := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · cases x <;> dsimp only [sInfFn] <;> split_ifs <;> simp_all [le]
    · cases y <;> dsimp only [sInfFn] <;> split_ifs <;>
        first
        | decide
        | (have h1 := hy ‹_›; simp [le] at h1)
        | (rcases ‹_ ∧ _› with ⟨h1, h2⟩; have h1' := hy h1; have h2' := hy h2; simp [le] at h1' h2')

end Quad4

attribute [local instance] PentagonN5.instCompleteLattice Quad4.instCompleteLattice

/-- The reflection `PentagonN5 → Quad4` sending `a ↦ b` and fixing all other elements. -/
def reflectN5 (x : PentagonN5) : Quad4 :=
  match x with
  | .bot => .bot
  | .a => .b
  | .b => .b
  | .c => .c
  | .top => .top

/-- The inclusion `Quad4 → PentagonN5`. -/
def inclQuad (y : Quad4) : PentagonN5 :=
  match y with
  | .bot => .bot
  | .b => .b
  | .c => .c
  | .top => .top

private theorem reflectN5_gc : GaloisConnection reflectN5 inclQuad := by
  intro x y
  cases x <;> cases y <;> simp [reflectN5, inclQuad, LE.le, PentagonN5.le, Quad4.le]

private theorem reflectN5_inclQuad (y : Quad4) : reflectN5 (inclQuad y) = y := by
  cases y <;> rfl

private theorem reflectN5_inf (x y : PentagonN5) :
    reflectN5 (x ⊓ y) = reflectN5 x ⊓ reflectN5 y := by
  cases x <;> cases y <;> rfl

private abbrev N5U := ULift.{1} PentagonN5
private abbrev Q4U := ULift.{1} Quad4

private def reflectU : N5U → Q4U := fun x ↦ ULift.up (reflectN5 x.down)
private def inclU : Q4U → N5U := fun y ↦ ULift.up (inclQuad y.down)

private theorem reflectU_gc : GaloisConnection reflectU inclU :=
  fun x y ↦ reflectN5_gc x.down y.down

private def reflectFunctor : N5U ⥤ Q4U := reflectU_gc.monotone_l.functor
private def inclFunctor : Q4U ⥤ N5U := reflectU_gc.monotone_u.functor

private def reflectAdj : reflectFunctor ⊣ inclFunctor := reflectU_gc.adjunction

private def inclFullyFaithful : inclFunctor.FullyFaithful where
  preimage {x y} f := homOfLE (by
    have h : inclU x ≤ inclU y := leOfHom f
    have h' : reflectU (inclU x) ≤ y := (reflectU_gc _ _).2 h
    have heq : reflectN5 (inclQuad x.down) = x.down := reflectN5_inclQuad x.down
    change (reflectN5 (inclQuad x.down)) ≤ y.down at h'
    rwa [heq] at h')
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The ambient presentable quasicategory `X = nerve (ULift.{1} PentagonN5)`. -/
abbrev X : SSet.{1} := nerve N5U

/-- The localized quasicategory `Y = nerve (ULift.{1} Quad4)`. -/
abbrev Y : SSet.{1} := nerve Q4U

/-- The topological localization functor `L : X ⟶ Y`. -/
abbrev L : X ⟶ Y := nerveMap reflectFunctor

/-- Its fully faithful right adjoint `G : Y ⟶ X`. -/
abbrev G : Y ⟶ X := nerveMap inclFunctor

/-! ### 2. Helper lemmas for `cospanConeProductIso` and `arrowCoherentSquare` vertices -/

private theorem simplicialJoin_inl_ne_inr (A B : SSet.{1}) (a : A _⦋0⦌) (b : B _⦋0⦌) :
    (simplicialJoinInl A B).app (op ⦋0⦌) a ≠ (simplicialJoinInr A B).app (op ⦋0⦌) b := by
  intro h
  let φ : simplicialJoin A B ⟶ nerve (ULift.{1} Bool) :=
    (nervePosetJoinHomEquiv A B (ULift.{1} Bool)).symm
      ⟨(SSet.const (ComposableArrows.mk₀ (ULift.up false)),
        SSet.const (ComposableArrows.mk₀ (ULift.up true))),
        fun _ _ ↦ by change false ≤ true; decide⟩
  have h1 := congrArg (fun u ↦ (nerveEquiv (φ.app (op ⦋0⦌) u)).down) h
  have hL : (simplicialJoinInl A B ≫ φ).app (op ⦋0⦌) a =
      ComposableArrows.mk₀ (ULift.up false) := by
    rw [nervePosetJoinHomEquiv_symm_inl]; rfl
  have hR : (simplicialJoinInr A B ≫ φ).app (op ⦋0⦌) b =
      ComposableArrows.mk₀ (ULift.up true) := by
    rw [nervePosetJoinHomEquiv_symm_inr]; rfl
  change (nerveEquiv ((simplicialJoinInl A B ≫ φ).app (op ⦋0⦌) a)).down =
    (nerveEquiv ((simplicialJoinInr A B ≫ φ).app (op ⦋0⦌) b)).down at h1
  rw [hL, hR] at h1
  exact Bool.false_ne_true h1

private theorem cospanCone_apex_val :
    ((simplicialJoinInl (Δ[0] : SSet.{1}) (Λ[2, 2] : SSet.{1}) ≫
      cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{1}) Δ[1]).hom).app (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0) =
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
  have h1 : (LeanFormalizations.Quasicategories.simplicialJoinInl standardPoint
      (Λ[2, 2] : SSet.{1}) ≫ cospanConeProductIso.{1}.hom).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) =
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
    have h := congrArg (fun f ↦ f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      (cospanConeProductIso_apex.{1})
    refine h.trans ?_
    apply Prod.ext <;> (apply stdSimplex.obj₀Equiv.injective; rfl)
  change (β_ (Δ[1] : SSet.{1}) Δ[1]).hom.app (op ⦋0⦌)
    ((LeanFormalizations.Quasicategories.simplicialJoinInl standardPoint
      (Λ[2, 2] : SSet.{1}) ≫ cospanConeProductIso.{1}.hom).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) = _
  rw [h1]; rfl

private theorem nerve_edge_le {P : Type 1} [PartialOrder P] (e : (nerve P) _⦋1⦌) :
    nerveEquiv ((nerve P).δ 1 e) ≤ nerveEquiv ((nerve P).δ 0 e) :=
  leOfHom (e.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

private theorem nerve_arrow_le {P : Type 1} [PartialOrder P] (g : (Δ[1] : SSet.{1}) ⟶ nerve P) :
    nerveEquiv (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≤
      nerveEquiv (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
  have h := nerve_edge_le (SSet.yonedaEquiv g)
  have h0 : (nerve P).δ 1 (SSet.yonedaEquiv g) = g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]
  have h1 : (nerve P).δ 0 (SSet.yonedaEquiv g) = g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]
  rwa [h0, h1] at h

private theorem cospanCone_inr_ne_00 (w : (Λ[2, 2] : SSet.{1}) _⦋0⦌) :
    ((simplicialJoinInr (Δ[0] : SSet.{1}) (Λ[2, 2] : SSet.{1}) ≫
      cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{1}) Δ[1]).hom).app (op ⦋0⦌) w) ≠
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
  intro h
  have h00 : ((cospanConeProductIso.{1}.hom ≫ (β_ (Δ[1] : SSet.{1}) Δ[1]).hom).app (op ⦋0⦌))
      ((simplicialJoinInl (Δ[0] : SSet.{1}) (Λ[2, 2] : SSet.{1})).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) =
      ((cospanConeProductIso.{1}.hom ≫ (β_ (Δ[1] : SSet.{1}) Δ[1]).hom).app (op ⦋0⦌))
      ((simplicialJoinInr (Δ[0] : SSet.{1}) (Λ[2, 2] : SSet.{1})).app (op ⦋0⦌) w) :=
    cospanCone_apex_val.trans h.symm
  have hinj := (((cospanConeProductIso.{1} ≪≫ β_ (Δ[1] : SSet.{1}) Δ[1]).app (op ⦋0⦌)).toEquiv).injective h00
  exact simplicialJoin_inl_ne_inr _ _ _ _ hinj

private theorem cospanCone_inr_surj (p : ((Δ[1] : SSet.{1}) ⊗ Δ[1]) _⦋0⦌)
    (hne : p ≠ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) :
    ∃ w : (Λ[2, 2] : SSet.{1}) _⦋0⦌,
      ((simplicialJoinInr (Δ[0] : SSet.{1}) (Λ[2, 2] : SSet.{1}) ≫
        cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{1}) Δ[1]).hom).app (op ⦋0⦌) w) = p := by
  let eIso := cospanConeProductIso.{1} ≪≫ β_ (Δ[1] : SSet.{1}) Δ[1]
  let u := eIso.inv.app (op ⦋0⦌) p
  rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{1}) (Λ[2, 2] : SSet.{1}) u with
    ⟨k, hk⟩ | ⟨w, hw⟩
  · exfalso
    have hk0 : k = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
    subst hk0
    apply hne
    have hp' : eIso.hom.app (op ⦋0⦌) u = p :=
      ConcreteCategory.congr_hom (eIso.inv_hom_id_app (op ⦋0⦌)) p
    rw [← hp', ← hk]
    exact cospanCone_apex_val
  · refine ⟨w, ?_⟩
    change eIso.hom.app (op ⦋0⦌)
      ((simplicialJoinInr (Δ[0] : SSet.{1}) (Λ[2, 2] : SSet.{1})).app (op ⦋0⦌) w) = p
    rw [hw]
    exact ConcreteCategory.congr_hom (eIso.inv_hom_id_app (op ⦋0⦌)) p

private theorem uncurry_corner_eq {C : SSet.{1}}
    (E : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj C) (i j : Fin 2) :
    (MonoidalClosed.uncurry E).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) =
      (arrowEndpoint C i).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) := by
  have h1 : E ≫ arrowEndpoint C i =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{1})) ≫
        MonoidalClosed.uncurry E := by
    rw [← MonoidalClosed.curry_uncurry E, LeanFormalizations.Quasicategories.curry_arrowEndpoint,
      MonoidalClosed.curry_uncurry]
    rfl
  exact (ConcreteCategory.congr_hom (congrArg (fun f ↦ f.app (op ⦋0⦌)) h1)
    (stdSimplex.obj₀Equiv.symm j)).symm

/-! ### 3. Presentability of `X` and failure of universal colimits -/

/-- `X = nerve (ULift.{1} PentagonN5)` is a presentable quasicategory. -/
theorem isPresentableQuasicategory_pentagon : IsPresentableQuasicategory.{0, 1} X :=
  isPresentableQuasicategory_nerve_ulift_iff_isLUB.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩

/-- Small colimits in `X = nerve (ULift.{1} PentagonN5)` are **not** universal: pulling back the
coproduct `a ⊔ c = top` along `b ≤ top` gives `a ⊔ bot = a ≠ b`. -/
theorem not_hasSmallUniversalColimits_pentagon : ¬ HasSmallUniversalColimits.{1, 0} X := by
  intro hUniv
  let K : SSet.{1} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{1} Bool)
  let : FunctorToTypes.Small.{0} K := fun _ ↦ inferInstanceAs (Small.{0} (ULift.{1} Bool))
  have hCart : IsCartesianFibration (arrowEndpoint X 1) :=
    IsPresentableQuasicategory.isCartesianFibration_arrowTarget_forTopologicalLocalization.{0, 0}
      isPresentableQuasicategory_pentagon
  have hColim : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c := fun d ↦ by
    obtain ⟨q, hq, hcol⟩ := isPresentableQuasicategory_pentagon.2 d
    exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 (by simpa using hcol)⟩
  let topBase : K ⟶ X :=
    { app := fun d ↦ TypeCat.ofHom fun b ↦ X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (ComposableArrows.mk₀ (if b.down then ULift.up PentagonN5.a else ULift.up PentagonN5.c))
      naturality := fun _ _ _ ↦ by ext b i; rfl }
  let botBase : K ⟶ X :=
    { app := fun d ↦ TypeCat.ofHom fun b ↦ X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (ComposableArrows.mk₀ (if b.down then ULift.up PentagonN5.a else ULift.up PentagonN5.bot))
      naturality := fun _ _ _ ↦ by ext b i; rfl }
  let targetCone : simplicialRightCone K ⟶ X :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) N5U).symm
      ⟨(topBase, SSet.const (ComposableArrows.mk₀ (ULift.up PentagonN5.top))),
        fun k _ ↦ by
          have hk : posetNerveEval topBase k =
              if k.down then ULift.up PentagonN5.a else ULift.up PentagonN5.c := rfl
          change posetNerveEval topBase k ≤ ULift.up PentagonN5.top
          rw [hk]; cases k.down <;> exact trivial⟩
  let sourceCone : simplicialRightCone K ⟶ X :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) N5U).symm
      ⟨(botBase, SSet.const (ComposableArrows.mk₀ (ULift.up PentagonN5.b))),
        fun k _ ↦ by
          have hk : posetNerveEval botBase k =
              if k.down then ULift.up PentagonN5.a else ULift.up PentagonN5.bot := rfl
          change posetNerveEval botBase k ≤ ULift.up PentagonN5.b
          rw [hk]; cases k.down <;> exact trivial⟩
  have hConeLe : ∀ v : (simplicialRightCone K) _⦋0⦌,
      nerveEquiv (sourceCone.app (op ⦋0⦌) v) ≤ nerveEquiv (targetCone.app (op ⦋0⦌) v) := by
    intro v
    rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{1}) v with ⟨k, rfl⟩ | ⟨w, rfl⟩
    · have hs : (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ sourceCone).app (op ⦋0⦌) k =
          botBase.app (op ⦋0⦌) k := by rw [nervePosetJoinHomEquiv_symm_inl]
      have ht : (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ targetCone).app (op ⦋0⦌) k =
          topBase.app (op ⦋0⦌) k := by rw [nervePosetJoinHomEquiv_symm_inl]
      change nerveEquiv ((simplicialJoinInl K Δ[0] ≫ sourceCone).app (op ⦋0⦌) k) ≤
        nerveEquiv ((simplicialJoinInl K Δ[0] ≫ targetCone).app (op ⦋0⦌) k)
      rw [hs, ht]
      change (if k.down then ULift.up PentagonN5.a else ULift.up PentagonN5.bot) ≤
        (if k.down then ULift.up PentagonN5.a else ULift.up PentagonN5.c)
      cases k.down <;> exact trivial
    · have hs : (simplicialJoinInr K (Δ[0] : SSet.{1}) ≫ sourceCone).app (op ⦋0⦌) w =
          ComposableArrows.mk₀ (ULift.up PentagonN5.b) := by rw [nervePosetJoinHomEquiv_symm_inr]; rfl
      have ht : (simplicialJoinInr K (Δ[0] : SSet.{1}) ≫ targetCone).app (op ⦋0⦌) w =
          ComposableArrows.mk₀ (ULift.up PentagonN5.top) := by rw [nervePosetJoinHomEquiv_symm_inr]; rfl
      change nerveEquiv ((simplicialJoinInr K Δ[0] ≫ sourceCone).app (op ⦋0⦌) w) ≤
        nerveEquiv ((simplicialJoinInr K Δ[0] ≫ targetCone).app (op ⦋0⦌) w)
      rw [hs, ht]
      exact trivial
  let αUncurry : (Δ[1] : SSet.{1}) ⊗ simplicialRightCone K ⟶ X :=
    { app := fun ⟨d⟩ ↦ TypeCat.ofHom fun p ↦
        ({ obj := fun i ↦
            if stdSimplex.objEquiv p.1 i = 0 then
              (sourceCone.app (op d) p.2).obj i
            else
              (targetCone.app (op d) p.2).obj i
           map := fun {i j} hij ↦ homOfLE (by
            have h01 : stdSimplex.objEquiv p.1 i ≤ stdSimplex.objEquiv p.1 j :=
              (stdSimplex.objEquiv p.1).toOrderHom.monotone (leOfHom hij)
            have hs : (sourceCone.app (op d) p.2).obj i ≤ (sourceCone.app (op d) p.2).obj j :=
              leOfHom ((sourceCone.app (op d) p.2).map hij)
            have ht : (targetCone.app (op d) p.2).obj i ≤ (targetCone.app (op d) p.2).obj j :=
              leOfHom ((targetCone.app (op d) p.2).map hij)
            have hpt (k : Fin (d.len + 1)) :
                (sourceCone.app (op d) p.2).obj k ≤ (targetCone.app (op d) p.2).obj k := by
              have hnatS := congrArg (fun a ↦ a.obj 0) (ConcreteCategory.congr_hom
                (sourceCone.naturality (SimplexCategory.const ⦋0⦌ d k).op) p.2)
              have hnatT := congrArg (fun a ↦ a.obj 0) (ConcreteCategory.congr_hom
                (targetCone.naturality (SimplexCategory.const ⦋0⦌ d k).op) p.2)
              have hv : (sourceCone.app (op ⦋0⦌)
                  ((simplicialRightCone K).map (SimplexCategory.const ⦋0⦌ d k).op p.2)).obj 0 ≤
                (targetCone.app (op ⦋0⦌)
                  ((simplicialRightCone K).map (SimplexCategory.const ⦋0⦌ d k).op p.2)).obj 0 :=
                hConeLe ((simplicialRightCone K).map (SimplexCategory.const ⦋0⦌ d k).op p.2)
              have hvS : (sourceCone.app (op d) p.2).obj k =
                  (sourceCone.app (op ⦋0⦌)
                    ((simplicialRightCone K).map (SimplexCategory.const ⦋0⦌ d k).op p.2)).obj 0 :=
                hnatS.symm
              have hvT : (targetCone.app (op ⦋0⦌)
                    ((simplicialRightCone K).map (SimplexCategory.const ⦋0⦌ d k).op p.2)).obj 0 =
                  (targetCone.app (op d) p.2).obj k :=
                hnatT
              exact hvS ▸ hvT ▸ hv
            by_cases hi : stdSimplex.objEquiv p.1 i = 0 <;>
              by_cases hj : stdSimplex.objEquiv p.1 j = 0 <;> simp only [hi, hj, ↓reduceIte]
            · exact hs
            · exact (hpt i).trans ht
            · exfalso
              have : stdSimplex.objEquiv p.1 i ≤ 0 := hj ▸ h01
              exact hi (Fin.le_zero_iff.mp this)
            · exact ht) } : ComposableArrows N5U d.len)
      naturality := fun d₁ d₂ f ↦ by
        rcases d₁ with ⟨d₁⟩; rcases d₂ with ⟨d₂⟩
        ext p i
        have hnatS := congrArg (fun a ↦ (a.obj i).down)
          (ConcreteCategory.congr_hom (sourceCone.naturality f) p.2)
        have hnatT := congrArg (fun a ↦ (a.obj i).down)
          (ConcreteCategory.congr_hom (targetCone.naturality f) p.2)
        change (if stdSimplex.objEquiv ((Δ[1] : SSet.{1}).map f p.1) i = 0 then
            (sourceCone.app (op d₂) ((simplicialRightCone K).map f p.2)).obj i
          else (targetCone.app (op d₂) ((simplicialRightCone K).map f p.2)).obj i).down =
          (if stdSimplex.objEquiv p.1 (f.unop.toOrderHom i) = 0 then
            (sourceCone.app (op d₁) p.2).obj (f.unop.toOrderHom i)
          else (targetCone.app (op d₁) p.2).obj (f.unop.toOrderHom i)).down
        have hEq : stdSimplex.objEquiv ((Δ[1] : SSet.{1}).map f p.1) i =
            stdSimplex.objEquiv p.1 (f.unop.toOrderHom i) := rfl
        rw [hEq]
        split_ifs
        · exact hnatS
        · exact hnatT }
  let α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{1})).obj X := MonoidalClosed.curry αUncurry
  have hα0 : α ≫ arrowEndpoint X 0 = sourceCone := by
    rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
    apply SSet.hom_ext; intro d; ext s i; rfl
  have hα1 : α ≫ arrowEndpoint X 1 = targetCone := by
    rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
    apply SSet.hom_ext; intro d; ext s i; rfl
  have hTargetColim : IsColimitDiagram targetCone := by
    refine (isColimitDiagram_nerve_iff targetCone).2 ?_
    have hApex : rightConeApex targetCone = ULift.up PentagonN5.top := by
      change nerveEquiv ((simplicialJoinInr K (Δ[0] : SSet.{1}) ≫ targetCone).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = _
      rw [nervePosetJoinHomEquiv_symm_inr]; rfl
    rw [hApex]
    refine ⟨fun x _ ↦ by change x.down ≤ PentagonN5.top; cases x.down <;> trivial, fun y hy ↦ ?_⟩
    have ha : ULift.up PentagonN5.a ≤ y := hy ⟨ULift.up true, by
      change nerveEquiv ((simplicialJoinInl K Δ[0] ≫ targetCone).app (op ⦋0⦌) (ULift.up true)) = _
      rw [nervePosetJoinHomEquiv_symm_inl]; rfl⟩
    have hc : ULift.up PentagonN5.c ≤ y := hy ⟨ULift.up false, by
      change nerveEquiv ((simplicialJoinInl K Δ[0] ≫ targetCone).app (op ⦋0⦌) (ULift.up false)) = _
      rw [nervePosetJoinHomEquiv_symm_inl]; rfl⟩
    change PentagonN5.top ≤ y.down
    cases hy' : y.down <;> simp [hy', LE.le, PentagonN5.le] at ha hc ⊢
  have hαCart : IsCartesianTransformation α := by
    intro e
    refine (isLimitDiagram_nerve_iff (arrowCoherentSquare (e ≫ α))).2 ?_
    have heval (v : (simplicialRightCone K) _⦋0⦌) :
        nerveEquiv (sourceCone.app (op ⦋0⦌) v) =
          nerveEquiv (targetCone.app (op ⦋0⦌) v) ⊓ ULift.up PentagonN5.b := by
      rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{1}) v with ⟨k, rfl⟩ | ⟨w, rfl⟩
      · have hs : (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ sourceCone).app (op ⦋0⦌) k =
            botBase.app (op ⦋0⦌) k := by rw [nervePosetJoinHomEquiv_symm_inl]
        have ht : (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ targetCone).app (op ⦋0⦌) k =
            topBase.app (op ⦋0⦌) k := by rw [nervePosetJoinHomEquiv_symm_inl]
        apply ULift.ext
        change (nerveEquiv ((simplicialJoinInl K Δ[0] ≫ sourceCone).app (op ⦋0⦌) k)).down =
          (nerveEquiv ((simplicialJoinInl K Δ[0] ≫ targetCone).app (op ⦋0⦌) k)).down ⊓ PentagonN5.b
        rw [hs, ht]
        rcases k with ⟨b⟩
        cases b <;> rfl
      · have hs : (simplicialJoinInr K (Δ[0] : SSet.{1}) ≫ sourceCone).app (op ⦋0⦌) w =
            ComposableArrows.mk₀ (ULift.up PentagonN5.b) := by rw [nervePosetJoinHomEquiv_symm_inr]; rfl
        have ht : (simplicialJoinInr K (Δ[0] : SSet.{1}) ≫ targetCone).app (op ⦋0⦌) w =
            ComposableArrows.mk₀ (ULift.up PentagonN5.top) := by rw [nervePosetJoinHomEquiv_symm_inr]; rfl
        apply ULift.ext
        change (nerveEquiv ((simplicialJoinInr K Δ[0] ≫ sourceCone).app (op ⦋0⦌) w)).down =
          (nerveEquiv ((simplicialJoinInr K Δ[0] ≫ targetCone).app (op ⦋0⦌) w)).down ⊓ PentagonN5.b
        rw [hs, ht]
        rfl
    let v₀ : (simplicialRightCone K) _⦋0⦌ := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    let v₁ : (simplicialRightCone K) _⦋0⦌ := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
    have hv01 : nerveEquiv (targetCone.app (op ⦋0⦌) v₀) ≤ nerveEquiv (targetCone.app (op ⦋0⦌) v₁) :=
      nerve_arrow_le (e ≫ targetCone)
    have hCorner (i j : Fin 2) :
        (MonoidalClosed.uncurry (e ≫ α)).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) =
          if i = 0 then sourceCone.app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))
          else targetCone.app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) := by
      rw [uncurry_corner_eq]
      fin_cases i
      · change ((e ≫ α ≫ arrowEndpoint X 0).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm j) = _
        rw [hα0]; rfl
      · change ((e ≫ α ≫ arrowEndpoint X 1).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm j) = _
        rw [hα1]; rfl
    have hApex : leftConeApex (arrowCoherentSquare (e ≫ α)) =
        nerveEquiv (sourceCone.app (op ⦋0⦌) v₀) := by
      change nerveEquiv ((simplicialJoinInl (Δ[0] : SSet.{1}) (Λ[2, 2] : SSet.{1}) ≫
        arrowCoherentSquare (e ≫ α)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
      rw [arrowCoherentSquare_eq]
      change nerveEquiv ((MonoidalClosed.uncurry (e ≫ α)).app (op ⦋0⦌)
        ((simplicialJoinInl (Δ[0] : SSet.{1}) (Λ[2, 2] : SSet.{1}) ≫
          cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{1}) Δ[1]).hom).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))) = _
      rw [cospanCone_apex_val, hCorner 0 0]; rfl
    rw [hApex]
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rintro _ ⟨w, rfl⟩
      let p : (Δ[1] : SSet.{1}) _⦋0⦌ × (Δ[1] : SSet.{1}) _⦋0⦌ :=
        (simplicialJoinInr (Δ[0] : SSet.{1}) (Λ[2, 2] : SSet.{1}) ≫
          cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{1}) Δ[1]).hom).app (op ⦋0⦌) w
      have hp : p = (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv p.1),
          stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv p.2)) :=
        Prod.ext (Equiv.symm_apply_apply _ _).symm (Equiv.symm_apply_apply _ _).symm
      change nerveEquiv (sourceCone.app (op ⦋0⦌) v₀) ≤
        nerveEquiv ((MonoidalClosed.uncurry (e ≫ α)).app (op ⦋0⦌) p)
      rw [hp]
      rcases Fin.exists_fin_two.mp ⟨stdSimplex.obj₀Equiv p.1, rfl⟩ with h1 | h1 <;>
        rcases Fin.exists_fin_two.mp ⟨stdSimplex.obj₀Equiv p.2, rfl⟩ with h2 | h2
      · exfalso
        apply cospanCone_inr_ne_00 w
        change p = _
        rw [hp, h1, h2]
      · rw [h1, h2, hCorner 0 1]; simp only [↓reduceIte]
        rw [heval v₀, heval v₁]; exact inf_le_inf_right _ hv01
      · rw [h1, h2, hCorner 1 0]; simp only [Fin.one_eq_zero_iff]
        rw [heval v₀]; exact inf_le_left
      · rw [h1, h2, hCorner 1 1]; simp only [Fin.one_eq_zero_iff]
        rw [heval v₀]; exact inf_le_left.trans hv01
    · obtain ⟨w₁₀, hw₁₀⟩ := cospanCone_inr_surj
        (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)
        (by
          intro h
          have h1 := congrArg (fun q ↦ stdSimplex.obj₀Equiv q.1) h
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
          exact absurd h1 (by decide))
      obtain ⟨w₀₁, hw₀₁⟩ := cospanCone_inr_surj
        (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)
        (by
          intro h
          have h1 := congrArg (fun q ↦ stdSimplex.obj₀Equiv q.2) h
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
          exact absurd h1 (by decide))
      have h1 : y ≤ nerveEquiv (targetCone.app (op ⦋0⦌) v₀) := by
        have h' := hy ⟨w₁₀, rfl⟩
        change y ≤ nerveEquiv ((MonoidalClosed.uncurry (e ≫ α)).app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{1}) (Λ[2, 2] : SSet.{1}) ≫
            cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{1}) Δ[1]).hom).app (op ⦋0⦌) w₁₀)) at h'
        rw [hw₁₀, hCorner 1 0] at h'
        exact h'
      have h2 : y ≤ nerveEquiv (sourceCone.app (op ⦋0⦌) v₁) := by
        have h' := hy ⟨w₀₁, rfl⟩
        change y ≤ nerveEquiv ((MonoidalClosed.uncurry (e ≫ α)).app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{1}) (Λ[2, 2] : SSet.{1}) ≫
            cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{1}) Δ[1]).hom).app (op ⦋0⦌) w₀₁)) at h'
        rw [hw₀₁, hCorner 0 1] at h'
        exact h'
      rw [heval v₀]
      rw [heval v₁] at h2
      exact le_inf h1 (h2.trans inf_le_right)
  have hSourceColim : IsColimitDiagram sourceCone := by
    have h0 := (hasUniversalColimitsOfShape_iff_cartesianTransformation hCart hColim).1
      (hUniv K) α hαCart (hα1.symm ▸ hTargetColim)
    rwa [hα0] at h0
  have hLub := (isColimitDiagram_nerve_iff sourceCone).1 hSourceColim
  have hApex : rightConeApex sourceCone = ULift.up PentagonN5.b := by
    change nerveEquiv ((simplicialJoinInr K (Δ[0] : SSet.{1}) ≫ sourceCone).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) = _
    rw [nervePosetJoinHomEquiv_symm_inr]; rfl
  rw [hApex] at hLub
  have hLe : ULift.up PentagonN5.b ≤ ULift.up PentagonN5.a := by
    refine hLub.2 ?_
    rintro _ ⟨k, rfl⟩
    have hs : (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ sourceCone).app (op ⦋0⦌) k =
        botBase.app (op ⦋0⦌) k := by rw [nervePosetJoinHomEquiv_symm_inl]
    change nerveEquiv ((simplicialJoinInl K Δ[0] ≫ sourceCone).app (op ⦋0⦌) k) ≤ _
    rw [hs]
    change (if k.down then ULift.up PentagonN5.a else ULift.up PentagonN5.bot) ≤ ULift.up PentagonN5.a
    cases k.down <;> exact trivial
  exact (show ¬ PentagonN5.b ≤ PentagonN5.a from fun h ↦ h) hLe

/-! ### 4. `L : X ⟶ Y` is a nontrivial, nonconstant, non-equivalence topological localization -/

private theorem all_arrows_monomorphism_nerve {P : Type 1} [PartialOrder P]
    (f : (Δ[1] : SSet.{1}) ⟶ nerve P) : f ∈ monomorphismArrows (nerve P) := by
  change IsMonomorphism (Edge.mk' (SSet.yonedaEquiv f))
  unfold IsMonomorphism
  rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory]
  let y : P := nerveEquiv ((nerve P).δ 0 (SSet.yonedaEquiv f))
  have hy : SSet.const ((nerve P).δ 0 (SSet.yonedaEquiv f)) = nervePoint y := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact (nerveEquiv.symm_apply_apply _).symm
  have key {p : (Δ[0] : SSet.{1}) ⟶ nerve P} (hp : nervePoint y = p)
      (v : (simplicialOvercategory p) _⦋0⦌) : IsTruncatedObject (-1) v := by
    subst hp
    let : (simplicialOvercategory (nervePoint y)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    refine (isTruncatedObject_iff_of_categoricalEquivalence (k := -1)
      (categoricalEquivalences.of_isIso (nerveOvercategoryIso P y).hom) v).1 ?_
    let Y' : Over y := nerveEquiv ((nerveOvercategoryIso P y).hom.app (op ⦋0⦌) v)
    have hY' : (nerveOvercategoryIso P y).hom.app (op ⦋0⦌) v = nerveVertex Y' :=
      (nerveEquiv.symm_apply_apply _).symm
    rw [hY']
    refine (isTruncatedObject_neg_one_nerve_iff Y').2 fun w ↦ ⟨fun a b ↦ ?_⟩
    ext
    exact Subsingleton.elim _ _
  exact key hy.symm _

/-- `L` is left adjoint to the fully faithful functor `G`. -/
theorem isQuasicategoryLeftAdjoint_L_G : IsQuasicategoryLeftAdjoint L G :=
  isQuasicategoryLeftAdjoint_nerveMap reflectAdj

/-- `G` is fully faithful. -/
theorem isFullyFaithful_G : SimplicialMap.IsFullyFaithful G :=
  isFullyFaithful_nerveMap inclFullyFaithful

/-- `L` is a localization functor. -/
theorem isLocalizationFunctor_L : IsLocalizationFunctor L :=
  ⟨G, isQuasicategoryLeftAdjoint_L_G, isFullyFaithful_G⟩

/-- An arrow `f : Δ[1] ⟶ X` is inverted by `L` iff `reflectN5` identifies its endpoints. -/
private theorem mem_invertedArrows_L_iff (f : (Δ[1] : SSet.{1}) ⟶ X) :
    f ∈ invertedArrows L ↔
      reflectN5 (nerveEquiv (X.δ 1 (SSet.yonedaEquiv f))).down =
        reflectN5 (nerveEquiv (X.δ 0 (SSet.yonedaEquiv f))).down := by
  constructor
  · intro hf
    have hIso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (f ≫ L)))) :=
      (isIso_homMk_iff_nonempty_invStruct _).2 hf
    obtain ⟨eInv, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
      (inv (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (f ≫ L)))))
    have hle1 : (nerveEquiv (Y.δ 1 (SSet.yonedaEquiv (f ≫ L)))).down ≤
        (nerveEquiv (Y.δ 0 (SSet.yonedaEquiv (f ≫ L)))).down :=
      nerve_edge_le (SSet.yonedaEquiv (f ≫ L))
    have hle2 : (nerveEquiv (Y.δ 0 (SSet.yonedaEquiv (f ≫ L)))).down ≤
        (nerveEquiv (Y.δ 1 (SSet.yonedaEquiv (f ≫ L)))).down := by
      have h := nerve_edge_le eInv.edge
      rw [eInv.src_eq, eInv.tgt_eq] at h
      exact h
    exact le_antisymm hle1 hle2
  · intro heq
    have h1 : Y.δ 1 (SSet.yonedaEquiv (f ≫ L)) = L.app (op ⦋0⦌) (X.δ 1 (SSet.yonedaEquiv f)) := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp,
        SSet.stdSimplex.yonedaEquiv_δ_comp]
    have h0 : Y.δ 0 (SSet.yonedaEquiv (f ≫ L)) = L.app (op ⦋0⦌) (X.δ 0 (SSet.yonedaEquiv f)) := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp,
        SSet.stdSimplex.yonedaEquiv_δ_comp]
    have heq' : (L.app (op ⦋0⦌) (X.δ 1 (SSet.yonedaEquiv f))) =
        (L.app (op ⦋0⦌) (X.δ 0 (SSet.yonedaEquiv f))) := by
      apply ComposableArrows.ext (fun i ↦ ?_) (by subsingleton)
      fin_cases i
      exact ULift.ext heq
    have hEdgeEq : (Edge.id (L.app (op ⦋0⦌) (X.δ 1 (SSet.yonedaEquiv f)))).edge =
        (Edge.mk' (SSet.yonedaEquiv (f ≫ L))).edge := by
      apply ComposableArrows.ext (fun i ↦ ?_) (by subsingleton)
      fin_cases i
      · change ((L.app (op ⦋0⦌) (X.δ 1 (SSet.yonedaEquiv f))).obj 0) =
          ((Y.δ 1 (SSet.yonedaEquiv (f ≫ L))).obj 0)
        rw [h1]
      · change ((L.app (op ⦋0⦌) (X.δ 1 (SSet.yonedaEquiv f))).obj 0) =
          ((Y.δ 0 (SSet.yonedaEquiv (f ≫ L))).obj 0)
        rw [h0, heq']
    have hIso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (f ≫ L)))) :=
      isIso_homMk_of_edge_eq (Edge.id _) (Edge.mk' (SSet.yonedaEquiv (f ≫ L))) hEdgeEq
        (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
    exact (isIso_homMk_iff_nonempty_invStruct _).1 hIso

/-- `L : X ⟶ Y` is a topological localization (`IsTopologicalLocalization`). -/
theorem isTopologicalLocalization_L : IsTopologicalLocalization.{1, 0} L := by
  have hY : IsPresentableQuasicategory.{0, 1} Y :=
    isPresentableQuasicategory_nerve_ulift_iff_isLUB.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩
  have hSat : LocalEquivalences.IsStronglySaturated.{1, 0} (invertedArrows L) := by
    have hEq : invertedArrows L = {f | IsEquivalenceEdge (f ≫ L)} := by
      ext f
      exact (isIso_homMk_iff_nonempty_invStruct _).symm
    rw [hEq]
    exact isStronglySaturated_equivalenceKernel (F := L)
      isPresentableQuasicategory_pentagon.2 hY.2
      (fun {_} _ c hc ↦ isQuasicategoryLeftAdjoint_L_G.isColimitDiagram_comp c hc)
  refine ⟨isLocalizationFunctor_L, hSat,
    ⟨invertedArrows L, subset_rfl, fun f _ ↦ all_arrows_monomorphism_nerve f,
      Set.Subset.antisymm ((stronglySaturatedClosure_subset_iff hSat).2 subset_rfl)
        (subset_stronglySaturatedClosure _)⟩,
    fun E hE h1 ↦ ?_⟩
  have hLim := (isLimitDiagram_nerve_iff (arrowCoherentSquare E)).1 hE
  let f₀ := arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ E))
  let f₁ := arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ E))
  let x₀₀ := (nerveEquiv (X.δ 1 (SSet.yonedaEquiv f₀))).down
  let x₁₀ := (nerveEquiv (X.δ 0 (SSet.yonedaEquiv f₀))).down
  let x₀₁ := (nerveEquiv (X.δ 1 (SSet.yonedaEquiv f₁))).down
  let x₁₁ := (nerveEquiv (X.δ 0 (SSet.yonedaEquiv f₁))).down
  have hf₁ : reflectN5 x₀₁ = reflectN5 x₁₁ := (mem_invertedArrows_L_iff f₁).1 h1
  have hEv0 : E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ E) := by
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have hEv1 : E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ E) := by
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have hEp0 (v : ((ihom (Δ[1] : SSet.{1})).obj X) _⦋0⦌) :
      (arrowEndpoint X 0).app (op ⦋0⦌) v = X.δ 1 (SSet.yonedaEquiv (arrowVertexEquiv X v)) := by
    have h1 : SSet.yonedaEquiv.symm v ≫ arrowEndpoint X 0 =
        stdSimplex.δ (1 : Fin 2) ≫ arrowVertexEquiv X v := by
      have hcur : SSet.yonedaEquiv.symm v =
          MonoidalClosed.curry (fst (Δ[1] : SSet.{1}) Δ[0] ≫ arrowVertexEquiv X v) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact ((arrowVertexEquiv X).symm_apply_apply v).symm
      rw [hcur, LeanFormalizations.Quasicategories.curry_arrowEndpoint, ← Category.assoc]
      unfold LeanFormalizations.Quasicategories.leftCylinderEndpoint
      rw [lift_fst, stdSimplex.δ_one_eq_const]
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← h1, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hEp1 (v : ((ihom (Δ[1] : SSet.{1})).obj X) _⦋0⦌) :
      (arrowEndpoint X 1).app (op ⦋0⦌) v = X.δ 0 (SSet.yonedaEquiv (arrowVertexEquiv X v)) := by
    have h1 : SSet.yonedaEquiv.symm v ≫ arrowEndpoint X 1 =
        stdSimplex.δ (0 : Fin 2) ≫ arrowVertexEquiv X v := by
      have hcur : SSet.yonedaEquiv.symm v =
          MonoidalClosed.curry (fst (Δ[1] : SSet.{1}) Δ[0] ≫ arrowVertexEquiv X v) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact ((arrowVertexEquiv X).symm_apply_apply v).symm
      rw [hcur, LeanFormalizations.Quasicategories.curry_arrowEndpoint, ← Category.assoc]
      unfold LeanFormalizations.Quasicategories.leftCylinderEndpoint
      rw [lift_fst, stdSimplex.δ_zero_eq_const]
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← h1, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hCorner (i j : Fin 2) :
      (MonoidalClosed.uncurry E).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) =
        match i, j with
        | 0, 0 => X.δ 1 (SSet.yonedaEquiv f₀)
        | 1, 0 => X.δ 0 (SSet.yonedaEquiv f₀)
        | 0, 1 => X.δ 1 (SSet.yonedaEquiv f₁)
        | 1, 1 => X.δ 0 (SSet.yonedaEquiv f₁) := by
    rw [uncurry_corner_eq]
    fin_cases i <;> fin_cases j
    · exact (hEp0 _).trans (congrArg (fun v ↦ X.δ 1 (SSet.yonedaEquiv (arrowVertexEquiv X v))) hEv0)
    · exact (hEp0 _).trans (congrArg (fun v ↦ X.δ 1 (SSet.yonedaEquiv (arrowVertexEquiv X v))) hEv1)
    · exact (hEp1 _).trans (congrArg (fun v ↦ X.δ 0 (SSet.yonedaEquiv (arrowVertexEquiv X v))) hEv0)
    · exact (hEp1 _).trans (congrArg (fun v ↦ X.δ 0 (SSet.yonedaEquiv (arrowVertexEquiv X v))) hEv1)
  have hApex : leftConeApex (arrowCoherentSquare E) = nerveEquiv (X.δ 1 (SSet.yonedaEquiv f₀)) := by
    change nerveEquiv ((MonoidalClosed.uncurry E).app (op ⦋0⦌)
      ((simplicialJoinInl (Δ[0] : SSet.{1}) (Λ[2, 2] : SSet.{1}) ≫
        cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{1}) Δ[1]).hom).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))) = _
    rw [cospanCone_apex_val, hCorner 0 0]
  have hle_bot : x₁₀ ≤ x₁₁ := by
    have h := nerve_arrow_le (E ≫ arrowEndpoint X 1)
    have h0 := hCorner 1 0
    have h1 := hCorner 1 1
    rw [uncurry_corner_eq] at h0 h1
    change nerveEquiv ((arrowEndpoint X 1).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ≤
      nerveEquiv ((arrowEndpoint X 1).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) at h
    rw [h0, h1] at h
    exact h
  have hle_left : x₀₀ ≤ x₁₀ := nerve_edge_le (SSet.yonedaEquiv f₀)
  have hle_top : x₀₀ ≤ x₀₁ := by
    have h := nerve_arrow_le (E ≫ arrowEndpoint X 0)
    have h0 := hCorner 0 0
    have h1 := hCorner 0 1
    rw [uncurry_corner_eq] at h0 h1
    change nerveEquiv ((arrowEndpoint X 0).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ≤
      nerveEquiv ((arrowEndpoint X 0).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) at h
    rw [h0, h1] at h
    exact h
  have hge_inf : x₁₀ ⊓ x₀₁ ≤ x₀₀ := by
    rw [hApex] at hLim
    have hLB : ULift.up (x₁₀ ⊓ x₀₁) ∈ lowerBounds
        (Set.range (posetNerveEval (simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{1}) ≫
          arrowCoherentSquare E))) := by
      rintro _ ⟨w, rfl⟩
      let p : (Δ[1] : SSet.{1}) _⦋0⦌ × (Δ[1] : SSet.{1}) _⦋0⦌ :=
        (simplicialJoinInr (Δ[0] : SSet.{1}) (Λ[2, 2] : SSet.{1}) ≫
          cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{1}) Δ[1]).hom).app (op ⦋0⦌) w
      have hp : p = (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv p.1),
          stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv p.2)) :=
        Prod.ext (Equiv.symm_apply_apply _ _).symm (Equiv.symm_apply_apply _ _).symm
      change ULift.up (x₁₀ ⊓ x₀₁) ≤
        nerveEquiv ((MonoidalClosed.uncurry E).app (op ⦋0⦌) p)
      rw [hp]
      rcases Fin.exists_fin_two.mp ⟨stdSimplex.obj₀Equiv p.1, rfl⟩ with h1' | h1' <;>
        rcases Fin.exists_fin_two.mp ⟨stdSimplex.obj₀Equiv p.2, rfl⟩ with h2' | h2'
      · exfalso
        apply cospanCone_inr_ne_00 w
        change p = _
        rw [hp, h1', h2']
      · rw [h1', h2', hCorner 0 1]; exact inf_le_right
      · rw [h1', h2', hCorner 1 0]; exact inf_le_left
      · rw [h1', h2', hCorner 1 1]; exact inf_le_left.trans hle_bot
    exact hLim.2 hLB
  have hx₀₀ : x₀₀ = x₁₀ ⊓ x₀₁ := le_antisymm (le_inf hle_left hle_top) hge_inf
  rw [mem_invertedArrows_L_iff]
  change reflectN5 x₀₀ = reflectN5 x₁₀
  rw [hx₀₀, reflectN5_inf, hf₁, ← reflectN5_inf, inf_eq_left.2 hle_bot]

/-! ### 5. Non-equivalence and non-constancy witnesses + unconditional HTT Corollary 6.2.1.6 -/

/-- The arrow `a ≤ b` in `X`, which is inverted by `L` even though it is not an isomorphism. -/
private def arrowAToB : (Δ[1] : SSet.{1}) ⟶ X :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (by trivial : PentagonN5.a ≤ PentagonN5.b) :
    ULift.up PentagonN5.a ⟶ ULift.up PentagonN5.b))

/-- The arrow `bot ≤ c` in `X`, which is NOT inverted by `L`. -/
private def arrowBotToC : (Δ[1] : SSet.{1}) ⟶ X :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (by trivial : PentagonN5.bot ≤ PentagonN5.c) :
    ULift.up PentagonN5.bot ⟶ ULift.up PentagonN5.c))

/-- **Witness for unconditional HTT Corollary 6.2.1.6 without universal colimits.**
`X = nerve (ULift.{1} PentagonN5)` is presentable, its small colimits are **not** universal,
and `L : X ⟶ Y` is a topological localization which is neither an equivalence (it inverts the
non-isomorphism `a ≤ b`) nor constant (it does not invert `bot ≤ c`). Applying unconditional
HTT Corollary 6.2.1.6 yields left exactness and accessibility of `G`, `L`, and `L ≫ G`. -/
example :
    IsPresentableQuasicategory.{0, 1} X ∧
      ¬ HasSmallUniversalColimits.{1, 0} X ∧
      IsTopologicalLocalization.{1, 0} L ∧
      arrowAToB ∈ invertedArrows L ∧
      arrowBotToC ∉ invertedArrows L ∧
      IsLeftExact L ∧
      (∀ G' : Y ⟶ X, IsQuasicategoryLeftAdjoint L G' → SimplicialMap.IsFullyFaithful G' →
        ∃ κ : Cardinal.{0},
          IsSmallKappaContinuous.{1, 0, 0} G' κ ∧
          IsSmallKappaContinuous.{1, 0, 0} L κ ∧
          IsSmallKappaContinuous.{1, 0, 0} (L ≫ G') κ) ∧
      (∃ G' : Y ⟶ X, IsQuasicategoryLeftAdjoint L G' ∧ SimplicialMap.IsFullyFaithful G' ∧
        ∃ κ : Cardinal.{0}, IsKappaContinuousOfSize.{0, 1} (L ≫ G') κ) := by
  have h1 :=
    IsPresentableQuasicategory.isAccessible_and_isLeftExact_topologicalLocalization.{0, 0}
      isPresentableQuasicategory_pentagon isTopologicalLocalization_L
  have h2 :=
    IsPresentableQuasicategory.isAccessibleOfSize_and_isLeftExact_topologicalLocalization.{0, 0}
      isPresentableQuasicategory_pentagon isTopologicalLocalization_L
  refine ⟨isPresentableQuasicategory_pentagon, not_hasSmallUniversalColimits_pentagon,
    isTopologicalLocalization_L, ?_, ?_, h1.1, h1.2, h2.2⟩
  · rw [mem_invertedArrows_L_iff]; rfl
  · rw [mem_invertedArrows_L_iff]; decide

end

end HigherToposTheoryExamples.TopologicalLocalizationAccessibility
