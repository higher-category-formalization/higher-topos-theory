module

public import HigherToposTheory.Chapter7.SplitHypercoverResolution
import all HigherToposTheory.Chapter7.SplitHypercoverResolution
public import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.CategoryTheory.EssentialImage

/-!
# Bounded split hypercover refinements

Over a small site, a strict local acyclic augmentation has a split refinement
whose evaluated levels have cardinal at most the maximum of `ℵ₀` and the
cardinality of the type of site arrows. At each stage, choose one filler for
each relative boundary square and each arrow in its covering sieve.

Coding the evaluated levels by subsets of a fixed carrier gives a family
indexed in the site universe. This family supplies common refinements and
lifts for the original finite-parameter squares. This is the bounded
construction used in
[Dugger–Hollander–Isaksen, *Hypercovers and simplicial presheaves*, §5](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/DHI.pdf#page=13),
an input to [HTT Example 7.1.6.9(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733).
-/

-- The bounded construction uses the internal cell assembly of split resolutions.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits Opposite Cardinal
open scoped Simplicial

namespace HigherToposTheory.BoundedSplitHypercover

open HypercoverFiniteRefinement StrictLocalLifting

universe u
variable {C : Type u} [SmallCategory C]

noncomputable section

/-- The site cardinal used to bound the chosen cells and the evaluated levels. -/
@[expose] public def siteCardinal (C : Type u) [SmallCategory C] : Cardinal.{u} :=
  max ℵ₀ #(Σ T U : C, T ⟶ U)

section Attachment

open SplitHypercoverResolution (Stage Cell exists_boundary_lift)
open SplitHypercoverResolution.Assembly

theorem exists_covering_choices {B : (Cᵒᵖ ⥤ SSet.{u})} {X : C} (J : GrothendieckTopology C)
    (p : B ⟶ representableSSet X) (hp : StrictLocalAcyclic J p)
    (S : Stage B) (n : ℕ) (T : C)
    (β : (∂Δ[n] : SSet.{u}) ⟶ S.X.obj (op T))
    (b : Δ[n] ⟶ (representableSSet X).obj (op T))
    (w : β ≫ S.r.app (op T) ≫ p.app (op T) = (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ b) :
    ∃ R : Sieve T, R ∈ J T ∧ ∀ ⦃V : C⦄ (g : V ⟶ T), R g →
      ∃ lift : Δ[n] ⟶ B.obj (op V),
        (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ lift =
          β ≫ S.X.map g.op ≫ S.r.app (op V) ∧
        lift ≫ p.app (op V) = b ≫ (representableSSet X).map g.op := by
  obtain ⟨R, hR, h⟩ := (locallyLift_iff_exists J _ p).mp (hp n) T
    (β ≫ S.r.app (op T)) b (by simpa only [Category.assoc] using w)
  exact ⟨R, hR, fun V g hg => by
    obtain ⟨lift, h₁, h₂⟩ := h g hg
    exact ⟨lift, by simpa only [Category.assoc, S.r.naturality] using h₁, h₂⟩⟩

def faceValues {Y : SSet.{u}} (n : ℕ)
    (β : (∂Δ[n + 1] : SSet.{u}) ⟶ Y) :
    Fin (n + 2) → Y.obj (op ⦋n⦌) :=
  fun i => SSet.yonedaEquiv (SSet.boundary.ι i ≫ β)

theorem faceValues_injective {Y : SSet.{u}} (n : ℕ) :
    Function.Injective (faceValues (Y := Y) n) := by
  intro β β' h
  exact SSet.boundary.hom_ext fun i => SSet.yonedaEquiv.injective (congrFun h i)

theorem sigma_le_bound {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {I : Type u} {A : I → Type u} (hI : #I ≤ κ) (hA : ∀ i, #(A i) ≤ κ) :
    #(Σ i, A i) ≤ κ := by
  rw [mk_sigma, ← mul_eq_self hκ]
  exact (sum_le_mk_mul_iSup _).trans (mul_le_mul' hI (ciSup_le' hA))

theorem hom_le_bound (T V : C) : #(T ⟶ V) ≤ siteCardinal C :=
  (mk_le_of_injective
    (f := fun g => (⟨T, V, g⟩ : Σ T U : C, T ⟶ U))
    (by intro g h e; cases e; rfl)).trans (le_max_right _ _)

theorem objects_le_bound : #C ≤ siteCardinal C :=
  (mk_le_of_injective
    (f := fun T => (⟨T, T, 𝟙 T⟩ : Σ T U : C, T ⟶ U))
    (by intro T V e; exact congrArg Sigma.fst e)).trans (le_max_right _ _)

theorem boundary_le_bound (Y : SSet.{u}) (n : ℕ)
    (hY : ∀ m, #(Y.obj (op ⦋m⦌)) ≤ siteCardinal C) :
    #((∂Δ[n] : SSet.{u}) ⟶ Y) ≤ siteCardinal C := by
  cases n with
  | zero =>
    let f : ((∂Δ[0] : SSet.{u}) ⟶ Y) → PUnit.{u + 1} := fun _ => PUnit.unit
    exact (mk_le_of_injective (f := f) (fun _ _ _ => SSet.boundary.hom_ext₀)).trans
      (by rw [mk_punit]; exact one_le_aleph0.trans (le_max_left _ _))
  | succ n =>
    refine (mk_le_of_injective (faceValues_injective (Y := Y) n)).trans ?_
    rw [mk_arrow, lift_uzero, lift_mk_fin]
    exact (power_le_power_right (hY n)).trans (power_nat_le (le_max_left _ _))

abbrev BoundaryInclusion (n : ℕ) : (∂Δ[n] : SSet.{u}) ⟶ Δ[n] :=
  (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι

structure RelativeBoundary {B : (Cᵒᵖ ⥤ SSet.{u})} {X : C}
    (p : B ⟶ representableSSet X) (S : Stage B) (n : ℕ) (T : C) where
  boundary : (∂Δ[n] : SSet.{u}) ⟶ S.X.obj (op T)
  simplex : Δ[n] ⟶ (representableSSet X).obj (op T)
  comm : boundary ≫ S.r.app (op T) ≫ p.app (op T) = BoundaryInclusion n ≫ simplex

variable {B : (Cᵒᵖ ⥤ SSet.{u})} {X : C} {p : B ⟶ representableSSet X}
  {J : GrothendieckTopology C} (hp : StrictLocalAcyclic J p)

def selectedSieve {S : Stage B} {n : ℕ} {T : C} (a : RelativeBoundary p S n T) : Sieve T :=
  (exists_covering_choices J p hp S n T a.boundary a.simplex a.comm).choose

theorem selectedSieve_mem {S : Stage B} {n : ℕ} {T : C} (a : RelativeBoundary p S n T) :
    selectedSieve hp a ∈ J T :=
  (exists_covering_choices J p hp S n T a.boundary a.simplex a.comm).choose_spec.1

structure SelectedIndex (S : Stage B) (n : ℕ) where
  target : C
  square : RelativeBoundary p S n target
  source : C
  arrow : source ⟶ target
  mem : selectedSieve hp square arrow

variable {S : Stage B} {n : ℕ}

def selectedLift (c : SelectedIndex hp S n) : Δ[n] ⟶ B.obj (op c.source) :=
  ((exists_covering_choices J p hp S n c.target c.square.boundary c.square.simplex
    c.square.comm).choose_spec.2 c.arrow c.mem).choose

theorem selectedLift_spec (c : SelectedIndex hp S n) :
    BoundaryInclusion n ≫ selectedLift hp c =
      c.square.boundary ≫ S.X.map c.arrow.op ≫ S.r.app (op c.source) ∧
    selectedLift hp c ≫ p.app (op c.source) =
      c.square.simplex ≫ (representableSSet X).map c.arrow.op :=
  ((exists_covering_choices J p hp S n c.target c.square.boundary c.square.simplex
    c.square.comm).choose_spec.2 c.arrow c.mem).choose_spec

def selectedCell (c : SelectedIndex hp S n) : Cell S n :=
  ⟨c.source, c.square.boundary ≫ S.X.map c.arrow.op, selectedLift hp c,
    (by simpa only [Category.assoc] using (selectedLift_spec hp c).1.symm)⟩

theorem selectedIndex_le_bound
    (hS : ∀ (T : C) (m : ℕ), #((S.X.obj (op T)).obj (op ⦋m⦌)) ≤ siteCardinal C) :
    #(SelectedIndex hp S n) ≤ siteCardinal C := by
  let f (c : SelectedIndex hp S n) :
      Σ T : C, ((∂Δ[n] : SSet.{u}) ⟶ S.X.obj (op T)) ×
        (T ⟶ X) × (Σ V : C, V ⟶ T) :=
    ⟨c.target, c.square.boundary, SSet.yonedaEquiv c.square.simplex, c.source, c.arrow⟩
  have hf : Function.Injective f := by
    rintro ⟨T, ⟨β, a, h⟩, V, g, hg⟩ ⟨T', ⟨β', a', h'⟩, V', g', hg'⟩ he
    have hT : T = T' := congrArg Sigma.fst he
    subst T'
    have hv := eq_of_heq (Sigma.mk.inj_iff.mp he).2
    simp only [Prod.mk.injEq, Equiv.apply_eq_iff_eq] at hv
    obtain ⟨rfl, rfl, ev⟩ := hv
    cases ev
    rfl
  refine (mk_le_of_injective hf).trans (sigma_le_bound (le_max_left _ _) objects_le_bound ?_)
  intro T
  have hmul {a b : Cardinal.{u}} (ha : a ≤ siteCardinal C) (hb : b ≤ siteCardinal C) :
      a * b ≤ siteCardinal C := (mul_le_mul' ha hb).trans ((mul_eq_self (le_max_left _ _)).le)
  simp only [mk_prod, lift_id]
  exact hmul (boundary_le_bound _ _ (hS T))
    (hmul (hom_le_bound _ _) (sigma_le_bound (le_max_left _ _) objects_le_bound
      (fun V => hom_le_bound V T)))

def selection : Selection B :=
  fun S n => ⟨SelectedIndex hp S n, selectedCell hp⟩

def nextSelected (S : Stage B) (n : ℕ) : Stage B :=
  SplitHypercoverResolution.Assembly.next S n (selection hp S n)

theorem nextSelected_le_bound
    (hS : ∀ (T : C) (m : ℕ), #((S.X.obj (op T)).obj (op ⦋m⦌)) ≤ siteCardinal C)
    (T : C) (m : ℕ) :
    #(((nextSelected hp S n).X.obj (op T)).obj (op ⦋m⦌)) ≤ siteCardinal C := by
  change #(((S.X.obj (op T)).obj (op ⦋m⦌)) ⊕
    (Σ c : SelectedIndex hp S n, (T ⟶ c.source) ×
      {A : ⦋m⦌ ⟶ ⦋n⦌ // Function.Surjective A.toOrderHom})) ≤ siteCardinal C
  rw [mk_sum, lift_id, lift_id]
  refine (add_le_add (hS T m) ?_).trans ((add_eq_self (le_max_left _ _)).le)
  refine sigma_le_bound (le_max_left _ _) (selectedIndex_le_bound hp hS) ?_
  intro c
  rw [mk_prod, lift_uzero]
  exact (mul_le_mul' (hom_le_bound T c.source) ((lift_le.mpr mk_le_aleph0).trans (lift_aleph0.le.trans (le_max_left _ _)))).trans
    ((mul_eq_self (le_max_left _ _)).le)

theorem stage_le_bound (k : ℕ) (T : C) (m : ℕ) :
    #(((stage B (selection hp) k).X.obj (op T)).obj (op ⦋m⦌)) ≤ siteCardinal C := by
  induction k generalizing T m with
  | zero =>
    change #PEmpty.{u + 1} ≤ siteCardinal C
    rw [mk_pempty]
    exact zero_le
  | succ k ih =>
    exact nextSelected_le_bound hp ih T m

theorem natSigma_le_bound {A : ℕ → Type u} (h : ∀ n, #(A n) ≤ siteCardinal C) :
    #(Σ n, A n) ≤ siteCardinal C := by
  rw [mk_sigma]
  refine (sum_le_lift_mk_mul_iSup_lift _).trans ?_
  simp only [mk_nat, lift_aleph0, lift_uzero]
  exact (mul_le_mul' (le_max_left _ _) (ciSup_le' h)).trans (mul_eq_self (le_max_left _ _)).le

theorem allCells_le_bound :
    #(Σ n : ℕ, (selection hp (stage B (selection hp) n) n).indices) ≤ siteCardinal C :=
  natSigma_le_bound fun n => selectedIndex_le_bound hp (stage_le_bound hp n)

theorem allLevelSummands_le_bound :
    #(Σ m k : ℕ, Σ _ : (selection hp (stage B (selection hp) k) k).indices,
      {A : ⦋m⦌ ⟶ ⦋k⦌ // Function.Surjective A.toOrderHom}) ≤ siteCardinal C := by
  refine natSigma_le_bound fun m => natSigma_le_bound fun k => ?_
  rw [mk_sigma]
  refine (sum_le_lift_mk_mul_iSup_lift _).trans ?_
  simp only [lift_uzero]
  have hs : lift.{u} #{A : ⦋m⦌ ⟶ ⦋k⦌ // Function.Surjective A.toOrderHom} ≤ siteCardinal C :=
    ((lift_le.mpr mk_le_aleph0).trans lift_aleph0.le).trans (le_max_left _ _)
  exact (mul_le_mul' (selectedIndex_le_bound hp (stage_le_bound hp k))
    (ciSup_le' fun _ => hs)).trans (mul_eq_self (le_max_left _ _)).le

theorem resolution_le_bound (T : C) (m : ℕ) :
    #(((resolution B (selection hp)).obj (op T)).obj (op ⦋m⦌)) ≤ siteCardinal C :=
  (mk_le_of_surjective (stageι_surjective (sel := selection hp) (m + 1) (op T)
    (op ⦋m⦌) (Nat.lt_succ_self m))).trans (stage_le_bound hp (m + 1) T m)

theorem strictLocalAcyclic_selectedAugmentation :
    StrictLocalAcyclic J (toBase B (selection hp) ≫ p) := by
  intro n
  rw [locallyLift_iff_exists]
  intro T β b w
  let sel := selection hp
  obtain ⟨β', hβ'⟩ := exists_boundary_lift ((stageι B sel n).app (op T))
    (fun m => stageι_injective (sel := sel) n (op T) m)
    (fun m hm => stageι_surjective (sel := sel) n (op T) (op ⦋m⦌) hm) β
  have h : β' ≫ (stage B sel n).r.app (op T) ≫ p.app (op T) = BoundaryInclusion n ≫ b := by
    simpa only [← NatTrans.comp_app, ← stageι_toBase, NatTrans.comp_app,
      ← Category.assoc, hβ'] using w
  let a : RelativeBoundary p (stage B sel n) n T := ⟨β', b, h⟩
  refine ⟨selectedSieve hp a, selectedSieve_mem hp a, fun V g hg => ?_⟩
  let c : (sel (stage B sel n) n).indices := ⟨T, a, V, g, hg⟩
  obtain ⟨h₁, h₂⟩ := cell_lift (sel := sel) c
  refine ⟨_, h₁.trans ?_, ?_⟩
  · change (β' ≫ (stage B sel n).X.map g.op) ≫ (stageι B sel n).app (op V) =
      β ≫ (resolution B sel).map g.op
    rw [Category.assoc, (stageι B sel n).naturality g.op, ← Category.assoc, hβ']
  · change (cellChi c ≫ (stageι B sel (n + 1)).app (op (picked sel c).1)) ≫
        (toBase B sel).app (op (picked sel c).1) ≫ p.app (op (picked sel c).1) = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ p.app (op (picked sel c).1)) h₂).trans
        (selectedLift_spec hp c).2)

theorem isSplitHypercover_selectedAugmentation :
    IsSplitHypercover J (toBase B (selection hp) ≫ p) :=
  ⟨⟨strictLocalAcyclic_selectedAugmentation hp, levels_isCoproduct⟩,
    splitting B (selection hp), fun n => nondegenerate_isCoproduct n⟩

include hp in
/-- A strict local acyclic augmentation admits a split refinement whose evaluated levels
are bounded by the site cardinal. The refinement is over the given augmentation. -/
public theorem exists_bounded_split_refinement :
    ∃ (W : (Cᵒᵖ ⥤ SSet.{u})) (r : W ⟶ B), IsSplitHypercover J (r ≫ p) ∧
      ∀ (T : C) (m : ℕ), #((W.obj (op T)).obj (op ⦋m⦌)) ≤ siteCardinal C :=
  ⟨resolution B (selection hp), toBase B (selection hp),
    isSplitHypercover_selectedAugmentation hp, resolution_le_bound hp⟩

end Attachment

def value {A : Type u} (s : Set A) : Type u := s

abbrev Subsets (A : Type u) := InducedCategory (Type u) (@value.{u} A)

abbrev valueFunctor (A : Type u) : Subsets A ⥤ Type u := inducedFunctor (@value.{u} A)

abbrev decodeSimplex (A : Type u) : (SimplexCategoryᵒᵖ ⥤ Subsets A) ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj (valueFunctor A)

abbrev decodePresheaf (A : Type u) :
    (Cᵒᵖ ⥤ (SimplexCategoryᵒᵖ ⥤ Subsets A)) ⥤ (Cᵒᵖ ⥤ SSet.{u}) :=
  (Functor.whiskeringRight _ _ _).obj (decodeSimplex A)

theorem decode_essImage {A : Type u} (W : (Cᵒᵖ ⥤ SSet.{u}))
    (hW : ∀ (T : C) (m : ℕ), #((W.obj (op T)).obj (op ⦋m⦌)) ≤ #A) :
    (decodePresheaf A).essImage W := by
  have h : ∀ T, (decodeSimplex A).essImage (W.obj T) := by
    intro T
    have h' (m : SimplexCategoryᵒᵖ) : (valueFunctor A).essImage ((W.obj T).obj m) := by
      obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (hW T.unop m.unop.len)
      exact ⟨Set.range e, ⟨(Equiv.ofInjective e e.injective).symm.toIso⟩⟩
    exact ⟨Functor.essImage.liftFunctor _ _ h', ⟨Functor.essImage.liftFunctorCompIso _ _ h'⟩⟩
  exact ⟨Functor.essImage.liftFunctor _ _ h, ⟨Functor.essImage.liftFunctorCompIso _ _ h⟩⟩

def levelsIso {W V : (Cᵒᵖ ⥤ SSet.{u})} (e : W ≅ V) : levels W ≅ levels V :=
  NatIso.ofComponents (fun m =>
    NatIso.ofComponents (fun T => ((evaluation _ _).obj m).mapIso (e.app T))
      (fun g => NatTrans.congr_app (e.hom.naturality g) m))
    (fun θ => by apply NatTrans.ext; funext T; exact (e.hom.app T).naturality θ)

theorem strictLocalAcyclic_iso (J : GrothendieckTopology C) {W V : (Cᵒᵖ ⥤ SSet.{u})} (e : W ≅ V) :
    StrictLocalAcyclic J e.hom := by
  intro n
  rw [locallyLift_iff_exists]
  intro T β b h
  refine ⟨⊤, J.top_mem T, fun U g _ => ?_⟩
  have hh : β = BoundaryInclusion n ≫ b ≫ e.inv.app (op T) := by
    rw [← Category.assoc, ← h, Category.assoc]
    simp
  refine ⟨b ≫ V.map g.op ≫ e.inv.app (op U), ?_, ?_⟩
  · rw [e.inv.naturality g.op]
    simpa only [Category.assoc] using congrArg (fun f => f ≫ W.map g.op) hh.symm
  · simp

theorem split_of_iso (J : GrothendieckTopology C) {X : C} {W V : (Cᵒᵖ ⥤ SSet.{u})}
    (e : W ≅ V) {p : V ⟶ representableSSet X} (h : IsSplitHypercover J p) :
    IsSplitHypercover J (e.hom ≫ p) := by
  obtain ⟨⟨hloc, hlevels⟩, split, hs⟩ := h
  refine ⟨⟨(strictLocalAcyclic_iso J e).comp hloc, ?_⟩, split.ofIso (levelsIso e).symm, hs⟩
  intro n
  obtain ⟨I, T, ⟨i⟩⟩ := hlevels n
  exact ⟨I, T, ⟨(levelsIso e).app _ ≪≫ i⟩⟩

abbrev Carrier (C : Type u) [SmallCategory C] : Type u := Quotient.out (siteCardinal C)

@[expose] public section

/-- A simplicial presheaf coded by subsets of a fixed site-sized carrier, with an augmentation. -/
structure AugmentedCode (X : C) where
  code : Cᵒᵖ ⥤ (SimplexCategoryᵒᵖ ⥤ Subsets (Carrier C))
  aug : (decodePresheaf (Carrier C)).obj code ⟶ representableSSet X

/-- The site-universe type of codes with split-hypercover augmentations over `X`. -/
abbrev Index (J : GrothendieckTopology C) (X : C) : Type u :=
  {a : AugmentedCode X // IsSplitHypercover J a.aug}

/-- The simplicial presheaf of a coded split hypercover. Its augmentation is `i.val.aug`. -/
abbrev family (J : GrothendieckTopology C) (X : C) (i : Index J X) : (Cᵒᵖ ⥤ SSet.{u}) :=
  (decodePresheaf (Carrier C)).obj i.val.code

/-- A member of the fixed family refines any strict local acyclic augmentation over `X`. -/
theorem exists_representative_refinement (J : GrothendieckTopology C) (X : C)
    {B : (Cᵒᵖ ⥤ SSet.{u})} (p : B ⟶ representableSSet X) (hp : StrictLocalAcyclic J p) :
    ∃ (i : Index J X) (r : family J X i ⟶ B), r ≫ p = i.val.aug := by
  obtain ⟨W, r, hw, hsize⟩ := exists_bounded_split_refinement hp
  have hcode : (decodePresheaf (Carrier C)).essImage W :=
    decode_essImage W (by simpa only [Carrier, mk_out] using hsize)
  obtain ⟨code, ⟨e⟩⟩ := hcode
  exact ⟨⟨⟨code, e.hom ≫ r ≫ p⟩, split_of_iso J e hw⟩, e.hom ≫ r, Category.assoc _ _ _⟩

section FiniteParameter

open MonoidalCategory

variable (J : GrothendieckTopology C) {X : C}
  {U F G : (Cᵒᵖ ⥤ SSet.{u})} {K L : SSet.{u}}

/-- A member of the fixed family refines the given augmentation and lifts the original
finite-parameter square, with both tensor equations. -/
theorem exists_representative_lift
    (p : U ⟶ representableSSet X) (hp : StrictLocalAcyclic J p)
    (f : F ⟶ G) (hf : StrictLocalAcyclic J f) (i : K ⟶ L) [Mono i] [L.Finite]
    (top : presheafTensor U K ⟶ F) (bot : presheafTensor U L ⟶ G)
    (w : top ≫ f = presheafTensorMapRight U i ≫ bot) :
    ∃ (j : Index J X) (r : family J X j ⟶ U)
      (ℓ : presheafTensor (family J X j) L ⟶ F),
      r ≫ p = j.val.aug ∧
      presheafTensorMapRight (family J X j) i ≫ ℓ = presheafTensorMapLeft r K ≫ top ∧
      ℓ ≫ f = presheafTensorMapLeft r L ≫ bot := by
  obtain ⟨hB, liftSpec⟩ := refinement_local J p hp f hf i top bot w
  obtain ⟨j, r, hr⟩ :=
    exists_representative_refinement J X (refinementProj top bot w ≫ p) hB
  exact ⟨j, r ≫ refinementProj top bot w, liftOfMap top bot w r,
    (Category.assoc _ _ _).trans hr, liftSpec r⟩

end FiniteParameter

/-- Two strict local acyclic augmentations have a common refinement in the fixed family. -/
theorem exists_joint_representative_refinement (J : GrothendieckTopology C) (X : C)
    {B₀ B₁ : (Cᵒᵖ ⥤ SSet.{u})} (p₀ : B₀ ⟶ representableSSet X) (p₁ : B₁ ⟶ representableSSet X)
    (hp₀ : StrictLocalAcyclic J p₀) (hp₁ : StrictLocalAcyclic J p₁) :
    ∃ (j : Index J X) (r₀ : family J X j ⟶ B₀) (r₁ : family J X j ⟶ B₁),
      r₀ ≫ p₀ = j.val.aug ∧ r₁ ≫ p₁ = j.val.aug := by
  have hf : StrictLocalAcyclic J (pullback.fst p₀ p₁) :=
    StrictLocalAcyclic.of_isPullback (fun T =>
      ((IsPullback.of_hasPullback p₀ p₁).flip.map ((evaluation _ _).obj T))) hp₁
  obtain ⟨j, r, hr⟩ := exists_representative_refinement J X _ (hf.comp hp₀)
  refine ⟨j, r ≫ pullback.fst _ _, r ≫ pullback.snd _ _, ?_, ?_⟩
  · rw [Category.assoc, hr]
  · rw [Category.assoc, ← pullback.condition, hr]

/-- A finite family of strict local acyclic augmentations has a common refinement
in the fixed family. -/
theorem exists_common_representative_refinement (J : GrothendieckTopology C) (X : C)
    {n : ℕ} (U : Fin n → (Cᵒᵖ ⥤ SSet.{u})) (p : ∀ i, U i ⟶ representableSSet X)
    (hp : ∀ i, StrictLocalAcyclic J (p i)) :
    ∃ j : Index J X, ∀ i, ∃ r : family J X j ⟶ U i, r ≫ p i = j.val.aug := by
  induction n with
  | zero =>
    obtain ⟨j, _, _⟩ := exists_representative_refinement J X
      (𝟙 (representableSSet X)) StrictLocalAcyclic.id
    exact ⟨j, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih (fun i => U i.succ) (fun i => p i.succ) (fun i => hp i.succ)
    obtain ⟨k, r₀, r, hr₀, hr⟩ :=
      exists_joint_representative_refinement J X (p 0) j.val.aug (hp 0) j.property.1.1
    refine ⟨k, fun i => Fin.cases ⟨r₀, hr₀⟩ (fun i => ?_) i⟩
    obtain ⟨s, hs⟩ := hj i
    exact ⟨r ≫ s, (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hs).trans hr)⟩

end

end

end HigherToposTheory.BoundedSplitHypercover
