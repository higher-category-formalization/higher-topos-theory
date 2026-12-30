module

public import HigherToposTheory.Chapter1.SliceNerve
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.ConeLifting
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import LeanFormalizations.Quasicategories.CofinalRestriction
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate

/-!
# Sections of cocartesian fibrations over finite posets

Let `p : X ⟶ S` be a cocartesian fibration of quasicategories, `A` a finite poset and
`g : N(A) ⟶ S` a diagram such that the fibres of `p` over all values of `g` are `κ`-filtered. Then

* the quasicategory of sections of `p` over `g` is `κ`-filtered
  (`isKappaFiltered_sectionSpace_nerve`),
* evaluation at every element of `A` is a cofinal map from the sections to the fibre
  (`isCofinal_sectionSpaceEval_nerve`).

Both follow from cone lifting: a finite poset is built from a lower set by adding one minimal
element of the complement at a time. For the evaluation at `a` we apply this to the poset obtained
from `A` by adjoining a copy of `a` just below it.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (sectionSpace functionSpaceDiagramPoint sectionSpaceHomEquiv IsKappaSmall)
open scoped Simplicial

universe u v

namespace HigherToposTheory

open PointwiseKanExtension (quasicategory_sectionSpace_of_innerFibration)

noncomputable section

/-- The map of nerves given by a monotone map of posets. -/
abbrev orderNerveMap {P Q : Type u} [PartialOrder P] [PartialOrder Q] (f : P →o Q) :
    nerve P ⟶ nerve Q :=
  nerveMap f.monotone.functor

private theorem nervePoint_surjective {Q : Type u} [PartialOrder Q] (x : (Δ[0] : SSet) ⟶ nerve Q) :
    ∃ q, nervePoint q = x := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective x
  refine ⟨x.obj 0, SSet.yonedaEquiv.injective ?_⟩
  refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply x).symm
  exact ComposableArrows.ext₀ rfl

open SSet.Subcomplex in
private theorem isPushout_of_range_sup_inf {Z X Y T : SSet.{u}}
    {f : Z ⟶ X} {g : Z ⟶ Y} {a : X ⟶ T} {b : Y ⟶ T}
    [Mono a] [Mono b] [Mono (f ≫ a)] (w : CommSq f g a b)
    (hsup : range a ⊔ range b = ⊤) (hinf : range a ⊓ range b = range (f ≫ a)) :
    IsPushout f g a b := by
  let sq : BicartSq (range (f ≫ a)) (range a) (range b) ⊤ := ⟨hsup, hinf⟩
  refine sq.isPushout.of_iso' (asIso (toRange (f ≫ a))) (asIso (toRange a))
    (asIso (toRange b)) (topIso T).symm ?_ ?_ ?_ ?_
  · apply (cancel_mono (range a).ι).1
    simp [Category.assoc]
  · apply (cancel_mono (range b).ι).1
    simpa [Category.assoc] using w.w
  · rfl
  · rfl

section

variable {Q : Type u} [PartialOrder Q] (q : Q)

private abbrev inclLt : {x : Q // x < q} →o {x : Q // x ≤ q} :=
  ⟨fun x ↦ ⟨x.1, x.2.le⟩, fun _ _ h ↦ h⟩

private abbrev inclLt' : {x : Q // x < q} →o {x : Q // x ≠ q} :=
  ⟨fun x ↦ ⟨x.1, x.2.ne⟩, fun _ _ h ↦ h⟩

private abbrev inclVal (P : Q → Prop) : {x : Q // P x} →o Q :=
  ⟨fun x ↦ x.1, fun _ _ h ↦ h⟩

private theorem mono_orderNerveMap {P Q : Type u} [PartialOrder P] [PartialOrder Q] (f : P →o Q)
    (hf : Function.Injective f) : Mono (orderNerveMap f) := by
  have (n : SimplexCategoryᵒᵖ) : Mono ((orderNerveMap f).app n) :=
    (mono_iff_injective _).2 fun x y h ↦
    CategoryTheory.Functor.ext (fun i ↦ hf (congrArg (fun z : (nerve Q).obj n ↦ z.obj i) h))
      fun _ _ _ ↦ Subsingleton.elim _ _
  exact NatTrans.mono_of_mono_app _

private theorem orderNerveMap_comp_eq_id {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) (g : Q →o P) (h : ∀ x, g (f x) = x) :
    orderNerveMap f ≫ orderNerveMap g = 𝟙 _ := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro (x : ComposableArrows P _)
  exact CategoryTheory.Functor.ext (F := (x ⋙ f.monotone.functor) ⋙ g.monotone.functor) (G := x)
    (fun i ↦ h (x.obj i)) fun _ _ _ ↦ Subsingleton.elim _ _

/-- A simplex of the nerve lies in the image of the nerve of a full subposet if its vertices do. -/
private theorem mem_range_inclVal (P : Q → Prop) {n : SimplexCategoryᵒᵖ} (s : (nerve Q).obj n) :
    s ∈ (Subcomplex.range (orderNerveMap (inclVal P))).obj n ↔ ∀ i, P (s.obj i) := by
  constructor
  · rintro ⟨t, rfl⟩ i
    exact (t.obj i).2
  · intro h
    refine ⟨Monotone.functor (f := fun i ↦ ⟨s.obj i, h i⟩) fun i j hij ↦
      leOfHom (s.map (homOfLE hij)), ?_⟩
    rfl

/-- The nerve of a poset with a maximal element `q` is glued from the nerve of the complement of
`q` and the nerve of the elements below `q`. -/
private theorem isPushout_nerve_of_isMax (hq : IsMax q) :
    IsPushout (orderNerveMap (inclLt' q)) (orderNerveMap (inclLt q))
      (orderNerveMap (inclVal (· ≠ q))) (orderNerveMap (inclVal (· ≤ q))) := by
  have := mono_orderNerveMap (inclVal (· ≠ q)) Subtype.val_injective
  have := mono_orderNerveMap (inclVal (· ≤ q)) Subtype.val_injective
  have : Mono (orderNerveMap (inclLt' q) ≫ orderNerveMap (inclVal (· ≠ q))) :=
    mono_orderNerveMap (inclVal (· < q)) Subtype.val_injective
  refine isPushout_of_range_sup_inf ⟨rfl⟩ ?_ ?_
  · refine top_le_iff.1 fun n s _ ↦ ?_
    by_cases h : ∃ i, s.obj i = q
    · obtain ⟨i, hi⟩ := h
      refine Or.inr ((mem_range_inclVal _ s).2 fun j ↦ ?_)
      rcases le_total i j with hij | hij
      · exact hq (hi.symm.trans_le (leOfHom (s.map (homOfLE hij))))
      · exact (leOfHom (s.map (homOfLE hij))).trans_eq hi
    · exact Or.inl ((mem_range_inclVal _ s).2 fun i hi ↦ h ⟨i, hi⟩)
  · ext n s
    refine (and_congr (mem_range_inclVal _ s) (mem_range_inclVal _ s)).trans
      (Iff.trans ?_ (mem_range_inclVal (· < q) s).symm)
    exact ⟨fun h i ↦ lt_of_le_of_ne (h.2 i) (h.1 i), fun h ↦ ⟨fun i ↦ (h i).ne, fun i ↦ (h i).le⟩⟩

private theorem isRightConeInclusion_inclLt :
    IsRightConeInclusion (orderNerveMap (inclLt q)) := by
  let : OrderTop {x : Q // x ≤ q} := { top := ⟨q, le_rfl⟩, le_top x := x.2 }
  let f : {x : Q // x < q} ↪o {x : Q // x ≤ q} :=
    ⟨⟨inclLt q, fun x y h ↦ Subtype.ext (congrArg (fun z : {x : Q // x ≤ q} ↦ z.1) h)⟩, Iff.rfl⟩
  refine IsRightConeInclusion.nerveMap_of_orderTop f fun x ↦ ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨y, rfl⟩ h
    exact y.2.ne (congrArg Subtype.val h)
  · exact ⟨⟨x.1, lt_of_le_of_ne x.2 fun h' ↦ h (Subtype.ext h')⟩, rfl⟩

end

/-- The nerve of a finite poset is `κ`-small. -/
theorem isKappaSmall_nerve_of_finite {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 ≤ κ)
    (P : Type u) [PartialOrder P] [Finite P] : IsKappaSmall (nerve P) κ := by
  have : (nerve P).Finite := ⟨Finite.of_injective
    (fun x : (nerve P).N ↦ (Set.range x.simplex.obj : Set P)) fun x y h ↦ le_antisymm
      ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff x.simplex y.simplex).2 (le_of_eq h))
      ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff y.simplex x.simplex).2 (le_of_eq h.symm))⟩
  exact hasCardinalLT_of_finite _ _ hκ

/-- Let `p : X ⟶ S` be a cocartesian fibration and `g : N(Q) ⟶ S` a diagram on a finite poset.
If the fibres of `p` over the values of `g` outside a lower set `P` are `κ`-filtered, then
restriction of sections of `p` over `g` from `Q` to `P` lifts `κ`-small cones. -/
theorem hasKappaConeLifts_sectionSpaceRestrictTo_nerve {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : IsCocartesianFibration p) {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {P Q : Type u} [PartialOrder P] [PartialOrder Q] [Finite Q] (f : P ↪o Q)
    (hf : IsLowerSet (Set.range f)) (g : nerve Q ⟶ S) {g' : nerve P ⟶ S}
    (hg : orderNerveMap (f : P →o Q) ≫ g = g')
    (hfib : ∀ q ∉ Set.range f, IsKappaFiltered (pullback p (nervePoint q ≫ g)) κ) :
    HasKappaConeLifts (sectionSpaceRestrictTo p (orderNerveMap (f : P →o Q)) hg) κ := by
  generalize hn : (Set.range f)ᶜ.ncard = n
  induction n generalizing Q with
  | zero =>
    have hs : Function.Surjective f := by
      rwa [Set.ncard_eq_zero, Set.compl_empty_iff, Set.range_eq_univ] at hn
    let e := RelIso.ofSurjective f hs
    let k : nerve Q ⟶ nerve P := orderNerveMap (e.symm : Q →o P)
    have h₁ : orderNerveMap (f : P →o Q) ≫ k = 𝟙 _ :=
      orderNerveMap_comp_eq_id _ _ e.symm_apply_apply
    have h₂ : k ≫ orderNerveMap (f : P →o Q) = 𝟙 _ :=
      orderNerveMap_comp_eq_id _ _ e.apply_symm_apply
    have : IsIso (sectionSpaceRestrictTo p (orderNerveMap (f : P →o Q)) hg) :=
      ⟨sectionSpaceRestrictTo p k (by rw [← hg, ← Category.assoc, h₂, Category.id_comp]), by
        rw [sectionSpaceRestrictTo_comp, sectionSpaceRestrictTo_congr p h₂ _ (Category.id_comp _),
          sectionSpaceRestrictTo_id], by
        rw [sectionSpaceRestrictTo_comp, sectionSpaceRestrictTo_congr p h₁ _ (Category.id_comp _),
          sectionSpaceRestrictTo_id]⟩
    exact .of_isIso _
  | succ n ih =>
    obtain ⟨q, hq, hmax⟩ := (Set.toFinite (Set.range f)ᶜ).exists_maximal
      (Set.nonempty_of_ncard_ne_zero (hn ▸ n.succ_ne_zero))
    have hqm : IsMax q := fun x hx ↦ by
      by_cases h : x ∈ Set.range f
      · exact (hq (hf hx h)).elim
      · exact hmax h hx
    let f₁ : P ↪o {x : Q // x ≠ q} :=
      ⟨⟨fun x ↦ ⟨f x, fun h ↦ hq ⟨x, h⟩⟩, fun x y h ↦ f.injective (congrArg Subtype.val h)⟩,
        f.le_iff_le⟩
    have hr (x : {x : Q // x ≠ q}) : x ∈ Set.range f₁ ↔ x.1 ∈ Set.range f :=
      ⟨fun ⟨y, h⟩ ↦ ⟨y, congrArg Subtype.val h⟩, fun ⟨y, h⟩ ↦ ⟨y, Subtype.ext h⟩⟩
    have hc : orderNerveMap (f₁ : P →o _) ≫ orderNerveMap (inclVal (· ≠ q)) =
        orderNerveMap (f : P →o Q) := rfl
    have hg₁ : orderNerveMap (f₁ : P →o _) ≫ orderNerveMap (inclVal (· ≠ q)) ≫ g = g' := by
      rw [← Category.assoc, hc, hg]
    have h₁ := ih (Q := {x : Q // x ≠ q}) f₁
      (fun x y hxy hx ↦ (hr y).2 (hf (show y.1 ≤ x.1 from hxy) ((hr x).1 hx)))
      (orderNerveMap (inclVal (· ≠ q)) ≫ g) hg₁
      (fun x hx ↦ hfib x.1 (fun h ↦ hx ((hr x).2 h))) (by
        have : (Set.range f)ᶜ = insert q (Subtype.val '' (Set.range f₁)ᶜ) := by
          ext x
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_image, hr]
          by_cases h : x = q
          · subst h
            simpa using hq
          · simp [h]
        rw [this, Set.ncard_insert_of_notMem (by simp), Set.ncard_image_of_injective _
          Subtype.val_injective] at hn
        exact Nat.succ_injective hn)
    have po := isPushout_nerve_of_isMax q hqm
    have h₂ : HasKappaConeLifts (sectionSpaceRestrictTo p (orderNerveMap (inclLt q))
        (g := orderNerveMap (inclVal (· ≤ q)) ≫ g) rfl) κ := by
      refine (isRightConeInclusion_inclLt q).hasKappaConeLifts_sectionSpaceRestrictTo hκ
        (isKappaSmall_nerve_of_finite hκ.aleph0_le _) hp rfl fun x hx ↦ ?_
      obtain ⟨⟨x, hxq⟩, rfl⟩ := nervePoint_surjective x
      have hxq' : x = q := by
        by_contra h
        exact hx (nervePoint ⟨x, lt_of_le_of_ne hxq h⟩) rfl
      subst hxq'
      exact hfib x hq
    have h₃ := h₂.of_isPullback (isPullback_sectionSpaceRestrictTo_of_isPushout po p (g := g)
      rfl rfl (by rw [po.w_assoc]) rfl).flip
    have h₄ := h₃.comp h₁
    rw [sectionSpaceRestrictTo_comp p _ _ rfl hg₁] at h₄
    rwa [sectionSpaceRestrictTo_congr p hc _ hg] at h₄

/-! ### Evaluation of sections -/

section

variable {B B' X S : SSet.{u}} (p : X ⟶ S)

/-- Evaluating the point given by a diagram `g` at the vertex `b` gives `g b`. -/
theorem functionSpaceDiagramPoint_comp_evalAtVertex (g : B ⟶ S) (b : B _⦋0⦌) :
    functionSpaceDiagramPoint g ≫ evalAtVertex b S = SSet.const b ≫ g := by
  have h := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint g Δ[0]
  rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[0]),
    Category.id_comp] at h
  rw [comp_evalAtVertex, h, lift_fst_assoc]

/-- Evaluation of the sections of `p` over `g` at a vertex `b`, as a map to the fibre of `p` over
the point `x = g b`. -/
def sectionSpaceEval (g : B ⟶ S) (b : B _⦋0⦌) {x : (Δ[0] : SSet) ⟶ S} (hx : SSet.const b ≫ g = x) :
    sectionSpace p g ⟶ pullback p x :=
  pullback.map _ _ _ _ (evalAtVertex b X) (𝟙 _) (evalAtVertex b S)
    (ihom_map_comp_evalAtVertex b p)
    ((functionSpaceDiagramPoint_comp_evalAtVertex g b).trans (hx.trans (Category.id_comp _).symm))

/-- The evaluation of sections as a map to the total space. -/
@[reassoc]
theorem sectionSpaceEval_fst (g : B ⟶ S) (b : B _⦋0⦌) {x : (Δ[0] : SSet) ⟶ S}
    (hx : SSet.const b ≫ g = x) :
    sectionSpaceEval p g b hx ≫ pullback.fst p x = pullback.fst _ _ ≫ evalAtVertex b X :=
  pullback.lift_fst _ _ _

/-- Evaluation of the section corresponding to a family. -/
theorem comp_sectionSpaceEval_fst (g : B ⟶ S) (b : B _⦋0⦌) {x : (Δ[0] : SSet) ⟶ S}
    (hx : SSet.const b ≫ g = x) {T : SSet.{u}} (s : T ⟶ sectionSpace p g) :
    s ≫ sectionSpaceEval p g b hx ≫ pullback.fst p x =
      lift (SSet.const b) (𝟙 T) ≫ (sectionSpaceHomEquiv p g T s).val := by
  rw [sectionSpaceEval_fst, ← Category.assoc, comp_evalAtVertex]
  rfl

/-- Restriction of sections followed by evaluation. -/
theorem sectionSpaceRestrictTo_eval {g : B ⟶ S} {g' : B' ⟶ S} (k : B' ⟶ B) (h : k ≫ g = g')
    (b : B' _⦋0⦌) {x : (Δ[0] : SSet) ⟶ S} (hx : SSet.const b ≫ g' = x)
    (hx' : SSet.const (k.app _ b) ≫ g = x) :
    sectionSpaceRestrictTo p k h ≫ sectionSpaceEval p g' b hx =
      sectionSpaceEval p g (k.app _ b) hx' := by
  apply pullback.hom_ext
  · rw [Category.assoc, comp_sectionSpaceEval_fst,
      ← Category.id_comp (sectionSpaceRestrictTo p k h),
      sectionSpaceHomEquiv_restrictTo, ← Category.assoc,
      ← Category.id_comp (sectionSpaceEval p g _ hx' ≫ _), comp_sectionSpaceEval_fst]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
    · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Over a terminal base, sections are the points of the fibre. -/
theorem isIso_sectionSpaceEval (hB : IsTerminal B) (g : B ⟶ S) (b : B _⦋0⦌)
    {x : (Δ[0] : SSet) ⟶ S} (hx : SSet.const b ≫ g = x) : IsIso (sectionSpaceEval p g b hx) := by
  let k : pullback p x ⟶ sectionSpace p g := (sectionSpaceHomEquiv p g _).symm
    ⟨snd _ _ ≫ pullback.fst p x, by
      rw [Category.assoc, pullback.condition, ← hx, ← Category.assoc, ← Category.assoc]
      congr 1
      exact hB.hom_ext _ _⟩
  refine ⟨k, ?_, ?_⟩
  · apply sectionSpace_hom_ext
    have h : snd B (sectionSpace p g) ≫ lift (SSet.const b) (𝟙 _) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact hB.hom_ext _ _
      · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
    rw [sectionSpaceHomEquiv_precomp, Equiv.apply_symm_apply, whiskerLeft_snd_assoc,
      ← Category.id_comp (sectionSpaceEval p g b hx ≫ _), comp_sectionSpaceEval_fst,
      ← Category.assoc, h, Category.id_comp]
  · apply pullback.hom_ext
    · rw [Category.assoc, comp_sectionSpaceEval_fst, Equiv.apply_symm_apply, lift_snd_assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A deformation of `B` over the base deforms the sections. -/
private theorem isRightAnodyne_restrict_of_retraction {g : B ⟶ S} {g' : B' ⟶ S} (r : B' ⟶ B)
    (s : B ⟶ B') (hr : r ≫ g = g') (hs : s ≫ g' = g) (hsr : s ≫ r = 𝟙 _)
    (H : B' ⊗ Δ[1] ⟶ B') (h₀ : SSet.ι₀ ≫ H = 𝟙 _) (h₁ : SSet.ι₁ ≫ H = r ≫ s)
    (hH : H ≫ r = fst _ _ ≫ r) : IsRightAnodyne (sectionSpaceRestrictTo p r hr) := by
  let Γ' := sectionSpace p g'
  let u := (sectionSpaceHomEquiv p g' Γ' (𝟙 _)).val
  have hu : u ≫ p = fst _ _ ≫ g' := (sectionSpaceHomEquiv p g' Γ' (𝟙 _)).property
  let m (T : SSet.{u}) : B' ⊗ (T ⊗ Δ[1]) ⟶ (B' ⊗ Δ[1]) ⊗ T := B' ◁ (β_ _ _).hom ≫ (α_ _ _ _).inv
  have hm {T Z : SSet.{u}} (z : B' ⟶ Z) : m T ≫ fst _ _ ≫ fst _ _ ≫ z = fst _ _ ≫ z := by
    simp [m]
  let K : Γ' ⊗ Δ[1] ⟶ Γ' := (sectionSpaceHomEquiv p g' _).symm
    ⟨m Γ' ≫ H ▷ Γ' ≫ u, by
      rw [Category.assoc (m Γ'), Category.assoc (H ▷ Γ'), hu, whiskerRight_fst_assoc, ← hr,
        reassoc_of% hH, hm]⟩
  have : Mono (sectionSpaceRestrictTo p r hr) := by
    refine SplitMono.mono ⟨sectionSpaceRestrictTo p s hs, ?_⟩
    rw [sectionSpaceRestrictTo_comp, sectionSpaceRestrictTo_congr p hsr _ (Category.id_comp _),
      sectionSpaceRestrictTo_id]
  refine (isRightAnodyne_iff_rightAnodyneExtensions _).2
    (LeanFormalizations.Quasicategories.rightAnodyneExtensions_of_deformation
      _ (sectionSpaceRestrictTo p s hs) K (fst _ _) ?_ ?_ ?_)
  · apply sectionSpace_hom_ext
    rw [sectionSpaceHomEquiv_precomp, Equiv.apply_symm_apply]
    have h : B' ◁ SSet.ι₀ ≫ m Γ' = SSet.ι₀ ▷ Γ' := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [m, SSet.comp_const]
      · simp [m]
    rw [reassoc_of% h, ← comp_whiskerRight_assoc, h₀, id_whiskerRight, Category.id_comp]
  · apply sectionSpace_hom_ext
    rw [sectionSpaceHomEquiv_precomp, Equiv.apply_symm_apply, sectionSpaceRestrictTo_comp]
    have h : B' ◁ SSet.ι₁ ≫ m Γ' = SSet.ι₁ ▷ Γ' := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [m, SSet.comp_const]
      · simp [m]
    rw [reassoc_of% h, ← comp_whiskerRight_assoc, h₁,
      ← Category.id_comp (sectionSpaceRestrictTo _ _ _), sectionSpaceHomEquiv_restrictTo]
  · apply sectionSpace_hom_ext
    let R := sectionSpaceRestrictTo p r hr
    have hR : B' ◁ R ≫ u = r ▷ _ ≫ (sectionSpaceHomEquiv p g _ (𝟙 _)).val := by
      rw [← sectionSpaceHomEquiv_restrictTo p r hr, ← sectionSpaceHomEquiv_precomp,
        Category.comp_id, Category.id_comp]
    have h : B' ◁ (R ▷ Δ[1]) ≫ m Γ' = m _ ≫ (B' ⊗ Δ[1]) ◁ R := rfl
    have h' : m (sectionSpace p g) ≫ fst B' Δ[1] ▷ _ = B' ◁ fst _ _ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [m]
    rw [sectionSpaceHomEquiv_precomp, sectionSpaceHomEquiv_precomp, Equiv.apply_symm_apply,
      reassoc_of% h, whisker_exchange_assoc, hR, ← comp_whiskerRight_assoc, hH,
      comp_whiskerRight_assoc, reassoc_of% h', ← Category.id_comp (sectionSpaceRestrictTo _ _ _),
      sectionSpaceHomEquiv_restrictTo]

end

section

variable {X S : SSet.{u}} {A : Type u} [PartialOrder A]

/-- The poset of the elements `a` (first coordinate `0`) and `x` (first coordinate `1`) for all
`x` in `A`, with `(0, a) ≤ (1, x)` for `a ≤ x`. -/
private abbrev AddCopy (a : A) := {x : A × Fin 2 // x.2 = 1 ∨ x.1 = a}

private def copyProj (a : A) : AddCopy a →o A := ⟨fun x ↦ x.1.1, fun _ _ h ↦ h.1⟩

private def copySection (a : A) : A →o AddCopy a :=
  ⟨fun x ↦ ⟨(x, 1), Or.inl rfl⟩, fun _ _ h ↦ ⟨h, le_rfl⟩⟩

private theorem le_copySection {a : A} (x : AddCopy a) : x ≤ copySection a (copyProj a x) :=
  ⟨le_rfl, Fin.le_last _⟩

private def copyPoint (a : A) : PUnit.{u + 1} ↪o AddCopy a where
  toFun _ := ⟨(a, 0), Or.inr rfl⟩
  inj' _ _ _ := rfl
  map_rel_iff' := ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

private theorem isLowerSet_range_copyPoint (a : A) : IsLowerSet (Set.range (copyPoint a)) := by
  rintro _ ⟨⟨y, j⟩, hy⟩ ⟨h₁, h₂⟩ ⟨⟨⟩, rfl⟩
  have hj : j = 0 := Fin.le_zero_iff.1 h₂
  subst hj
  have hya : y = a := hy.resolve_left Fin.zero_ne_one
  subst hya
  exact ⟨⟨⟩, rfl⟩

/-- The deformation of the nerve of `AddCopy a` onto the copy of `A`. -/
private def copyHomotopy (a : A) : nerve (AddCopy a) ⊗ Δ[1] ⟶ nerve (AddCopy a) where
  app n := ↾fun z ↦ Monotone.functor
    (f := fun i ↦ if (stdSimplex.objEquiv z.2).toOrderHom i = 0 then z.1.obj i else
      copySection a (copyProj a (z.1.obj i))) fun i j h ↦ by
        have hz : z.1.obj i ≤ z.1.obj j := leOfHom (z.1.map (homOfLE h))
        dsimp only
        split_ifs with h₁ h₂ h₂
        · exact hz
        · exact (le_copySection _).trans ((copySection a).monotone ((copyProj a).monotone hz))
        · exact (h₁ (Fin.le_zero_iff.1 (h₂ ▸ (stdSimplex.objEquiv z.2).toOrderHom.monotone h))).elim
        · exact (copySection a).monotone ((copyProj a).monotone hz)
  naturality _ _ _ := rfl

private theorem ι₀_copyHomotopy (a : A) : SSet.ι₀ ≫ copyHomotopy a = 𝟙 _ := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro (z : ComposableArrows (AddCopy a) _)
  exact CategoryTheory.Functor.ext (fun i ↦ show (if (0 : Fin 2) = 0 then z.obj i else
    copySection a (copyProj a (z.obj i))) = z.obj i from rfl) fun _ _ _ ↦ Subsingleton.elim _ _

private theorem ι₁_copyHomotopy (a : A) :
    SSet.ι₁ ≫ copyHomotopy a = orderNerveMap (copyProj a) ≫ orderNerveMap (copySection a) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro (z : ComposableArrows (AddCopy a) _)
  exact CategoryTheory.Functor.ext (fun i ↦ show (if (1 : Fin 2) = 0 then z.obj i else
    copySection a (copyProj a (z.obj i))) = copySection a (copyProj a (z.obj i)) from rfl)
    fun _ _ _ ↦ Subsingleton.elim _ _

private theorem copyHomotopy_proj (a : A) :
    copyHomotopy a ≫ orderNerveMap (copyProj a) = fst _ _ ≫ orderNerveMap (copyProj a) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  change copyProj a (if _ then _ else _) = copyProj a _
  split_ifs <;> rfl

variable {p : X ⟶ S} (hp : IsCocartesianFibration p) {κ : Cardinal.{v}} (hκ : κ.IsRegular)
  [S.Quasicategory] [Finite A] (g : nerve A ⟶ S)
  (hfib : ∀ a, IsKappaFiltered (pullback p (nervePoint a ≫ g)) κ)

include hp hκ hfib

/-- The sections of a cocartesian fibration over a diagram on a finite poset form a `κ`-filtered
quasicategory if the fibres over the values of the diagram are `κ`-filtered. -/
theorem isKappaFiltered_sectionSpace_nerve : IsKappaFiltered (sectionSpace p g) κ := by
  let : InnerFibration p :=
    (innerFibration_iff p).2 ((isCocartesianFibration_iff_shared p).1 hp).1
  let f : PEmpty.{u + 1} ↪o A := ⟨⟨PEmpty.elim, fun x ↦ x.elim⟩, fun {x} ↦ x.elim⟩
  have hf : Set.range f = ∅ := Set.range_eq_empty _
  have h := hasKappaConeLifts_sectionSpaceRestrictTo_nerve hp hκ f
    (by rw [hf]; exact isLowerSet_empty) g rfl fun a _ ↦ hfib a
  let g₀ := orderNerveMap (f : PEmpty →o A) ≫ g
  have hu {T Z : SSet.{u}} (x y : nerve PEmpty.{u + 1} ⊗ T ⟶ Z) : x = y := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    exact (z.1.obj 0).elim
  have := quasicategory_sectionSpace_of_innerFibration p g
  refine h.isKappaFiltered ⟨quasicategory_sectionSpace_of_innerFibration p _, hκ, fun K _ x ↦ ?_⟩
  let e : simplicialRightCone K ⟶ sectionSpace p g₀ := (sectionSpaceHomEquiv p g₀ _).symm
    ⟨{ app n := ↾fun z ↦ (z.1.obj 0).elim
       naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun z ↦ (z.1.obj 0).elim }, hu _ _⟩
  exact ⟨e, sectionSpace_hom_ext (hu _ _)⟩

/-- Evaluation of the sections of a cocartesian fibration over a diagram on a finite poset is
cofinal if the fibres over the values of the diagram are `κ`-filtered. -/
theorem isCofinal_sectionSpaceEval_nerve (a : A) :
    IsCofinal (sectionSpaceEval p g (ComposableArrows.mk₀ a) (x := nervePoint a ≫ g) rfl) := by
  let : InnerFibration p :=
    (innerFibration_iff p).2 ((isCocartesianFibration_iff_shared p).1 hp).1
  let r := orderNerveMap (copyProj a)
  let g' := r ≫ g
  let d := orderNerveMap (copyPoint a : PUnit →o AddCopy a)
  have h₁ : IsRightAnodyne (sectionSpaceRestrictTo p r (rfl : r ≫ g = g')) :=
    isRightAnodyne_restrict_of_retraction p r (orderNerveMap (copySection a)) rfl
      (by rw [← Category.assoc, orderNerveMap_comp_eq_id _ _ fun _ ↦ rfl, Category.id_comp])
      (orderNerveMap_comp_eq_id _ _ fun _ ↦ rfl) (copyHomotopy a) (ι₀_copyHomotopy a)
      (ι₁_copyHomotopy a) (copyHomotopy_proj a)
  have h₂ := hasKappaConeLifts_sectionSpaceRestrictTo_nerve hp hκ (copyPoint a)
    (isLowerSet_range_copyPoint a) g' rfl fun x _ ↦ hfib (copyProj a x)
  have : (sectionSpace p g').Quasicategory := quasicategory_sectionSpace_of_innerFibration p _
  have h₃ : IsKappaFiltered (sectionSpace p (d ≫ g')) κ :=
    isKappaFiltered_sectionSpace_nerve hp hκ _ fun x ↦ hfib a
  have hT : IsTerminal (nerve PUnit.{u + 1}) := by
    refine IsTerminal.ofUniqueHom (fun T ↦ SSet.const (ComposableArrows.mk₀ ⟨⟩)) fun T m ↦ ?_
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  have := isIso_sectionSpaceEval p hT (d ≫ g') (ComposableArrows.mk₀ ⟨⟩)
    (x := nervePoint a ≫ g) rfl
  have h := (isCofinal_of_isRightAnodyne h₁).comp
    ((h₂.isCofinal h₃).comp (isCofinal_of_isIso
      (sectionSpaceEval p (d ≫ g') (ComposableArrows.mk₀ ⟨⟩) (x := nervePoint a ≫ g) rfl)))
  have e₁ : sectionSpaceRestrictTo p d rfl ≫ sectionSpaceEval p (d ≫ g')
      (ComposableArrows.mk₀ ⟨⟩) (x := nervePoint a ≫ g) rfl =
        sectionSpaceEval p g' (d.app _ (ComposableArrows.mk₀ ⟨⟩)) rfl :=
    sectionSpaceRestrictTo_eval p d rfl _ rfl rfl
  have e₂ : sectionSpaceRestrictTo p r (rfl : r ≫ g = g') ≫ sectionSpaceEval p g'
      (d.app _ (ComposableArrows.mk₀ ⟨⟩)) (x := nervePoint a ≫ g) rfl =
        sectionSpaceEval p g (r.app _ (d.app _ (ComposableArrows.mk₀ ⟨⟩))) rfl :=
    sectionSpaceRestrictTo_eval p r rfl _ rfl rfl
  have e := (congrArg (sectionSpaceRestrictTo p r (rfl : r ≫ g = g') ≫ ·) e₁).trans e₂
  have h' := cast (congrArg IsCofinal e) h
  exact cast (by congr 1) h'

end

end

end HigherToposTheory
