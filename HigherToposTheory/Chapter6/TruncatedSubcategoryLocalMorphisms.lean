module

public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.PullbackStableArrowClasses
public import HigherToposTheory.Chapter6.ToposFibrations

import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import LeanFormalizations.Quasicategories.RelativeOvercategoryPushouts

/-!
# Truncated-morphism arrow fibrations and locality reduction in `τ≤n Y` (HTT Proposition 6.4.4.7)

Formalizes the unconditional domain-truncation stability, intrinsic morphism-truncation,
pullback-stability, and arrow-fibration pullback-isomorphism results underlying
[HTT Proposition 6.4.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=670)
(April 9, 2017, printed p. 652; Hub `#3994`, tracking `#3940`):

1. **Domain truncation stability** (`isTruncatedObject_source_of_isTruncatedMorphism`,
   `isTruncatedObject_source_of_isTruncatedMorphism_sub_two`): for any quasicategory `C`, `k ≤ n`,
   and `k`-truncated morphism `f : x ⟶ y` with `n`-truncated target `y`, the source `x` is also
   `n`-truncated (in particular for `k = (n : ℤ) - 2`).
2. **Overcategories and intrinsic morphism truncation in `τ≤n C`**:
   - `simplicialOvercategoryFullSubcategoryIso`: for any full subcategory `F = fullSubcategory C P`
     and vertex `y` of `F`, the overcategory `F_{/y}` is literally isomorphic to the full
     subcategory of `C_{/y.val}` spanned by objects whose source vertex lies in `P`.
   - `isTruncatedMorphism_of_fullSubcategory`: for any full subcategory `fullSubcategory C P` of a
     quasicategory `C`, a morphism whose image in `C` is `k`-truncated is `k`-truncated in the
     full subcategory (proved by identifying fixed-source edge-cone fibers strictly across the
     inclusion via `leftJoinExtensionsPostcomp`).
   - `isTruncatedMorphism_truncatedObjects_iff`: for any quasicategory `C` with finite limits and
     any `k n : ℤ`, an arrow in `τ≤n C` is `k`-truncated intrinsically precisely when its
     inclusion into `C` is `k`-truncated.
3. **Pullback stability & Cartesian/right arrow fibrations** (HTT Notation 6.1.3.4):
   - `truncatedArrowClass k C` is pullback-stable in any quasicategory `C`
     (`isPullbackStableArrowClass_truncatedArrowClass`), giving the Cartesian fibration
     `arrowClassTarget (truncatedArrowClass k C)` (`isCartesianFibration_truncatedArrowClassTarget`)
     and the right fibration `arrowClassPullbackTarget (truncatedArrowClass k C)`
     (`isRightFibration_truncatedArrowClassPullbackTarget`).
4. **Literal arrow-fibration pullback isomorphisms over `τ≤n C`**:
   - For any quasicategory `C` with finite limits and any `k ≤ n` (in particular `k = (n : ℤ) - 2`),
     `truncatedArrowClassPullbackIso` gives a literal simplicial-set isomorphism
     `O_{τ≤n C}^{(k)} ≅ O_C^{(k)} ×_C τ≤n C` commuting strictly with both projections, and
     `truncatedArrowClassCartPullbackIso` restricts it to a literal isomorphism
     `O_{τ≤n C}^{(k),cart} ≅ O_C^{(k),cart} ×_C τ≤n C` of right fibrations over `τ≤n C`.
   - `truncatedArrowClassFiberIso` and `truncatedArrowClassCartFiberIso` identify the fibers over
     every `v ∈ τ≤n C` with the corresponding fibers in `C`, and `IsInfinityTopos` specializations
     apply directly to every `∞`-topos `Y` and `n : ℕ`.

Scope boundary: this module proves the unconditional truncation-stability, arrow-fibration
pullback-isomorphism, and fiber-identification core of HTT Proposition 6.4.4.7 on `origin/main`;
full colimit-descent locality of `(n - 2)`-truncated morphisms in `τ≤n Y` depends additionally
on locality in `Y` (`6.2.3.14` / `6.2.3.17`) and connective-slice descent (`7.2.1.13`), which
are tracked separately.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse arrowEndpoint
  arrowEndpoint_postcomp toKanHomotopyCategory)
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.TruncatedSubcategoryLocalMorphisms

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Domain truncation stability and intrinsic morphism truncation -/

/-- If `f : x ⟶ y` is a `k`-truncated morphism in a quasicategory `C` with `k ≤ n` and `y` is
`n`-truncated, then `x` is also `n`-truncated. -/
theorem isTruncatedObject_source_of_isTruncatedMorphism
    {C : SSet.{u}} [C.Quasicategory] {k n : ℤ} (hkn : k ≤ n)
    {x y : C _⦋0⦌} (hy : IsTruncatedObject n y) {f : SSet.Edge x y}
    (hf : IsTruncatedMorphism k f) : IsTruncatedObject n x :=
  (isTruncatedObject_source_iff_isTruncatedMorphism hy f).2 (hf.mono hkn)

/-- Specialization of domain truncation stability to `(n - 2)`-truncated morphisms into an
`n`-truncated object (HTT Proposition 6.4.4.7). -/
theorem isTruncatedObject_source_of_isTruncatedMorphism_sub_two
    {C : SSet.{u}} [C.Quasicategory] (n : ℕ) {x y : C _⦋0⦌}
    (hy : IsTruncatedObject (n : ℤ) y) {f : SSet.Edge x y}
    (hf : IsTruncatedMorphism ((n : ℤ) - 2) f) : IsTruncatedObject (n : ℤ) x :=
  isTruncatedObject_source_of_isTruncatedMorphism (by omega : (n : ℤ) - 2 ≤ (n : ℤ)) hy hf

/-- The vertex property on `C_{/y.val}` selecting objects whose source vertex lies in `P`. -/
abbrev overcategorySourceProperty {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (y : (fullSubcategory C P : SSet.{u}) _⦋0⦌) :
    ObjectProperty (simplicialOvercategory (SSet.const y.val : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory :=
  fun v ↦ P (HomotopyCategory.mk
    ((simplicialOvercategoryProjection (SSet.const y.val : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌)
      (HomotopyCategory.objEquiv v)))

private theorem const_comp_fullSubcategory_ι {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (y : (fullSubcategory C P : SSet.{u}) _⦋0⦌) :
    (SSet.const y : (Δ[0] : SSet.{u}) ⟶ fullSubcategory C P) ≫ (fullSubcategory C P).ι =
      SSet.const y.val := by
  rw [SSet.const_comp]
  rfl

private theorem simplicialJoinBifunctor_map_id_id (A B : SSet.{u}) :
    simplicialJoinBifunctor.map (Prod.mkHom (𝟙 A) (𝟙 B)) = 𝟙 (simplicialJoin A B) :=
  simplicialJoinBifunctor.map_id (A, B)

private theorem simplicialOvercategory_change_range_le {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (y : (fullSubcategory C P : SSet.{u}) _⦋0⦌) :
    Subcomplex.range
      (simplicialOvercategoryChange (SSet.const y : (Δ[0] : SSet.{u}) ⟶ fullSubcategory C P)
        (𝟙 Δ[0]) (fullSubcategory C P).ι (const_comp_fullSubcategory_ι P y)) ≤
      fullSubcategory (simplicialOvercategory (SSet.const y.val : (Δ[0] : SSet.{u}) ⟶ C))
        (overcategorySourceProperty P y) := by
  apply range_le_fullSubcategory_of_vertices
  intro v
  have hProj :
      (simplicialOvercategoryProjection (SSet.const y.val : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌)
        ((simplicialOvercategoryChange (SSet.const y : (Δ[0] : SSet.{u}) ⟶ fullSubcategory C P)
          (𝟙 Δ[0]) (fullSubcategory C P).ι (const_comp_fullSubcategory_ι P y)).app (op ⦋0⦌) v) =
        ((simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ fullSubcategory C P)).app
          (op ⦋0⦌) v).val := by
    let pF : (Δ[0] : SSet.{u}) ⟶ fullSubcategory C P := SSet.const y
    let pC : (Δ[0] : SSet.{u}) ⟶ C := SSet.const y.val
    let ch := simplicialOvercategoryChange pF (𝟙 Δ[0]) (fullSubcategory C P).ι
      (const_comp_fullSubcategory_ι P y)
    have hEq := simplicialOvercategoryHomEquiv_change pF (𝟙 Δ[0]) (fullSubcategory C P).ι
      (const_comp_fullSubcategory_ι P y) (SSet.yonedaEquiv.symm v)
    rw [show ch.app (op ⦋0⦌) v = SSet.yonedaEquiv (SSet.yonedaEquiv.symm v ≫ ch) by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]]
    rw [← SSet.yonedaEquiv_comp, simplicialOvercategoryProjection_homEquiv, hEq,
      simplicialJoinBifunctor_map_id_id, Category.id_comp, ← Category.assoc,
      ← simplicialOvercategoryProjection_homEquiv pF (SSet.yonedaEquiv.symm v),
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  change P (HomotopyCategory.mk
    ((simplicialOvercategoryProjection (SSet.const y.val : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌)
      ((simplicialOvercategoryChange (SSet.const y : (Δ[0] : SSet.{u}) ⟶ fullSubcategory C P)
        (𝟙 Δ[0]) (fullSubcategory C P).ι (const_comp_fullSubcategory_ι P y)).app (op ⦋0⦌) v)))
  rw [hProj]
  exact (mem_fullSubcategory_obj_zero P _).1
    ((simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ fullSubcategory C P)).app
      (op ⦋0⦌) v).property

/-- For any full subcategory `F = fullSubcategory C P` and vertex `y` of `F`, the overcategory
`F_{/y}` is literally isomorphic to the full subcategory of `C_{/y.val}` spanned by objects
whose source vertex lies in `P`. -/
def simplicialOvercategoryFullSubcategoryIso {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (y : (fullSubcategory C P : SSet.{u}) _⦋0⦌) :
    simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ fullSubcategory C P) ≅
      (fullSubcategory (simplicialOvercategory (SSet.const y.val : (Δ[0] : SSet.{u}) ⟶ C))
        (overcategorySourceProperty P y) : SSet.{u}) := by
  let pF : (Δ[0] : SSet.{u}) ⟶ fullSubcategory C P := SSet.const y
  let pC : (Δ[0] : SSet.{u}) ⟶ C := SSet.const y.val
  let ch : simplicialOvercategory pF ⟶ simplicialOvercategory pC :=
    simplicialOvercategoryChange pF (𝟙 Δ[0]) (fullSubcategory C P).ι
      (const_comp_fullSubcategory_ι P y)
  let Q := overcategorySourceProperty P y
  let toSub : simplicialOvercategory pF ⟶ (fullSubcategory (simplicialOvercategory pC) Q : SSet.{u}) :=
    Subcomplex.lift ch (simplicialOvercategory_change_range_le P y)
  have hSubRange :
      Subcomplex.range ((simplicialOvercategoryHomEquiv pC
          (fullSubcategory (simplicialOvercategory pC) Q : SSet.{u})
          (fullSubcategory (simplicialOvercategory pC) Q).ι).val) ≤
        fullSubcategory C P := by
    let σ := (simplicialOvercategoryHomEquiv pC
      (fullSubcategory (simplicialOvercategory pC) Q : SSet.{u})
      (fullSubcategory (simplicialOvercategory pC) Q).ι).val
    apply range_le_fullSubcategory_of_vertices P σ
    intro v
    rcases simplicialJoin_vertex_mem_range _ _ v with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have hProj := simplicialOvercategoryProjection_homEquiv pC
        (fullSubcategory (simplicialOvercategory pC) Q).ι
      have hv : σ.app (op ⦋0⦌) ((simplicialJoinInl _ _).app (op ⦋0⦌) a) =
          (simplicialOvercategoryProjection pC).app (op ⦋0⦌) a.val := by
        have := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
          (NatTrans.congr_app hProj (op ⦋0⦌)) a
        exact this.symm
      rw [hv]
      exact (mem_fullSubcategory_obj_zero Q a.val).1 a.property
    · have hInr := (simplicialOvercategoryHomEquiv pC
        (fullSubcategory (simplicialOvercategory pC) Q : SSet.{u})
        (fullSubcategory (simplicialOvercategory pC) Q).ι).property
      have hv : σ.app (op ⦋0⦌) ((simplicialJoinInr _ _).app (op ⦋0⦌) b) = y.val := by
        have := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
          (NatTrans.congr_app hInr (op ⦋0⦌)) b
        change σ.app (op ⦋0⦌) ((simplicialJoinInr _ _).app (op ⦋0⦌) b) = pC.app (op ⦋0⦌) b at this
        rw [this]
        change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y.val = y.val
        rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from by ext t; fin_cases t; rfl,
          op_id, CategoryTheory.Functor.map_id]
        rfl
      rw [hv]
      exact (mem_fullSubcategory_obj_zero P y.val).1 y.property
  let liftedJoin :
      simplicialJoin (fullSubcategory (simplicialOvercategory pC) Q : SSet.{u}) Δ[0] ⟶
        fullSubcategory C P :=
    Subcomplex.lift _ hSubRange
  have hLiftedInr : simplicialJoinInr _ Δ[0] ≫ liftedJoin = pF := by
    apply (cancel_mono (fullSubcategory C P).ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    exact (simplicialOvercategoryHomEquiv pC _ _).property
  let fromSub :
      (fullSubcategory (simplicialOvercategory pC) Q : SSet.{u}) ⟶ simplicialOvercategory pF :=
    (simplicialOvercategoryHomEquiv pF _).symm ⟨liftedJoin, hLiftedInr⟩
  have hch_mono : Mono ch := by
    refine ⟨fun {Z} f g hfg ↦ ?_⟩
    apply (simplicialOvercategoryHomEquiv pF Z).injective
    apply Subtype.ext
    apply (cancel_mono (fullSubcategory C P).ι).1
    have h1 := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv pC Z z).val) hfg
    rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_change,
      simplicialJoinBifunctor_map_id_id, Category.id_comp, Category.id_comp] at h1
    exact h1
  refine
    { hom := toSub
      inv := fromSub
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_mono ch).1
    rw [Category.id_comp, Category.assoc]
    have hBack : fromSub ≫ ch = (fullSubcategory (simplicialOvercategory pC) Q).ι := by
      apply (simplicialOvercategoryHomEquiv pC _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_change, simplicialJoinBifunctor_map_id_id, Category.id_comp]
      have hFrom : (simplicialOvercategoryHomEquiv pF _ fromSub).val = liftedJoin :=
        congrArg Subtype.val ((simplicialOvercategoryHomEquiv pF _).apply_symm_apply _)
      rw [hFrom]
      exact Subcomplex.lift_ι _ hSubRange
    rw [hBack]
    exact Subcomplex.lift_ι ch _
  · apply (cancel_mono (fullSubcategory (simplicialOvercategory pC) Q).ι).1
    rw [Category.id_comp, Category.assoc, Subcomplex.lift_ι]
    apply (simplicialOvercategoryHomEquiv pC _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_change, simplicialJoinBifunctor_map_id_id, Category.id_comp]
    have hFrom : (simplicialOvercategoryHomEquiv pF _ fromSub).val = liftedJoin :=
      congrArg Subtype.val ((simplicialOvercategoryHomEquiv pF _).apply_symm_apply _)
    rw [hFrom]
    exact Subcomplex.lift_ι _ hSubRange

private def coneFiberPostcomp {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {K : SSet.{u}}
    (q : K ⟶ fullSubcategory C P) (z : (fullSubcategory C P : SSet.{u}) _⦋0⦌) :
    pullback (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection q)
        (SSet.const z : (Δ[0] : SSet.{u}) ⟶ fullSubcategory C P) ⟶
      pullback (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection
          (q ≫ (fullSubcategory C P).ι))
        (SSet.const z.val : (Δ[0] : SSet.{u}) ⟶ C) :=
  pullback.lift
    (pullback.fst _ _ ≫
      LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp q (fullSubcategory C P).ι)
    (pullback.snd _ _)
    (by
      rw [Category.assoc,
        LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp_projection,
        pullback.condition_assoc, const_comp_fullSubcategory_ι])

private theorem isIso_coneFiberPostcomp {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {K : SSet.{u}}
    (q : K ⟶ fullSubcategory C P) (z : (fullSubcategory C P : SSet.{u}) _⦋0⦌) :
    IsIso (coneFiberPostcomp P q z) := by
  let F : SSet.{u} := (fullSubcategory C P : SSet.{u})
  let ι : F ⟶ C := (fullSubcategory C P).ι
  let pF := LeanFormalizations.Quasicategories.leftJoinExtensionsProjection q
  let pC := LeanFormalizations.Quasicategories.leftJoinExtensionsProjection (q ≫ ι)
  have hApp : ∀ d, Function.Bijective ((coneFiberPostcomp P q z).app d) := by
    intro d
    constructor
    · intro a b hab
      apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        apply (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv q d.unop).injective
        apply Subtype.ext
        apply (cancel_mono ι).1
        have h1 := congrArg (fun t ↦ (pullback.fst pC (SSet.const z.val)).app d t) hab
        have hFst : ∀ t,
            (pullback.fst pC (SSet.const z.val)).app d ((coneFiberPostcomp P q z).app d t) =
              (LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp q ι).app d
                ((pullback.fst pF (SSet.const z)).app d t) := fun t ↦
          ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
            (NatTrans.congr_app (pullback.lift_fst _ _ _) d) t
        rw [hFst, hFst] at h1
        exact congrArg (fun u ↦
          (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv (q ≫ ι) d.unop u).val)
          h1
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have h2 := congrArg (fun t ↦ (pullback.snd pC (SSet.const z.val)).app d t) hab
        have hSnd : ∀ t,
            (pullback.snd pC (SSet.const z.val)).app d ((coneFiberPostcomp P q z).app d t) =
              (pullback.snd pF (SSet.const z)).app d t := fun t ↦
          ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
            (NatTrans.congr_app (pullback.lift_snd _ _ _) d) t
        rwa [hSnd, hSnd] at h2
    · intro b
      let b₁ := (pullback.fst pC (SSet.const z.val)).app d b
      let b₂ := (pullback.snd pC (SSet.const z.val)).app d b
      let σ : simplicialJoin (SSet.stdSimplex.obj d.unop) K ⟶ C :=
        (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv (q ≫ ι) d.unop b₁).val
      have hCond : pC.app d b₁ = (SSet.const z.val : (Δ[0] : SSet.{u}) ⟶ C).app d b₂ :=
        ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
          (NatTrans.congr_app (pullback.condition (f := pC) (g := SSet.const z.val)) d) b
      have hRange : Subcomplex.range σ ≤ fullSubcategory C P := by
        apply range_le_fullSubcategory_of_vertices P σ
        intro v
        rcases simplicialJoin_vertex_mem_range _ _ v with ⟨u, rfl⟩ | ⟨w, rfl⟩
        · have hInl : (simplicialJoinInl (SSet.stdSimplex.obj d.unop) K ≫ σ).app (op ⦋0⦌) u =
              z.val := by
            have h1 : simplicialJoinInl (SSet.stdSimplex.obj d.unop) K ≫ σ =
                SSet.yonedaEquiv.symm (pC.app d b₁) := by
              apply SSet.yonedaEquiv.injective
              rw [Equiv.apply_symm_apply]
              rfl
            rw [h1, hCond]
            have h2 := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
              (NatTrans.congr_app
                (show SSet.yonedaEquiv.symm ((SSet.const z.val : (Δ[0] : SSet.{u}) ⟶ C).app d b₂) =
                  SSet.yonedaEquiv.symm b₂ ≫ SSet.const z.val from
                    (SSet.yonedaEquiv_symm_comp _ _).symm)
                (op ⦋0⦌)) u
            rw [h2]
            change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z.val = z.val
            rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from by ext t; fin_cases t; rfl,
              op_id, CategoryTheory.Functor.map_id]
            rfl
          change P (HomotopyCategory.mk
            ((simplicialJoinInl (SSet.stdSimplex.obj d.unop) K ≫ σ).app (op ⦋0⦌) u))
          rw [hInl]
          exact (mem_fullSubcategory_obj_zero P z.val).1 z.property
        · have hInr := (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
            (q ≫ ι) d.unop b₁).property
          change P (HomotopyCategory.mk
            ((LeanFormalizations.Quasicategories.simplicialJoinInr (SSet.stdSimplex.obj d.unop) K ≫
              σ).app (op ⦋0⦌) w))
          dsimp only [σ]
          rw [hInr]
          exact (mem_fullSubcategory_obj_zero P _).1 (q.app (op ⦋0⦌) w).property
      let σF : simplicialJoin (SSet.stdSimplex.obj d.unop) K ⟶ F := Subcomplex.lift σ hRange
      have hInrF : simplicialJoinInr (SSet.stdSimplex.obj d.unop) K ≫ σF = q := by
        apply (cancel_mono ι).1
        rw [Category.assoc, Subcomplex.lift_ι]
        exact (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
          (q ≫ ι) d.unop b₁).property
      let a₁ : (LeanFormalizations.Quasicategories.leftJoinExtensions q).obj d :=
        (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv q d.unop).symm
          ⟨σF, hInrF⟩
      have hPostA₁ :
          (LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp q ι).app d a₁ = b₁ := by
        apply (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv (q ≫ ι) d.unop).injective
        apply Subtype.ext
        exact Subcomplex.lift_ι σ hRange
      have hSq : SSet.yonedaEquiv.symm a₁ ≫ pF = SSet.yonedaEquiv.symm b₂ ≫ SSet.const z := by
        apply (cancel_mono ι).1
        rw [Category.assoc, Category.assoc, const_comp_fullSubcategory_ι,
          ← LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp_projection q ι,
          ← Category.assoc, SSet.yonedaEquiv_symm_comp, hPostA₁,
          SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hCond]
      let a := SSet.yonedaEquiv
        (pullback.lift (SSet.yonedaEquiv.symm a₁) (SSet.yonedaEquiv.symm b₂) hSq)
      refine ⟨a, ?_⟩
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp]
      dsimp only [a]
      rw [Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · dsimp only [coneFiberPostcomp]
        rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
          SSet.yonedaEquiv_symm_comp, hPostA₁, ← SSet.yonedaEquiv_symm_comp]
      · dsimp only [coneFiberPostcomp]
        rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← SSet.yonedaEquiv_symm_comp]
  have : ∀ d, IsIso ((coneFiberPostcomp P q z).app d) := fun d ↦
    (CategoryTheory.isIso_iff_bijective _).2 (hApp d)
  exact NatIso.isIso_of_isIso_app _

private def homotopyRefl {A B : SSet.{u}} (f : A ⟶ B) : SSet.Homotopy f f where
  h := fst A Δ[1] ≫ f
  h₀ := by rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp]; rfl
  h₁ := by rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp]; rfl
  rel := by
    rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
    exact congrArg (fst _ Δ[1] ≫ ·) (Subcomplex.isInitialBot.hom_ext _ _)

private theorem hasSimplicialHomotopyInverse_of_comp_right {A B C : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex] {f : A ⟶ B} {g : B ⟶ C}
    (hg : HasSimplicialHomotopyInverse g) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse f := by
  have : IsIso (toKanHomotopyCategory.map g) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan g).2 hg
  have : IsIso (toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map g) := by
    rw [← Functor.map_comp]
    exact (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hfg
  exact (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan f).1
    (IsIso.of_isIso_comp_right (toKanHomotopyCategory.map f) (toKanHomotopyCategory.map g))

private theorem isTruncatedKanMap_edgePostcompose_iff_target {C : SSet.{u}} [C.Quasicategory]
    (k : ℤ) (z : C _⦋0⦌) {x y : C _⦋0⦌} (f : SSet.Edge x y) :
    IsTruncatedKanMap k (edgePostcompose z f) ↔
      IsTruncatedKanMap k
        (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget z f) := by
  have : (LeanFormalizations.Quasicategories.rightMappingSpace z x).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z x
  have : (LeanFormalizations.Quasicategories.rightMappingSpace z y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z y
  have hRF : IsRightFibration
      (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget z f) :=
    (isRightFibration_iff_rightFibrations _).2
      (LeanFormalizations.Quasicategories.rightFibrations_rightMappingSpaceOverEdgeToTarget z f)
  have : HomotopicalAlgebra.Fibration
      (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget z f) :=
    fibration_of_isRightFibration_of_kanComplex _ hRF
  have : (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdge z f).KanComplex :=
    HomotopicalAlgebra.isFibrant_of_fibration
      (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget z f)
  have hTriv : trivialKanFibrations
      (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToSource z f) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact LeanFormalizations.Quasicategories.rlp_rightMappingSpaceOverEdgeToSource z f
  have hSrcWeq : HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToSource z f) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hTriv))
  have hSec : HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeSection z f) :=
    hasSimplicialHomotopyInverse_of_comp_right hSrcWeq (by
      rw [LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeSection_comp]
      exact hasSimplicialHomotopyInverse_of_isIso _)
  have hEq : edgePostcompose z f ≫ 𝟙 _ =
      LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeSection z f ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget z f := by
    rw [Category.comp_id]; rfl
  exact isTruncatedKanMap_iff_of_homotopySquare hSec
    (hasSimplicialHomotopyInverse_of_isIso (𝟙 _))
    ⟨by rw [hEq]; exact homotopyRefl _⟩ k

/-- A morphism in a full subcategory `fullSubcategory C P` is `k`-truncated whenever its image in
the ambient quasicategory `C` is `k`-truncated. -/
theorem isTruncatedMorphism_of_fullSubcategory {C : SSet.{u}} [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory} {k : ℤ}
    {x y : (fullSubcategory C P : SSet.{u}) _⦋0⦌} (f : SSet.Edge x y)
    (hf : IsTruncatedMorphism k (f.map (fullSubcategory C P).ι)) :
    IsTruncatedMorphism k f := by
  let : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  let F : SSet.{u} := (fullSubcategory C P : SSet.{u})
  let ι : F ⟶ C := (fullSubcategory C P).ι
  intro z
  have : (LeanFormalizations.Quasicategories.rightMappingSpace z y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z y
  have : (LeanFormalizations.Quasicategories.rightMappingSpace (ι.app (op ⦋0⦌) z)
      (ι.app (op ⦋0⦌) y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have hRFF : IsRightFibration
      (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget z f) :=
    (isRightFibration_iff_rightFibrations _).2
      (LeanFormalizations.Quasicategories.rightFibrations_rightMappingSpaceOverEdgeToTarget z f)
  have : HomotopicalAlgebra.Fibration
      (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget z f) :=
    fibration_of_isRightFibration_of_kanComplex _ hRFF
  have : (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdge z f).KanComplex :=
    HomotopicalAlgebra.isFibrant_of_fibration
      (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget z f)
  have hRFC : IsRightFibration
      (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget
        (ι.app (op ⦋0⦌) z) (f.map ι)) :=
    (isRightFibration_iff_rightFibrations _).2
      (LeanFormalizations.Quasicategories.rightFibrations_rightMappingSpaceOverEdgeToTarget _ _)
  have : HomotopicalAlgebra.Fibration
      (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget
        (ι.app (op ⦋0⦌) z) (f.map ι)) :=
    fibration_of_isRightFibration_of_kanComplex _ hRFC
  have : (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdge
      (ι.app (op ⦋0⦌) z) (f.map ι)).KanComplex :=
    HomotopicalAlgebra.isFibrant_of_fibration
      (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget
        (ι.app (op ⦋0⦌) z) (f.map ι))
  rw [isTruncatedKanMap_edgePostcompose_iff_target k z f]
  have hfTgt : IsTruncatedKanMap k
      (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget
        (ι.app (op ⦋0⦌) z) (f.map ι)) :=
    (isTruncatedKanMap_edgePostcompose_iff_target k (ι.app (op ⦋0⦌) z) (f.map ι)).1
      (hf (ι.app (op ⦋0⦌) z))
  let q : (Δ[1] : SSet.{u}) ⟶ F := SSet.yonedaEquiv.symm f.edge
  let q' : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm (f.map ι).edge
  have hq : q ≫ ι = q' := (SSet.yonedaEquiv_symm_comp f.edge ι).symm
  have hδF : stdSimplex.δ (0 : Fin 2) ≫ q = SSet.const y :=
    f.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y)
  have hδC : stdSimplex.δ (0 : Fin 2) ≫ q' = SSet.const (ι.app (op ⦋0⦌) y) :=
    (f.map ι).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero (ι.app (op ⦋0⦌) y))
  let trQ :
      pullback (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection (q ≫ ι))
          (SSet.const z.val : (Δ[0] : SSet.{u}) ⟶ C) ≅
        LeanFormalizations.Quasicategories.rightMappingSpaceOverEdge (ι.app (op ⦋0⦌) z) (f.map ι) :=
    eqToIso (congrArg (fun r ↦
      pullback (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection r)
        (SSet.const z.val : (Δ[0] : SSet.{u}) ⟶ C)) hq)
  let trY :
      pullback (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection
          ((SSet.const y : (Δ[0] : SSet.{u}) ⟶ F) ≫ ι))
          (SSet.const z.val : (Δ[0] : SSet.{u}) ⟶ C) ≅
        LeanFormalizations.Quasicategories.rightMappingSpace (ι.app (op ⦋0⦌) z) (ι.app (op ⦋0⦌) y) :=
    eqToIso (congrArg (fun r ↦
      pullback (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection r)
        (SSet.const z.val : (Δ[0] : SSet.{u}) ⟶ C)) (const_comp_fullSubcategory_ι P y))
  let a : LeanFormalizations.Quasicategories.rightMappingSpaceOverEdge z f ⟶
      LeanFormalizations.Quasicategories.rightMappingSpaceOverEdge (ι.app (op ⦋0⦌) z) (f.map ι) :=
    coneFiberPostcomp P q z ≫ trQ.hom
  let b : LeanFormalizations.Quasicategories.rightMappingSpace z y ⟶
      LeanFormalizations.Quasicategories.rightMappingSpace (ι.app (op ⦋0⦌) z) (ι.app (op ⦋0⦌) y) :=
    coneFiberPostcomp P (SSet.const y : (Δ[0] : SSet.{u}) ⟶ F) z ≫ trY.hom
  have : IsIso (coneFiberPostcomp P q z) := isIso_coneFiberPostcomp P q z
  have : IsIso (coneFiberPostcomp P (SSet.const y : (Δ[0] : SSet.{u}) ⟶ F) z) :=
    isIso_coneFiberPostcomp P (SSet.const y : (Δ[0] : SSet.{u}) ⟶ F) z
  have : IsIso a := inferInstance
  have : IsIso b := inferInstance
  have hComm :
      LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget z f ≫ b =
        a ≫ LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget
          (ι.app (op ⦋0⦌) z) (f.map ι) := by
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo,
      LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo]
    have hAux : ∀ {r₁ : (Δ[1] : SSet.{u}) ⟶ C} {r₀ : (Δ[0] : SSet.{u}) ⟶ C}
        (hr₁ : q ≫ ι = r₁) (hr₀ : (SSet.const y : (Δ[0] : SSet.{u}) ⟶ F) ≫ ι = r₀)
        (hδ : stdSimplex.δ (0 : Fin 2) ≫ r₁ = r₀),
        LeanFormalizations.Quasicategories.coneFiberRestrictTo (stdSimplex.δ (0 : Fin 2)) hδF z ≫
            coneFiberPostcomp P (SSet.const y : (Δ[0] : SSet.{u}) ⟶ F) z ≫
            (eqToIso (congrArg (fun r ↦
              pullback (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection r)
                (SSet.const z.val : (Δ[0] : SSet.{u}) ⟶ C)) hr₀)).hom =
          (coneFiberPostcomp P q z ≫
            (eqToIso (congrArg (fun r ↦
              pullback (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection r)
                (SSet.const z.val : (Δ[0] : SSet.{u}) ⟶ C)) hr₁)).hom) ≫
            LeanFormalizations.Quasicategories.coneFiberRestrictTo (stdSimplex.δ (0 : Fin 2)) hδ z.val := by
      rintro _ _ rfl rfl hδ
      dsimp only [eqToIso_refl, Iso.refl_hom, coneFiberPostcomp]
      rw [Category.comp_id, Category.comp_id]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
          LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst, Category.assoc,
          Category.assoc, LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst,
          pullback.lift_fst_assoc]
        exact congrArg (pullback.fst _ _ ≫ ·)
          (LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo_postcomp
            (stdSimplex.δ (0 : Fin 2)) hδF ι)
      · rw [Category.assoc, pullback.lift_snd,
          LeanFormalizations.Quasicategories.coneFiberRestrictTo_snd,
          Category.assoc, LeanFormalizations.Quasicategories.coneFiberRestrictTo_snd,
          pullback.lift_snd]
    exact hAux hq (const_comp_fullSubcategory_ι P y) hδC
  exact (isTruncatedKanMap_iff_of_homotopySquare
    (hasSimplicialHomotopyInverse_of_isIso a)
    (hasSimplicialHomotopyInverse_of_isIso b)
    ⟨by rw [hComm]; exact homotopyRefl _⟩ k).2 hfTgt

/-- **Intrinsic morphism truncation in `τ≤n C`.** Let `C` be a quasicategory with finite limits.
An arrow in `τ≤n C` is `k`-truncated intrinsically precisely when its inclusion into `C` is
`k`-truncated. -/
theorem isTruncatedMorphism_truncatedObjects_iff {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {k n : ℤ}
    {x y : (truncatedObjects n C : SSet.{u}) _⦋0⦌} (f : SSet.Edge x y) :
    IsTruncatedMorphism k f ↔ IsTruncatedMorphism k (f.map (truncatedObjects n C).ι) := by
  let : (truncatedObjects n C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  refine ⟨fun hf ↦ ?_, isTruncatedMorphism_of_fullSubcategory f⟩
  exact (isLeftExact_truncatedObjects_ι hC n).isTruncatedMorphism_map
    (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      (admitsFiniteColimits_op_truncatedObjects hC n) K p) k f hf

/-! ### Section 2: Pullback stability and arrow fibrations of `k`-truncated morphisms -/

/-- The class of `k`-truncated arrows `Δ[1] ⟶ C` in a quasicategory `C`. -/
@[expose]
def truncatedArrowClass (k : ℤ) (C : SSet.{u}) [C.Quasicategory] :
    Set ((Δ[1] : SSet.{u}) ⟶ C) :=
  { f | IsTruncatedMorphism k (SSet.Edge.mk' (SSet.yonedaEquiv f)) }

private theorem isTruncatedMorphism_congr_edge {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {a b a' b' : C _⦋0⦌} (e : SSet.Edge a b) (e' : SSet.Edge a' b') (h : e.edge = e'.edge) :
    IsTruncatedMorphism k e ↔ IsTruncatedMorphism k e' := by
  obtain rfl : a = a' := e.src_eq.symm.trans (h ▸ e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans (h ▸ e'.tgt_eq)
  obtain rfl : e = e' := SSet.Edge.ext h
  rfl

private theorem yonedaEquiv_δ_comp_eq_app {Y : SSet.{u}} (F : (Δ[1] : SSet.{u}) ⟶ Y) (i : Fin 2) :
    SSet.yonedaEquiv (stdSimplex.δ i ≫ F) =
      F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.rev i)) := by
  rw [SSet.yonedaEquiv_comp]
  congr 1
  apply stdSimplex.obj₀Equiv.injective
  fin_cases i <;> rfl

/-- `k`-truncated morphisms form a pullback-stable arrow class in every quasicategory `C`
(HTT Remark 5.5.6.12 / Notation 6.1.3.4). -/
theorem isPullbackStableArrowClass_truncatedArrowClass (k : ℤ) (C : SSet.{u}) [C.Quasicategory] :
    IsPullbackStableArrowClass (truncatedArrowClass k C) := by
  intro F hF h0
  have key (i : Fin 2) :
      IsTruncatedMorphism k (SSet.Edge.mk' (SSet.yonedaEquiv
        (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ i ≫ F))))) ↔
      IsTruncatedMorphism k
        (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.rev i)))) := by
    rw [yonedaEquiv_δ_comp_eq_app]
    exact isTruncatedMorphism_congr_edge _ _ (arrowVertexEdge_edge_eq _).symm
  exact (key 1).2 (IsLimitDiagram.isTruncatedMorphism_of_pullback hF ((key 0).1 h0))

/-- Target evaluation `O_C^{(k)} ⟶ C` on `k`-truncated morphisms is a Cartesian fibration whenever
`C` admits pullbacks. -/
theorem isCartesianFibration_truncatedArrowClassTarget (k : ℤ) (C : SSet.{u}) [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) :
    IsCartesianFibration (arrowClassTarget (truncatedArrowClass k C)) :=
  isCartesianFibration_arrowClassTarget (isPullbackStableArrowClass_truncatedArrowClass k C)
    (fun p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC _ p)

/-- Target evaluation `O_C^{(k),cart} ⟶ C` on `k`-truncated morphisms with pullback-square
morphisms is a right fibration whenever `C` admits pullbacks. -/
theorem isRightFibration_truncatedArrowClassPullbackTarget (k : ℤ) (C : SSet.{u})
    [C.Quasicategory] (hC : AdmitsFiniteColimits C.op) :
    IsRightFibration (arrowClassPullbackTarget (truncatedArrowClass k C)) :=
  isRightFibration_arrowClassPullbackTarget (isPullbackStableArrowClass_truncatedArrowClass k C)
    (fun p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC _ p)

/-! ### Section 3: Literal pullback isomorphisms `O_{τ≤n C}^{(k)} ≅ O_C^{(k)} ×_C τ≤n C` -/

private theorem arrowVertexEquiv_naturality {A B : SSet.{u}} (f : A ⟶ B)
    (v : ((ihom (Δ[1] : SSet.{u})).obj A) _⦋0⦌) :
    arrowVertexEquiv B (((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) v) =
      arrowVertexEquiv A v ≫ f := by
  dsimp only [arrowVertexEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  change uncurry' ((SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) v)) =
    uncurry' ((SSet.unitHomEquiv _).symm v) ≫ f
  have h1 : (SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) v) =
      (SSet.unitHomEquiv _).symm v ≫ (ihom (Δ[1] : SSet.{u})).map f := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change ((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) v =
      ((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌)
        (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm v))
    rw [Equiv.apply_symm_apply]
  rw [h1]
  dsimp only [uncurry']
  rw [Category.assoc, MonoidalClosed.uncurry_natural_right]

private theorem arrowVertexEquiv_eval_one {A : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj A) _⦋0⦌) :
    (arrowVertexEquiv A v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (arrowEndpoint A 1).app (op ⦋0⦌) v := by
  have h1 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ arrowVertexEquiv A v =
      SSet.yonedaEquiv.symm ((arrowEndpoint A 1).app (op ⦋0⦌) v) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp, ← arrowVertexEdge_edge_eq v]
    exact (arrowVertexEdge v).tgt_eq
  have hApp := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
    (NatTrans.congr_app h1 (op ⦋0⦌)) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  have h0 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌)
      (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = stdSimplex.obj₀Equiv.symm 1 := by
    apply stdSimplex.obj₀Equiv.injective
    rfl
  change (arrowVertexEquiv A v).app (op ⦋0⦌)
      ((stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm ((arrowEndpoint A 1).app (op ⦋0⦌) v)) at hApp
  rw [h0, Equiv.apply_symm_apply] at hApp
  exact hApp

private theorem truncatedArrowClassMap_range_le {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {k n : ℤ} :
    letI : (truncatedObjects n C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    Subcomplex.range
      ((arrowClassFullSubcategory (truncatedArrowClass k (truncatedObjects n C : SSet.{u}))).ι ≫
        (ihom (Δ[1] : SSet.{u})).map (truncatedObjects n C).ι) ≤
      arrowClassFullSubcategory (truncatedArrowClass k C) := by
  let : (truncatedObjects n C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  apply range_le_fullSubcategory_of_vertices
  intro v
  change arrowVertexEquiv C (((ihom (Δ[1] : SSet.{u})).map (truncatedObjects n C).ι).app (op ⦋0⦌) v.val) ∈
    truncatedArrowClass k C
  rw [arrowVertexEquiv_naturality]
  have hv : IsTruncatedMorphism k (SSet.Edge.mk' (SSet.yonedaEquiv (arrowVertexEquiv _ v.val))) :=
    (mem_fullSubcategory_obj_zero _ v.val).1 v.property
  have hMap := (isTruncatedMorphism_truncatedObjects_iff hC _).1 hv
  exact (isTruncatedMorphism_congr_edge _ _ (by
    rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp])).1 hMap

/-- **Literal arrow-fibration pullback isomorphism over `τ≤n C`.**
Let `C` be a quasicategory with finite limits and `k ≤ n`. Then the Cartesian fibration
`O_{τ≤n C}^{(k)} ⟶ τ≤n C` of `k`-truncated morphisms in `τ≤n C` is literally isomorphic to the
pullback `O_C^{(k)} ×_C τ≤n C` of the Cartesian fibration `O_C^{(k)} ⟶ C` along the inclusion
`τ≤n C ⟶ C`. -/
def truncatedArrowClassPullbackIso {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {k n : ℤ} (hkn : k ≤ n) :
    letI : (truncatedObjects n C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    (arrowClassFullSubcategory (truncatedArrowClass k (truncatedObjects n C : SSet.{u})) : SSet.{u}) ≅
      pullback (arrowClassTarget (truncatedArrowClass k C)) (truncatedObjects n C).ι := by
  let : (truncatedObjects n C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let X : SSet.{u} := (truncatedObjects n C : SSet.{u})
  let ι : X ⟶ C := (truncatedObjects n C).ι
  let OX := arrowClassFullSubcategory (truncatedArrowClass k X)
  let OC := arrowClassFullSubcategory (truncatedArrowClass k C)
  let toOC : (OX : SSet.{u}) ⟶ (OC : SSet.{u}) :=
    Subcomplex.lift (OX.ι ≫ (ihom (Δ[1] : SSet.{u})).map ι) (truncatedArrowClassMap_range_le hC)
  have hSq : toOC ≫ arrowClassTarget (truncatedArrowClass k C) =
      arrowClassTarget (truncatedArrowClass k X) ≫ ι := by
    change (toOC ≫ OC.ι) ≫ arrowEndpoint C 1 = (OX.ι ≫ arrowEndpoint X 1) ≫ ι
    rw [Subcomplex.lift_ι, Category.assoc, arrowEndpoint_postcomp, Category.assoc]
  let toPb : (OX : SSet.{u}) ⟶ pullback (arrowClassTarget (truncatedArrowClass k C)) ι :=
    pullback.lift toOC (arrowClassTarget (truncatedArrowClass k X)) hSq
  -- Construct the inverse from `P := O_C^{(k)} ×_C τ≤n C` using domain `n`-truncation stability.
  let P := pullback (arrowClassTarget (truncatedArrowClass k C)) ι
  let p₁ : P ⟶ (OC : SSet.{u}) := pullback.fst _ _
  let p₂ : P ⟶ X := pullback.snd _ _
  let M : (Δ[1] : SSet.{u}) ⊗ P ⟶ C := MonoidalClosed.uncurry (p₁ ≫ OC.ι)
  have hMRange : Subcomplex.range M ≤ truncatedObjects n C := by
    apply range_le_fullSubcategory_of_vertices (truncatedObjectProperty n C) M
    rintro ⟨t, v⟩
    have hvC : IsTruncatedMorphism k (SSet.Edge.mk' (SSet.yonedaEquiv (arrowVertexEquiv C (p₁.app (op ⦋0⦌) v).val))) :=
      (mem_fullSubcategory_obj_zero _ (p₁.app (op ⦋0⦌) v).val).1 (p₁.app (op ⦋0⦌) v).property
    have hTgt : (arrowVertexEquiv C (p₁.app (op ⦋0⦌) v).val).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        (p₂.app (op ⦋0⦌) v).val := by
      rw [arrowVertexEquiv_eval_one]
      have hw := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
        (NatTrans.congr_app (pullback.condition (f := arrowClassTarget (truncatedArrowClass k C)) (g := ι))
          (op ⦋0⦌)) v
      exact hw
    have hMval : M.app (op ⦋0⦌) (t, v) = (arrowVertexEquiv C (p₁.app (op ⦋0⦌) v).val).app (op ⦋0⦌) t := by
      have hSlice : (ρ_ (Δ[1] : SSet.{u})).inv ≫ (Δ[1] ◁ (SSet.unitHomEquiv P).symm v) ≫ M =
          arrowVertexEquiv C (p₁.app (op ⦋0⦌) v).val := by
        dsimp only [M, arrowVertexEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, uncurry']
        rw [← MonoidalClosed.uncurry_natural_left]
        congr 2
        apply (SSet.unitHomEquiv _).injective
        rw [Equiv.apply_symm_apply]
        change (p₁ ≫ OC.ι).app (op ⦋0⦌) (SSet.unitHomEquiv P ((SSet.unitHomEquiv P).symm v)) = _
        rw [Equiv.apply_symm_apply]
        rfl
      have hApp := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
        (NatTrans.congr_app hSlice (op ⦋0⦌)) t
      have hvUnit : ((SSet.unitHomEquiv P).symm v).app (op ⦋0⦌) PUnit.unit = v :=
        (SSet.unitHomEquiv P).apply_symm_apply v
      change M.app (op ⦋0⦌) (t, ((SSet.unitHomEquiv P).symm v).app (op ⦋0⦌) PUnit.unit) = _ at hApp
      rwa [hvUnit] at hApp
    rw [hMval]
    have ht : t = stdSimplex.obj₀Equiv.symm 0 ∨ t = stdSimplex.obj₀Equiv.symm 1 := by
      rcases Fin.eq_zero_or_eq_succ (stdSimplex.obj₀Equiv t) with h0 | ⟨j, hj⟩
      · left
        exact stdSimplex.obj₀Equiv.{u}.injective
          (h0.trans (stdSimplex.obj₀Equiv.{u}.apply_symm_apply (0 : Fin 2)).symm)
      · right
        fin_cases j
        exact stdSimplex.obj₀Equiv.{u}.injective
          (hj.trans (stdSimplex.obj₀Equiv.{u}.apply_symm_apply (1 : Fin 2)).symm)
    rcases ht with rfl | rfl
    · have hTgtTrunc : IsTruncatedObject n
          (C.δ 0 (SSet.yonedaEquiv (arrowVertexEquiv C (p₁.app (op ⦋0⦌) v).val))) := by
        have hδ0 : C.δ 0 (SSet.yonedaEquiv (arrowVertexEquiv C (p₁.app (op ⦋0⦌) v).val)) =
            (arrowVertexEquiv C (p₁.app (op ⦋0⦌) v).val).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
          rw [← stdSimplex.yonedaEquiv_δ_comp]
          change (arrowVertexEquiv C (p₁.app (op ⦋0⦌) v).val).app (op ⦋0⦌)
            ((stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌)
              (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = _
          congr 1
          apply stdSimplex.obj₀Equiv.injective
          rfl
        rw [hδ0, hTgt]
        exact isTruncatedObject_val (p₂.app (op ⦋0⦌) v)
      have hSrcTrunc : IsTruncatedObject n
          (C.δ 1 (SSet.yonedaEquiv (arrowVertexEquiv C (p₁.app (op ⦋0⦌) v).val))) :=
        isTruncatedObject_source_of_isTruncatedMorphism hkn hTgtTrunc hvC
      have hδ1 : C.δ 1 (SSet.yonedaEquiv (arrowVertexEquiv C (p₁.app (op ⦋0⦌) v).val)) =
          (arrowVertexEquiv C (p₁.app (op ⦋0⦌) v).val).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        change (arrowVertexEquiv C (p₁.app (op ⦋0⦌) v).val).app (op ⦋0⦌)
          ((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌)
            (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = _
        congr 1
        apply stdSimplex.obj₀Equiv.injective
        rfl
      rwa [← hδ1]
    · rw [hTgt]
      exact isTruncatedObject_val (p₂.app (op ⦋0⦌) v)
  let N : P ⟶ (ihom (Δ[1] : SSet.{u})).obj X := MonoidalClosed.curry (Subcomplex.lift M hMRange)
  have hN_map : N ≫ (ihom (Δ[1] : SSet.{u})).map ι = p₁ ≫ OC.ι := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Subcomplex.lift_ι]
  have hNRange : Subcomplex.range N ≤ OX := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    change IsTruncatedMorphism k (SSet.Edge.mk' (SSet.yonedaEquiv (arrowVertexEquiv X (N.app (op ⦋0⦌) v))))
    apply (isTruncatedMorphism_truncatedObjects_iff hC _).2
    refine (isTruncatedMorphism_congr_edge _
      (SSet.Edge.mk' (SSet.yonedaEquiv (arrowVertexEquiv C (p₁.app (op ⦋0⦌) v).val))) ?_).2
      ((mem_fullSubcategory_obj_zero _ (p₁.app (op ⦋0⦌) v).val).1 (p₁.app (op ⦋0⦌) v).property)
    rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge, ← SSet.yonedaEquiv_comp,
      ← arrowVertexEquiv_naturality]
    have hApp := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (NatTrans.congr_app hN_map (op ⦋0⦌)) v
    exact congrArg (fun z ↦ SSet.yonedaEquiv (arrowVertexEquiv C z)) hApp
  let fromPb : P ⟶ (OX : SSet.{u}) := Subcomplex.lift N hNRange
  have hIhomMono : Mono ((ihom (Δ[1] : SSet.{u})).map ι) := by
    have : Mono ι := inferInstance
    infer_instance
  refine
    { hom := toPb
      inv := fromPb
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_mono OX.ι).1
    apply (cancel_mono ((ihom (Δ[1] : SSet.{u})).map ι)).1
    rw [Category.id_comp, Category.assoc, Category.assoc, ← Category.assoc fromPb OX.ι,
      Subcomplex.lift_ι, hN_map, ← Category.assoc, pullback.lift_fst, Subcomplex.lift_ι]
  · apply pullback.hom_ext
    · apply (cancel_mono OC.ι).1
      rw [Category.id_comp, Category.assoc, Category.assoc, ← Category.assoc toPb,
        pullback.lift_fst, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, hN_map]
    · apply (cancel_mono ι).1
      rw [Category.id_comp, Category.assoc, Category.assoc, ← Category.assoc toPb,
        pullback.lift_snd,
        show arrowClassTarget (truncatedArrowClass k X) ≫ ι =
          OX.ι ≫ (ihom (Δ[1] : SSet.{u})).map ι ≫ arrowEndpoint C 1 by
          change (OX.ι ≫ arrowEndpoint X 1) ≫ ι = _
          rw [Category.assoc, arrowEndpoint_postcomp],
        ← Category.assoc, ← Category.assoc, Subcomplex.lift_ι, hN_map, Category.assoc]
      exact pullback.condition

@[reassoc]
theorem truncatedArrowClassPullbackIso_hom_snd {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {k n : ℤ} (hkn : k ≤ n) :
    letI : (truncatedObjects n C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    (truncatedArrowClassPullbackIso hC hkn).hom ≫
        pullback.snd (arrowClassTarget (truncatedArrowClass k C)) (truncatedObjects n C).ι =
      arrowClassTarget (truncatedArrowClass k (truncatedObjects n C : SSet.{u})) := by
  dsimp only [truncatedArrowClassPullbackIso]
  exact pullback.lift_snd _ _ _

@[reassoc]
theorem truncatedArrowClassPullbackIso_hom_fst_ι {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {k n : ℤ} (hkn : k ≤ n) :
    letI : (truncatedObjects n C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    (truncatedArrowClassPullbackIso hC hkn).hom ≫
        pullback.fst (arrowClassTarget (truncatedArrowClass k C)) (truncatedObjects n C).ι ≫
        (arrowClassFullSubcategory (truncatedArrowClass k C)).ι =
      (arrowClassFullSubcategory (truncatedArrowClass k (truncatedObjects n C : SSet.{u}))).ι ≫
        (ihom (Δ[1] : SSet.{u})).map (truncatedObjects n C).ι := by
  let : (truncatedObjects n C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  dsimp only [truncatedArrowClassPullbackIso]
  rw [← Category.assoc, pullback.lift_fst, Subcomplex.lift_ι]

private theorem arrowCoherentSquare_postcomp {A B : SSet.{u}} (f : A ⟶ B)
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A) :
    arrowCoherentSquare (e ≫ (ihom (Δ[1] : SSet.{u})).map f) = arrowCoherentSquare e ≫ f := by
  simp only [arrowCoherentSquare_eq, MonoidalClosed.uncurry_natural_right, Category.assoc]

/-- **Literal pullback-subcategory isomorphism over `τ≤n C`.**
For any quasicategory `C` with finite limits and `k ≤ n`, restricting `truncatedArrowClassPullbackIso`
to Cartesian edges (pullback squares) yields a literal isomorphism of right fibrations
`O_{τ≤n C}^{(k),cart} ≅ O_C^{(k),cart} ×_C τ≤n C` over `τ≤n C`. -/
def truncatedArrowClassCartPullbackIso {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {k n : ℤ} (hkn : k ≤ n) :
    letI : (truncatedObjects n C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    (arrowClassPullbackSubcategory (truncatedArrowClass k (truncatedObjects n C : SSet.{u})) : SSet.{u}) ≅
      pullback (arrowClassPullbackTarget (truncatedArrowClass k C)) (truncatedObjects n C).ι := by
  let : (truncatedObjects n C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let X : SSet.{u} := (truncatedObjects n C : SSet.{u})
  let ι : X ⟶ C := (truncatedObjects n C).ι
  let OX := arrowClassFullSubcategory (truncatedArrowClass k X)
  let OC := arrowClassFullSubcategory (truncatedArrowClass k C)
  let CX := arrowClassPullbackSubcategory (truncatedArrowClass k X)
  let CC := arrowClassPullbackSubcategory (truncatedArrowClass k C)
  let e := truncatedArrowClassPullbackIso hC hkn
  let hSX := isPullbackStableArrowClass_truncatedArrowClass k X
  let hSC := isPullbackStableArrowClass_truncatedArrowClass k C
  have hLimX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c :=
    fun p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      (admitsFiniteColimits_op_truncatedObjects hC n) _ p
  have hLimC : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c :=
    fun p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC _ p
  -- Check that `e.hom ≫ fst` preserves and reflects membership in the pullback subcategories.
  have hMemIff (m : ℕ) (s : (OX : SSet.{u}) _⦋m⦌) :
      s ∈ CX.obj (op ⦋m⦌) ↔
        ((e.hom ≫ pullback.fst _ _).app (op ⦋m⦌) s) ∈ CC.obj (op ⦋m⦌) := by
    rw [mem_arrowClassPullbackSubcategory_iff hSX hLimX,
      mem_arrowClassPullbackSubcategory_iff hSC hLimC]
    refine forall_congr' fun a ↦ ?_
    have hEq :
        a ≫ SSet.yonedaEquiv.symm ((e.hom ≫ pullback.fst _ _).app (op ⦋m⦌) s) ≫ OC.ι =
          (a ≫ SSet.yonedaEquiv.symm s ≫ OX.ι) ≫ (ihom (Δ[1] : SSet.{u})).map ι := by
      rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, Category.assoc,
        truncatedArrowClassPullbackIso_hom_fst_ι hC hkn]
      simp only [Category.assoc]
      rfl
    rw [hEq, arrowCoherentSquare_postcomp]
    exact ⟨fun h ↦ h.comp_truncatedObjects_ι hC, fun h ↦ h.isLimitDiagram_truncatedObjects⟩
  have hToCCRange : Subcomplex.range (CX.ι ≫ e.hom ≫ pullback.fst _ _) ≤ CC := by
    intro d _ hs
    rcases hs with ⟨s, rfl⟩
    exact (hMemIff d.unop.len s.val).1 s.property
  let toCC : (CX : SSet.{u}) ⟶ (CC : SSet.{u}) := Subcomplex.lift _ hToCCRange
  have hSq : toCC ≫ arrowClassPullbackTarget (truncatedArrowClass k C) =
      arrowClassPullbackTarget (truncatedArrowClass k X) ≫ ι := by
    change (toCC ≫ CC.ι) ≫ arrowClassTarget (truncatedArrowClass k C) =
      (CX.ι ≫ arrowClassTarget (truncatedArrowClass k X)) ≫ ι
    rw [Subcomplex.lift_ι, Category.assoc, Category.assoc, pullback.condition,
      ← Category.assoc, Category.assoc CX.ι, truncatedArrowClassPullbackIso_hom_snd_assoc hC hkn]
    rfl
  let toPb : (CX : SSet.{u}) ⟶ pullback (arrowClassPullbackTarget (truncatedArrowClass k C)) ι :=
    pullback.lift toCC (arrowClassPullbackTarget (truncatedArrowClass k X)) hSq
  let Q := pullback (arrowClassPullbackTarget (truncatedArrowClass k C)) ι
  let liftToFull : Q ⟶ pullback (arrowClassTarget (truncatedArrowClass k C)) ι :=
    pullback.lift (pullback.fst _ _ ≫ CC.ι) (pullback.snd _ _) (by
      rw [Category.assoc]
      exact pullback.condition)
  have hFromRange : Subcomplex.range (liftToFull ≫ e.inv) ≤ CX := by
    intro d _ hs
    rcases hs with ⟨q, rfl⟩
    apply (hMemIff d.unop.len _).2
    have hComp : (liftToFull ≫ e.inv ≫ e.hom ≫ pullback.fst _ _).app d q =
        ((pullback.fst _ _ : Q ⟶ (CC : SSet.{u})).app d q).val := by
      rw [← Category.assoc e.inv e.hom, e.inv_hom_id, Category.id_comp, pullback.lift_fst]
      rfl
    change (liftToFull ≫ e.inv ≫ e.hom ≫ pullback.fst _ _).app d q ∈ CC.obj d
    rw [hComp]
    exact ((pullback.fst _ _ : Q ⟶ (CC : SSet.{u})).app d q).property
  let fromPb : Q ⟶ (CX : SSet.{u}) := Subcomplex.lift _ hFromRange
  refine
    { hom := toPb
      inv := fromPb
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_mono CX.ι).1
    apply (cancel_mono e.hom).1
    rw [Category.id_comp, Category.assoc, Category.assoc, ← Category.assoc fromPb CX.ι,
      Subcomplex.lift_ι, Category.assoc, e.inv_hom_id, Category.comp_id]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Subcomplex.lift_ι,
        Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc,
        truncatedArrowClassPullbackIso_hom_snd hC hkn]
      rfl
  · apply pullback.hom_ext
    · apply (cancel_mono CC.ι).1
      rw [Category.id_comp, Category.assoc, Category.assoc, ← Category.assoc toPb,
        pullback.lift_fst, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
        Category.assoc, ← Category.assoc e.inv e.hom, e.inv_hom_id, Category.id_comp,
        pullback.lift_fst]
    · rw [Category.id_comp, Category.assoc, pullback.lift_snd]
      change (fromPb ≫ CX.ι) ≫ arrowClassTarget (truncatedArrowClass k X) = pullback.snd _ _
      rw [Subcomplex.lift_ι, ← truncatedArrowClassPullbackIso_hom_snd hC hkn,
        Category.assoc, ← Category.assoc e.inv e.hom, e.inv_hom_id, Category.id_comp,
        pullback.lift_snd]

@[reassoc]
theorem truncatedArrowClassCartPullbackIso_hom_snd {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {k n : ℤ} (hkn : k ≤ n) :
    letI : (truncatedObjects n C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    (truncatedArrowClassCartPullbackIso hC hkn).hom ≫
        pullback.snd (arrowClassPullbackTarget (truncatedArrowClass k C)) (truncatedObjects n C).ι =
      arrowClassPullbackTarget (truncatedArrowClass k (truncatedObjects n C : SSet.{u})) := by
  dsimp only [truncatedArrowClassCartPullbackIso]
  exact pullback.lift_snd _ _ _

/-- Fiber identification over every `v ∈ τ≤n C`: the fiber of `O_{τ≤n C}^{(k)} ⟶ τ≤n C` over `v`
is literally isomorphic to the fiber of `O_C^{(k)} ⟶ C` over `v.val`. -/
def truncatedArrowClassFiberIso {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {k n : ℤ} (hkn : k ≤ n)
    (v : (truncatedObjects n C : SSet.{u}) _⦋0⦌) :
    letI : (truncatedObjects n C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    pullback (arrowClassTarget (truncatedArrowClass k (truncatedObjects n C : SSet.{u})))
        (SSet.const v : (Δ[0] : SSet.{u}) ⟶ (truncatedObjects n C : SSet.{u})) ≅
      pullback (arrowClassTarget (truncatedArrowClass k C))
        (SSet.const v.val : (Δ[0] : SSet.{u}) ⟶ C) := by
  let : (truncatedObjects n C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let e := truncatedArrowClassPullbackIso hC hkn
  have hConst : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ (truncatedObjects n C : SSet.{u})) ≫
      (truncatedObjects n C).ι = SSet.const v.val :=
    const_comp_fullSubcategory_ι (truncatedObjectProperty n C) v
  let toFiber :
      pullback (arrowClassTarget (truncatedArrowClass k (truncatedObjects n C : SSet.{u})))
          (SSet.const v : (Δ[0] : SSet.{u}) ⟶ (truncatedObjects n C : SSet.{u})) ⟶
        pullback (arrowClassTarget (truncatedArrowClass k C))
          (SSet.const v.val : (Δ[0] : SSet.{u}) ⟶ C) :=
    pullback.lift
      (pullback.fst (arrowClassTarget (truncatedArrowClass k (truncatedObjects n C : SSet.{u})))
        (SSet.const v) ≫ e.hom ≫ pullback.fst _ _)
      (pullback.snd _ _)
      (by
        rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc e.hom,
          show e.hom ≫ pullback.snd _ _ = arrowClassTarget _ from
            truncatedArrowClassPullbackIso_hom_snd hC hkn,
          pullback.condition_assoc, hConst])
  let fromFiber :
      pullback (arrowClassTarget (truncatedArrowClass k C))
          (SSet.const v.val : (Δ[0] : SSet.{u}) ⟶ C) ⟶
        pullback (arrowClassTarget (truncatedArrowClass k (truncatedObjects n C : SSet.{u})))
          (SSet.const v : (Δ[0] : SSet.{u}) ⟶ (truncatedObjects n C : SSet.{u})) :=
    pullback.lift
      (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ SSet.const v)
        (by rw [Category.assoc, hConst]; exact pullback.condition) ≫ e.inv)
      (pullback.snd _ _)
      (by
        rw [Category.assoc, ← truncatedArrowClassPullbackIso_hom_snd hC hkn,
          ← Category.assoc e.inv e.hom, e.inv_hom_id, Category.id_comp, pullback.lift_snd])
  refine
    { hom := toFiber
      inv := fromFiber
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply pullback.hom_ext
    · apply (cancel_mono e.hom).1
      rw [Category.id_comp, Category.assoc, Category.assoc, ← Category.assoc fromFiber,
        show fromFiber ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _,
        Category.assoc, e.inv_hom_id, Category.comp_id]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst,
          show toFiber ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _, Category.assoc]
      · rw [Category.assoc, pullback.lift_snd,
          show toFiber ≫ pullback.snd _ _ ≫ SSet.const v = pullback.snd _ _ ≫ SSet.const v by
            rw [← Category.assoc, pullback.lift_snd],
          Category.assoc,
          show e.hom ≫ pullback.snd _ _ = arrowClassTarget _ from
            truncatedArrowClassPullbackIso_hom_snd hC hkn]
        exact pullback.condition.symm
    · rw [Category.id_comp, Category.assoc,
        show fromFiber ≫ pullback.snd _ _ = pullback.snd _ _ from pullback.lift_snd _ _ _,
        show toFiber ≫ pullback.snd _ _ = pullback.snd _ _ from pullback.lift_snd _ _ _]
  · apply pullback.hom_ext
    · rw [Category.id_comp, Category.assoc,
        show toFiber ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _,
        ← Category.assoc fromFiber,
        show fromFiber ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _,
        Category.assoc, ← Category.assoc e.inv e.hom, e.inv_hom_id, Category.id_comp,
        pullback.lift_fst]
    · rw [Category.id_comp, Category.assoc,
        show toFiber ≫ pullback.snd _ _ = pullback.snd _ _ from pullback.lift_snd _ _ _,
        show fromFiber ≫ pullback.snd _ _ = pullback.snd _ _ from pullback.lift_snd _ _ _]

/-- Fiber identification for the right fibration `O_{τ≤n C}^{(k),cart} ⟶ τ≤n C`: over every
`v ∈ τ≤n C`, its fiber is literally isomorphic to the fiber of `O_C^{(k),cart} ⟶ C` over
`v.val`. -/
def truncatedArrowClassCartFiberIso {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {k n : ℤ} (hkn : k ≤ n)
    (v : (truncatedObjects n C : SSet.{u}) _⦋0⦌) :
    letI : (truncatedObjects n C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    pullback (arrowClassPullbackTarget (truncatedArrowClass k (truncatedObjects n C : SSet.{u})))
        (SSet.const v : (Δ[0] : SSet.{u}) ⟶ (truncatedObjects n C : SSet.{u})) ≅
      pullback (arrowClassPullbackTarget (truncatedArrowClass k C))
        (SSet.const v.val : (Δ[0] : SSet.{u}) ⟶ C) := by
  let : (truncatedObjects n C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let e := truncatedArrowClassCartPullbackIso hC hkn
  have hConst : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ (truncatedObjects n C : SSet.{u})) ≫
      (truncatedObjects n C).ι = SSet.const v.val :=
    const_comp_fullSubcategory_ι (truncatedObjectProperty n C) v
  let toFiber :
      pullback (arrowClassPullbackTarget (truncatedArrowClass k (truncatedObjects n C : SSet.{u})))
          (SSet.const v : (Δ[0] : SSet.{u}) ⟶ (truncatedObjects n C : SSet.{u})) ⟶
        pullback (arrowClassPullbackTarget (truncatedArrowClass k C))
          (SSet.const v.val : (Δ[0] : SSet.{u}) ⟶ C) :=
    pullback.lift
      (pullback.fst (arrowClassPullbackTarget (truncatedArrowClass k (truncatedObjects n C : SSet.{u})))
        (SSet.const v) ≫ e.hom ≫ pullback.fst _ _)
      (pullback.snd _ _)
      (by
        rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc e.hom,
          show e.hom ≫ pullback.snd _ _ = arrowClassPullbackTarget _ from
            truncatedArrowClassCartPullbackIso_hom_snd hC hkn,
          pullback.condition_assoc, hConst])
  let fromFiber :
      pullback (arrowClassPullbackTarget (truncatedArrowClass k C))
          (SSet.const v.val : (Δ[0] : SSet.{u}) ⟶ C) ⟶
        pullback (arrowClassPullbackTarget (truncatedArrowClass k (truncatedObjects n C : SSet.{u})))
          (SSet.const v : (Δ[0] : SSet.{u}) ⟶ (truncatedObjects n C : SSet.{u})) :=
    pullback.lift
      (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ SSet.const v)
        (by rw [Category.assoc, hConst]; exact pullback.condition) ≫ e.inv)
      (pullback.snd _ _)
      (by
        rw [Category.assoc, ← truncatedArrowClassCartPullbackIso_hom_snd hC hkn,
          ← Category.assoc e.inv e.hom, e.inv_hom_id, Category.id_comp, pullback.lift_snd])
  refine
    { hom := toFiber
      inv := fromFiber
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply pullback.hom_ext
    · apply (cancel_mono e.hom).1
      rw [Category.id_comp, Category.assoc, Category.assoc, ← Category.assoc fromFiber,
        show fromFiber ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _,
        Category.assoc, e.inv_hom_id, Category.comp_id]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst,
          show toFiber ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _, Category.assoc]
      · rw [Category.assoc, pullback.lift_snd,
          show toFiber ≫ pullback.snd _ _ ≫ SSet.const v = pullback.snd _ _ ≫ SSet.const v by
            rw [← Category.assoc, pullback.lift_snd],
          Category.assoc,
          show e.hom ≫ pullback.snd _ _ = arrowClassPullbackTarget _ from
            truncatedArrowClassCartPullbackIso_hom_snd hC hkn]
        exact pullback.condition.symm
    · rw [Category.id_comp, Category.assoc,
        show fromFiber ≫ pullback.snd _ _ = pullback.snd _ _ from pullback.lift_snd _ _ _,
        show toFiber ≫ pullback.snd _ _ = pullback.snd _ _ from pullback.lift_snd _ _ _]
  · apply pullback.hom_ext
    · rw [Category.id_comp, Category.assoc,
        show toFiber ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _,
        ← Category.assoc fromFiber,
        show fromFiber ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _,
        Category.assoc, ← Category.assoc e.inv e.hom, e.inv_hom_id, Category.id_comp,
        pullback.lift_fst]
    · rw [Category.id_comp, Category.assoc,
        show toFiber ≫ pullback.snd _ _ = pullback.snd _ _ from pullback.lift_snd _ _ _,
        show fromFiber ≫ pullback.snd _ _ = pullback.snd _ _ from pullback.lift_snd _ _ _]

/-! ### Section 4: Specializations to `k = (n : ℤ) - 2` and `∞`-topoi (HTT Proposition 6.4.4.7) -/

/-- For any quasicategory `C` with finite limits and any `n : ℕ`, the Cartesian fibration of
`(n - 2)`-truncated morphisms in `τ≤n C` is literally the pullback of the Cartesian fibration of
`(n - 2)`-truncated morphisms in `C`. -/
@[expose]
def truncatedArrowClassPullbackIso_sub_two {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (n : ℕ) :
    letI : (truncatedObjects (n : ℤ) C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    (arrowClassFullSubcategory
        (truncatedArrowClass ((n : ℤ) - 2) (truncatedObjects (n : ℤ) C : SSet.{u})) : SSet.{u}) ≅
      pullback (arrowClassTarget (truncatedArrowClass ((n : ℤ) - 2) C))
        (truncatedObjects (n : ℤ) C).ι :=
  truncatedArrowClassPullbackIso hC (by omega : (n : ℤ) - 2 ≤ (n : ℤ))

/-- For any quasicategory `C` with finite limits and any `n : ℕ`, the right fibration of
`(n - 2)`-truncated morphisms and pullback squares in `τ≤n C` is literally the pullback of that
in `C`. -/
@[expose]
def truncatedArrowClassCartPullbackIso_sub_two {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (n : ℕ) :
    letI : (truncatedObjects (n : ℤ) C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    (arrowClassPullbackSubcategory
        (truncatedArrowClass ((n : ℤ) - 2) (truncatedObjects (n : ℤ) C : SSet.{u})) : SSet.{u}) ≅
      pullback (arrowClassPullbackTarget (truncatedArrowClass ((n : ℤ) - 2) C))
        (truncatedObjects (n : ℤ) C).ι :=
  truncatedArrowClassCartPullbackIso hC (by omega : (n : ℤ) - 2 ≤ (n : ℤ))

/-- In every `∞`-topos `Y` and every `n : ℕ`, the `(n - 2)`-truncated arrow fibration on `τ≤n Y`
is a Cartesian fibration literally isomorphic to `O_Y^{(n-2)} ×_Y τ≤n Y`, and its pullback-square
subfibration is a right fibration literally isomorphic to `O_Y^{(n-2),cart} ×_Y τ≤n Y`. -/
theorem IsInfinityTopos.truncatedArrowClass_sub_two_pullback
    {Y : SSet.{max (u + 1) v}} (hY : IsInfinityTopos.{u, v} Y) (n : ℕ) :
    letI : Y.Quasicategory := hY.quasicategory
    letI : (truncatedObjects (n : ℤ) Y : SSet.{max (u + 1) v}).Quasicategory :=
      fullSubcategory_quasicategory _
    IsCartesianFibration
        (arrowClassTarget
          (truncatedArrowClass ((n : ℤ) - 2) (truncatedObjects (n : ℤ) Y : SSet.{max (u + 1) v}))) ∧
      IsRightFibration
        (arrowClassPullbackTarget
          (truncatedArrowClass ((n : ℤ) - 2) (truncatedObjects (n : ℤ) Y : SSet.{max (u + 1) v}))) ∧
      Nonempty
        ((arrowClassFullSubcategory
            (truncatedArrowClass ((n : ℤ) - 2) (truncatedObjects (n : ℤ) Y : SSet.{max (u + 1) v})) :
            SSet.{max (u + 1) v}) ≅
          pullback (arrowClassTarget (truncatedArrowClass ((n : ℤ) - 2) Y))
            (truncatedObjects (n : ℤ) Y).ι) ∧
      Nonempty
        ((arrowClassPullbackSubcategory
            (truncatedArrowClass ((n : ℤ) - 2) (truncatedObjects (n : ℤ) Y : SSet.{max (u + 1) v})) :
            SSet.{max (u + 1) v}) ≅
          pullback (arrowClassPullbackTarget (truncatedArrowClass ((n : ℤ) - 2) Y))
            (truncatedObjects (n : ℤ) Y).ι) := by
  let : Y.Quasicategory := hY.quasicategory
  let : (truncatedObjects (n : ℤ) Y : SSet.{max (u + 1) v}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hLimY : AdmitsFiniteColimits Y.op := hY.admitsFiniteColimits_op
  have hLimX : AdmitsFiniteColimits (truncatedObjects (n : ℤ) Y : SSet.{max (u + 1) v}).op :=
    admitsFiniteColimits_op_truncatedObjects hLimY (n : ℤ)
  exact ⟨isCartesianFibration_truncatedArrowClassTarget ((n : ℤ) - 2) _ hLimX,
    isRightFibration_truncatedArrowClassPullbackTarget ((n : ℤ) - 2) _ hLimX,
    ⟨truncatedArrowClassPullbackIso_sub_two hLimY n⟩,
    ⟨truncatedArrowClassCartPullbackIso_sub_two hLimY n⟩⟩

end

end HigherToposTheory.TruncatedSubcategoryLocalMorphisms
