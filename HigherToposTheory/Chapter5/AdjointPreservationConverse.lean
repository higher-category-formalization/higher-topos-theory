module

public import HigherToposTheory.Chapter5.AdjointColimitPreservation
public import HigherToposTheory.Chapter5.PresentablePosets
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
public import HigherToposTheory.Chapter6.LiteralAccessibility
public import Mathlib.SetTheory.Ordinal.Basic

import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import Mathlib.SetTheory.Ordinal.Family

/-!
# Converses to adjoint limit/colimit preservation and set-theoretic hypotheses

Context for [HTT Remark 5.2.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=368) (April 9,
2017, printed p. 350) and [HTT Remark 5.5.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=478)
(printed p. 460).

HTT Proposition 5.2.3.5 (`IsQuasicategoryLeftAdjoint.isColimitDiagram_comp`,
`IsQuasicategoryLeftAdjoint.isLimitDiagram_comp`) shows that left adjoints preserve all colimits and
right adjoints preserve all limits. Remark 5.2.3.6 notes that under appropriate set-theoretic
hypotheses (presentability, Corollary 5.5.2.9) one can establish a converse.

## Main results

1. **Colimit-preservation converse for presentable ∞-categories**
   (`exists_rightAdjoint_iff_preservesSmallColimits_of_isPresentable`,
   `exists_rightAdjoint_iff_preservesSmallColimits_of_isIndAccessible`): combining Proposition
   5.2.3.5 with `ElementaryToposCartesianClosed.exists_rightAdjoint_of_isPresentable`, a functor
   `F : X ⟶ Y` from a presentable quasicategory `X : SSet.{u + 1}` to a locally `u`-small
   quasicategory `Y : SSet.{u + 1}` admits a right adjoint if and only if it preserves `u`-small
   colimits.
2. **Full bidirectional converse for presentable posets**
   (`isQuasicategoryLeftAdjoint_nerveMap_iff_galoisConnection`,
   `exists_rightAdjoint_nerve_iff_preservesSmallColimits`,
   `exists_leftAdjoint_nerve_iff_preservesSmallLimits`): for nerves of small complete lattices
   (the presentable small posets of HTT Remark 5.5.2.5), both the right-adjoint and left-adjoint
   converses hold unconditionally.
3. **Necessity of set-theoretic hypotheses** (`isLocallySmallQuasicategory_nerve_partialOrder`,
   `admitsSmallColimits_nerve_ordinal`, `not_exists_rightAdjoint_nerve_ordinal_toTerminal`,
   `admitsSmallLimits_nerve_ordinalDual`, `not_exists_leftAdjoint_nerve_ordinalDual_toTerminal`):
   the nerve of `Ordinal.{u}` is a locally `u`-small quasicategory admitting all `u`-small colimits,
   and its unique functor to the presentable terminal ∞-category `Δ[0]` preserves all colimits of
   every simplicial shape, yet admits no right adjoint. Dually, `nerve (Ordinal.{u}ᵒᵈ)` is locally
   `u`-small and admits all `u`-small limits, and its unique functor to `Δ[0]` preserves all limits
   of every shape, yet admits no left adjoint.
4. **Non-presentable ∞-categories** (`not_isPresentableQuasicategory_nerve_ordinal`,
   `not_isPresentableQuasicategory_nerve_nat`): concrete witnesses that neither local smallness plus
   small cocompleteness (`nerve (Ordinal.{u})`) nor smallness plus accessibility
   (`nerve (ULift.{u + 1} (ULift.{u} ℕ))`) implies presentability, illustrating the restriction noted
   in HTT Remark 5.5.1.5.
-/

public section

open CategoryTheory Limits Opposite Order SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory.AdjointPreservationConverse

noncomputable section

/-! ### Section 1: Colimit-preservation converse on presentable ∞-categories -/

/-- **HTT Remark 5.2.3.6 (colimit-preservation converse).** For a presentable quasicategory
`X : SSet.{u + 1}` and a locally `u`-small quasicategory `Y : SSet.{u + 1}`, a functor
`F : X ⟶ Y` admits a right adjoint if and only if it preserves all `u`-small colimits. -/
theorem exists_rightAdjoint_iff_preservesSmallColimits_of_isPresentable
    {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (hY : IsLocallySmallQuasicategory.{u, u + 1} Y)
    (F : X ⟶ Y) :
    (∃ G : Y ⟶ X, IsQuasicategoryLeftAdjoint F G) ↔
      PresheafAmbient.PreservesSmallColimits.{u} F :=
  ⟨fun ⟨_, hAdj⟩ _ _ q hq ↦ hAdj.isColimitDiagram_comp q hq,
    fun hF ↦ ElementaryToposCartesianClosed.exists_rightAdjoint_of_isPresentable hX hY hF⟩

/-- **HTT Remark 5.2.3.6 (colimit-preservation converse, Definition 5.5.0.1 form).** Same
equivalence stated with `IsIndAccessible ∧ AdmitsSmallColimits` for both `X` and `Y`. -/
theorem exists_rightAdjoint_iff_preservesSmallColimits_of_isIndAccessible
    {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (hX : IsIndAccessible.{u} X ∧ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} X)
    (hY : IsIndAccessible.{u} Y ∧ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} Y)
    (F : X ⟶ Y) :
    (∃ G : Y ⟶ X, IsQuasicategoryLeftAdjoint F G) ↔
      PresheafAmbient.PreservesSmallColimits.{u} F :=
  exists_rightAdjoint_iff_preservesSmallColimits_of_isPresentable
    (isPresentableQuasicategory_iff_isIndAccessible.2 hX)
    (isPresentableQuasicategory_iff_isIndAccessible.2 hY).1.1 F

/-! ### Section 2: Full bidirectional converse for presentable posets -/

private def nerveObj {A : Type v} [PartialOrder A] (a : A) : (nerve A) _⦋0⦌ :=
  nerveEquiv.symm a

private theorem nerveObj_eq_of_nerveEquiv {A : Type v} [PartialOrder A] (x : (nerve A) _⦋0⦌) :
    x = nerveObj (nerveEquiv x) :=
  (Equiv.symm_apply_apply nerveEquiv x).symm

private theorem nerve_hom_ext_of_obj₀ {K : SSet.{v}} {A : Type v} [PartialOrder A]
    {f g : K ⟶ nerve A} (h : ∀ k : K _⦋0⦌, f.app (op ⦋0⦌) k = g.app (op ⦋0⦌) k) :
    f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  have hf := congrFun (congrArg (fun k : K.obj d ⟶ (nerve A).obj (op ⦋0⦌) ↦ (k : _ → _))
    (f.naturality (SimplexCategory.const ⦋0⦌ d.unop i).op)) x
  have hg := congrFun (congrArg (fun k : K.obj d ⟶ (nerve A).obj (op ⦋0⦌) ↦ (k : _ → _))
    (g.naturality (SimplexCategory.const ⦋0⦌ d.unop i).op)) x
  have hL : (f.app d x).obj i =
      (f.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ d.unop i).op x)).obj ⟨0, by omega⟩ :=
    congrArg (fun z : (nerve A) _⦋0⦌ ↦ z.obj ⟨0, by omega⟩) hf.symm
  have hR : (g.app d x).obj i =
      (g.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ d.unop i).op x)).obj ⟨0, by omega⟩ :=
    congrArg (fun z : (nerve A) _⦋0⦌ ↦ z.obj ⟨0, by omega⟩) hg.symm
  exact hL.trans ((congrArg (fun z : (nerve A) _⦋0⦌ ↦ z.obj ⟨0, by omega⟩) (h _)).trans hR.symm)

private theorem le_iff_nonempty_homMk_nerve {A : Type v} [PartialOrder A] (a b : A) :
    a ≤ b ↔ Nonempty (HomotopyCategory.mk (X := nerve A) (nerveObj a) ⟶
      HomotopyCategory.mk (X := nerve A) (nerveObj b)) := by
  constructor
  · intro h
    let f : (nerve A) _⦋1⦌ := ComposableArrows.mk₁ (homOfLE h)
    refine ⟨HomotopyCategory.homMk (X := nerve A) (SSet.Edge.mk f ?_ ?_)⟩
    · apply ComposableArrows.ext₀; rfl
    · apply ComposableArrows.ext₀; rfl
  · rintro ⟨φ⟩
    obtain ⟨e, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ
    have h0 : e.edge.obj 0 = a := congrArg (fun z : (nerve A) _⦋0⦌ ↦ z.obj 0) e.src_eq
    have h1 : e.edge.obj 1 = b := congrArg (fun z : (nerve A) _⦋0⦌ ↦ z.obj 0) e.tgt_eq
    exact (le_of_eq h0.symm).trans ((leOfHom (e.edge.map' 0 1)).trans (le_of_eq h1))

private theorem exists_orderHom_of_nerve_map {A B : Type v} [PartialOrder A] [PartialOrder B]
    (F : nerve A ⟶ nerve B) :
    ∃ f : A →o B, F = nerveMap f.monotone.functor := by
  have hmono : Monotone (fun a : A ↦ nerveEquiv (F.app (op ⦋0⦌) (nerveObj a))) := by
    intro a₁ a₂ h
    obtain ⟨φ⟩ := (le_iff_nonempty_homMk_nerve a₁ a₂).1 h
    have hMap := (mapHomotopyCategory F).map φ
    rw [SSet.mapHomotopyCategory_obj_mk, SSet.mapHomotopyCategory_obj_mk] at hMap
    rw [nerveObj_eq_of_nerveEquiv (F.app (op ⦋0⦌) (nerveObj a₁)),
      nerveObj_eq_of_nerveEquiv (F.app (op ⦋0⦌) (nerveObj a₂))] at hMap
    exact (le_iff_nonempty_homMk_nerve _ _).2 ⟨hMap⟩
  let f : A →o B := OrderHom.mk (fun a ↦ nerveEquiv (F.app (op ⦋0⦌) (nerveObj a))) hmono
  refine ⟨f, nerve_hom_ext_of_obj₀ fun k ↦ ?_⟩
  rw [nerveObj_eq_of_nerveEquiv k]
  apply ComposableArrows.ext₀
  rfl

/-- For monotone maps between posets, an ∞-categorical adjunction on their nerves is equivalent to a
Galois connection. -/
theorem isQuasicategoryLeftAdjoint_nerveMap_iff_galoisConnection
    {A B : Type v} [PartialOrder A] [PartialOrder B] (f : A →o B) (g : B →o A) :
    IsQuasicategoryLeftAdjoint (nerveMap f.monotone.functor) (nerveMap g.monotone.functor) ↔
      GaloisConnection f g := by
  constructor
  · intro hAdj a b
    obtain ⟨adj⟩ := hAdj.nonempty_adjunction
    have hEqA (x : A) : (mapHomotopyCategory (nerveMap f.monotone.functor)).obj
        (HomotopyCategory.mk (X := nerve A) (nerveObj x)) =
        HomotopyCategory.mk (X := nerve B) (nerveObj (f x)) := by
      rw [SSet.mapHomotopyCategory_obj_mk]
      exact congrArg (HomotopyCategory.mk (X := nerve B)) (ComposableArrows.ext₀ rfl)
    have hEqB (y : B) : (mapHomotopyCategory (nerveMap g.monotone.functor)).obj
        (HomotopyCategory.mk (X := nerve B) (nerveObj y)) =
        HomotopyCategory.mk (X := nerve A) (nerveObj (g y)) := by
      rw [SSet.mapHomotopyCategory_obj_mk]
      exact congrArg (HomotopyCategory.mk (X := nerve A)) (ComposableArrows.ext₀ rfl)
    rw [le_iff_nonempty_homMk_nerve (f a) b, le_iff_nonempty_homMk_nerve a (g b),
      ← hEqA a, ← hEqB b]
    exact (adj.homEquiv _ _).nonempty_congr
  · intro hgc
    exact isQuasicategoryLeftAdjoint_nerveMap hgc.adjunction

/-- **HTT Remark 5.2.3.6 (right-adjoint converse for presentable posets).** A functor between the
nerves of small complete lattices admits a right adjoint if and only if it preserves all small
colimits. -/
theorem exists_rightAdjoint_nerve_iff_preservesSmallColimits
    {A B : Type u} [CompleteLattice A] [CompleteLattice B] (F : nerve A ⟶ nerve B) :
    (∃ G : nerve B ⟶ nerve A, IsQuasicategoryLeftAdjoint F G) ↔
      PresheafAmbient.PreservesSmallColimits.{u, u} F := by
  obtain ⟨f, rfl⟩ := exists_orderHom_of_nerve_map F
  constructor
  · rintro ⟨G, hAdj⟩ K _ q hq
    exact hAdj.isColimitDiagram_comp q hq
  · intro hPres
    have hsSup : ∀ s : Set A, f (sSup s) = sSup (f '' s) := by
      intro s
      let p : nerve s ⟶ nerve A :=
        nerveMap (Monotone.functor (f := ((↑) : s → A)) fun _ _ h ↦ h)
      have hp : Set.range (posetNerveEval p) = s := by
        ext a
        exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (nerveEquiv k).2, fun ha ↦ ⟨nerveEquiv.symm ⟨a, ha⟩, rfl⟩⟩
      have hLUBp : IsLUB (Set.range (posetNerveEval p)) (sSup s) := by
        rw [hp]; exact isLUB_sSup s
      obtain ⟨c, hbase, hc⟩ := (exists_isColimitDiagram_nerve_iff_isLUB p).2 ⟨sSup s, hLUBp⟩
      have hApex : rightConeApex c = sSup s := by
        have h1 : IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app (nerve s) ≫ c)))
            (rightConeApex c) := (isColimitDiagram_nerve_iff c).1 hc
        rw [hbase] at h1
        exact h1.unique hLUBp
      have hFc : IsColimitDiagram (c ≫ nerveMap f.monotone.functor) := hPres c hc
      have hLUB : IsLUB (Set.range (posetNerveEval
          (simplicialRightConeDiagram.app (nerve s) ≫ c ≫ nerveMap f.monotone.functor)))
          (rightConeApex (c ≫ nerveMap f.monotone.functor)) :=
        (isColimitDiagram_nerve_iff (c ≫ nerveMap f.monotone.functor)).1 hFc
      have hApexF : rightConeApex (c ≫ nerveMap f.monotone.functor) = f (sSup s) := by
        rw [← hApex]; rfl
      have hRangeF : Set.range (posetNerveEval
          (simplicialRightConeDiagram.app (nerve s) ≫ c ≫ nerveMap f.monotone.functor)) = f '' s := by
        rw [← Category.assoc, hbase]
        ext b
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨(nerveEquiv k).1, (nerveEquiv k).2, rfl⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨nerveEquiv.symm ⟨a, ha⟩, rfl⟩
      rw [hApexF, hRangeF] at hLUB
      exact hLUB.unique (isLUB_sSup (f '' s))
    let g : B →o A := OrderHom.mk (fun b ↦ sSup (Set.ofPred fun a : A ↦ f a ≤ b))
      fun b₁ b₂ hb ↦ sSup_le_sSup fun a ha ↦ le_trans ha hb
    have hgc : GaloisConnection f g := fun a b ↦ by
      constructor
      · intro h
        exact le_sSup h
      · intro h
        calc f a ≤ f (sSup (Set.ofPred fun x : A ↦ f x ≤ b)) := f.monotone h
          _ = sSup (f '' (Set.ofPred fun x : A ↦ f x ≤ b)) := hsSup _
          _ ≤ b := sSup_le fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hx
    exact ⟨nerveMap g.monotone.functor,
      (isQuasicategoryLeftAdjoint_nerveMap_iff_galoisConnection f g).2 hgc⟩

/-- **HTT Remark 5.2.3.6 (left-adjoint converse for presentable posets).** A functor between the
nerves of small complete lattices admits a left adjoint if and only if it preserves all small
limits. -/
theorem exists_leftAdjoint_nerve_iff_preservesSmallLimits
    {A B : Type u} [CompleteLattice A] [CompleteLattice B] (G : nerve B ⟶ nerve A) :
    (∃ F : nerve A ⟶ nerve B, IsQuasicategoryLeftAdjoint F G) ↔
      HigherToposTheory.PreservesSmallLimits.{u, u} G := by
  obtain ⟨g, rfl⟩ := exists_orderHom_of_nerve_map G
  constructor
  · rintro ⟨F, hAdj⟩ K _ q hq
    exact hAdj.isLimitDiagram_comp q hq
  · intro hPres
    have hsInf : ∀ s : Set B, g (sInf s) = sInf (g '' s) := by
      intro s
      let p : nerve s ⟶ nerve B :=
        nerveMap (Monotone.functor (f := ((↑) : s → B)) fun _ _ h ↦ h)
      have hp : Set.range (posetNerveEval p) = s := by
        ext b
        exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (nerveEquiv k).2, fun hb ↦ ⟨nerveEquiv.symm ⟨b, hb⟩, rfl⟩⟩
      have hGLBp : IsGLB (Set.range (posetNerveEval p)) (sInf s) := by
        rw [hp]; exact isGLB_sInf s
      obtain ⟨c, hbase, hc⟩ := (exists_isLimitDiagram_nerve_iff_isGLB p).2 ⟨sInf s, hGLBp⟩
      have hApex : leftConeApex c = sInf s := by
        have h1 : IsGLB (Set.range (posetNerveEval (simplicialLeftConeDiagram.app (nerve s) ≫ c)))
            (leftConeApex c) := (isLimitDiagram_nerve_iff c).1 hc
        rw [hbase] at h1
        exact h1.unique hGLBp
      have hGc : IsLimitDiagram (c ≫ nerveMap g.monotone.functor) := hPres c hc
      have hGLB : IsGLB (Set.range (posetNerveEval
          (simplicialLeftConeDiagram.app (nerve s) ≫ c ≫ nerveMap g.monotone.functor)))
          (leftConeApex (c ≫ nerveMap g.monotone.functor)) :=
        (isLimitDiagram_nerve_iff (c ≫ nerveMap g.monotone.functor)).1 hGc
      have hApexG : leftConeApex (c ≫ nerveMap g.monotone.functor) = g (sInf s) := by
        rw [← hApex]; rfl
      have hRangeG : Set.range (posetNerveEval
          (simplicialLeftConeDiagram.app (nerve s) ≫ c ≫ nerveMap g.monotone.functor)) = g '' s := by
        rw [← Category.assoc, hbase]
        ext a
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨(nerveEquiv k).1, (nerveEquiv k).2, rfl⟩
        · rintro ⟨b, hb, rfl⟩
          exact ⟨nerveEquiv.symm ⟨b, hb⟩, rfl⟩
      rw [hApexG, hRangeG] at hGLB
      exact hGLB.unique (isGLB_sInf (g '' s))
    let f : A →o B := OrderHom.mk (fun a ↦ sInf (Set.ofPred fun b : B ↦ a ≤ g b))
      fun a₁ a₂ ha ↦ sInf_le_sInf fun b hb ↦ le_trans ha hb
    have hgc : GaloisConnection f g := fun a b ↦ by
      constructor
      · intro h
        calc a ≤ sInf (g '' (Set.ofPred fun y : B ↦ a ≤ g y)) :=
            le_sInf fun _ ⟨y, hy, hEq⟩ ↦ hEq ▸ hy
          _ = g (sInf (Set.ofPred fun y : B ↦ a ≤ g y)) := (hsInf _).symm
          _ ≤ g b := g.monotone h
      · intro h
        exact sInf_le h
    exact ⟨nerveMap f.monotone.functor,
      (isQuasicategoryLeftAdjoint_nerveMap_iff_galoisConnection f g).2 hgc⟩

/-! ### Section 3: Necessity of set-theoretic hypotheses (Ordinal counterexamples) -/

/-- The nerve of any partially ordered set (in any universe) is locally `u`-small: each right
mapping space has at most one simplex in every degree. -/
theorem isLocallySmallQuasicategory_nerve_partialOrder (A : Type v) [PartialOrder A] :
    IsLocallySmallQuasicategory.{u, v} (nerve A) := by
  intro x y
  have hSub : ∀ d : SimplexCategoryᵒᵖ, Subsingleton ((rightMappingSpace x y).obj d) := by
    intro d
    constructor
    intro s₁ s₂
    apply SSet.yonedaEquiv.symm.injective
    apply (rightMappingSpaceHomEquiv (stdSimplex.obj d.unop) x y).injective
    apply Subtype.ext
    apply (nervePosetJoinHomEquiv (stdSimplex.obj d.unop) Δ[0] A).injective
    apply Subtype.ext
    have h1 := (rightMappingSpaceHomEquiv (stdSimplex.obj d.unop) x y
      (SSet.yonedaEquiv.symm s₁)).2
    have h2 := (rightMappingSpaceHomEquiv (stdSimplex.obj d.unop) x y
      (SSet.yonedaEquiv.symm s₂)).2
    exact Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)
  refine ⟨rightMappingSpace x y, fun d ↦ ?_,
    rightMappingSpace_kanComplex x y, 𝟙 _, simplicialGeometricWeakEquivalences.id_mem _⟩
  let _ := hSub d
  exact inferInstance

/-- Every `u`-small diagram in `nerve (Ordinal.{u})` has a colimit: `Ordinal.{u}` has suprema of all
`u`-small sets. -/
theorem admitsSmallColimits_nerve_ordinal :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (nerve (Ordinal.{u})) := by
  intro K hK d
  let _ : Small.{u} (K _⦋0⦌) := hK (op ⦋0⦌)
  let s : Set (Ordinal.{u}) := Set.range (posetNerveEval d)
  have hb : BddAbove s := Ordinal.bddAbove_of_small
  exact (exists_isColimitDiagram_nerve_iff_isLUB d).2 ⟨sSup s, isLUB_csSup' hb⟩

/-- Every `u`-small diagram in `nerve (Ordinal.{u}ᵒᵈ)` has a limit (dual to
`admitsSmallColimits_nerve_ordinal`). -/
theorem admitsSmallLimits_nerve_ordinalDual :
    AdmitsSmallLimits.{u + 1, u} (nerve (Ordinal.{u}ᵒᵈ)) := by
  intro K hK d
  let _ : Small.{u} (K _⦋0⦌) := hK (op ⦋0⦌)
  let s : Set (Ordinal.{u}) := Set.range (fun k ↦ OrderDual.ofDual (posetNerveEval d k))
  have hb : BddAbove s := Ordinal.bddAbove_of_small
  have hLUB : IsLUB s (sSup s) := isLUB_csSup' hb
  refine (exists_isLimitDiagram_nerve_iff_isGLB d).2 ⟨OrderDual.toDual (sSup s), ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact hLUB.1 ⟨k, rfl⟩
  · intro b hb'
    exact hLUB.2 (by rintro _ ⟨k, rfl⟩; exact hb' ⟨k, rfl⟩)

/-- Every cone in `Δ[0]` is a colimit diagram. -/
theorem isColimitDiagram_toTerminal {K : SSet.{v}} (c : simplicialRightCone K ⟶ (Δ[0] : SSet.{v})) :
    IsColimitDiagram c := by
  let e : (Δ[0] : SSet.{v}) ≅ nerve (PUnit.{v + 1}) :=
    { hom := SSet.const (nerveObj PUnit.unit)
      inv := stdSimplex.isTerminalObj₀.from (nerve (PUnit.{v + 1}))
      hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := nerve_hom_ext_of_obj₀ fun _ ↦ ComposableArrows.ext₀ rfl }
  have : IsIso e.hom := e.isIso_hom
  refine (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso e.hom) c).1 ?_
  rw [isColimitDiagram_nerve_iff]
  exact ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩

/-- Every cone in `Δ[0]` is a limit diagram. -/
theorem isLimitDiagram_toTerminal {K : SSet.{v}} (c : simplicialLeftCone K ⟶ (Δ[0] : SSet.{v})) :
    IsLimitDiagram c := by
  let _ : (Δ[0] : SSet.{v}).op.Quasicategory := quasicategory_op
  have hCol : IsColimitDiagram (oppositeLimitConeDiagram c ≫ (stdSimplex.opIso ⦋0⦌).hom) :=
    isColimitDiagram_toTerminal _
  have hCol' : IsColimitDiagram (oppositeLimitConeDiagram c) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (stdSimplex.opIso ⦋0⦌).hom) _).1 hCol
  exact (isLimitDiagram_iff_isColimitDiagram_opposite c).2 hCol'

/-- The unique functor `C ⟶ Δ[0]` preserves all `u`-small colimits. -/
theorem preservesSmallColimits_toTerminal (C : SSet.{v}) :
    PresheafAmbient.PreservesSmallColimits.{u, v} (stdSimplex.isTerminalObj₀.from C) :=
  fun _ _ ↦ isColimitDiagram_toTerminal _

/-- The unique functor `C ⟶ Δ[0]` preserves all `u`-small limits. -/
theorem preservesSmallLimits_toTerminal (C : SSet.{v}) :
    HigherToposTheory.PreservesSmallLimits.{u, v} (stdSimplex.isTerminalObj₀.from C) :=
  fun _ _ ↦ isLimitDiagram_toTerminal _

/-- **HTT Remark 5.2.3.6 (necessity of set-theoretic hypotheses, colimit half).**
The unique functor `nerve (Ordinal.{u}) ⟶ Δ[0]` has a locally `u`-small, `u`-cocomplete source and
a presentable target, and preserves all colimits of every simplicial shape, yet admits no right
adjoint (because `Ordinal.{u}` has no greatest element). -/
theorem not_exists_rightAdjoint_nerve_ordinal_toTerminal :
    ¬ ∃ G : (Δ[0] : SSet.{u + 1}) ⟶ nerve (Ordinal.{u}),
      IsQuasicategoryLeftAdjoint (stdSimplex.isTerminalObj₀.from (nerve (Ordinal.{u}))) G := by
  rintro ⟨G, hAdj⟩
  obtain ⟨adj⟩ := hAdj.nonempty_adjunction
  let t : Ordinal.{u} := nerveEquiv (G.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  have htEq : (mapHomotopyCategory G).obj
      (HomotopyCategory.mk (X := (Δ[0] : SSet.{u + 1})) (stdSimplex.obj₀Equiv.symm 0)) =
      HomotopyCategory.mk (X := nerve (Ordinal.{u})) (nerveObj t) := by
    rw [SSet.mapHomotopyCategory_obj_mk]
    exact congrArg (HomotopyCategory.mk (X := nerve (Ordinal.{u}))) (ComposableArrows.ext₀ rfl)
  have hTerm : Nonempty (HomotopyCategory.mk (X := nerve (Ordinal.{u})) (nerveObj (Order.succ t)) ⟶
      HomotopyCategory.mk (X := nerve (Ordinal.{u})) (nerveObj t)) := by
    rw [← htEq]
    have hMap : (mapHomotopyCategory (stdSimplex.isTerminalObj₀.from (nerve (Ordinal.{u})))).obj
        (HomotopyCategory.mk (X := nerve (Ordinal.{u})) (nerveObj (Order.succ t))) =
        HomotopyCategory.mk (X := (Δ[0] : SSet.{u + 1})) (stdSimplex.obj₀Equiv.symm 0) := by
      rw [SSet.mapHomotopyCategory_obj_mk]
      exact congrArg (HomotopyCategory.mk (X := (Δ[0] : SSet.{u + 1})))
        (stdSimplex.ext _ _ (fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm))
    exact ⟨adj.homEquiv _ _ (eqToHom hMap)⟩
  have hle : Order.succ t ≤ t := (le_iff_nonempty_homMk_nerve (Order.succ t) t).2 hTerm
  exact not_lt_of_ge hle (Order.lt_succ t)

/-- **HTT Remark 5.2.3.6 (necessity of set-theoretic hypotheses, limit half).**
The unique functor `nerve (Ordinal.{u}ᵒᵈ) ⟶ Δ[0]` has a locally `u`-small, `u`-complete source and
a presentable target, and preserves all limits of every simplicial shape, yet admits no left
adjoint (because `Ordinal.{u}ᵒᵈ` has no least element). -/
theorem not_exists_leftAdjoint_nerve_ordinalDual_toTerminal :
    ¬ ∃ F : (Δ[0] : SSet.{u + 1}) ⟶ nerve (Ordinal.{u}ᵒᵈ),
      IsQuasicategoryLeftAdjoint F (stdSimplex.isTerminalObj₀.from (nerve (Ordinal.{u}ᵒᵈ))) := by
  rintro ⟨F, hAdj⟩
  obtain ⟨adj⟩ := hAdj.nonempty_adjunction
  let s : Ordinal.{u}ᵒᵈ := nerveEquiv (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  have hsEq : (mapHomotopyCategory F).obj
      (HomotopyCategory.mk (X := (Δ[0] : SSet.{u + 1})) (stdSimplex.obj₀Equiv.symm 0)) =
      HomotopyCategory.mk (X := nerve (Ordinal.{u}ᵒᵈ)) (nerveObj s) := by
    rw [SSet.mapHomotopyCategory_obj_mk]
    exact congrArg (HomotopyCategory.mk (X := nerve (Ordinal.{u}ᵒᵈ))) (ComposableArrows.ext₀ rfl)
  let s' : Ordinal.{u}ᵒᵈ := OrderDual.toDual (Order.succ (OrderDual.ofDual s))
  have hInit : Nonempty (HomotopyCategory.mk (X := nerve (Ordinal.{u}ᵒᵈ)) (nerveObj s) ⟶
      HomotopyCategory.mk (X := nerve (Ordinal.{u}ᵒᵈ)) (nerveObj s')) := by
    rw [← hsEq]
    have hMap : (mapHomotopyCategory (stdSimplex.isTerminalObj₀.from (nerve (Ordinal.{u}ᵒᵈ)))).obj
        (HomotopyCategory.mk (X := nerve (Ordinal.{u}ᵒᵈ)) (nerveObj s')) =
        HomotopyCategory.mk (X := (Δ[0] : SSet.{u + 1})) (stdSimplex.obj₀Equiv.symm 0) := by
      rw [SSet.mapHomotopyCategory_obj_mk]
      exact congrArg (HomotopyCategory.mk (X := (Δ[0] : SSet.{u + 1})))
        (stdSimplex.ext _ _ (fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm))
    exact ⟨(adj.homEquiv _ _).symm (eqToHom hMap.symm)⟩
  have hle : s ≤ s' := (le_iff_nonempty_homMk_nerve s s').2 hInit
  exact not_lt_of_ge hle (Order.lt_succ (OrderDual.ofDual s))

/-! ### Section 4: Non-presentable ∞-categories (context for HTT Remark 5.5.1.5) -/

/-- `Δ[0]` is locally `u`-small (in fact presentable). -/
theorem isLocallySmallQuasicategory_terminal :
    IsLocallySmallQuasicategory.{u, u + 1} (Δ[0] : SSet.{u + 1}) := by
  intro x y
  have hSub : ∀ d : SimplexCategoryᵒᵖ, Subsingleton ((rightMappingSpace x y).obj d) := by
    intro d
    constructor
    intro a b
    apply SSet.yonedaEquiv.symm.injective
    apply (rightMappingSpaceHomEquiv (stdSimplex.obj d.unop) x y).injective
    apply Subtype.ext
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨rightMappingSpace x y, fun d ↦ ?_, rightMappingSpace_kanComplex x y, 𝟙 _,
    simplicialGeometricWeakEquivalences.id_mem _⟩
  let _ := hSub d
  exact inferInstance

/-- `nerve (Ordinal.{u})` is locally `u`-small and admits all `u`-small colimits, yet is not
presentable (illustrating both the set-theoretic hypothesis of HTT Remark 5.2.3.6 and the
restriction to presentable ∞-categories noted in HTT Remark 5.5.1.5). -/
theorem not_isPresentableQuasicategory_nerve_ordinal :
    ¬ IsPresentableQuasicategory.{u, u + 1} (nerve (Ordinal.{u})) := fun hPres ↦
  not_exists_rightAdjoint_nerve_ordinal_toTerminal
    (ElementaryToposCartesianClosed.exists_rightAdjoint_of_isPresentable hPres
      isLocallySmallQuasicategory_terminal (preservesSmallColimits_toTerminal _))

/-- `nerve (ULift.{u + 1} (ULift.{u} ℕ))` is a small accessible quasicategory that is not
presentable (since `ℕ` has no greatest element), illustrating why restricting to presentable
∞-categories (HTT Remark 5.5.1.5) excludes even elementary small ∞-categories. -/
theorem not_isPresentableQuasicategory_nerve_nat :
    ¬ IsPresentableQuasicategory.{u, u + 1} (nerve (ULift.{u + 1} (ULift.{u} ℕ))) := by
  intro hPres
  have hLUB := isPresentableQuasicategory_nerve_ulift_iff_isLUB.1 hPres Set.univ
  obtain ⟨⟨n⟩, hn⟩ := hLUB
  have hle : n + 1 ≤ n := hn.1 (Set.mem_univ (ULift.up (n + 1)))
  omega

end

end HigherToposTheory.AdjointPreservationConverse
