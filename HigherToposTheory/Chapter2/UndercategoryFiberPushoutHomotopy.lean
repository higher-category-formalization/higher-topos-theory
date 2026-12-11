module

public import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
public import LeanFormalizations.Quasicategories.KanPullbackCospans

/-!
# Homotopy invariance of strict undercategory fibers over diagram pushouts

The successor step of HTT Lemma 2.4.5.1 (April 9, 2017, printed p. 135,
PDF p. 153) compares the strict fibers for the attached simplex, the previous
shape and their overlap. We apply the shared homotopy-invariance theorem for
Kan pullbacks to the actual Book restrictions. The same-ambient maps along
the monic leg are the fibrations used in the proof.
-/

public section

open CategoryTheory Limits SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories (KanHomotopyCategory HasSimplicialHomotopyInverse
  kanFibration_pullback_snd hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
  isIso_kanHomotopyClass_of_isIso)
open LeanFormalizations.Quasicategories.KanHomotopyCategory

universe u

namespace HigherToposTheory

noncomputable section

private theorem hasSimplicialHomotopyInverse_of_kanPullbackSquares
    {A B S P A' B' S' P' : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [S.KanComplex] [P.KanComplex]
    [A'.KanComplex] [B'.KanComplex] [S'.KanComplex] [P'.KanComplex]
    {p : B ⟶ S} [Fibration p] {t : A ⟶ S}
    {p' : B' ⟶ S'} [Fibration p'] {t' : A' ⟶ S'}
    {l : P ⟶ B} {r : P ⟶ A} (h : IsPullback l r p t)
    {l' : P' ⟶ B'} {r' : P' ⟶ A'} (h' : IsPullback l' r' p' t')
    (a : A ⟶ A') (b : B ⟶ B') (z : S ⟶ S') (f : P ⟶ P')
    (ha : a ≫ t' = t ≫ z) (hb : b ≫ p' = p ≫ z)
    (hl : f ≫ l' = l ≫ b) (hr : f ≫ r' = r ≫ a)
    (hA : HasSimplicialHomotopyInverse a)
    (hB : HasSimplicialHomotopyInverse b)
    (hS : HasSimplicialHomotopyInverse z) : HasSimplicialHomotopyInverse f := by
  let e := h.isoPullback
  let e' := h'.isoPullback
  let m := pullback.map p t p' t' b a z hb.symm ha.symm
  have hm := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans a b z ha hb hA hB hS
  have hf : f ≫ e'.hom = e.hom ≫ m := by
    apply pullback.hom_ext
    · simp only [Category.assoc, m, pullback.map, pullback.lift_fst, e, e',
        IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst_assoc, hl]
    · simp only [Category.assoc, m, pullback.map, pullback.lift_snd, e, e',
        IsPullback.isoPullback_hom_snd, IsPullback.isoPullback_hom_snd_assoc, hr]
  let : Fibration (pullback.snd p t) := kanFibration_pullback_snd p t
  let : Fibration (pullback.snd p' t') := kanFibration_pullback_snd p' t'
  let X : KanHomotopyCategory.{u} := ⟨P, inferInstance⟩
  let X' : KanHomotopyCategory.{u} := ⟨P', inferInstance⟩
  let Y : KanHomotopyCategory.{u} := ⟨pullback p t, isFibrant_of_fibration (pullback.snd p t)⟩
  let Y' : KanHomotopyCategory.{u} := ⟨pullback p' t', isFibrant_of_fibration (pullback.snd p' t')⟩
  let : IsIso (classOf (X := X) (Y := Y) e.hom) :=
    isIso_kanHomotopyClass_of_isIso (X := X) (Y := Y) e.hom
  let : IsIso (classOf (X := X') (Y := Y') e'.hom) :=
    isIso_kanHomotopyClass_of_isIso (X := X') (Y := Y') e'.hom
  let : IsIso (classOf (X := Y) (Y := Y') m) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hm
  let : IsIso (classOf (X := X) (Y := X') f ≫ classOf (Y := Y') e'.hom) := by
    rw [← classOf_comp, hf, classOf_comp (Y := Y)]
    infer_instance
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := X) (Y := X') f).1
    (IsIso.of_isIso_comp_right _ (classOf (X := X') (Y := Y') e'.hom))

/-- A prescribed restriction along a monomorphism is a Kan fibration. -/
theorem fibration_simplicialUndercategoryFiberRestrictTo
    {A K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) {r : A ⟶ C}
    (k : A ⟶ K) [Mono k] (h : k ≫ p = r) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    Fibration (simplicialUndercategoryFiberRestrictTo p k h x) := by
  subst r
  exact fibration_simplicialUndercategoryFiberRestrict p k x

attribute [local instance] kanComplex_simplicialUndercategoryFiber

/-- Homotopy invertibility of the actual strict-fiber comparisons on the two pieces
and their overlap implies homotopy invertibility on the pushout shape. -/
theorem hasSimplicialHomotopyInverse_simplicialUndercategoryFiberPostcomp_of_isPushout
    {A K L P C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {i : A ⟶ K} [Mono i] {j : A ⟶ L} {a : K ⟶ P} {b : L ⟶ P} (h : IsPushout i j a b)
    {p : P ⟶ C} {pK : K ⟶ C} {pL : L ⟶ C} {pA : A ⟶ C}
    (ha : a ≫ p = pK) (hb : b ≫ p = pL) (hi : i ≫ pK = pA) (hj : j ≫ pL = pA)
    (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (hA : HasSimplicialHomotopyInverse (simplicialUndercategoryFiberPostcomp pA q x))
    (hK : HasSimplicialHomotopyInverse (simplicialUndercategoryFiberPostcomp pK q x))
    (hL : HasSimplicialHomotopyInverse (simplicialUndercategoryFiberPostcomp pL q x)) :
    HasSimplicialHomotopyInverse (simplicialUndercategoryFiberPostcomp p q x) := by
  have ha' : a ≫ (p ≫ q) = pK ≫ q := by rw [← Category.assoc, ha]
  have hb' : b ≫ (p ≫ q) = pL ≫ q := by rw [← Category.assoc, hb]
  have hi' : i ≫ (pK ≫ q) = pA ≫ q := by rw [← Category.assoc, hi]
  have hj' : j ≫ (pL ≫ q) = pA ≫ q := by rw [← Category.assoc, hj]
  let lhs := isPullback_simplicialUndercategoryFiberRestrictTo_of_isPushout h ha hb hi hj x
  let rhs := isPullback_simplicialUndercategoryFiberRestrictTo_of_isPushout h ha' hb' hi' hj' (x ≫ q)
  let : Fibration (simplicialUndercategoryFiberRestrictTo pK i hi x) :=
    fibration_simplicialUndercategoryFiberRestrictTo pK i hi x
  let : Fibration (simplicialUndercategoryFiberRestrictTo (pK ≫ q) i hi' (x ≫ q)) :=
    fibration_simplicialUndercategoryFiberRestrictTo (pK ≫ q) i hi' (x ≫ q)
  exact hasSimplicialHomotopyInverse_of_kanPullbackSquares lhs rhs
    (simplicialUndercategoryFiberPostcomp pL q x)
    (simplicialUndercategoryFiberPostcomp pK q x)
    (simplicialUndercategoryFiberPostcomp pA q x)
    (simplicialUndercategoryFiberPostcomp p q x)
    (simplicialUndercategoryFiberRestrictTo_postcomp pL j hj q x).symm (simplicialUndercategoryFiberRestrictTo_postcomp pK i hi q x).symm
    (simplicialUndercategoryFiberRestrictTo_postcomp p a ha q x).symm (simplicialUndercategoryFiberRestrictTo_postcomp p b hb q x).symm
    hL hK hA

end

end HigherToposTheory
