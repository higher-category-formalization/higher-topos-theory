module

public import HigherToposTheory.Chapter5.FullFactorizationSystem
public import HigherToposTheory.Chapter5.SaturatedClosure

import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import all HigherToposTheory.Chapter5.ArrowsInvertedByObjects

/-!
# Factorizations in families

Let `(L, R)` be a factorization system on an ∞-category `C`. By [HTT Proposition
5.2.8.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=391) the factorizations of morphisms
form a trivial fibration over `Fun(Δ¹, C)`, so a family of morphisms, indexed by any simplicial set
`Z`, has a family of factorizations.

`exists_family_factorization` applies this to the composites of a family of morphisms `w ⟶ b` with a
family of morphisms `b ⟶ c`. The result is a family of squares

```
w ⟶ w'
|    |
v    v
b ⟶ c
```

in which `w ⟶ w'` belongs to `L` and `w' ⟶ c` to `R`: the direct image of the arrow `w ⟶ b` along
`b ⟶ c`, for the right class, formed in families.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd lift_fst lift_snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace FactorizationFamilies

variable {C : SSet.{u}}

/-- The member of a family of diagrams at a vertex. -/
private abbrev member {A Z : SSet.{u}} (T : A ⊗ Z ⟶ C) (z : Z _⦋0⦌) : A ⟶ C :=
  lift (𝟙 A) (SSet.const z) ≫ T

private theorem member_whiskerRight {A B Z : SSet.{u}} (i : B ⟶ A) (T : A ⊗ Z ⟶ C) (z : Z _⦋0⦌) :
    member ((i ▷ Z) ≫ T) z = i ≫ member T z := by
  rw [member, member, ← Category.assoc, ← Category.assoc]
  rfl

private theorem edgeOfArrowVertex_curry {Z : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⊗ Z ⟶ C)
    (z : Z _⦋0⦌) : edgeOfArrowVertex ((curry f).app (op ⦋0⦌) z) = member f z := by
  unfold edgeOfArrowVertex
  rw [show SSet.yonedaEquiv.symm ((curry f).app (op ⦋0⦌) z) = SSet.const z ≫ curry f by
    rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero], uncurry_natural_left,
    uncurry_curry, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, SSet.comp_const]

private theorem edgeOfArrowVertex_comp_map {Y Z W : SSet.{u}} (f : Y ⟶ Z)
    (Q : W ⟶ (ihom (Δ[1] : SSet.{u})).obj Y) (w : W _⦋0⦌) :
    edgeOfArrowVertex ((Q ≫ (ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) w) =
      edgeOfArrowVertex (Q.app (op ⦋0⦌) w) ≫ f := by
  unfold edgeOfArrowVertex
  change _ ≫ uncurry (SSet.yonedaEquiv.symm
    (((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) (Q.app (op ⦋0⦌) w))) = _
  rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right, Category.assoc]

private theorem δ_zero_whisker (Z : SSet.{u}) : stdSimplex.δ (0 : Fin 2) ▷ Z =
    snd _ _ ≫ leftCylinderEndpoint 1 Z := by
  rw [stdSimplex.δ_zero_eq_const]
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]

private theorem δ_one_whisker (Z : SSet.{u}) : stdSimplex.δ (1 : Fin 2) ▷ Z =
    snd _ _ ≫ leftCylinderEndpoint 0 Z := by
  rw [stdSimplex.δ_one_eq_const]
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]

/-- Families of composable morphisms have families of composites. -/
private theorem exists_triangleFamily [C.Quasicategory] {Z : SSet.{u}}
    (f g : (Δ[1] : SSet.{u}) ⊗ Z ⟶ C)
    (h : (stdSimplex.δ (0 : Fin 2) ▷ Z) ≫ f = (stdSimplex.δ (1 : Fin 2) ▷ Z) ≫ g) :
    ∃ T : (Δ[2] : SSet.{u}) ⊗ Z ⟶ C, (stdSimplex.δ (2 : Fin 3) ▷ Z) ≫ T = f ∧
      (stdSimplex.δ (0 : Fin 3) ▷ Z) ≫ T = g := by
  have hp := horn₂₁.isPushout.{u}.map (tensorRight Z)
  let d : (Λ[2, 1] : SSet.{u}) ⊗ Z ⟶ C := hp.desc f g h
  have := (((trivialKanFibrations_eq_rlp_monomorphisms.{u} ▸
    (quasicategory_iff_trivialKanFibrations_pre_horn C).1 inferInstance) :
      (MorphismProperty.monomorphisms SSet.{u}).rlp _) (initial.to Z) inferInstance)
  have sq : CommSq (initial.to _) (initial.to Z) ((pre (horn.{u} 2 1).ι).app C) (curry d) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  have hT : ((horn.{u} 2 1).ι ▷ Z) ≫ uncurry sq.lift = d := by
    rw [← uncurry_pre_app, sq.fac_right, uncurry_curry]
  refine ⟨uncurry sq.lift, ?_, ?_⟩
  · rw [show stdSimplex.δ (2 : Fin 3) = horn₂₁.ι₀₁.{u} ≫ (horn 2 1).ι by simp,
      comp_whiskerRight, Category.assoc, hT]
    exact hp.inl_desc _ _ _
  · rw [show stdSimplex.δ (0 : Fin 3) = horn₂₁.ι₁₂.{u} ≫ (horn 2 1).ι by simp,
      comp_whiskerRight, Category.assoc, hT]
    exact hp.inr_desc _ _ _

variable {L R : Set ((Δ[1] : SSet.{u}) ⟶ C)}

/-- Families of morphisms have families of factorizations. -/
private theorem exists_factorizationFamily [C.Quasicategory] (F : IsFactorizationSystem L R)
    {Z : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⊗ Z ⟶ C) :
    ∃ T : (Δ[2] : SSet.{u}) ⊗ Z ⟶ C, (stdSimplex.δ (1 : Fin 3) ▷ Z) ≫ T = f ∧
      ∀ z, stdSimplex.δ 2 ≫ member T z ∈ L ∧ stdSimplex.δ 0 ≫ member T z ∈ R := by
  have hL : EdgeClassStableUnderEquivalence L := fun _ _ ⟨e⟩ h ↦
    F.left_retract ⟨⟨e.inv, e.hom, e.inv_hom_id⟩⟩ h
  have hR : EdgeClassStableUnderEquivalence R := fun _ _ ⟨e⟩ h ↦
    F.right_retract ⟨⟨e.inv, e.hom, e.inv_hom_id⟩⟩ h
  have := ((trivialKanFibrations_eq_rlp_monomorphisms.{u} ▸
    F.trivialKanFibrations_factorizationLongEdge hL hR :
      (MorphismProperty.monomorphisms SSet.{u}).rlp _) (initial.to Z) inferInstance)
  have sq : CommSq (initial.to _) (initial.to Z) (factorizationLongEdge L R) (curry f) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let t := sq.lift ≫ (factorizationTriangles L R).ι
  refine ⟨uncurry t, ?_, fun z ↦ ?_⟩
  · rw [← uncurry_pre_app, Category.assoc]
    exact (congrArg uncurry sq.fac_right).trans (uncurry_curry _)
  · have h := (mem_fullSubcategory_obj_zero (factorizationTriangleObjects L R) _).1
      (sq.lift.app (op ⦋0⦌) z).property
    have e : (functionSpaceVertexEquiv (Δ[2] : SSet.{u}) C).symm (t.app (op ⦋0⦌) z) =
        member (uncurry t) z := by
      rw [Equiv.symm_apply_eq]
      have h' : t.app (op ⦋0⦌) z = SSet.yonedaEquiv (SSet.const z ≫ t) := by
        rw [SSet.const_comp, SSet.yonedaEquiv_const]
      rw [h']
      simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
        Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry', ← curry_natural_left,
        CartesianMonoidalCategory.rightUnitor_hom, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
      refine congrArg _ (uncurry_injective ?_)
      rw [uncurry_curry, uncurry_natural_left, member, ← Category.assoc]
      congr 1
    rw [← e]
    exact h

/-- **Factorization in families.** Let `β` be a family of morphisms `w ⟶ b` and `q` a family of
morphisms `b ⟶ c`. The family of factorizations `w ⟶ w' ⟶ c` of the composites is a family of
morphisms of arrows `(w ⟶ b) ⟶ (w' ⟶ c)` over `q`. -/
theorem exists_family_factorization [C.Quasicategory] (F : IsFactorizationSystem L R)
    {Z : SSet.{u}} (β q : Z ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h : β ≫ arrowEndpoint C 1 = q ≫ arrowEndpoint C 0) :
    ∃ τ : Z ⟶ (ihom (Δ[1] : SSet.{u})).obj ((ihom (Δ[1] : SSet.{u})).obj C),
      τ ≫ arrowEndpoint _ 0 = β ∧ τ ≫ (ihom (Δ[1] : SSet.{u})).map (arrowEndpoint C 1) = q ∧
      ∀ z, edgeOfArrowVertex (τ.app (op ⦋0⦌) z) ≫ arrowEndpoint C 0 ∈ L ∧
        edgeOfArrowVertex ((τ ≫ arrowEndpoint _ 1).app (op ⦋0⦌) z) ∈ R := by
  obtain ⟨T, hT₂, hT₀⟩ := exists_triangleFamily (uncurry β) (uncurry q) (by
    rw [δ_zero_whisker, δ_one_whisker, Category.assoc, Category.assoc, ← curry_arrowEndpoint,
      ← curry_arrowEndpoint, curry_uncurry, curry_uncurry, h])
  obtain ⟨U, hU₁, hU⟩ := exists_factorizationFamily F ((stdSimplex.δ (1 : Fin 3) ▷ Z) ≫ T)
  have hp := SimplicialSquareGluing.isPushout.{u}.map (tensorRight Z)
  let s : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Z ⟶ C := hp.desc T U hU₁.symm
  have hsT : (SimplicialSquareGluing.triangle10 ▷ Z) ≫ s = T := hp.inl_desc _ _ _
  have hsU : (SimplicialSquareGluing.triangle01 ▷ Z) ≫ s = U := hp.inr_desc _ _ _
  let g : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Z) ⟶ C := (α_ _ _ _).inv ≫ s
  have key {i : Fin 2} {f : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]}
      (hf : f = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i))) :
      curry (curry g) ≫ arrowEndpoint _ i = curry ((f ▷ Z) ≫ s) := by
    rw [curry_arrowEndpoint, ← curry_natural_left, ← Category.assoc]
    congr 2
    subst hf
    rw [Iso.comp_inv_eq]
    apply CartesianMonoidalCategory.hom_ext
    · simp [leftCylinderEndpoint]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
  have key' {i : Fin 2} {f : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]}
      (hf : f = lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)) :
      curry (curry g) ≫ (ihom (Δ[1] : SSet.{u})).map (arrowEndpoint C i) = curry ((f ▷ Z) ≫ s) := by
    rw [← curry_natural_right, curry_arrowEndpoint, ← Category.assoc]
    congr 2
    subst hf
    rw [Iso.comp_inv_eq]
    apply CartesianMonoidalCategory.hom_ext
    · simp [leftCylinderEndpoint, SSet.comp_const]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  refine ⟨curry (curry g), ?_, ?_, fun z ↦ ⟨?_, ?_⟩⟩
  · rw [key (f := stdSimplex.δ (2 : Fin 3) ≫ SimplicialSquareGluing.triangle10) (by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [SimplicialSquareGluing.triangle10, Category.assoc, lift_fst, lift_snd] <;>
        decide), comp_whiskerRight, Category.assoc, hsT, hT₂, curry_uncurry]
  · rw [key' (f := stdSimplex.δ (0 : Fin 3) ≫ SimplicialSquareGluing.triangle10) (by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [SimplicialSquareGluing.triangle10, Category.assoc, lift_fst, lift_snd] <;>
        decide), comp_whiskerRight, Category.assoc, hsT, hT₀, curry_uncurry]
  · rw [← edgeOfArrowVertex_comp_map,
      key' (f := stdSimplex.δ (2 : Fin 3) ≫ SimplicialSquareGluing.triangle01) (by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [SimplicialSquareGluing.triangle01, Category.assoc, lift_fst, lift_snd] <;>
        decide), comp_whiskerRight, Category.assoc, hsU, edgeOfArrowVertex_curry,
      member_whiskerRight]
    exact (hU z).1
  · rw [key (f := stdSimplex.δ (0 : Fin 3) ≫ SimplicialSquareGluing.triangle01) (by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [SimplicialSquareGluing.triangle01, Category.assoc, lift_fst, lift_snd] <;>
        decide), comp_whiskerRight, Category.assoc, hsU, edgeOfArrowVertex_curry,
      member_whiskerRight]
    exact (hU z).2

end FactorizationFamilies

end

end HigherToposTheory
