module

public import HigherToposTheory.Chapter5.SaturatedArrowRetracts
public import HigherToposTheory.Chapter6.MonomorphismCriteria

import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import all HigherToposTheory.Chapter2.MinimalInnerFibrations
import all HigherToposTheory.Chapter5.SaturatedOrdinaryNervePushout
import all HigherToposTheory.Chapter5.StronglySaturatedUndercategories
import all HigherToposTheory.Chapter6.MonomorphismCriteria

/-!
# Pushouts of arrows as colimits in the arrow category

A saturated class of morphisms ([HTT Definition
5.5.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=504)) contains the equivalences and is
closed under composition, pushout and small colimits in `Fun(Δ¹, C)`. The closure under pushout
follows from the other conditions: if

```
A ⟶ A'
|     |
f     f'
v     v
B ⟶ B'
```

is a pushout square in `C`, then `f'` is the pushout in `Fun(Δ¹, C)` of `f ← id_A → id_{A'}`. The
square of arrows is the composite of the given square `s` with
`(k, (a, b)) ↦ (min (k, a), b)`.

- `mem_of_isColimitDiagram_arrowCoherentPushoutSquare`: a class of morphisms which contains the
  equivalences and is closed under colimits of shape `Λ²₀` in `Fun(Δ¹, C)` is closed under pushout.
- `isSaturated_of_colimit_of_comp`: the resulting criterion for saturated classes.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u w

namespace HigherToposTheory

noncomputable section

namespace PushoutOfArrows

/-- The map `(k, (a, b)) ↦ (min (k, a), b)`. -/
private def shrink : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ MonomorphismCriteria.squareMin)
    (snd _ _ ≫ snd _ _)

variable {C : SSet.{u}}

/-- The square of arrows `(a, b) ↦ (s(b)(0) ⟶ s(b)(a))` attached to a square `s`. -/
private def squareOfArrows (s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry (shrink ≫ uncurry s)

private theorem arrowCoherentPushoutSquare_eq
    (s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    arrowCoherentPushoutSquare s = horn20RightConeIsoSquare.hom ≫ uncurry s := by
  rw [arrowCoherentPushoutSquare, arrowCoherentSquare_eq, ← arrowCoherentPushoutShape]
  rfl

private theorem square_hom_ext {T : SSet.{u}} {f g : T ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]}
    (h : ∀ v : T _⦋0⦌, f.app (op ⦋0⦌) v = g.app (op ⦋0⦌) v) : f = g := by
  apply CartesianMonoidalCategory.hom_ext <;> refine stdSimplex_hom_ext fun v ↦ ?_
  · exact congrArg Prod.fst (h v)
  · exact congrArg Prod.snd (h v)

/-- The vertex `(a, b)` of the square. -/
private def corner (a b : Fin 2) : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b)

private theorem square_vertex (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    ∃ a b : Fin 2, v = corner a b :=
  ⟨stdSimplex.obj₀Equiv v.1, stdSimplex.obj₀Equiv v.2, by
    unfold corner
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl⟩

private theorem squareOfArrows_zero (s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    squareOfArrows s ≫ arrowEndpoint C 0 =
      uncurry ((s ≫ arrowEndpoint C 0) ≫ LocalEquivalences.identities C) := by
  have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1])) ≫ shrink =
      snd _ _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) := by
    refine square_hom_ext fun v ↦ ?_
    obtain ⟨a, b, rfl⟩ := square_vertex v
    fin_cases a <;> fin_cases b <;> rfl
  rw [squareOfArrows, LeanFormalizations.Quasicategories.curry_arrowEndpoint, uncurry_natural_left,
    MonomorphismCriteria.curry_arrowEndpoint_eq, LocalEquivalences.identities, uncurry_curry,
    CartesianMonoidalCategory.whiskerLeft_snd]
  exact congrArg (· ≫ uncurry s) h

private theorem squareOfArrows_one (s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    squareOfArrows s ≫ arrowEndpoint C 1 = uncurry s := by
  have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1])) ≫ shrink =
      𝟙 _ := by
    refine square_hom_ext fun v ↦ ?_
    obtain ⟨a, b, rfl⟩ := square_vertex v
    fin_cases a <;> fin_cases b <;> rfl
  rw [squareOfArrows, LeanFormalizations.Quasicategories.curry_arrowEndpoint, ← Category.assoc]
  exact (congrArg (· ≫ uncurry s) h).trans (Category.id_comp _)

private theorem edgeOfArrowVertex_curry {T : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⊗ T ⟶ C)
    (x : T _⦋0⦌) :
    edgeOfArrowVertex ((curry f).app (op ⦋0⦌) x) = lift (𝟙 _) (SSet.const x) ≫ f := by
  unfold edgeOfArrowVertex
  rw [show SSet.yonedaEquiv.symm ((curry f).app (op ⦋0⦌) x) = SSet.const x ≫ curry f by
    rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero], uncurry_natural_left,
    uncurry_curry, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, SSet.comp_const]

private theorem edge_squareOfArrows (s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (a b : Fin 2) :
    edgeOfArrowVertex ((squareOfArrows s).app (op ⦋0⦌) (corner a b)) =
      if a = 0 then SSet.const ((uncurry s).app (op ⦋0⦌)
        (corner 0 b))
      else edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm b)) := by
  have hs : edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm b)) =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm b)) ≫ uncurry s := by
    rw [← edgeOfArrowVertex_curry, curry_uncurry]
  rw [squareOfArrows, edgeOfArrowVertex_curry, hs, ← Category.assoc]
  split_ifs with h
  · subst h
    rw [← SSet.const_comp]
    refine congrArg (· ≫ uncurry s) (square_hom_ext fun v ↦ ?_)
    obtain ⟨c, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases c <;> fin_cases b <;> rfl
  · obtain rfl : a = 1 := by omega
    refine congrArg (· ≫ uncurry s) (square_hom_ext fun v ↦ ?_)
    obtain ⟨c, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases c <;> fin_cases b <;> rfl

private theorem square_vertex_of_nerve {v : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋0⦌}
    {p : Fin 2 × Fin 2} (h : (squareIsoNerve.hom.app (op ⦋0⦌) v).obj 0 = ⟨p⟩) :
    v = corner p.1 p.2 := by
  obtain ⟨a, b, rfl⟩ := square_vertex v
  have h' : (⟨(a, b)⟩ : SquarePoset.{u}) = ⟨p⟩ := h
  obtain rfl : (a, b) = p := congrArg ULift.down h'
  rfl

private theorem horn_vertex (x : (Λ[2, 0] : SSet.{u}) _⦋0⦌) :
    ∃ a b : Fin 2, (a = 0 ∨ b = 0) ∧
      horn20RightConeIsoSquare.hom.app (op ⦋0⦌) ((simplicialRightConeDiagram.app Λ[2, 0]).app
        (op ⦋0⦌) x) = corner a b := by
  let p : SpanPoset.{u} := (horn20IsoNerveSpan.hom.app (op ⦋0⦌) x).obj 0
  have h := congrArg (fun f ↦ (f.app (op ⦋0⦌) x).obj 0) horn20RightConeIsoSquare_hom_inl.{u}
  refine ⟨p.down.1.1, p.down.1.2, ?_, square_vertex_of_nerve h⟩
  have hp := p.down.2
  generalize p.down.1 = r at hp
  revert r
  decide

private theorem cone_vertex :
    horn20RightConeIsoSquare.{u}.hom.app (op ⦋0⦌) (simplicialRightConeVertex Λ[2, 0]) =
      corner 1 1 := by
  have h := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ nerve SquarePoset.{u} ↦
    ((SSet.yonedaEquiv f : nerve SquarePoset.{u} _⦋0⦌) : ComposableArrows _ 0).obj 0)
    horn20RightConeIsoSquare_hom_inr.{u}
  exact square_vertex_of_nerve (p := (1, 1)) h

private theorem small_horn : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{u}) := by
  rintro ⟨d⟩
  have h : Function.Injective (((Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).ι).app (op d)) :=
    (CategoryTheory.mono_iff_injective _).1 inferInstance
  let : Finite ((Δ[2] : SSet.{u}).obj (op d)) := inferInstance
  let : Finite ((Λ[2, 0] : SSet.{u}).obj (op d)) := Finite.of_injective _ h
  infer_instance

end PushoutOfArrows

open PushoutOfArrows

variable {C : SSet.{u}} [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}

/-- A class of morphisms which contains the equivalences and is closed under colimits of shape `Λ²₀`
in the arrow category is closed under pushout. -/
theorem mem_of_isColimitDiagram_arrowCoherentPushoutSquare
    (colimit : ∀ q : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      IsColimitDiagram q →
      (∀ x, edgeOfArrowVertex ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) x) ∈ S) →
      edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex _)) ∈ S)
    (equivalence : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, IsEquivalenceEdge f → f ∈ S)
    {s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hs : IsColimitDiagram (arrowCoherentPushoutSquare s))
    (h₀ : edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∈ S) :
    edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ∈ S := by
  let q : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    horn20RightConeIsoSquare.hom ≫ squareOfArrows s
  have hq₀ : IsColimitDiagram (q ≫ arrowEndpoint C 0) := by
    have h := LocalEquivalences.identitySquare_colimit (s ≫ arrowEndpoint C 0)
    rw [arrowCoherentPushoutSquare_eq, ← squareOfArrows_zero] at h
    exact h
  have hq₁ : IsColimitDiagram (q ≫ arrowEndpoint C 1) := by
    rw [arrowCoherentPushoutSquare_eq, ← squareOfArrows_one] at hs
    exact hs
  have hq' (v : (Δ[1] : SSet.{u}) _⦋0⦌) : IsColimitDiagram (q ≫ evalAtVertex v C) := by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · exact hq₀
    · exact hq₁
  have h := colimit q ((isColimitDiagram_functorSimplicialSet_iff (S := (Δ[1] : SSet.{u})) q
    fun v ↦ ⟨_, rfl, hq' v⟩).2 hq') fun x ↦ ?_
  · change edgeOfArrowVertex ((squareOfArrows s).app _
      (horn20RightConeIsoSquare.hom.app _ _)) ∈ S at h
    rwa [cone_vertex, edge_squareOfArrows] at h
  · change edgeOfArrowVertex ((squareOfArrows s).app _ (horn20RightConeIsoSquare.hom.app _
      ((simplicialRightConeDiagram.app Λ[2, 0]).app _ x))) ∈ S
    obtain ⟨a, b, hab, h⟩ := horn_vertex x
    rw [h, edge_squareOfArrows]
    split
    · exact equivalence _ (isEquivalenceEdge_const _)
    · obtain rfl : b = 0 := by simp_all
      exact h₀

/-- **Criterion for saturated classes.** In [HTT Definition
5.5.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=504) the closure under pushout is
implied by the other conditions. -/
theorem isSaturated_of_colimit_of_comp
    (colimit : ∀ {K : SSet.{u}} {q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C},
      FunctorToTypes.Small.{w} K → IsColimitDiagram q →
      (∀ x : K _⦋0⦌,
        edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x) ∈ S) →
      edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S)
    (equivalence : ∀ {f : (Δ[1] : SSet.{u}) ⟶ C}, IsEquivalenceEdge f → f ∈ S)
    (comp : ∀ s : (Δ[2] : SSet.{u}) ⟶ C,
      stdSimplex.δ 2 ≫ s ∈ S → stdSimplex.δ 0 ≫ s ∈ S → stdSimplex.δ 1 ≫ s ∈ S) :
    IsSaturated.{u, w} S where
  colimit := colimit
  equivalence := equivalence
  comp := comp
  pushout hs h₀ := mem_of_isColimitDiagram_arrowCoherentPushoutSquare
    (fun _ hq ↦ colimit small_horn.{u, w} hq) (fun _ ↦ equivalence) hs h₀

end

end HigherToposTheory
