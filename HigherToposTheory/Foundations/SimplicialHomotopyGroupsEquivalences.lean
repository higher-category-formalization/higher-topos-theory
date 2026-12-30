module

public import HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres

/-!
# Homotopy equivalences and simplicial homotopy groups

Let `f : X ⟶ Y` be a map of Kan complexes and `x` a vertex of `X`. If `f` is a trivial Kan
fibration, or if `f` has a simplicial homotopy inverse, then `f` induces a bijection from
`πₙ(X, x)` to `πₙ(Y, f x)` for every `n > 0`. The homotopies are not assumed to preserve the
vertices: a homotopy from `a` to `b` is a map to the path space of the target, and the two
evaluations of a path space are trivial Kan fibrations, so `a` is bijective on homotopy groups if
and only if `b` is (`SimplicialHomotopyGroup.map_bijective_iff_of_homotopy`).
-/

public section

universe u

open CategoryTheory Limits Simplicial SSet MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed Opposite
open LeanFormalizations.Quasicategories (boundaryLastVertex HasSimplicialHomotopyInverse)

namespace HigherToposTheory

noncomputable section

namespace SimplicialHomotopyGroup

variable {X Y Z : SSet.{u}} {n : ℕ} {x : X _⦋0⦌} [X.KanComplex] [Y.KanComplex] [Z.KanComplex]

/-- A trivial Kan fibration is bijective on homotopy groups of positive degree. -/
theorem map_bijective_of_trivialKanFibrations {f : X ⟶ Y} (hf : trivialKanFibrations f)
    (y : Y _⦋0⦌) (h : f.app (op ⦋0⦌) x = y) : Function.Bijective (map (n := n + 1) f y h) := by
  refine ⟨map_injective_of_trivialKanFibrations hf y h, fun a ↦ ?_⟩
  obtain ⟨g, hg, rfl⟩ := exists_sphereClass_eq a
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  have := hf (SSet.const (boundaryLastVertex (n + 1)) : (Δ[0] : SSet.{u}) ⟶ _)
    (stdSimplex.isTerminalObj₀.mono_from _)
  have sq : CommSq (SSet.const x) (SSet.const (boundaryLastVertex (n + 1)) :
      (Δ[0] : SSet.{u}) ⟶ _) f g := ⟨by rw [SSet.const_comp, SSet.const_comp, h, hg]⟩
  have hx : sq.lift.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = x := by
    have h' := congrArg SSet.yonedaEquiv ((SSet.const_comp _ _).symm.trans sq.fac_left)
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
  refine ⟨sphereClass sq.lift hx, ?_⟩
  rw [map_sphereClass]
  congr 1
  exact sq.fac_right

/-- Evaluating a Kan path space at an endpoint is a trivial Kan fibration. -/
theorem intervalEvaluation_trivialKanFibration (T : SSet.{u}) [T.KanComplex]
    (k : (Δ[1] : SSet.{u}) _⦋0⦌) : trivialKanFibrations (evalAtVertex k T) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms, ← pre_const_comp_pointCotensor]
  exact (MorphismProperty.cancel_right_of_respectsIso
    (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) _ _).2
    (anodyneExtensions.rlp_pre (anodyneExtensions_vertex_of_isWeaklyContractible _
      (isWeaklyContractible_stdSimplex _)))

omit [X.KanComplex] in
/-- Two homotopic maps of Kan complexes are bijective on the homotopy groups at a vertex of the
source at the same time. The homotopy need not preserve the vertex. -/
theorem map_bijective_iff_of_homotopy {a b : X ⟶ Z} (H : SSet.Homotopy a b) (z z' : Z _⦋0⦌)
    (ha : a.app (op ⦋0⦌) x = z) (hb : b.app (op ⦋0⦌) x = z') :
    Function.Bijective (map (n := n + 1) a z ha) ↔
      Function.Bijective (map (n := n + 1) b z' hb) := by
  let P := (ihom (Δ[1] : SSet.{u})).obj Z
  let γ : X ⟶ P := curry ((β_ _ _).hom ≫ H.h)
  have hγ (i : Fin 2) : γ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) Z =
      lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H.h := by
    rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
    congr 1
  have key (i : Fin 2) {c : X ⟶ Z}
      (hc : γ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) Z = c) (w : Z _⦋0⦌)
      (hw : c.app (op ⦋0⦌) x = w) : Function.Bijective (map (n := n + 1) c w hw) ↔
        Function.Bijective (map (n := n + 1) γ _ (rfl : _ = γ.app (op ⦋0⦌) x)) := by
    subst hc
    have h : map (n := n + 1) (γ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) Z) w hw =
        map (evalAtVertex (stdSimplex.obj₀Equiv.symm i) Z) w hw ∘ map γ _ rfl :=
      funext fun c ↦ map_comp _ _ _ _ _ _ c
    rw [h]
    exact Function.Bijective.of_comp_iff' (map_bijective_of_trivialKanFibrations
      (intervalEvaluation_trivialKanFibration Z (stdSimplex.obj₀Equiv.symm i)) _ _) _
  exact (key 0 ((hγ 0).trans H.h₀) z ha).trans (key 1 ((hγ 1).trans H.h₁) z' hb).symm

/-- A map of Kan complexes with a simplicial homotopy inverse is bijective on homotopy groups of
positive degree. -/
theorem map_bijective_of_hasSimplicialHomotopyInverse {f : X ⟶ Y}
    (hf : HasSimplicialHomotopyInverse f) (y : Y _⦋0⦌) (h : f.app (op ⦋0⦌) x = y) :
    Function.Bijective (map (n := n + 1) f y h) := by
  subst h
  obtain ⟨g, ⟨H⟩, ⟨K⟩⟩ := hf
  have h₁ : Function.Bijective (map (n := n + 1) (f ≫ g) _
      (rfl : _ = (f ≫ g).app (op ⦋0⦌) x)) := by
    refine (map_bijective_iff_of_homotopy H _ x rfl rfl).2 ?_
    convert Function.bijective_id
    exact funext fun c ↦ map_id c
  have h₂ : Function.Bijective (map (n := n + 1) (g ≫ f) _
      (rfl : _ = (g ≫ f).app (op ⦋0⦌) (f.app (op ⦋0⦌) x))) := by
    refine (map_bijective_iff_of_homotopy K _ (f.app (op ⦋0⦌) x) rfl rfl).2 ?_
    convert Function.bijective_id
    exact funext fun c ↦ map_id c
  have e₁ : map (n := n + 1) (f ≫ g) _ rfl =
      map g _ rfl ∘ map f _ (rfl : _ = f.app (op ⦋0⦌) x) := funext fun c ↦ map_comp _ _ _ _ _ _ c
  have e₂ : map (n := n + 1) (g ≫ f) _ rfl =
      map f _ rfl ∘ map g _ (rfl : _ = g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) :=
    funext fun c ↦ map_comp _ _ _ _ _ _ c
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact (Function.Bijective.of_comp_iff' ⟨h₂.1.of_comp, h₁.2.of_comp⟩ _).1 h₁

end SimplicialHomotopyGroup

end

end HigherToposTheory
