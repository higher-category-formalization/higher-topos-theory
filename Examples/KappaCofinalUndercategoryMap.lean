module

import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter5.KappaCofinalUndercategoryMap
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
The original map is the projection from the undercategory of vertex 1 in
`Δ[5]`. The original diagram projects to the edge (2,3) and the supplied test
diagram projects to the edge (4,5). The proof uses κ = ℵ₀ and τ = ℵ₁.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

namespace KappaCofinalUndercategoryMapExamples

noncomputable section

private abbrev point : SSet.{0} := Δ[0]
private abbrev E : SSet.{0} := Δ[1]
private abbrev J : SSet.{0} := Δ[5]

private def joinedSimplex : simplicialJoin point (Δ[3] : SSet.{0}) ⟶ J :=
  (simplicialJoinStdIso 0 3).hom ≫ stdSimplex.δ (0 : Fin 6)

private def base : point ⟶ J := simplicialJoinInl point Δ[3] ≫ joinedSimplex
private abbrev I := simplicialUndercategory base
private abbrev f : I ⟶ J := simplicialUndercategoryProjection base

private def q : simplicialJoin E E ⟶ I :=
  (simplicialJoinStdIso 1 1).hom ≫
    (simplicialUndercategoryHomEquiv base Δ[3]).symm ⟨joinedSimplex, rfl⟩

private def p : E ⟶ I := simplicialJoinInl E E ≫ q
private def t : E ⟶ simplicialUndercategory p :=
  (simplicialUndercategoryHomEquiv p E).symm ⟨q, rfl⟩

private theorem q_eq : (simplicialUndercategoryHomEquiv p E t).val = q := by
  rw [t, Equiv.apply_symm_apply]

private theorem q_comp :
    q ≫ f = (simplicialJoinStdIso 1 1).hom ≫
      (simplicialJoinInr point Δ[3] ≫ joinedSimplex) := by
  rw [q, Category.assoc, simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]

private def edgeMap (k : Fin 5) : ⦋1⦌ ⟶ ⦋5⦌ :=
  SimplexCategory.Hom.mk ⟨fun i : Fin 2 ↦ (⟨i.val + k.val, by omega⟩ : Fin 6),
    fun _ _ hij ↦ Nat.add_le_add_right hij _⟩

private theorem p_comp : p ≫ f = stdSimplex.map (edgeMap 2) := by
  change (simplicialJoinInl E E ≫ q) ≫ f = _
  rw [Category.assoc, q_comp, ← Category.assoc (simplicialJoinInl E E), simplicialJoinStdIso_inl]
  simp only [joinedSimplex, ← Category.assoc, simplicialJoinStdIso_inr]
  change stdSimplex.map _ ≫ stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
  simp only [← Functor.map_comp]
  congr 1
  decide

private theorem t_comp :
    (t ≫ simplicialUndercategoryProjection p) ≫ f = stdSimplex.map (edgeMap 4) := by
  rw [← simplicialJoinInr_comp_undercategoryTranspose t, q_eq, Category.assoc, q_comp,
    ← Category.assoc (simplicialJoinInr E E), simplicialJoinStdIso_inr]
  simp only [joinedSimplex, ← Category.assoc, simplicialJoinStdIso_inr]
  change stdSimplex.map _ ≫ stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
  simp only [← Functor.map_comp]
  congr 1
  decide

private theorem endpoints_ne (k : Fin 5) :
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.map (edgeMap k) ≠
      (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ E) ≫ stdSimplex.map (edgeMap k) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ ≠ stdSimplex.map _ ≫ stdSimplex.map _
  simp only [← Functor.map_comp]
  intro h
  have h' := congrArg (fun φ : ⦋0⦌ ⟶ ⦋5⦌ ↦ (φ.toOrderHom 0).val) (stdSimplex.map_injective h)
  change 0 + k.val = 1 + k.val at h'
  omega

private theorem stdSimplex_filtered (n : ℕ) {μ : Cardinal.{v}} (hμ : μ.IsRegular) :
    IsKappaFiltered (Δ[n] : SSet.{0}) μ :=
  (isKappaFiltered_iff_of_iso (stdSimplex.isoNerve.{0} n) μ).2
    ((isKappaFiltered_nerve_iff hμ).2
      fun _ _ ↦ ⟨ULift.up (Fin.last n), fun a _ ↦ Fin.le_last a.down⟩)

private theorem small (n : ℕ) :
    HasCardinalLT (Δ[n] : SSet.{0}).N Cardinal.aleph0.{v} :=
  (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff _).2 inferInstance

private theorem cofinal_f : IsKappaCofinal f Cardinal.aleph0.{0} :=
  ((stdSimplex_filtered 5 Cardinal.isRegular_aleph0).undercategoryProjection_kappaCofinal
    (small 0) base).2

example : IsKappaCofinal (simplicialUndercategoryPostcomp p f) Cardinal.aleph0.{0} := by
  have hJ := stdSimplex_filtered 5 Cardinal.isRegular_aleph_one.{1}
  have hI := hJ.simplicialUndercategory ((small 0).of_le Cardinal.aleph0_lt_aleph_one.le) base
  exact kappaCofinal_simplicialUndercategoryPostcomp Cardinal.isRegular_aleph0
    Cardinal.isRegular_aleph_one hI hJ cofinal_f p ((small 1).of_le Cardinal.aleph0_lt_aleph_one.le)

example :
    let e := simplicialUndercategoryIteratedIso t ≪≫
      eqToIso (congrArg simplicialUndercategory q_eq)
    let e' := simplicialUndercategoryIteratedPostcompIso t f ≪≫
      eqToIso (congrArg (fun r ↦ simplicialUndercategory (r ≫ f)) q_eq)
    stdSimplex.δ (1 : Fin 2) ≫ (p ≫ f) ≠ stdSimplex.δ (0 : Fin 2) ≫ (p ≫ f) ∧
      stdSimplex.δ (1 : Fin 2) ≫ ((t ≫ simplicialUndercategoryProjection p) ≫ f) ≠
        stdSimplex.δ (0 : Fin 2) ≫ ((t ≫ simplicialUndercategoryProjection p) ≫ f) ∧
      CommSq (simplicialUndercategoryPostcomp t (simplicialUndercategoryPostcomp p f))
        e.hom e'.hom (simplicialUndercategoryPostcomp q f) ∧
      IsWeaklyCofinal
        (simplicialUndercategoryPostcomp t (simplicialUndercategoryPostcomp p f)) := by
  dsimp only
  let hJ := stdSimplex_filtered 5 Cardinal.isRegular_aleph0.{0}
  let : J.Quasicategory := hJ.1
  let : I.Quasicategory := (hJ.simplicialUndercategory (small 0) base).1
  refine ⟨?_, ?_, ?_, (cofinal_f.simplicialUndercategoryPostcomp p)
    (small 1) (isWeaklyContractible_stdSimplex ⦋1⦌) t⟩
  · rw [p_comp]
    exact endpoints_ne 2
  · rw [t_comp]
    exact endpoints_ne 4
  · have h (r s : simplicialJoin E E ⟶ I) (hr : r = s) :
        simplicialUndercategoryPostcomp r f ≫
          eqToHom (congrArg (fun d ↦ simplicialUndercategory (d ≫ f)) hr) =
        eqToHom (congrArg simplicialUndercategory hr) ≫
          simplicialUndercategoryPostcomp s f := by
      subst s
      simp
    exact (simplicialUndercategoryIteratedIso_postcomp t f).vert_comp ⟨h _ _ q_eq⟩

end

end KappaCofinalUndercategoryMapExamples
