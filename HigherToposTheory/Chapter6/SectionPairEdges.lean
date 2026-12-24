module

public import HigherToposTheory.Chapter6.LTopSlicePushouts
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SelfProductSquares
import all HigherToposTheory.Chapter6.SquareCorners
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import all HigherToposTheory.Chapter6.LTopSlicePushouts

/-!
# Arrows between pairs of an inverse image functor and a section

Let `U` be an object of an ∞-topos `X`. An object of `sectionPairs U D` is a pair of an inverse
image functor `q : X ⟶ D` and a section `β : 1 ⟶ q(U)`. Let `c : q ⟶ r` be an arrow of `Fun*(X, D)`.
We show that `c` lifts to an arrow of pairs from `(q, β)` to `(r, γ)` if and only if the square with
sides `β`, `γ`, `c_U` and an arrow between the final objects commutes in the homotopy category of
`D` (`exists_edge_sectionPair_iff`).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

open SliceClassification

noncomputable section

variable {X D : SSet.{u + 1}} {U : X _⦋0⦌}

/-- The value at the object `U` of an arrow between inverse image functors `q` and `r`. -/
def inverseImageEdgeAt {q r : X ⟶ D} {hq : IsInverseImageFunctor q} {hr : IsInverseImageFunctor r}
    (c : Edge (inverseImageVertex hq) (inverseImageVertex hr)) (U : X _⦋0⦌) :
    Edge (q.app (op ⦋0⦌) U) (r.app (op ⦋0⦌) U) :=
  (c.map (inverseImageEvaluation U D)).ofEq (inverseImageEvaluation_app_inverseImageVertex hq U)
    (inverseImageEvaluation_app_inverseImageVertex hr U)

theorem inverseImageEdgeAt_edge {q r : X ⟶ D} {hq : IsInverseImageFunctor q}
    {hr : IsInverseImageFunctor r} (c : Edge (inverseImageVertex hq) (inverseImageVertex hr))
    (U : X _⦋0⦌) : (inverseImageEdgeAt c U).edge =
      (inverseImageEvaluation U D).app (op ⦋1⦌) c.edge := by
  rfl

/-- The value at `U` of an equivalence of inverse image functors is an equivalence. -/
theorem isIso_homMk_inverseImageEdgeAt {q r : X ⟶ D} {hq : IsInverseImageFunctor q}
    {hr : IsInverseImageFunctor r} (c : Edge (inverseImageVertex hq) (inverseImageVertex hr))
    [IsIso (homMk c)] (U : X _⦋0⦌) : IsIso (homMk (inverseImageEdgeAt c U)) := by
  have h : IsIso (homMk (c.map (inverseImageEvaluation U D))) :=
    inferInstanceAs (IsIso ((mapHomotopyCategory (inverseImageEvaluation U D)).map (homMk c)))
  have key {x y x' y' : D _⦋0⦌} (e : Edge x y) (hx : x = x') (hy : y = y') [IsIso (homMk e)] :
      IsIso (homMk (e.ofEq hx hy)) := by
    subst hx hy
    exact ‹IsIso (homMk e)›
  exact key _ _ _

private theorem mem_pointedObjects_edge {C : SSet.{u}}
    {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v w)
    (hv : v ∈ (pointedObjects C).obj (op ⦋0⦌)) (hw : w ∈ (pointedObjects C).obj (op ⦋0⦌)) :
    F.edge ∈ (pointedObjects C).obj (op ⦋1⦌) := by
  rw [pointedObjects_eq_fullSubcategory, mem_fullSubcategory_obj_zero] at hv hw
  rw [pointedObjects_eq_fullSubcategory, mem_fullSubcategory_obj]
  intro f
  have hf : f = SimplexCategory.δ (1 : Fin 2) ∨ f = SimplexCategory.δ (0 : Fin 2) := by
    have h (i : Fin 2) (g : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) (hi : g.toOrderHom 0 = i) :
        f.toOrderHom 0 = i → f = g := by
      intro hfi
      ext j : 3
      fin_cases j
      exact hfi.trans hi.symm
    rcases Fin.exists_fin_two.1 ⟨f.toOrderHom 0, rfl⟩ with h₀ | h₀
    · exact Or.inl (h 0 _ rfl h₀)
    · exact Or.inr (h 1 _ rfl h₀)
  rcases hf with rfl | rfl
  · exact (congrArg (fun x ↦ stronglyFinal C ((mapHomotopyCategory (arrowEndpoint C 0)).obj
      (HomotopyCategory.mk x))) F.src_eq).mpr hv
  · exact (congrArg (fun x ↦ stronglyFinal C ((mapHomotopyCategory (arrowEndpoint C 0)).obj
      (HomotopyCategory.mk x))) F.tgt_eq).mpr hw

private theorem arrowEndpoint_zero_vertex {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) :
    (arrowEndpoint C 0).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C (SSet.yonedaEquiv.symm e.edge)) =
      x := by
  refine (evalAtVertex_app_functionSpaceVertexEquiv _ _).trans ?_
  have h := e.δ_one_yonedaEquiv_symm
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'

/-- **Arrows of pairs.** An arrow `c : q ⟶ r` of inverse image functors lifts to an arrow of pairs
from `(q, β)` to `(r, γ)` if and only if `c_U ∘ β` is the composite of `γ` with an arrow between the
final objects. -/
theorem exists_edge_sectionPair_iff (hD : IsInfinityTopos.{u, u + 1} D) {q r : X ⟶ D}
    {hq : IsInverseImageFunctor q} {hr : IsInverseImageFunctor r} {o o' : D _⦋0⦌}
    (β : Edge o (q.app (op ⦋0⦌) U)) (ho : IsFinal D o) (γ : Edge o' (r.app (op ⦋0⦌) U))
    (ho' : IsFinal D o') (c : Edge (inverseImageVertex hq) (inverseImageVertex hr)) :
    (∃ E : Edge (sectionPair hD hq β ho) (sectionPair hD hr γ ho'),
      (pullback.snd (pointedObjectsTarget D) (inverseImageEvaluation U D)).app (op ⦋1⦌) E.edge =
        c.edge) ↔
      ∃ t : Edge o o', homMk β ≫ homMk (inverseImageEdgeAt c U) = homMk t ≫ homMk γ := by
  have := hD.quasicategory_ambient
  have hside {x y : D _⦋0⦌} (δ : Edge x y) : δ.edge = (arrowVertexEdge
      (functionSpaceVertexEquiv _ D (SSet.yonedaEquiv.symm δ.edge))).edge := by
    rw [arrowVertexEdge_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
  constructor
  · rintro ⟨E, hE⟩
    let F := ((E.map (pullback.fst (pointedObjectsTarget D) (inverseImageEvaluation U D))).map
      (pointedObjects D).ι).ofEq (sectionPair_fst hD hq β ho) (sectionPair_fst hD hr γ ho')
    let t : Edge o o' := (F.map (arrowEndpoint D 0)).ofEq (arrowEndpoint_zero_vertex β)
      (arrowEndpoint_zero_vertex γ)
    refine ⟨t, (isSquareWithSides_uncurry F (xa := β) (xb := t) (ac := inverseImageEdgeAt c U)
      (bc := γ) (hside β) ?_ ?_ (hside γ)).homMk_comp_eq⟩
    · rfl
    · refine (congrArg ((inverseImageEvaluation U D).app (op ⦋1⦌)) hE.symm).trans ?_
      exact (ConcreteCategory.congr_hom (congr_app (pullback.condition
        (f := pointedObjectsTarget D) (g := inverseImageEvaluation U D)) (op ⦋1⦌)) E.edge).symm
  · rintro ⟨t, ht⟩
    obtain ⟨s, hs⟩ := exists_square_of_comp_eq β t (inverseImageEdgeAt c U) γ ht
    obtain ⟨F, -, -, hF⟩ := exists_edge_of_square hs (hside β) (hside γ)
    let F' : (pointedObjects D : SSet.{u + 1}) _⦋1⦌ := ⟨F.edge, mem_pointedObjects_edge F
      ((sectionPair_fst hD hq β ho) ▸ Subtype.property _)
      ((sectionPair_fst hD hr γ ho') ▸ Subtype.property _)⟩
    have hF' : SSet.yonedaEquiv.symm F' ≫ pointedObjectsTarget D =
        SSet.yonedaEquiv.symm c.edge ≫ inverseImageEvaluation U D := by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm hF.symm
    let E := SSet.yonedaEquiv (pullback.lift _ _ hF')
    have h₁ : (pullback.fst (pointedObjectsTarget D) (inverseImageEvaluation U D)).app (op ⦋1⦌) E =
        F' := by
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    have h₂ : (pullback.snd (pointedObjectsTarget D) (inverseImageEvaluation U D)).app (op ⦋1⦌) E =
        c.edge := by
      rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
    refine ⟨Edge.mk E ?_ ?_, h₂⟩
    · refine sectionPairs_vertex_ext ?_ ?_
      · refine (congrArg Subtype.val ((SSet.δ_naturality_apply (pullback.fst _ _) 1 E).trans
          (congrArg _ h₁))).trans (F.src_eq.trans (sectionPair_fst hD hq β ho).symm)
      · exact ((SSet.δ_naturality_apply (pullback.snd _ _) 1 E).trans (congrArg _ h₂)).trans
          (c.src_eq.trans (sectionPair_snd hD hq β ho).symm)
    · refine sectionPairs_vertex_ext ?_ ?_
      · refine (congrArg Subtype.val ((SSet.δ_naturality_apply (pullback.fst _ _) 0 E).trans
          (congrArg _ h₁))).trans (F.tgt_eq.trans (sectionPair_fst hD hr γ ho').symm)
      · exact ((SSet.δ_naturality_apply (pullback.snd _ _) 0 E).trans (congrArg _ h₂)).trans
          (c.tgt_eq.trans (sectionPair_snd hD hr γ ho').symm)

end

end HigherToposTheory
