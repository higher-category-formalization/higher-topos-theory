module

public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.PrintedYonedaMapping

/-!
# Limits of local objects

Let `S` be a class of arrows of an ∞-category `C`. An object `z` is `S`-local if precomposition with
every arrow of `S` is an equivalence on the mapping spaces into `z`
([HTT, Definition 5.5.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=491)). This file
proves that the limit of a diagram of `S`-local objects is `S`-local, for diagrams of any shape and
without a hypothesis on `C` (`LocalEquivalences.isLocal_of_isLimitDiagram`).

For an arrow `f : a ⟶ b`, let `H_f : C ⟶ Fun(Δ¹, 𝒮)` be the functor which sends `z` to the arrow
`Map(b, z) ⟶ Map(a, z)`. Each of its two values is corepresentable, so `H_f` preserves limits. A
limit of equivalences in `Fun(Δ¹, 𝒮)` is an equivalence. The Book writes `C` as `(C.op).op`, so that
corepresentable functors on `C` are the presheaves represented by objects of `C.op`.

Private declarations of `StronglySaturatedLocalEquivalences` and `PrintedYonedaLimits` are used for
limits in functor categories and for cones in the next universe.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace LocalEquivalences

private abbrev Up := SSet.uliftFunctor.{u + 1, u}

/-- The functor attached to a value of `G : T ⟶ Fun(A, X)`. -/
theorem functionSpaceVertexEquiv_symm_app {A T X : SSet.{u}} (G : T ⟶ (ihom A).obj X)
    (t : T _⦋0⦌) : (SSet.functionSpaceVertexEquiv A X).symm (G.app (op ⦋0⦌) t) =
      lift (𝟙 A) (SSet.const t) ≫ uncurry G := by
  apply (SSet.functionSpaceVertexEquiv A X).injective
  apply SSet.yonedaEquiv.symm.injective
  simp only [SSet.functionSpaceVertexEquiv, Equiv.apply_symm_apply, Equiv.trans_apply,
    curryHomEquiv'_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry',
    ← curry_natural_left, CartesianMonoidalCategory.rightUnitor_hom, whiskerLeft_fst_assoc,
    Equiv.symm_apply_apply]
  rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
  congr 1

/-- The map of presheaves on `C.op` represented by an arrow of `C`. -/
private def representedArrow {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Up.obj C.op.op)).obj spaces.{u} :=
  (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ Up.map (edgeOp f) ≫ printedYonedaEmbedding C.op

/-- The functor `z ↦ (Map(b, z) ⟶ Map(a, z))` for an arrow `f : a ⟶ b`. -/
private def precompositionFunctor {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    Up.obj C.op.op ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
  curry (lift (snd _ _) (fst _ _) ≫ uncurry (representedArrow f))

private theorem edgeOfArrowVertex_precompositionFunctor {C : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ C) (w : (Up.obj C.op.op) _⦋0⦌) :
    edgeOfArrowVertex ((precompositionFunctor f).app (op ⦋0⦌) w) =
      representedArrow f ≫ evalAtVertex w spaces.{u} := by
  rw [comp_evalAtVertex]
  unfold edgeOfArrowVertex precompositionFunctor
  rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, uncurry_natural_left,
    uncurry_curry, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem precompositionFunctor_eval {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C)
    (i : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    ∃ x : C.op _⦋0⦌, precompositionFunctor f ≫ evalAtVertex i spaces.{u} =
      printedYonedaPresheaf x := by
  refine ⟨(((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ Up.map (edgeOp f)).app (op ⦋0⦌) i).down, ?_⟩
  let g := (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ Up.map (edgeOp f)
  have h := functionSpaceVertexEquiv_symm_app (printedYonedaEmbedding C.op)
    (g.app (op ⦋0⦌) i)
  refine Eq.trans ?_ h.symm
  rw [comp_evalAtVertex]
  unfold precompositionFunctor representedArrow
  have hg : (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ Up.map (edgeOp f) ≫ printedYonedaEmbedding C.op =
      g ≫ printedYonedaEmbedding C.op := (Category.assoc _ _ _).symm
  rw [uncurry_curry, hg, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]

/-- **Local objects are closed under limits.** Let `q` be a limit diagram in an ∞-category `C` and
`S` a class of arrows of `C`. If all the objects of the diagram are `S`-local, then so is the
limit. -/
theorem isLocal_of_isLimitDiagram {C K : SSet.{u}} [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) {q : simplicialLeftCone K ⟶ C} (hq : IsLimitDiagram q)
    (h : ∀ k : K _⦋0⦌, IsLocal S ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k)) :
    IsLocal S (q.app (op ⦋0⦌) (simplicialLeftConeVertex K)) := by
  intro f hf
  let : C.op.Quasicategory := quasicategory_op
  let : C.op.op.Quasicategory := quasicategory_op
  let r := (printedYonedaLiftedConeIso K).inv ≫ Up.map (q ≫ (opOpIso C).inv)
  have hr : IsLimitDiagram r := isLimitDiagram_printedYonedaLiftedCone _
    ((isLimitDiagram_iff_of_iso_right (opOpIso C).symm q).2 hq)
  have ht : IsLimitDiagram (r ≫ precompositionFunctor f) := by
    refine limitDiagram_of_pointwise _ fun i ↦ ?_
    obtain ⟨x, hx⟩ := precompositionFunctor_eval f i
    rw [Category.assoc, hx]
    exact isLimitDiagram_printedYonedaPresheaf (A := C.op) r hr x
  have key (z : C _⦋0⦌) : edgeOfArrowVertex ((precompositionFunctor f).app (op ⦋0⦌)
      (ULift.up (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm z)))) = representedEdge z f := by
    rw [edgeOfArrowVertex_precompositionFunctor]
    rfl
  have hlim := mem_rightOrthogonal_of_isLimitDiagram
    (exists_limit_liftedShape_spaces K) ht (S := Set.univ) (fun x ↦ by
      rw [rightOrthogonal_univ_iff]
      have := h x.down f hf
      rw [← key] at this
      have hr' : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Up.obj K) ≫ r =
          Up.map ((simplicialLeftConeDiagram.app K ≫ q) ≫ (opOpIso C).inv) := by
        change simplicialLeftConeDiagram.app (Up.obj K) ≫ _ ≫ _ = _
        rw [← Category.assoc, printedYonedaLiftedConeIso_diagram, ← Functor.map_comp,
          Category.assoc]
      have hx := congrArg (fun g ↦ g.app (op ⦋0⦌) x) hr'
      change r.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Up.obj K)).app _ x) = _ at hx
      change IsEquivalenceEdge (edgeOfArrowVertex ((precompositionFunctor f).app (op ⦋0⦌)
        (r.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Up.obj K)).app _ x))))
      rw [hx]
      exact this)
  rw [rightOrthogonal_univ_iff] at hlim
  rw [← key]
  have hpt : (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Up.obj K)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = simplicialLeftConeVertex (Up.obj K) := by
    change (simplicialLeftConePoint.app (Up.obj K)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = _
    unfold simplicialLeftConeVertex
    rw [← Category.id_comp (simplicialLeftConePoint.app (Up.obj K)), SSet.yonedaEquiv_comp]
    apply congrArg ((simplicialLeftConePoint.app (Up.obj K)).app (op ⦋0⦌))
    apply stdSimplex.obj₀Equiv.injective
    exact Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm
  rw [hpt] at hlim
  change IsEquivalenceEdge (edgeOfArrowVertex ((precompositionFunctor f).app (op ⦋0⦌)
    ((Up.map (q ≫ (opOpIso C).inv)).app (op ⦋0⦌) ((printedYonedaLiftedConeIso K).inv.app (op ⦋0⦌)
      (simplicialLeftConeVertex (Up.obj K)))))) at hlim
  rw [liftedCone_apex] at hlim
  exact hlim

end LocalEquivalences

end

end HigherToposTheory
