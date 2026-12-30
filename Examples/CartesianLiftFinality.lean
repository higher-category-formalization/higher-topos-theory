module
import HigherToposTheory.Chapter2.CartesianLiftFinality
import all HigherToposTheory.Chapter2.CartesianLiftSliceComparison
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import HigherToposTheory.Chapter4.SingularGroupoidCompletion

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories (IsFinal)
namespace HigherToposTheory.CartesianLiftFinalityExamples
open CartesianLiftSliceComparison
noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev p : I ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
private abbrev A := cartesianLiftStrictFiber (𝟙 I) p
private abbrev π : A ⟶ I :=
  pullback.fst _ _ ≫ simplicialOvercategoryProjection (targetFace ≫ 𝟙 I)

private theorem π_mono : Mono π := by
  constructor
  intro T f g h
  apply pullback.hom_ext
  · let r := targetFace ≫ 𝟙 I
    let F := simplicialOvercategoryHomEquiv r T
    apply F.injective
    apply Subtype.ext
    have hfree : (f ≫ pullback.fst _ _) ≫ simplicialOvercategoryProjection r =
        (g ≫ pullback.fst _ _) ≫ simplicialOvercategoryProjection r := by
      simpa only [Category.assoc] using h
    rw [simplicialOvercategoryProjection_homEquiv, simplicialOvercategoryProjection_homEquiv] at hfree
    apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
    intro v
    rcases simplicialJoin_vertex_mem_range T Δ[0] v with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hfree (op ⦋0⦌)) x
    · have hh := (F (f ≫ pullback.fst _ _)).property.trans (F (g ≫ pullback.fst _ _)).property.symm
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hh (op ⦋0⦌)) x
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The triangle 0 → 1 → 1 supplies the inverse to the source projection. -/
private def fiberIso : A ≅ I := by
  let r := targetFace ≫ 𝟙 I
  let F := simplicialOvercategoryHomEquiv r I
  let t := (simplicialJoinStdIso.{0} 1 0).hom ≫ stdSimplex.map (SimplexCategory.σ 1)
  have ht : simplicialJoinInr I Δ[0] ≫ t = r := by
    unfold t r targetFace I
    rw [← Category.assoc, simplicialJoinStdIso_inr, ← Functor.map_comp, Category.comp_id]
    exact congrArg stdSimplex.map (by decide)
  let s := F.symm ⟨t, ht⟩
  have hs : s ≫ simplicialOvercategoryProjection r = 𝟙 I := by
    rw [simplicialOvercategoryProjection_homEquiv]
    change simplicialJoinInl I Δ[0] ≫ (F (F.symm ⟨t, ht⟩)).val = _
    rw [Equiv.apply_symm_apply]
    change simplicialJoinInl I Δ[0] ≫ t = _
    unfold t I
    rw [← Category.assoc, simplicialJoinStdIso_inl, ← Functor.map_comp, ← stdSimplex.map_id]
    exact congrArg stdSimplex.map (by decide)
  have w : s ≫ cartesianLiftTargetSliceChange (𝟙 I) p =
      p ≫ cartesianLiftSlicePoint (𝟙 I ≫ p) := by
    apply (simplicialOvercategoryHomEquiv _ I).injective
    apply Subtype.ext
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let i : I ⟶ A := pullback.lift s p w
  have hi : i ≫ π = 𝟙 I := by
    unfold i π
    rw [pullback.lift_fst_assoc]
    exact hs
  have := π_mono
  exact ⟨π, i, (cancel_mono π).mp (by rw [Category.assoc, hi, Category.comp_id, Category.id_comp]), hi⟩

example : ¬ A.KanComplex := by
  intro h
  exact not_kanComplex_stdSimplex_one (isFibrant_of_fibration fiberIso.inv)

private instance : InnerFibration p :=
  (quasicategory_iff_of_isTerminal p stdSimplex.isTerminalObj₀).1 inferInstance

example : A.Quasicategory := cartesianLiftStrictFiber_quasicategory _ _

/-- The constant lift at the terminal vertex is Cartesian and hence final. -/
example :
    let e : I ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm 1)
    IsFinal (cartesianLiftStrictFiber e p)
      ((cartesianLiftStrictPoint e p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
  cartesianLiftStrictPoint_isFinal _ _ (isPCartesianEdge_const p _)

/-- The nondegenerate lift is not final. Its source is 0 and no edge starts at 1 and ends at 0. -/
example : ¬ IsFinal A
    ((cartesianLiftStrictPoint (𝟙 I) p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  have hπ : cartesianLiftStrictPoint (𝟙 I) p ≫ π = stdSimplex.δ (1 : Fin 2) := by
    unfold cartesianLiftStrictPoint π
    rw [pullback.lift_fst_assoc, simplicialOvercategoryProjection_homEquiv]
    unfold cartesianLiftSlicePoint
    rw [Equiv.apply_symm_apply]
    change simplicialJoinInl Δ[0] Δ[0] ≫ (simplicialJoinStdIso 0 0).hom ≫ 𝟙 I = _
    rw [Category.comp_id, simplicialJoinStdIso_inl]
    exact congrArg stdSimplex.map (by decide)
  intro h
  obtain ⟨e, h₁, h₀⟩ := h.exists_hom (fiberIso.inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
  let a := π.app (op ⦋1⦌) e
  have hv (i : Fin 2) : I.δ i a = π.app (op ⦋0⦌) (A.δ i e) :=
    (ConcreteCategory.congr_hom (π.naturality (SimplexCategory.δ i).op) e).symm
  have hsrc : a 0 = 1 := by
    have he := hv 1
    rw [h₁] at he
    have hi := ConcreteCategory.congr_hom (NatTrans.congr_app fiberIso.inv_hom_id (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 1)
    exact congrArg (fun v : I _⦋0⦌ => v 0) (he.trans hi)
  have htgt : a 1 = 0 := by
    have he := hv 0
    rw [h₀] at he
    have hi := ConcreteCategory.congr_hom (NatTrans.congr_app hπ (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
    exact congrArg (fun v : I _⦋0⦌ => v 0) (he.trans hi)
  have hle : a 0 ≤ a 1 := a.down.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [hsrc, htgt] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

end
end HigherToposTheory.CartesianLiftFinalityExamples
