module

public import HigherToposTheory.Chapter5.AccessibleFunctorFiberTransport
import all HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import all HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import all HigherToposTheory.Chapter4.PointedSectionSpaces

/-!
# Small slices of original functor categories in a presheaf model

The labels of a cone on a simplex of the actual generator functor category
are fixed at its vertices by the base simplex and the tip. Two successive
transpositions identify those labels in the value universe of spaces.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped CategoryTheory.MonoidalCategory Simplicial

universe u v

namespace HigherToposTheory.FunctorAccessibility

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem small_fixed_functor_cones
    {O K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} O] [FunctorToTypes.Small.{u} K]
    (j : C ⟶ (ihom O).obj spaces.{u}) [Mono j] (n : ℕ)
    (b : (Δ[n] : SSet.{u + 1}) ⟶ (ihom K).obj C) (p : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj C) :
    Small.{u} {c : simplicialRightCone (Δ[n] : SSet.{u + 1}) ⟶ (ihom K).obj C //
      simplicialRightConeDiagram.app (Δ[n] : SSet.{u + 1}) ≫ c = b ∧
      simplicialRightConePoint.app (Δ[n] : SSet.{u + 1}) ≫ c = p} := by
  classical
  let T := (Δ[n] : SSet.{u + 1})
  let R := simplicialRightCone T
  let Q := {c : R ⟶ (ihom K).obj C //
    simplicialRightConeDiagram.app T ≫ c = b ∧ simplicialRightConePoint.app T ≫ c = p}
  by_cases hQ : Nonempty Q
  · let c₀ := Classical.choice hQ
    let : FunctorToTypes.Small.{u} R := fun d ↦
      small_of_injective (((simplicialJoinStdIso.{u + 1} n 0).app d).toEquiv.injective)
    let : FunctorToTypes.Small.{u} (K ⊗ R) := fun d ↦ inferInstanceAs (Small.{u} (K.obj d × R.obj d))
    let : FunctorToTypes.Small.{u} (O ⊗ (K ⊗ R)) :=
      fun d ↦ inferInstanceAs (Small.{u} (O.obj d × (K ⊗ R).obj d))
    have hc (c : Q) (y : R _⦋0⦌) : c.val.app (op ⦋0⦌) y = c₀.val.app (op ⦋0⦌) y := by
      rcases simplicialJoin_vertex_mem_range T (Δ[0] : SSet.{u + 1}) y with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (c.property.1.trans c₀.property.1.symm) (op ⦋0⦌)) z
      · exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (c.property.2.trans c₀.property.2.symm) (op ⦋0⦌)) z
    let G (c : Q) : O ⊗ (K ⊗ R) ⟶ spaces.{u} := uncurry (uncurry c.val ≫ j)
    let f : (O ⊗ (K ⊗ R)) _⦋0⦌ → spaces.{u} _⦋0⦌ := (G c₀).app (op ⦋0⦌)
    let := small_maps_to_spaces_fixed_vertices f
    let encode (c : Q) : {g : O ⊗ (K ⊗ R) ⟶ spaces.{u} //
        ∀ x : (O ⊗ (K ⊗ R)) _⦋0⦌, g.app (op ⦋0⦌) x = f x} :=
      ⟨G c, fun ⟨s, k, y⟩ ↦ by
        change (G c).app (op ⦋0⦌) (s, (k, y)) = (G c₀).app (op ⦋0⦌) (s, (k, y))
        dsimp only [G]
        rw [uncurry_app_vertex, uncurry_app_vertex]
        change (evalAtVertex s spaces).app (op ⦋0⦌)
            (j.app (op ⦋0⦌) ((uncurry c.val).app (op ⦋0⦌) (k, y))) =
          (evalAtVertex s spaces).app (op ⦋0⦌)
            (j.app (op ⦋0⦌) ((uncurry c₀.val).app (op ⦋0⦌) (k, y)))
        rw [uncurry_app_vertex, uncurry_app_vertex, hc]⟩
    apply small_of_injective (f := encode)
    intro c c' h
    apply Subtype.ext
    apply uncurry_injective
    apply (cancel_mono j).1
    exact uncurry_injective (congrArg Subtype.val h)
  · let : IsEmpty Q := not_nonempty_iff.mp hQ
    exact small_of_injective (f := fun _ : Q ↦ PUnit.unit) fun c _ _ ↦ isEmptyElim c

set_option backward.isDefEq.respectTransparency false in
/-- The literal comma over a functor in a subcategory of presheaves
is degreewise small when the parameter and generator have small degrees. -/
theorem degreewiseSmall_joinDiagramComma_of_monoToPresheaves
    {O K B C : SSet.{u + 1}} [FunctorToTypes.Small.{u} O] [FunctorToTypes.Small.{u} K]
    [FunctorToTypes.Small.{u} B]
    (j : C ⟶ (ihom O).obj spaces.{u}) [Mono j] (i : B ⟶ C) (F : K ⟶ C) :
    FunctorToTypes.Small.{u} (joinComma ((ihom K).map i) (functionSpaceDiagramPoint F)) := by
  rintro ⟨⟨n⟩⟩
  let D := (ihom K).obj B
  let J := (ihom K).map i
  let p := functionSpaceDiagramPoint F
  let π := simplicialOvercategoryProjection p
  let S := joinComma J p
  let T := (Δ[n] : SSet.{u + 1})
  let : FunctorToTypes.Small.{u} D := degreewiseSmall_functorSimplicialSet K B
  let : Small.{u} (D _⦋n⦌) := ‹FunctorToTypes.Small.{u} D› (op ⦋n⦌)
  let E (b : D _⦋n⦌) := {c : simplicialRightCone T ⟶ (ihom K).obj C //
    simplicialRightConeDiagram.app T ≫ c = SSet.yonedaEquiv.symm b ≫ J ∧
    simplicialRightConePoint.app T ≫ c = p}
  let (b : D _⦋n⦌) : Small.{u} (E b) := small_fixed_functor_cones j n _ p
  let encode (z : S _⦋n⦌) : Σ b, E b := by
    let az : T ⟶ S := SSet.yonedaEquiv.symm z
    let b := (pullback.snd π J).app (op ⦋n⦌) z
    let w := simplicialOvercategoryHomEquiv p T (az ≫ pullback.fst π J)
    refine ⟨b, w.val, ?_, w.property⟩
    change simplicialJoinInl T Δ[0] ≫ w.val = _
    rw [← simplicialOvercategoryProjection_homEquiv, Category.assoc, pullback.condition,
      ← Category.assoc, SSet.yonedaEquiv_symm_comp]
  apply small_of_injective (f := encode)
  intro z z' h
  have h₀ : (encode z).1 = (encode z').1 := congrArg Sigma.fst h
  have h₁ : (encode z).2.val = (encode z').2.val :=
    congrArg (fun p : Σ b, E b ↦ p.2.val) h
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · exact (simplicialOvercategoryHomEquiv p T).injective (Subtype.ext h₁)
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h₀

end

end HigherToposTheory.FunctorAccessibility
