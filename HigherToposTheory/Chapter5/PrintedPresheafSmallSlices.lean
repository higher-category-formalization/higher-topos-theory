module

import all HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import all HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
public import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit

/-!
# Small comma slices for the printed Yoneda embedding

In [HTT Lemma 5.1.5.5(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=344),
the actual slice over a presheaf admits a small presentation. A simplex of
the original Yoneda comma object is a cone on a simplex of the original
index with the presheaf at its endpoint. Transposing that cone fixes its
labels on every vertex of the product with the original opposite index.
In the realization–singular model of spaces, the remaining coherent
simplex labels belong to the universe of the Kan-complex homs.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open CartesianMonoidalCategory (lift)

private abbrev vertexAtSimplex {K : SSet.{u+1}} {d : SimplexCategoryᵒᵖ}
    (x : K.obj d) (k : Fin (d.unop.len + 1)) : K _⦋0⦌ :=
  K.map (SimplexCategory.const ⦋0⦌ d.unop k).op x

private abbrev spaceSimplexLabel {d : SimplexCategoryᵒᵖ} (z : spaces.{u}.obj d) :
    EnrichedFunctor SSet.{u} (cosimplicialThickening.{u}.obj d.unop) KanCat.{u} :=
  z

private theorem small_maps_to_spaces_fixed_vertices {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K]
    (v : K _⦋0⦌ → spaces.{u} _⦋0⦌) :
    Small.{u} {f : K ⟶ spaces.{u} // ∀ x : K _⦋0⦌, f.app (op ⦋0⦌) x = v x} := by
  classical
  let row (d : SimplexCategoryᵒᵖ) (x : K.obj d) :=
    {z : spaces.{u}.obj d // ∀ k : Fin (d.unop.len + 1),
      (spaceSimplexLabel z).obj ⟨⟨k⟩⟩ =
        (spaceSimplexLabel (v (vertexAtSimplex x k))).obj ⟨⟨0⟩⟩}
  let (d : SimplexCategoryᵒᵖ) (x : K.obj d) : Small.{u} (row d x) := by
    apply small_of_fixed_objects (fun z : row d x ↦ spaceSimplexLabel z.val)
    · intro z w h
      exact Subtype.ext h
    · rintro z w ⟨⟨k⟩⟩
      exact (z.property k).trans (w.property k).symm
  let encode (f : {f : K ⟶ spaces.{u} // ∀ x : K _⦋0⦌, f.app (op ⦋0⦌) x = v x})
      (d : SimplexCategoryᵒᵖ) (x : K.obj d) : row d x := ⟨f.val.app d x, fun k ↦ by
    let α := SimplexCategory.const ⦋0⦌ d.unop k
    have he := ConcreteCategory.congr_hom (f.val.naturality α.op) x
    change f.val.app (op ⦋0⦌) (vertexAtSimplex x k) =
      spaces.{u}.map α.op (f.val.app d x) at he
    rw [f.property] at he
    have h := congrArg (fun w : spaces.{u} _⦋0⦌ ↦ (spaceSimplexLabel w).obj ⟨⟨0⟩⟩) he
    exact h.symm⟩
  apply small_of_injective (f := encode)
  intro f g h
  apply Subtype.ext
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact congrArg Subtype.val (congrFun (congrFun h d) x)

private theorem uncurry_app_vertex {B C D : SSet.{u+1}} (f : C ⟶ (ihom B).obj D)
    (s : B _⦋0⦌) (t : C _⦋0⦌) :
    (uncurry f).app (op ⦋0⦌) (s, t) = (evalAtVertex s D).app (op ⦋0⦌) (f.app (op ⦋0⦌) t) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (comp_evalAtVertex s f) (op ⦋0⦌)) t
  change (evalAtVertex s D).app (op ⦋0⦌) (f.app (op ⦋0⦌) t) =
    (uncurry f).app (op ⦋0⦌) ((lift (SSet.const s) (𝟙 C)).app (op ⦋0⦌) t) at h
  have ht : (lift (SSet.const s) (𝟙 C)).app (op ⦋0⦌) t = (s,t) := by
    change ((SSet.const (X := C) s).app (op ⦋0⦌) t, t) = (s,t)
    simp [SSet.const_app, SimplexCategory.const_eq_id]
  rw [ht] at h
  exact h.symm

private theorem small_fixed_presheaf_cones (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌)
    (n : ℕ) (b : (Δ[n] : SSet.{u+1}) ⟶ (SSet.uliftFunctor.{u+1,u}).obj A) :
    Small.{u} {c : simplicialRightCone (Δ[n] : SSet.{u+1}) ⟶ printedPresheaves A //
      simplicialRightConeDiagram.app (Δ[n] : SSet.{u+1}) ≫ c = b ≫ printedYonedaEmbedding A ∧
      simplicialRightConePoint.app (Δ[n] : SSet.{u+1}) ≫ c = SSet.const X} := by
  classical
  let K := simplicialRightCone (Δ[n] : SSet.{u+1})
  let O := (SSet.uliftFunctor.{u+1,u}).obj A.op
  let Q := {c : K ⟶ printedPresheaves A //
    simplicialRightConeDiagram.app (Δ[n] : SSet.{u+1}) ≫ c = b ≫ printedYonedaEmbedding A ∧
    simplicialRightConePoint.app (Δ[n] : SSet.{u+1}) ≫ c = SSet.const X}
  by_cases hQ : Nonempty Q
  · let c₀ := Classical.choice hQ
    let : FunctorToTypes.Small.{u} O := fun d ↦
      small_of_injective (ULift.down_injective : Function.Injective
        (ULift.down : ULift.{u+1} (A.op.obj d) → A.op.obj d))
    let : FunctorToTypes.Small.{u} K := fun d ↦ small_of_injective
      (((simplicialJoinStdIso.{u+1} n 0).app d).toEquiv.injective)
    let : FunctorToTypes.Small.{u} (O ⊗ K) := fun d ↦ inferInstanceAs (Small.{u} (O.obj d × K.obj d))
    have hc (c : Q) (y : K _⦋0⦌) : c.val.app (op ⦋0⦌) y = c₀.val.app (op ⦋0⦌) y := by
      rcases simplicialJoin_vertex_mem_range (Δ[n] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) y with
        ⟨z, rfl⟩ | ⟨z, rfl⟩
      · exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (c.property.1.trans c₀.property.1.symm) (op ⦋0⦌)) z
      · exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (c.property.2.trans c₀.property.2.symm) (op ⦋0⦌)) z
    let v : (O ⊗ K) _⦋0⦌ → spaces.{u} _⦋0⦌ := (uncurry c₀.val).app (op ⦋0⦌)
    let := small_maps_to_spaces_fixed_vertices v
    let encode (c : Q) : {g : O ⊗ K ⟶ spaces.{u} // ∀ x : (O ⊗ K) _⦋0⦌, g.app (op ⦋0⦌) x = v x} :=
      ⟨uncurry c.val, fun ⟨s, y⟩ ↦ by
        change (uncurry c.val).app (op ⦋0⦌) (s,y) = (uncurry c₀.val).app (op ⦋0⦌) (s,y)
        rw [uncurry_app_vertex, uncurry_app_vertex, hc]⟩
    apply small_of_injective (f := encode)
    intro c d h
    exact Subtype.ext (uncurry_injective (congrArg Subtype.val h))
  · let : IsEmpty Q := not_nonempty_iff.mp hQ
    exact small_of_injective (f := fun _ : Q ↦ PUnit.unit) fun c _ _ ↦ isEmptyElim c

set_option backward.isDefEq.respectTransparency false in
/-- The actual original Yoneda comma slice is degreewise small in the
universe of presheaf values, before any cofinal replacement. -/
theorem printedYonedaDensityIndex_degreewiseSmall (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) :
    FunctorToTypes.Small.{u} (printedYonedaDensityIndex A X) := by
  rintro ⟨⟨n⟩⟩
  let U := (SSet.uliftFunctor.{u+1,u}).obj A
  let J := printedYonedaEmbedding A
  let X₀ : (Δ[0] : SSet.{u+1}) ⟶ printedPresheaves A := SSet.const X
  let π := simplicialOvercategoryProjection X₀
  let K := printedYonedaDensityIndex A X
  let Q := (Δ[n] : SSet.{u+1})
  let E (b : U _⦋n⦌) := {c : simplicialRightCone Q ⟶ printedPresheaves A //
    simplicialRightConeDiagram.app Q ≫ c = SSet.yonedaEquiv.symm b ≫ J ∧
    simplicialRightConePoint.app Q ≫ c = X₀}
  let : Small.{u} (U _⦋n⦌) :=
    small_of_injective (ULift.down_injective : Function.Injective
      (ULift.down : ULift.{u+1} (A _⦋n⦌) → A _⦋n⦌))
  let (b : U _⦋n⦌) : Small.{u} (E b) := small_fixed_presheaf_cones A X n (SSet.yonedaEquiv.symm b)
  let encode (z : K _⦋n⦌) : Σ b, E b := by
    let az : Q ⟶ K := SSet.yonedaEquiv.symm z
    let b := (pullback.snd π J).app (op ⦋n⦌) z
    let w := simplicialOvercategoryHomEquiv X₀ Q (az ≫ pullback.fst π J)
    refine ⟨b, w.val, ?_, w.property⟩
    change simplicialJoinInl Q Δ[0] ≫ w.val = _
    rw [← simplicialOvercategoryProjection_homEquiv, Category.assoc, pullback.condition,
      ← Category.assoc, SSet.yonedaEquiv_symm_comp]
  apply small_of_injective (f := encode)
  intro z z' h
  have h₀ : (encode z).1 = (encode z').1 := congrArg Sigma.fst h
  have h₁ : (encode z).2.val = (encode z').2.val :=
    congrArg (fun p : Σ b, E b ↦ p.2.val) h
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · exact (simplicialOvercategoryHomEquiv X₀ Q).injective (Subtype.ext h₁)
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h₀

/-- The full image slice over an original presheaf has a genuinely small
presentation, categorically equivalent via the original Yoneda slice map. -/
theorem exists_small_categoricalEquivalence_printedYonedaRepresentableSlice (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) :
    ∃ (K : SSet.{u}) (q : (SSet.uliftFunctor.{u+1,u}).obj K ⟶
      PointwiseKanExtension.relativeLink (printedYonedaRepresentables A).ι
        (SSet.const X : (Δ[0] : SSet.{u+1}) ⟶ printedPresheaves A)),
      SSet.categoricalEquivalences q := by
  let := printedYonedaDensityIndex_degreewiseSmall A X
  let K := printedYonedaDensityIndex A X
  let e := simplicialShrinkLiftIso K
  exact ⟨FunctorToTypes.shrink.{u} K, e.hom ≫ printedYonedaDensityToRepresentables A X,
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (categoricalEquivalences_printedYonedaDensityToRepresentables_any A X)⟩

end
end HigherToposTheory
end
