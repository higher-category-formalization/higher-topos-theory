module

public import HigherToposTheory.Chapter6.SpacesSliceCoskeleton

/-!
# The boundary test for final relative truncation in spaces

For a Kan fibration replacement, lifting against the boundaries through `n`
is equivalent to the mapping test of HTT Corollary 6.5.1.14 at level `n-1`.
For the converse, its relative coskeleton projects by a trivial Kan fibration.
The unit need not be monic, but regarding simplices as discrete rows lets us
apply the strict realization criterion to its low-degree isomorphisms.
-/

public section

noncomputable section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet MorphismProperty
open HigherToposTheory.RealizationConnectivity HigherToposTheory.BisimplicialDiagonal
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.SpacesSliceMapping

variable {X Y : SSet.{u}} (q : X ⟶ Y) (n : ℕ)

/-- Low boundary lifts suffice for any monomorphism with low-dimensional target. -/
theorem hasLiftingProperty_of_boundary_of_dimension {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (d : ℕ) [B.HasDimensionLT d] (hd : d ≤ n + 1)
    (hq : ∀ m, m ≤ n → HasLiftingProperty (boundary m).ι q) : HasLiftingProperty i q := by
  let P := ofHoms (fun m : { m : ℕ // m ≤ n } ↦ (boundary.{u} m.1).ι)
  have hp : P.rlp q := by
    rintro _ _ _ ⟨⟨m, hm⟩⟩
    exact hq m hm
  refine transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp.{u}
    P ℕ i ⟨(relativeCellComplexOfMono i).transfiniteCompositionOfShape' ?_⟩ q hp
  intro c
  let cell : relativeCellComplexOfMono.Cell i c.j := c.k
  have h := B.dim_lt_of_nonDegenerate ⟨cell.simplex, cell.nonDegenerate⟩ d
  exact ofHoms.mk (⟨c.j, by omega⟩ : { m : ℕ // m ≤ n })

/-- In low degrees lift the given boundary to `X`; in high degrees the
coskeleton projection lifts without any hypothesis on `q`. -/
theorem relativeCoskProj_trivial_of_boundary
    (hq : ∀ m, m ≤ n → HasLiftingProperty (boundary m).ι q) :
    trivialKanFibrations (relativeCoskProj q n) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms, SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  by_cases hm : m ≤ n
  · constructor
    intro a b sq
    have : Mono (initial.to (∂Δ[m] : SSet.{u})) := initialIsInitial.mono_from _
    have hi := hasLiftingProperty_of_boundary_of_dimension (relativeCoskUnit q n) n
      (initial.to (∂Δ[m] : SSet.{u})) m (by omega) (relativeCoskUnit_boundary q n)
    let s : CommSq (initial.to _) (initial.to _) (relativeCoskUnit q n) a :=
      ⟨initialIsInitial.hom_ext _ _⟩
    have := hq m hm
    let t : CommSq s.lift (boundary m).ι q b := by
      constructor
      simpa only [Category.assoc, relativeCoskUnit_proj] using
        (congrArg (· ≫ relativeCoskProj q n) s.fac_right).trans sq.w
    exact ⟨⟨t.lift ≫ relativeCoskUnit q n, by rw [← Category.assoc, t.fac_left, s.fac_right],
      by rw [Category.assoc, relativeCoskUnit_proj, t.fac_right]⟩⟩
  · exact (boundaryAbove_rlp_iff _ n).1 (relativeCoskProj_boundaryAbove q n) m (by omega)

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- Test the composite of a low-degree isomorphism and a weak equivalence
by realizing the low-degree isomorphism with discrete rows. -/
theorem slicePrecomp_weak_of_iso_through {Z : SSet.{u}} (i : X ⟶ Z) (r : Z ⟶ Y)
    (hi : ∀ d, d ≤ n → IsIso (i.app (op ⦋d⦌))) (hr : simplicialGeometricWeakEquivalences r)
    (fac : i ≫ r = q) {A : SSet.{u}} (p : A ⟶ Y) [Fibration p]
    (hp : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y, IsHomotopyTruncated ((n : ℤ) - 1) (pullback p v)) :
    simplicialGeometricWeakEquivalences (slicePrecomp p q (𝟙 Y) q (Category.comp_id q)) := by
  let F : Diagram.{u} := X ⋙ Functor.const SimplexCategoryᵒᵖ
  let G : Diagram.{u} := Z ⋙ Functor.const SimplexCategoryᵒᵖ
  let w : F ⟶ G := Functor.whiskerRight i (Functor.const SimplexCategoryᵒᵖ)
  have hw : ∀ d, d ≤ n → simplicialGeometricWeakEquivalences (w.app (op ⦋d⦌)) := by
    intro d hd
    let := hi d hd
    exact simplicialGeometricWeakEquivalences.of_isIso
      ((Functor.const SimplexCategoryᵒᵖ).map (i.app (op ⦋d⦌)))
  let a : realization F ⟶ X := (realizationIso F).hom
  let b : realization G ⟶ Y := (realizationIso G).hom ≫ r
  have h : a ≫ q = realizationMap w ≫ b := by
    dsimp only [b]
    erw [← Category.assoc, realizationIso_natural, Category.assoc, ← fac]
    rfl
  have hb : simplicialGeometricWeakEquivalences b :=
    MorphismProperty.comp_mem _ _ _ (simplicialGeometricWeakEquivalences.of_isIso _) hr
  apply MorphismProperty.of_postcomp _ _ _
    (slicePrecomp_weak p a (simplicialGeometricWeakEquivalences.of_isIso (realizationIso F).hom) q _ rfl)
  have hw' := MorphismProperty.comp_mem _ _ _
    (slicePrecomp_weak p b hb (𝟙 Y) b (Category.comp_id b)) (realization_slicePrecomp_weak w n hw p hp b)
  rw [slicePrecomp_comp] at hw' ⊢
  exact (congrArg (fun w : realization F ⟶ Y ↦ simplicialGeometricWeakEquivalences
    (slicePrecomp p w (𝟙 Y) w (Category.comp_id w))) h).mpr hw'

/-- The strict mapping test follows from the low boundary lifting properties. -/
theorem slicePrecomp_weak_of_boundary
    (hq : ∀ m, m ≤ n → HasLiftingProperty (boundary m).ι q)
    {A : SSet.{u}} (p : A ⟶ Y) [Fibration p]
    (hp : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y, IsHomotopyTruncated ((n : ℤ) - 1) (pullback p v)) :
    simplicialGeometricWeakEquivalences (slicePrecomp p q (𝟙 Y) q (Category.comp_id q)) :=
  slicePrecomp_weak_of_iso_through q n _ _ (relativeCoskUnit_iso q n)
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (relativeCoskProj_trivial_of_boundary q n hq)) (relativeCoskUnit_proj q n) p hp

/-- The boundary criterion for any Kan fibration replacement of a map of spaces. -/
theorem hasFinalRelativeTruncation_iff_boundary [Fibration q] [Y.KanComplex]
    {A : SSet.{u}} [A.KanComplex] (f : A ⟶ Y) (j : A ⟶ X)
    (hj : simplicialGeometricWeakEquivalences j) (hf : j ≫ q = f) :
    HasFinalRelativeTruncation ((n : ℤ) - 1) (spacesEdge f) ↔
      ∀ m, m ≤ n → HasLiftingProperty (boundary m).ι q := by
  refine ⟨hasLiftingProperty_boundary_of_finalTruncation q n f j hj hf, ?_⟩
  subst f
  intro hq
  apply (hasFinalRelativeTruncation_spacesEdge_iff _ _).2
  intro T p _ hp
  exact (slicePrecomp_self_iff_of_fac p j q hj).1 (slicePrecomp_weak_of_boundary q n hq p hp)

end HigherToposTheory.SpacesSliceMapping
