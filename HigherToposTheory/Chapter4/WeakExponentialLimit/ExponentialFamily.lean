module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedAttachmentEndpointProbe
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.ReconstructFamily

/-!
# Coherent right adjoints to multiplication

The selected right adjoints come from the existing paired-adjunction
quasicategory. The chosen pair retains the original product family and its
universal units. Evaluation at the fixed target gives the contravariant
exponential functor needed for A.3.6.15.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.AdjointFunctorCategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory]

/-- A paired family keeping the original product in its left component. -/
structure ProductAdjointFamily (mul : C ⊗ C ⟶ C) where
  paired : C ⟶ Paired C C
  originalProduct : leftFamily (paired ≫ leftEndpoint C C) = mul

/-- The contravariant exponential in the fixed target `x`. -/
def ProductAdjointFamily.exponential {mul : C ⊗ C ⟶ C} (F : ProductAdjointFamily mul)
    (x : C _⦋0⦌) : C.op ⟶ C :=
  lift (SSet.const x) (𝟙 C.op) ≫ rightFamily (F.paired ≫ rightEndpoint C C)

/-- The universal units are the units of the chosen pair and have the original
fixed-product functors on the left. -/
theorem ProductAdjointFamily.unitAt {mul : C ⊗ C ⟶ C} (F : ProductAdjointFamily mul)
    (a : (Δ[0] : SSet.{u}) ⟶ C) :
    IsUniversalUnit (atPoint C a ≫ mul)
      (rightAt (F.paired ≫ rightEndpoint C C) a) ((familyOfPairedMap F.paired).unit a).h := by
  have h := familyOfPairedMap_isPointwiseUnit F.paired a
  change IsUniversalUnit (atPoint C a ≫ leftFamily (F.paired ≫ leftEndpoint C C))
    (rightAt (F.paired ≫ rightEndpoint C C) a) ((familyOfPairedMap F.paired).unit a).h at h
  rwa [F.originalProduct] at h

omit [C.Quasicategory] in
set_option backward.isDefEq.respectTransparency false in
/-- The left family at a product vertex is multiplication by that original
vertex. -/
theorem productVertex_eq_fixedProduct (mul : C ⊗ C ⟶ C) (a : C _⦋0⦌) :
    functorSimplicialSetVertexEquiv C C ((curry mul).app (op ⦋0⦌) a) =
      lift (𝟙 C) (SSet.const a) ≫ mul := by
  let e := stdSimplex.isTerminalObj₀.uniqueUpToIso (isTerminalTensorUnit (C := SSet.{u}))
  let p := (Iso.refl C ⊗ᵢ e) ≪≫ ρ_ C
  change (p.inv ≫ uncurry (SSet.yonedaEquiv.symm (((curry mul).app (op ⦋0⦌)) a))) ≫ 𝟙 _ = _
  rw [Category.comp_id, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry,
    ← Category.assoc]
  congr 1

/-- Choosing a right adjoint at each product vertex suffices to assemble a
paired family over the original product parameter. -/
theorem exists_productAdjointFamily (mul : C ⊗ C ⟶ C)
    (h : ∀ a : C _⦋0⦌, ∃ g : C ⟶ C, IsQuasicategoryLeftAdjoint
      (lift (𝟙 C) (SSet.const a) ≫ mul) g) :
    Nonempty (ProductAdjointFamily mul) := by
  let P : ObjectProperty ((ihom C).obj C).HomotopyCategory := fun x ↦
    ∃ g : C ⟶ C, IsQuasicategoryLeftAdjoint
      (functorSimplicialSetVertexEquiv C C (HomotopyCategory.objEquiv x)) g
  let l : C ⟶ (FunLeft C C : SSet) := Subcomplex.lift (curry mul)
    (range_le_fullSubcategory_of_vertices P _ fun a ↦ by
      change ∃ g : C ⟶ C, IsQuasicategoryLeftAdjoint
        (functorSimplicialSetVertexEquiv C C ((curry mul).app (op ⦋0⦌) a)) g
      rw [productVertex_eq_fixedProduct]
      exact h a)
  have hl : l ≫ (FunLeft C C).ι = curry mul := Subcomplex.lift_ι _ _
  let cotop := initial.to C
  let initialPair := initial.to (Paired C C)
  let s : CommSq initialPair cotop (leftEndpoint C C) l := ⟨initial.hom_ext _ _⟩
  have hLift := TwistedAttachment.endpointFibrations (C := C) (D := C)
  let := hLift.1 cotop (inferInstance : Mono cotop)
  refine ⟨⟨s.lift, ?_⟩⟩
  rw [leftFamily, s.fac_right]
  exact (congrArg MonoidalClosed.uncurry hl).trans (uncurry_curry mul)

end

end HigherToposTheory.WeakExponentialLimit
