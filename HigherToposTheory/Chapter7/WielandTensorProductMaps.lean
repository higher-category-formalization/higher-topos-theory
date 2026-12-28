module

public import HigherToposTheory.Chapter7.WielandTensorMap
public import HigherToposTheory.Chapter7.WielandUnstableProduct

/-!
# Maps into the positive polynomial tensor of a product

In the Brown–Gitler resolution for HTT Warning 7.2.2.31, extensions into the
individual tensor factors must assemble into a single map. In each total
degree we can exchange the coefficient and product indices, since positivity
just requires the last coefficient to vanish in every factor.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

variable {ι : Type} {M : UnstableModule} {J : ι → UnstableModule}

/-- The tensored product projections jointly detect equality in every degree. -/
theorem tensorPi_ext (J : ι → UnstableModule) (d : ℕ)
    {x y : (positivePolynomialTensor (piModule J)).grade d}
    (h : ∀ i, (tensorMap (piProj J i)).map d x = (tensorMap (piProj J i)).map d y) :
    x = y := by
  apply Subtype.ext
  funext b i
  exact congrArg (fun z : (positivePolynomialTensor (J i)).grade d => z.val b) (h i)

/-- Assemble maps to the individual tensors, with no finiteness condition on the product. -/
theorem exists_tensorPiLift (f : ∀ i, M.Hom (positivePolynomialTensor (J i))) :
    ∃ g : M.Hom (positivePolynomialTensor (piModule J)),
      ∀ i d x, (tensorMap (piProj J i)).map d (g.map d x) = (f i).map d x := by
  let lift (d : ℕ) : M.grade d →ₗ[ZMod 2] (positivePolynomialTensor (piModule J)).grade d :=
    { toFun := fun x => ⟨fun b i => ((f i).map d x).val b, by
        apply funext
        intro i
        exact (mem_positiveTensorGrade _ d _).mp ((f i).map d x).property⟩
      map_add' := fun x y => by
        apply Subtype.ext
        funext b i
        exact congrArg (fun z : (positivePolynomialTensor (J i)).grade d => z.val b)
          (map_add ((f i).map d) x y)
      map_smul' := fun a x => by
        apply Subtype.ext
        funext b i
        exact congrArg (fun z : (positivePolynomialTensor (J i)).grade d => z.val b)
          (map_smul ((f i).map d) a x) }
  refine ⟨⟨lift, ?_⟩, fun _ _ _ => rfl⟩
  intro k d x
  apply tensorPi_ext J (d + k)
  intro i
  rw [(tensorMap (piProj J i)).comm_sq]
  exact (f i).comm_sq k d x

end HigherToposTheory.WielandUnstableSquares.TensorResolution
