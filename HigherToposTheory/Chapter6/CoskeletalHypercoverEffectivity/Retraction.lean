module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.TruncatedRetraction
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.SemiRestriction
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.NerveIndex

/-!
# The actual semisimplicial retract in HTT 6.5.3.9

The natural transformation from the degree zero row into the diagonal
splits after restriction to the modified indexing square. The coskeletality
of the original row extends this left inverse to the actual semisimplicial
objects.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

open SemiSimplexCoskeletal

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev SemiSimplexOpposite := (AsSmall.{u} SemiSimplexCategory)ᵒᵖ

abbrev semiDiagonal :=
  liftedOp.{u} (SemiSimplexCategory.toSimplexCategory ⋙ diagonal)

abbrev semiZeroRow :=
  liftedOp.{u} (SemiSimplexCategory.toSimplexCategory ⋙ zeroRow)

private abbrev semiRowToDiagonal : semiZeroRow.{u} ⟶ semiDiagonal.{u} :=
  liftedOpTrans.{u} (CategoryTheory.Functor.whiskerLeft
    SemiSimplexCategory.toSimplexCategory diagonalToZeroRow)

variable {X : SSet.{u}} (W : CechNerveIndex.{u} ⟶ X)

/-- The actual degree-zero row as a simplicial object. -/
abbrev cechZeroRow : SimplexIndex.{u} ⟶ X :=
  nerveMap (liftedOp.{u} zeroRow) ≫ W

/-- The actual diagonal as a simplicial object. -/
abbrev cechDiagonal : SimplexIndex.{u} ⟶ X :=
  nerveMap (liftedOp.{u} diagonal) ≫ W

private theorem semiIndex_comp (F : SimplexCategory ⥤ CechIndex) :
    semiSimplexInclusion.{u} ≫ nerveMap (liftedOp.{u} F) =
      nerveMap (liftedOp.{u} (SemiSimplexCategory.toSimplexCategory ⋙ F)) := by
  change nerveFunctor.map (liftedOp.{u} SemiSimplexCategory.toSimplexCategory).toCatHom ≫
    nerveFunctor.map (liftedOp.{u} F).toCatHom =
      nerveFunctor.map (liftedOp.{u} (SemiSimplexCategory.toSimplexCategory ⋙ F)).toCatHom
  rw [← nerveFunctor.map_comp]
  rfl

/-- The source of the indexed map is the actual semisimplicial restriction of the zero row. -/
theorem semiZeroRow_obj :
    (diagramHo SemiSimplexOpposite.{u} W).obj semiZeroRow.{u} =
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (semiSimplexInclusion ≫ cechZeroRow W)) := by
  rw [diagramHo_obj, cechZeroRow, ← Category.assoc, semiIndex_comp]

/-- The target of the indexed map is the actual semisimplicial restriction of the diagonal. -/
theorem semiDiagonal_obj :
    (diagramHo SemiSimplexOpposite.{u} W).obj semiDiagonal.{u} =
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (semiSimplexInclusion ≫ cechDiagonal W)) := by
  rw [diagramHo_obj, cechDiagonal, ← Category.assoc, semiIndex_comp]

/-- The actual map from the semisimplicial degree-zero row into the diagonal. -/
def rowToDiagonal : (diagramHo SemiSimplexOpposite.{u} W).obj semiZeroRow.{u} ⟶
    (diagramHo SemiSimplexOpposite.{u} W).obj semiDiagonal.{u} :=
  (diagramHo SemiSimplexOpposite.{u} W).map semiRowToDiagonal.{u}

/-- The actual map `θ` is split in the homotopy category of semisimplicial
objects, once the modified zero-row comparison is a pointwise equivalence. -/
theorem exists_rowToDiagonal_retraction [X.Quasicategory] (n : ℕ)
    (hU : IsCoskeletal n (cechZeroRow W))
    (h : ∀ x, IsIso (HomotopyCategory.homMk
      ((nerve.edgeMk ((liftedOpTrans.{u} (boundaryToZeroRow n)).app x)).map W))) :
    ∃ r, rowToDiagonal W ≫ r = 𝟙 _ := by
  let T := diagramHo SemiSimplexOpposite.{u} W
  let i := liftedOp.{u} (semiTruncatedInclusion n)
  let R := semiRestriction n X
  have hr : ∃ r : (T ⋙ R).obj semiDiagonal.{u} ⟶ (T ⋙ R).obj semiZeroRow.{u},
      (T ⋙ R).map semiRowToDiagonal.{u} ≫ r = 𝟙 _ := by
    change ∃ r : (T ⋙ mapHomotopyCategory ((pre (nerveMap i)).app X)).obj _ ⟶
      (T ⋙ mapHomotopyCategory ((pre (nerveMap i)).app X)).obj _,
      (T ⋙ mapHomotopyCategory ((pre (nerveMap i)).app X)).map semiRowToDiagonal.{u} ≫ r = 𝟙 _
    rw [show T ⋙ mapHomotopyCategory ((pre (nerveMap i)).app X) =
      (CategoryTheory.Functor.whiskeringLeft _ _ _).obj i ⋙ diagramHo (TruncatedSemiSimplexOpposite.{u} n) W from
        diagramHo_whisker i W]
    exact truncatedSplit W n h
  obtain ⟨r, hr⟩ := hr
  have hU' : IsSemiCoskeletal n (nerveMap semiZeroRow.{u} ≫ W) := by
    have hh := (isCoskeletal_iff_isSemiCoskeletal n (cechZeroRow W)).1 hU
    rwa [cechZeroRow, ← Category.assoc, semiIndex_comp] at hh
  have general {a b : ((ihom (SemiSimplexIndex.{u})).obj X).HomotopyCategory}
      (ha : a = HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (nerveMap semiZeroRow.{u} ≫ W)))
      (hb : b = HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (nerveMap semiDiagonal.{u} ≫ W)))
      (f : a ⟶ b) (g : R.obj b ⟶ R.obj a) (hg : R.map f ≫ g = 𝟙 _) :
      ∃ s, f ≫ s = 𝟙 _ := by
    subst a
    subst b
    exact exists_semiRetraction_of_restriction hU' f g hg
  exact general (diagramHo_obj W _) (diagramHo_obj W _) (rowToDiagonal W) r hr

/-- The semisimplicial retraction needs equivalences only for the actual
augmentation edges of the degree-zero row in degrees below `n`. At degree
`n` the modified comparison is already an isomorphism of indices. -/
theorem exists_rowToDiagonal_retraction_of_augmentation [X.Quasicategory] (n : ℕ)
    (hU : IsCoskeletal n (cechZeroRow W))
    (h : ∀ m : ℕ, m < n → IsIso (HomotopyCategory.homMk
      ((nerve.edgeMk ((AsSmall.up.map (zeroRowAugmentation ⦋m⦌)).op)).map W))) :
    ∃ r, rowToDiagonal W ≫ r = 𝟙 _ := by
  apply exists_rowToDiagonal_retraction W n hU
  rintro ⟨⟨x⟩⟩
  let L := nerveToHo (AsSmall.{u} CechIndex)ᵒᵖ ⋙ mapHomotopyCategory W
  change IsIso (L.map ((AsSmall.up.map ((boundaryToZeroRow n).app x)).op))
  by_cases hx : x.obj.len < n
  · rw [boundaryToZeroRow_app_lt x hx, AsSmall.up.map_comp, CategoryTheory.op_comp, L.map_comp]
    let : IsIso (L.map ((AsSmall.up.map (zeroRowAugmentation ((truncatedSimplex n).obj x))).op)) :=
      h x.obj.len hx
    infer_instance
  · let : IsIso ((boundaryToZeroRow n).app x) := isIso_boundaryToZeroRow_app_top x hx
    infer_instance

end

end HigherToposTheory.CoskeletalHypercoverEffectivity
