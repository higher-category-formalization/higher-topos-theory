module

public import HigherToposTheory.Chapter7.CechNerveSliceLift
public import HigherToposTheory.Chapter7.GroupObjectMultiplication
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import all HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import all HigherToposTheory.Chapter6.CechDecalage
import all HigherToposTheory.Chapter7.CechNerveEilenbergMacLane
import all HigherToposTheory.Chapter7.GroupObjectMultiplication

/-!
# The faces of the Čech nerve in the slice

Let `V` be a lift of a Čech nerve `W` to the slice over `W₋₁` with final term `V₋₁`. In the homotopy
category of the slice, `V₁` is the product of two copies of `V₀` with projections `d₁` and `d₀`, and
two morphisms `a, b` to `V₁` with `d₀ a = d₁ b` come from a morphism to `V₂`.

- `AugmentedSimplicialObjectIn.homotopyFaces V`: the simplicial object of the homotopy category
given by an augmented simplicial object.
- `nonempty_homotopyFaces_iso`: it is the one given by the underlying simplicial object.
- `IsCechNerve.homotopyFaces_of_sliceLift`: the statement on products.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

/-- The index category of augmented simplicial objects. -/
private abbrev AugIx := (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ

/-- The inclusion of the index category of simplicial objects. -/
private def augIncl : SimplexCategoryᵒᵖ ⥤ AugIx.{u} :=
  (AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op

/-- The simplicial object of the homotopy category given by an augmented simplicial object. -/
def AugmentedSimplicialObjectIn.homotopyFaces (V : AugmentedSimplicialObjectIn C) :
    SimplicialObject C.HomotopyCategory :=
  augIncl ⋙ toHomotopyNerve _ ⋙ mapHomotopyCategory V

private theorem homotopyFaces_map (V : AugmentedSimplicialObjectIn C) {a b : SimplexCategoryᵒᵖ}
    (f : a ⟶ b) : V.homotopyFaces.map f = homMk ((nerve.edgeMk (augIncl.{u}.map f)).map V) := rfl

private theorem nonempty_isLimit_congr {a b c a' b' c' : C _⦋0⦌} {f : Edge a b} {g : Edge a c}
    {f' : Edge a' b'} {g' : Edge a' c'} (hf : f.edge = f'.edge) (hg : g.edge = g'.edge)
    (h : Nonempty (IsLimit (BinaryFan.mk (homMk f) (homMk g)))) :
    Nonempty (IsLimit (BinaryFan.mk (homMk f') (homMk g'))) := by
  obtain rfl : a = a' := by rw [← f.src_eq, hf, f'.src_eq]
  obtain rfl : b = b' := by rw [← f.tgt_eq, hf, f'.tgt_eq]
  obtain rfl : c = c' := by rw [← g.tgt_eq, hg, g'.tgt_eq]
  rwa [← Edge.ext hf, ← Edge.ext hg]

private theorem horizontal_zero (W : AugmentedSimplicialObjectIn C) (n : ℕ) :
    (cechSquareHorizontal (cechSquare W n) 0).edge =
      ((nerve.edgeMk (augIncl.{u}.map (SimplexCategory.δ (Fin.last (n + 1))).op)).map W).edge := by
  change SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u}))
    (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ cechSquare W n) = _
  rw [cechSquare, AugmentedSimplicialObjectIn.decalageTransformation,
    uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
  refine congrArg (W.app (op ⦋1⦌)) ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  apply Quiver.Hom.unop_inj
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact (Fin.succAbove_last_apply i).symm

private theorem vertical_zero (W : AugmentedSimplicialObjectIn C) (n : ℕ) :
    (cechSquareVertical (cechSquare W n) 0).edge =
      ((nerve.edgeMk (augIncl.{u}.map
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op)).map W).edge := by
  change SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (𝟙 (Δ[1] : SSet.{u})) ≫ cechSquare W n) = _
  rw [cechSquare, AugmentedSimplicialObjectIn.decalageTransformation,
    uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
  refine congrArg (W.app (op ⦋1⦌)) ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  apply Quiver.Hom.unop_inj
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  rfl

/-- `homotopyFaces` depends only on the underlying simplicial object. -/
theorem nonempty_homotopyFaces_iso (W : AugmentedSimplicialObjectIn C) :
    Nonempty (W.homotopyFaces ≅ homotopySimplicialObject W.forget) := by
  have h : (nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ W.forget =
      nerveMap raisedInclusion ≫ W :=
    Iso.hom_inv_id_assoc (nerveOpIso (AsSmall.{u} SimplexCategory)) (nerveMap raisedInclusion ≫ W)
  let up := (AsSmall.up : SimplexCategory ⥤ AsSmall.{u} SimplexCategory).op
  let e₁ : homotopySimplicialObject W.forget ≅ up ⋙ toHomotopyNerve _ ⋙
      mapHomotopyCategory (nerveMap raisedInclusion ≫ W) :=
    Functor.isoWhiskerLeft up (Functor.isoWhiskerLeft (toHomotopyNerve _)
      ((IntervalCorrespondence.mapHomotopyCategoryCompIso _ _).symm ≪≫
        eqToIso (congrArg mapHomotopyCategory h)))
  let e₂ : up ⋙ toHomotopyNerve _ ⋙ mapHomotopyCategory (nerveMap raisedInclusion ≫ W) ≅
      up ⋙ (raisedInclusion ⋙ toHomotopyNerve _) ⋙ mapHomotopyCategory W :=
    Functor.isoWhiskerLeft up (Functor.isoWhiskerLeft (toHomotopyNerve _)
      (IntervalCorrespondence.mapHomotopyCategoryCompIso _ _) ≪≫
        Functor.isoWhiskerRight (toHomotopyNerveIso raisedInclusion) (mapHomotopyCategory W))
  exact ⟨(e₁ ≪≫ e₂).symm⟩

/-- **The faces of the Čech nerve.** Let `V` be a lift of a Čech nerve to the slice over `x` with
final term `V₋₁`. Then `V₁` is the product of two copies of `V₀` with projections `d₁` and `d₀`, and
morphisms `a, b` to `V₁` with `d₀ a = d₁ b` are `d₂ c` and `d₀ c` for a morphism `c` to `V₂`. -/
theorem IsCechNerve.homotopyFaces_of_sliceLift [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {x : C _⦋0⦌}
    {V : AugmentedSimplicialObjectIn (simplicialOvercategory
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))}
    (hW : IsCechNerve (V ≫ simplicialOvercategoryProjection _))
    (hV : IsFinal _ (V.app (op ⦋0⦌) augmentedEmptyVertex)) :
    letI S := V.homotopyFaces
    Nonempty (IsLimit (BinaryFan.mk (S.δ (1 : Fin 2)) (S.δ (0 : Fin 2)))) ∧
      ∀ {d} (a b : d ⟶ S.obj (op ⦋1⦌)), a ≫ S.δ (0 : Fin 2) = b ≫ S.δ (1 : Fin 2) →
        ∃ c : d ⟶ S.obj (op ⦋2⦌), c ≫ S.δ (2 : Fin 3) = a ∧ c ≫ S.δ (0 : Fin 3) = b := by
  let S := V.homotopyFaces
  have h (n : ℕ) : Nonempty (IsLimit (BinaryFan.mk (S.δ (Fin.last (n + 1)))
      (S.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op))) :=
    nonempty_isLimit_congr (horizontal_zero V n) (vertical_zero V n)
      (hW.nonempty_isLimit_of_sliceLift hC hV n)
  have h₀ : S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = S.δ (0 : Fin 2) :=
    congrArg (fun f ↦ S.map (Quiver.Hom.op f)) (by ext i; fin_cases i; rfl)
  have h₁ : S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op = S.δ (0 : Fin 3) ≫ S.δ (0 : Fin 2) := by
    refine Eq.trans (congrArg (fun f ↦ S.map (Quiver.Hom.op f)) ?_) (S.map_comp _ _)
    ext i; fin_cases i; rfl
  obtain ⟨l₁⟩ : Nonempty (IsLimit (BinaryFan.mk (S.δ (1 : Fin 2)) (S.δ (0 : Fin 2)))) := h₀ ▸ h 0
  obtain ⟨l₂⟩ : Nonempty (IsLimit (BinaryFan.mk (S.δ (2 : Fin 3))
    (S.δ (0 : Fin 3) ≫ S.δ (0 : Fin 2)))) := h₁ ▸ h 1
  refine ⟨⟨l₁⟩, fun {d} a b hab ↦ ?_⟩
  let c : d ⟶ S.obj (op ⦋2⦌) := l₂.lift (BinaryFan.mk a (b ≫ S.δ (0 : Fin 2)))
  have hc₁ : c ≫ S.δ (2 : Fin 3) = a := l₂.fac _ ⟨.left⟩
  have hc₂ : c ≫ S.δ (0 : Fin 3) ≫ S.δ (0 : Fin 2) = b ≫ S.δ (0 : Fin 2) := l₂.fac _ ⟨.right⟩
  have hs : S.δ (2 : Fin 3) ≫ S.δ (0 : Fin 2) = S.δ (0 : Fin 3) ≫ S.δ (1 : Fin 2) :=
    S.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  refine ⟨c, hc₁, BinaryFan.IsLimit.hom_ext l₁ ?_ ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) hs.symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc₁).trans hab)
  · exact (Category.assoc _ _ _).trans hc₂

end

end HigherToposTheory
