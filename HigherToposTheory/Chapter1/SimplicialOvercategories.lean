module

public import HigherToposTheory.Chapter1.SimplicialJoin
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Simplices of diagram overcategories

In the standard-simplex case of HTT Proposition 1.2.9.2, a simplex of
the overcategory of a diagram is a map from a join whose restriction
to the diagram factor is the prescribed map. The ordinary category of
simplicial sets under that factor supplies the presheaf and its
restriction maps.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- Join with a fixed right factor, under its canonical inclusion. -/
def simplicialJoinUnderRight (K : SSet.{u}) : SSet.{u} ⥤ Under K :=
  let J := (𝟭 SSet.{u}).prod' ((Functor.const SSet.{u}).obj K) ⋙ simplicialJoinBifunctor
  { obj U := Under.mk (simplicialJoinInr U K)
    map {U V} f := Under.homMk (J.map f) (by
      change simplicialJoinInr U K ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 K) =
        simplicialJoinInr V K
      simpa only [Category.id_comp] using simplicialJoinInr_naturality f (𝟙 K))
    map_id U := Under.UnderMorphism.ext (J.map_id U)
    map_comp f g := Under.UnderMorphism.ext (J.map_comp f g) }

/-- The overcategory of a diagram as a simplicial presheaf. -/
def simplicialOvercategory {K S : SSet.{u}} (p : K ⟶ S) : SSet.{u} :=
  (SSet.stdSimplex.{u} ⋙ simplicialJoinUnderRight K).op ⋙
    CategoryTheory.yoneda.obj (Under.mk p)

/-- A simplex is a join map with exactly the given restriction to the right factor. -/
def simplicialOvercategorySimplexEquiv {K S : SSet.{u}} (p : K ⟶ S) (n : SimplexCategory) :
    (simplicialOvercategory p).obj (op n) ≃
      { f : simplicialJoin (SSet.stdSimplex.obj n) K ⟶ S //
        simplicialJoinInr (SSet.stdSimplex.obj n) K ≫ f = p } := by
  change (Under.mk (simplicialJoinInr (SSet.stdSimplex.obj n) K) ⟶ Under.mk p) ≃ _
  exact
    { toFun α := ⟨α.right, Under.w α⟩
      invFun α := Under.homMk α.val α.property
      left_inv α := Under.UnderMorphism.ext rfl
      right_inv α := Subtype.ext rfl }

/-- A simplex operator restricts the join map by precomposition on its free factor. -/
theorem simplicialOvercategorySimplexEquiv_naturality {K S : SSet.{u}} (p : K ⟶ S)
    {m n : SimplexCategory} (f : m ⟶ n) (x : (simplicialOvercategory p).obj (op n)) :
    (simplicialOvercategorySimplexEquiv p m ((simplicialOvercategory p).map f.op x)).val =
      simplicialJoinBifunctor.map (SSet.stdSimplex.map f ×ₘ 𝟙 K) ≫
        (simplicialOvercategorySimplexEquiv p n x).val := by
  rfl

/-- The universal property of the overcategory with a standard simplex as test object. -/
def simplicialOvercategoryStdHomEquiv {K S : SSet.{u}} (p : K ⟶ S) (n : SimplexCategory) :
    (SSet.stdSimplex.obj n ⟶ simplicialOvercategory p) ≃
      { f : simplicialJoin (SSet.stdSimplex.obj n) K ⟶ S //
        simplicialJoinInr (SSet.stdSimplex.obj n) K ≫ f = p } :=
  SSet.yonedaEquiv.trans (simplicialOvercategorySimplexEquiv p n)

/-- The standard-simplex universal property respects every simplex operator. -/
theorem simplicialOvercategoryStdHomEquiv_naturality {K S : SSet.{u}} (p : K ⟶ S)
    {m n : SimplexCategory} (f : m ⟶ n)
    (x : SSet.stdSimplex.obj n ⟶ simplicialOvercategory p) :
    (simplicialOvercategoryStdHomEquiv p m (SSet.stdSimplex.map f ≫ x)).val =
      simplicialJoinBifunctor.map (SSet.stdSimplex.map f ×ₘ 𝟙 K) ≫
        (simplicialOvercategoryStdHomEquiv p n x).val := by
  change (simplicialOvercategorySimplexEquiv p m (SSet.yonedaEquiv (SSet.stdSimplex.map f ≫ x))).val = _
  rw [← SSet.yonedaEquiv_naturality]
  exact simplicialOvercategorySimplexEquiv_naturality p f (SSet.yonedaEquiv x)

end

end HigherToposTheory
