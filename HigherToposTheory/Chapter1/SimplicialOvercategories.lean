module

public import HigherToposTheory.Chapter1.SimplicialJoin
public import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Limits.IsConnected
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over

/-!
# Diagram overcategories and undercategories

In the standard-simplex case of HTT Proposition 1.2.9.2, a simplex of
the overcategory of a diagram is a map from a join whose restriction
to the diagram factor is the prescribed map. The ordinary category of
simplicial sets under that factor supplies the presheaf and its
restriction maps.

For arbitrary simplicial sets `Y`, the same equivalence follows from
the density of standard simplices. Joining on the left with a fixed
right factor sends colimits into the category under that factor.
For the undercategory of HTT Remark 1.2.9.5 the specified diagram
occupies the left factor instead.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- Join with a fixed right factor, under its canonical inclusion. -/
def simplicialJoinUnderRight (K : SSet.{u}) : SSet.{u} ⥤ Under K :=
  let J := simplicialJoinFixedRight K
  { obj U := Under.mk (simplicialJoinInr U K)
    map {U V} f := Under.homMk (J.map f) (by
      change simplicialJoinInr U K ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 K) =
        simplicialJoinInr V K
      simpa only [Category.id_comp] using simplicialJoinInr_naturality f (𝟙 K))
    map_id U := Under.UnderMorphism.ext (J.map_id U)
    map_comp f g := Under.UnderMorphism.ext (J.map_comp f g) }

/-- The join with a fixed right factor preserves colimits in the category under that factor. -/
theorem simplicialJoinUnderRight_preservesColimitsOfShape
    (J : Type u) [Category* J] (K : SSet.{u}) :
    PreservesColimitsOfShape J (simplicialJoinUnderRight K) := by
  let E : SSet.{u} := ⊥_ SSet.{u}
  let L := simplicialJoinFixedRight K
  let e := simplicialJoinLeftUnitIso (E := E) initialIsInitial K
  let A := (Under.equivalenceOfIsInitial (X := E) initialIsInitial).inverse
  let B := Under.post (X := E) L
  let C := Under.map e.hom
  -- The added initial index records the common map from the fixed factor.
  let : IsConnected (WithInitial J) := isConnected_of_isInitial _ WithInitial.starInitial
  let : PreservesColimitsOfShape (WithInitial J) L :=
    simplicialJoinFixedRight_preservesConnectedColimits (WithInitial J) K
  let i : A ⋙ B ⋙ C ≅ simplicialJoinUnderRight K :=
    NatIso.ofComponents (fun U ↦ Under.isoMk (Iso.refl _) (by
      change e.hom ≫ L.map (initial.to U) ≫ 𝟙 _ = simplicialJoinInr U K
      simp only [e, simplicialJoinLeftUnitIso_hom, Category.comp_id]
      exact (simplicialJoinInr_naturality (initial.to U : E ⟶ U) (𝟙 K)).trans
        (Category.id_comp _))) (by
      intro X Y f
      apply Under.UnderMorphism.ext
      change L.map f ≫ 𝟙 (L.obj Y) = 𝟙 (L.obj X) ≫ L.map f
      rw [Category.comp_id, Category.id_comp])
  exact preservesColimitsOfShape_of_natIso i

/-- The overcategory of a diagram as a simplicial presheaf. -/
def simplicialOvercategory {K S : SSet.{u}} (p : K ⟶ S) : SSet.{u} :=
  (SSet.stdSimplex.{u} ⋙ simplicialJoinUnderRight K).op ⋙
    CategoryTheory.yoneda.obj (Under.mk p)

/-- The overcategory over the diagram classified by a simplex. -/
abbrev simplicialOvercategoryAtSimplex {S : SSet.{u}} {n : SimplexCategory} (x : S.obj (op n)) :
    SSet.{u} :=
  simplicialOvercategory (SSet.yonedaEquiv.symm x)

/-- Morphisms under the fixed right factor are join maps with the specified restriction. -/
def simplicialJoinUnderRightHomEquiv {K S : SSet.{u}} (p : K ⟶ S) (Y : SSet.{u}) :
    ((simplicialJoinUnderRight K).obj Y ⟶ Under.mk p) ≃
      { f : simplicialJoin Y K ⟶ S // simplicialJoinInr Y K ≫ f = p } := by
  change (Under.mk (simplicialJoinInr Y K) ⟶ Under.mk p) ≃ _
  exact
    { toFun α := ⟨α.right, Under.w α⟩
      invFun α := Under.homMk α.val α.property
      left_inv α := Under.UnderMorphism.ext rfl
      right_inv α := Subtype.ext rfl }

/-- A simplex is a join map with exactly the given restriction to the right factor. -/
def simplicialOvercategorySimplexEquiv {K S : SSet.{u}} (p : K ⟶ S) (n : SimplexCategory) :
    (simplicialOvercategory p).obj (op n) ≃
      { f : simplicialJoin (SSet.stdSimplex.obj n) K ⟶ S //
        simplicialJoinInr (SSet.stdSimplex.obj n) K ≫ f = p } := by
  change ((simplicialJoinUnderRight K).obj (SSet.stdSimplex.obj n) ⟶ Under.mk p) ≃ _
  exact simplicialJoinUnderRightHomEquiv p (SSet.stdSimplex.obj n)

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

private abbrev stdJoin {K : SSet.{u}} (L : SSet.{u} ⥤ Under K) :=
  uliftYoneda.{u} (C := SimplexCategory) ⋙ L

private instance (K : SSet.{u}) : PreservesColimitsOfSize.{0, u} (simplicialJoinUnderRight K) :=
  ⟨fun {J} _ ↦ simplicialJoinUnderRight_preservesColimitsOfShape J K⟩

private def stdJoinAdjunction {K : SSet.{u}} (L : SSet.{u} ⥤ Under K)
    [PreservesColimitsOfSize.{0, u} L] : L ⊣ Presheaf.restrictedULiftYoneda.{u} (stdJoin L) :=
  Presheaf.restrictedULiftYonedaAdjunction.{u} (𝟙 (stdJoin L))

private def slicePresheafComparison {K : SSet.{u}} (L : SSet.{u} ⥤ Under K) (p : Under K) :
    (Presheaf.restrictedULiftYoneda.{u} (stdJoin L)).obj p ≅
      (SSet.stdSimplex ⋙ L).op ⋙ CategoryTheory.yoneda.obj p :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso Equiv.ulift) (by intros; rfl)

private def sliceHomEquiv {K : SSet.{u}} (L : SSet.{u} ⥤ Under K) (p : Under K)
    [PreservesColimitsOfSize.{0, u} L] (Y : SSet.{u}) :
    (Y ⟶ (SSet.stdSimplex ⋙ L).op ⋙ CategoryTheory.yoneda.obj p) ≃ (L.obj Y ⟶ p) :=
  ((Iso.refl Y).homCongr (slicePresheafComparison L p)).symm.trans
    ((stdJoinAdjunction L).homEquiv Y p).symm

private theorem sliceHomEquiv_stdSimplex {K : SSet.{u}} (L : SSet.{u} ⥤ Under K)
    [PreservesColimitsOfSize.{0, u} L] (p : Under K) (n : SimplexCategory)
    (a : L.obj (SSet.stdSimplex.obj n) ⟶ p) :
    (sliceHomEquiv L p (SSet.stdSimplex.obj n)).symm a = SSet.yonedaEquiv.symm a := by
  apply SSet.yonedaEquiv.injective
  let Y := SSet.stdSimplex.{u}.obj n
  let g := (stdJoinAdjunction L).homEquiv Y p a
  let e := slicePresheafComparison L p
  change SSet.yonedaEquiv (𝟙 Y ≫ g ≫ e.hom) = SSet.yonedaEquiv (SSet.yonedaEquiv.symm a)
  rw [Category.id_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have h := Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{u}
    (𝟙 (stdJoin L)) a (SSet.yonedaEquiv (𝟙 Y))
  change g.app (op n) (SSet.yonedaEquiv (𝟙 Y)) =
    ULift.up (𝟙 _ ≫ L.map (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 Y))) ≫ a) at h
  rw [Equiv.symm_apply_apply, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.id_comp] at h
  exact congrArg ULift.down h

private theorem sliceHomEquiv_naturality {K : SSet.{u}} (L : SSet.{u} ⥤ Under K) (p : Under K)
    [PreservesColimitsOfSize.{0, u} L] {Y Z : SSet.{u}} (f : Y ⟶ Z)
    (x : Z ⟶ (SSet.stdSimplex ⋙ L).op ⋙ CategoryTheory.yoneda.obj p) :
    sliceHomEquiv L p Y (f ≫ x) = L.map f ≫ sliceHomEquiv L p Z x := by
  let adj := stdJoinAdjunction L
  let e := slicePresheafComparison L p
  change (adj.homEquiv Y p).symm (𝟙 Y ≫ (f ≫ x) ≫ e.inv) =
    L.map f ≫ (adj.homEquiv Z p).symm (𝟙 Z ≫ x ≫ e.inv)
  rw [Category.id_comp, Category.id_comp, Category.assoc, adj.homEquiv_naturality_left_symm]

/-- HTT Proposition 1.2.9.2 for every simplicial test object and every diagram. -/
@[no_expose]
def simplicialOvercategoryHomEquiv {K S : SSet.{u}} (p : K ⟶ S) (Y : SSet.{u}) :
    (Y ⟶ simplicialOvercategory p) ≃
      { f : simplicialJoin Y K ⟶ S // simplicialJoinInr Y K ≫ f = p } :=
  (sliceHomEquiv (simplicialJoinUnderRight K) (Under.mk p) Y).trans (simplicialJoinUnderRightHomEquiv p Y)

/-- Restriction along a map of arbitrary test objects acts on the free join factor. -/
theorem simplicialOvercategoryHomEquiv_naturality {K S Y Z : SSet.{u}} (p : K ⟶ S)
    (f : Y ⟶ Z) (x : Z ⟶ simplicialOvercategory p) :
    (simplicialOvercategoryHomEquiv p Y (f ≫ x)).val =
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 K) ≫ (simplicialOvercategoryHomEquiv p Z x).val := by
  exact congrArg (fun α ↦ α.right) (sliceHomEquiv_naturality (simplicialJoinUnderRight K) (Under.mk p) f x)

/-- The arbitrary-probe equivalence recovers the original equivalence on each standard simplex. -/
theorem simplicialOvercategoryHomEquiv_stdSimplex {K S : SSet.{u}} (p : K ⟶ S)
    (n : SimplexCategory) :
    simplicialOvercategoryHomEquiv p (SSet.stdSimplex.obj n) =
      simplicialOvercategoryStdHomEquiv p n := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro f
  exact sliceHomEquiv_stdSimplex (simplicialJoinUnderRight K) (Under.mk p) n
    ((simplicialJoinUnderRightHomEquiv p (SSet.stdSimplex.obj n)).symm f)

/-- Join with a fixed left factor, under its canonical inclusion. -/
def simplicialJoinUnderLeft (K : SSet.{u}) : SSet.{u} ⥤ Under K :=
  Under.lift (simplicialJoinFixedLeft K)
    { app Y := simplicialJoinInl K Y
      naturality := by
        intro X Y f
        change 𝟙 K ≫ simplicialJoinInl K Y =
          simplicialJoinInl K X ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ f)
        exact (simplicialJoinInl_naturality (𝟙 K) f).symm }

/-- Joining with a fixed left factor preserves colimits under that factor. -/
theorem simplicialJoinUnderLeft_preservesColimitsOfShape
    (J : Type u) [Category* J] (K : SSet.{u}) :
    PreservesColimitsOfShape J (simplicialJoinUnderLeft K) := by
  let E : SSet.{u} := ⊥_ SSet.{u}
  let L := simplicialJoinFixedLeft K
  let e := simplicialJoinRightUnitIso (E := E) initialIsInitial K
  let A := (Under.equivalenceOfIsInitial (X := E) initialIsInitial).inverse
  let B := Under.post (X := E) L
  let C := Under.map e.hom
  let : IsConnected (WithInitial J) := isConnected_of_isInitial _ WithInitial.starInitial
  let : PreservesColimitsOfShape (WithInitial J) L :=
    simplicialJoinFixedLeft_preservesConnectedColimits (WithInitial J) K
  let i : A ⋙ B ⋙ C ≅ simplicialJoinUnderLeft K :=
    NatIso.ofComponents (fun U ↦ Under.isoMk (Iso.refl _) (by
      change e.hom ≫ L.map (initial.to U) ≫ 𝟙 _ = simplicialJoinInl K U
      simp only [e, simplicialJoinRightUnitIso_hom, Category.comp_id]
      exact (simplicialJoinInl_naturality (𝟙 K) (initial.to U : E ⟶ U)).trans
        (Category.id_comp _))) (by
      intro X Y f
      apply Under.UnderMorphism.ext
      change L.map f ≫ 𝟙 (L.obj Y) = 𝟙 (L.obj X) ≫ L.map f
      rw [Category.comp_id, Category.id_comp])
  exact preservesColimitsOfShape_of_natIso i

private instance (K : SSet.{u}) : PreservesColimitsOfSize.{0, u} (simplicialJoinUnderLeft K) :=
  ⟨fun {J} _ ↦ simplicialJoinUnderLeft_preservesColimitsOfShape J K⟩

/-- The undercategory of a diagram as a simplicial presheaf. -/
def simplicialUndercategory {K S : SSet.{u}} (p : K ⟶ S) : SSet.{u} :=
  (SSet.stdSimplex.{u} ⋙ simplicialJoinUnderLeft K).op ⋙
    CategoryTheory.yoneda.obj (Under.mk p)

/-- The undercategory under the diagram classified by a simplex. -/
abbrev simplicialUndercategoryAtSimplex {S : SSet.{u}} {n : SimplexCategory} (x : S.obj (op n)) :
    SSet.{u} :=
  simplicialUndercategory (SSet.yonedaEquiv.symm x)

private def joinUnderLeftHomEquiv {K S : SSet.{u}} (p : K ⟶ S) (Y : SSet.{u}) :
    ((simplicialJoinUnderLeft K).obj Y ⟶ Under.mk p) ≃
      { f : simplicialJoin K Y ⟶ S // simplicialJoinInl K Y ≫ f = p } := by
  change (Under.mk (simplicialJoinInl K Y) ⟶ Under.mk p) ≃ _
  exact
    { toFun α := ⟨α.right, Under.w α⟩
      invFun α := Under.homMk α.val α.property
      left_inv α := Under.UnderMorphism.ext rfl
      right_inv α := Subtype.ext rfl }

/-- HTT Remark 1.2.9.5 for every simplicial test object and every diagram. -/
@[no_expose]
def simplicialUndercategoryHomEquiv {K S : SSet.{u}} (p : K ⟶ S) (Y : SSet.{u}) :
    (Y ⟶ simplicialUndercategory p) ≃
      { f : simplicialJoin K Y ⟶ S // simplicialJoinInl K Y ≫ f = p } :=
  (sliceHomEquiv (simplicialJoinUnderLeft K) (Under.mk p) Y).trans (joinUnderLeftHomEquiv p Y)

/-- Restriction along a map of test objects acts on the free right join factor. -/
theorem simplicialUndercategoryHomEquiv_naturality {K S Y Z : SSet.{u}} (p : K ⟶ S)
    (f : Y ⟶ Z) (x : Z ⟶ simplicialUndercategory p) :
    (simplicialUndercategoryHomEquiv p Y (f ≫ x)).val =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ f) ≫ (simplicialUndercategoryHomEquiv p Z x).val := by
  exact congrArg (fun α ↦ α.right) (sliceHomEquiv_naturality (simplicialJoinUnderLeft K) (Under.mk p) f x)

/-- The arbitrary-probe equivalence on a standard simplex is its Yoneda simplex. -/
theorem simplicialUndercategoryHomEquiv_stdSimplex_right {K C : SSet.{u}}
    (p : K ⟶ C) (n : SimplexCategory)
    (f : SSet.stdSimplex.obj n ⟶ simplicialUndercategory p) :
    (simplicialUndercategoryHomEquiv p (SSet.stdSimplex.obj n) f).val =
      (SSet.yonedaEquiv f).right := by
  let l := simplicialJoinUnderLeft K
  let f' : SSet.stdSimplex.obj n ⟶ (SSet.stdSimplex ⋙ l).op ⋙ yoneda.obj (Under.mk p) := f
  let e := sliceHomEquiv l (Under.mk p) (SSet.stdSimplex.obj n)
  have h := sliceHomEquiv_stdSimplex l (Under.mk p) n (e f')
  have hf := congrArg SSet.yonedaEquiv ((e.symm_apply_apply f').symm.trans h)
  exact congrArg Under.Hom.right ((Equiv.apply_symm_apply _ _).symm.trans hf.symm)

end

end HigherToposTheory
