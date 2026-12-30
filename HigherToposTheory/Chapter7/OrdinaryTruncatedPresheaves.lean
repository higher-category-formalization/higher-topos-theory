module

public import HigherToposTheory.Chapter7.OrdinarySieveComparison
public import HigherToposTheory.Chapter5.IndOrdinaryCategories
import all HigherToposTheory.Chapter5.IndOrdinaryCategories

/-!
# Ordinary presheaves from zero-truncated presheaves of spaces

For a small ordinary category `I`, the ordinary full subcategory of the homotopy category of
`P(N(I))` spanned by zero-truncated presheaves of spaces is equivalent to the ordinary category of
small set-valued presheaves on `hN(I)`. The equivalence is compared by a natural isomorphism with
the actual restricted Yoneda functor on this full subcategory, followed by the required universe
lift. This retains the actual map on Hom presheaves needed to compare sheaf conditions.

The proof uses the existing path-component functor and its actual bijective map theorem for
zero-truncated targets, and the representable comparison of `IndOrdinaryCategories`. The
auxiliary equivalence of `hN(I)` with `I` is determined on maps by conjugating the actual
component-Yoneda maps across those chosen representable isomorphisms. The natural comparison
then identifies its associated ordinary presheaf functor with the actual restricted Hom functor.

Source: [HTT Definition 5.5.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=511)
and [HTT Lemma 5.1.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=342), as a prerequisite
for the ordinary-topos comparison in Warning 7.2.2.31 (PDF p. 754), Hub #3952.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial
open HigherToposTheory.OrdinarySieveComparison

universe u

namespace HigherToposTheory.OrdinaryTruncatedPresheaves

noncomputable section

variable (I : Type u) [SmallCategory I]

/-- The ordinary full subcategory of zero-truncated space-valued presheaves. -/
abbrev TruncatedPresheaves :=
  (truncatedObjectProperty 0 (printedPresheaves (nerve I))).FullSubcategory

/-- Take path components of the values of a zero-truncated presheaf. -/
@[expose] def components : TruncatedPresheaves I ⥤ (Iᵒᵖ ⥤ Type u) :=
  (truncatedObjectProperty 0 (printedPresheaves (nerve I))).ι ⋙ presheafπ₀ I

/-- Full faithfulness of components on the actual zero-truncated full subcategory. -/
def componentsFullyFaithful : (components I).FullyFaithful :=
  Classical.choice (fullyFaithful_truncated (I := I))

/-- Path components identify the zero-truncated presheaves with ordinary presheaves on `I`. -/
def componentsEquivalence : TruncatedPresheaves I ≌ (Iᵒᵖ ⥤ Type u) := by
  let ff := componentsFullyFaithful I
  let : (components I).Full := ff.full
  let : (components I).Faithful := ff.faithful
  let : (components I).EssSurj := ⟨fun P ↦
    ⟨⟨HomotopyCategory.mk (discretePresheaf P), isTruncatedObject_discretePresheaf P⟩,
      ⟨presheafπ₀DiscretePresheafIso P⟩⟩⟩
  let : (components I).IsEquivalence := { }
  exact (components I).asEquivalence

@[simp]
theorem componentsEquivalence_functor : (componentsEquivalence I).functor = components I := by
  unfold componentsEquivalence
  rfl

/-- The ordinary presheaf of components of an actual representable space-valued presheaf. -/
@[expose] def representableComponents : (nerve I).HomotopyCategory ⥤ (Iᵒᵖ ⥤ Type u) :=
  homotopyYoneda (nerve I) ⋙ presheafπ₀ I

/-- Actual representables on the nerve of an ordinary category are zero-truncated. -/
theorem isTruncatedObject_printedYonedaVertex_nerve (x : (nerve I) _⦋0⦌) :
    IsTruncatedObject 0 (printedYonedaVertex x) := by
  obtain ⟨i, rfl⟩ := (nerveEquiv (C := I)).symm.surjective x
  exact isTruncatedObject_of_isIndObject_nerve (isIndObject_printedYonedaVertex_nerve i)

/-- The functor of components of actual representables is fully faithful, by the genuine
printed Yoneda and the component map bijection into zero-truncated objects. -/
def representableComponentsFullyFaithful : (representableComponents I).FullyFaithful := by
  refine Classical.choice ((Functor.FullyFaithful.nonempty_iff_map_bijective _).mpr ?_)
  intro x y
  induction x using HomotopyCategory.rec with | mk x => ?_
  induction y using HomotopyCategory.rec with | mk y => ?_
  exact (bijective_presheafπ₀_map (printedYonedaVertex x) (printedYonedaVertex y)
      (isTruncatedObject_printedYonedaVertex_nerve I y)).comp
    ((homotopyYonedaFullyFaithful (nerve I)).map_bijective _ _)

/-- The original ordinary object underlying a vertex of the homotopy category of a nerve. -/
abbrev ordinaryObj (x : (nerve I).HomotopyCategory) : I := nerveEquiv (HomotopyCategory.objEquiv x)

private theorem nonempty_coordinateIso (x : (nerve I).HomotopyCategory) :
    Nonempty ((representableComponents I).obj x ≅ yoneda.obj (ordinaryObj I x)) := by
  induction x using HomotopyCategory.rec with
  | mk x =>
    obtain ⟨i, rfl⟩ := (nerveEquiv (C := I)).symm.surjective x
    change Nonempty ((presheafπ₀ I).obj (HomotopyCategory.mk (printedYonedaVertex (nerveVertex i))) ≅
      yoneda.obj (nerveEquiv (nerveEquiv.symm i)))
    rw [Equiv.apply_symm_apply]
    exact nonempty_presheafπ₀_printedYonedaVertex_iso i

/-- Comparison of the actual representable component presheaf with the selected ordinary representable. -/
def coordinateIso (x : (nerve I).HomotopyCategory) :
    (representableComponents I).obj x ≅ yoneda.obj (ordinaryObj I x) :=
  Classical.choice (nonempty_coordinateIso I x)

/-- The equivalence of source categories determined by the comparison of actual representable
presheaves and ordinary representables. Its maps are induced by the actual Yoneda-component maps. -/
@[expose] def coordinates : (nerve I).HomotopyCategory ⥤ I where
  obj := ordinaryObj I
  map {x y} f := yoneda.preimage
    ((coordinateIso I x).inv ≫ (representableComponents I).map f ≫ (coordinateIso I y).hom)
  map_id x := by
    apply yoneda.map_injective
    simp
  map_comp f g := by
    apply yoneda.map_injective
    simp [Category.assoc]

/-- The coordinate functor recovers actual representables, including their maps. -/
def coordinateNatIso : representableComponents I ≅ coordinates I ⋙ yoneda :=
  NatIso.ofComponents (coordinateIso I) fun f ↦ by
    change (representableComponents I).map f ≫ (coordinateIso I _).hom =
      (coordinateIso I _).hom ≫ yoneda.map ((coordinates I).map f)
    simp [coordinates]

/-- The coordinate comparison is an ordinary equivalence of categories. -/
def coordinateEquivalence : (nerve I).HomotopyCategory ≌ I := by
  let ff : (coordinates I).FullyFaithful :=
    Functor.FullyFaithful.ofCompFaithful
      ((representableComponentsFullyFaithful I).ofIso (coordinateNatIso I))
  let : (coordinates I).Full := ff.full
  let : (coordinates I).Faithful := ff.faithful
  let : (coordinates I).EssSurj := ⟨fun i ↦
    ⟨HomotopyCategory.mk (nerveEquiv.symm i), ⟨eqToIso (by
      change nerveEquiv (nerveEquiv.symm i) = i
      exact Equiv.apply_symm_apply _ _)⟩⟩⟩
  let : (coordinates I).IsEquivalence := { }
  exact (coordinates I).asEquivalence

@[simp]
theorem coordinateEquivalence_functor : (coordinateEquivalence I).functor = coordinates I := by
  unfold coordinateEquivalence
  rfl

/-- A small-valued ordinary presheaf on the homotopy category of the ordinary nerve, obtained
by taking components and then restricting along the coordinate equivalence. -/
@[expose] def ordinaryPresheaf : TruncatedPresheaves I ⥤ ((nerve I).HomotopyCategoryᵒᵖ ⥤ Type u) :=
  components I ⋙ (Functor.whiskeringLeft _ _ _).obj (coordinates I).op

/-- Zero-truncated presheaves are equivalent to the small-valued ordinary presheaves on the
homotopy category of the nerve. -/
def ordinaryPresheafEquivalence : TruncatedPresheaves I ≌ ((nerve I).HomotopyCategoryᵒᵖ ⥤ Type u) := by
  let : (components I).IsEquivalence := (componentsEquivalence I).isEquivalence_functor
  let : (coordinates I).IsEquivalence := (coordinateEquivalence I).isEquivalence_functor
  let : (ordinaryPresheaf I).IsEquivalence := inferInstanceAs
    ((components I ⋙ (Functor.whiskeringLeft _ _ _).obj (coordinates I).op).IsEquivalence)
  exact (ordinaryPresheaf I).asEquivalence

@[simp]
theorem ordinaryPresheafEquivalence_functor :
    (ordinaryPresheafEquivalence I).functor = ordinaryPresheaf I := by
  unfold ordinaryPresheafEquivalence
  rfl

/-- The actual map of components is bijective on homotopy classes of maps into a
zero-truncated target, for arbitrary objects of the homotopy category. -/
private theorem componentMap_bijective (A B : (printedPresheaves (nerve I)).HomotopyCategory)
    (hB : truncatedObjectProperty 0 (printedPresheaves (nerve I)) B) :
    Function.Bijective (fun f : A ⟶ B ↦ (presheafπ₀ I).map f) := by
  induction A using HomotopyCategory.rec with | mk A => ?_
  induction B using HomotopyCategory.rec with | mk B => ?_
  exact bijective_presheafπ₀_map A B hB


private def restrictedValueEquiv (U : TruncatedPresheaves I) (x : (nerve I).HomotopyCategoryᵒᵖ) :
    ((restrictedHom (nerve I)).obj U.obj).obj x ≃
      (((ordinaryPresheaf I).obj U) ⋙ uliftFunctor.{u + 1, u}).obj x :=
  (Equiv.ofBijective _ (componentMap_bijective I ((homotopyYoneda (nerve I)).obj x.unop)
    U.obj U.property)).trans
      (((coordinateIso I x.unop).homCongr (Iso.refl _)).trans
        (yonedaEquiv.trans Equiv.ulift.symm))

private theorem restrictedValueEquiv_apply (U : TruncatedPresheaves I)
    (x : (nerve I).HomotopyCategoryᵒᵖ)
    (k : (homotopyYoneda (nerve I)).obj x.unop ⟶ U.obj) :
    restrictedValueEquiv I U x k =
      ULift.up (yonedaEquiv ((coordinateIso I x.unop).inv ≫ (presheafπ₀ I).map k)) := by
  change ULift.up (CategoryTheory.yonedaEquiv (((coordinateIso I x.unop).homCongr
    (Iso.refl ((presheafπ₀ I).obj U.obj))) ((presheafπ₀ I).map k))) = _
  have h : ((coordinateIso I x.unop).homCongr (Iso.refl ((presheafπ₀ I).obj U.obj)))
      ((presheafπ₀ I).map k) = (coordinateIso I x.unop).inv ≫ (presheafπ₀ I).map k := by
    change (coordinateIso I x.unop).inv ≫ (presheafπ₀ I).map k ≫ 𝟙 _ = _
    exact congrArg ((coordinateIso I x.unop).inv ≫ ·) (Category.comp_id ((presheafπ₀ I).map k))
  exact congrArg (fun f ↦ ULift.up (CategoryTheory.yonedaEquiv f)) h

/-- At a zero-truncated presheaf, the actual restricted Hom presheaf is the smaller ordinary
presheaf, with its values lifted to the original ambient universe. -/
def objectComparison (U : TruncatedPresheaves I) :
    (restrictedHom (nerve I)).obj U.obj ≅ (ordinaryPresheaf I).obj U ⋙ uliftFunctor.{u + 1, u} :=
  NatIso.ofComponents (fun x ↦ (restrictedValueEquiv I U x).toIso) fun {x y} f ↦ by
    ext k
    change (homotopyYoneda (nerve I)).obj x.unop ⟶ U.obj at k
    change restrictedValueEquiv I U y ((homotopyYoneda (nerve I)).map f.unop ≫ k) =
      ULift.up (((ordinaryPresheaf I).obj U).map f (restrictedValueEquiv I U x k).down)
    rw [restrictedValueEquiv_apply, restrictedValueEquiv_apply]
    apply ULift.ext
    change yonedaEquiv ((coordinateIso I y.unop).inv ≫
      (presheafπ₀ I).map ((homotopyYoneda (nerve I)).map f.unop ≫ k)) =
        ((presheafπ₀ I).obj U.obj).map ((coordinates I).map f.unop).op
          (yonedaEquiv ((coordinateIso I x.unop).inv ≫ (presheafπ₀ I).map k))
    refine (congrArg CategoryTheory.yonedaEquiv ?_).trans
      (CategoryTheory.yonedaEquiv_naturality _ ((coordinates I).map f.unop)).symm
    have h : yoneda.map ((coordinates I).map f.unop) ≫ (coordinateIso I x.unop).inv =
        (coordinateIso I y.unop).inv ≫ (presheafπ₀ I).map ((homotopyYoneda (nerve I)).map f.unop) :=
      (coordinateNatIso I).inv.naturality f.unop
    exact (congrArg ((coordinateIso I y.unop).inv ≫ ·) ((presheafπ₀ I).map_comp _ k)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (presheafπ₀ I).map k) h.symm).trans (Category.assoc _ _ _)))

/-- The small ordinary presheaf equivalence preserves the actual restricted Hom functor
naturally in the zero-truncated space-valued presheaf. Its map on every morphism is the
original restricted Hom map under the indicated isomorphisms. -/
def liftedComparison :
    (truncatedObjectProperty 0 (printedPresheaves (nerve I))).ι ⋙ restrictedHom (nerve I) ≅
      ordinaryPresheaf I ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1, u} :=
  NatIso.ofComponents (objectComparison I) fun {U V} g ↦ by
    ext x k
    change (homotopyYoneda (nerve I)).obj x.unop ⟶ U.obj at k
    change restrictedValueEquiv I V x (k ≫ g.hom) =
      ULift.up (((ordinaryPresheaf I).map g).app x (restrictedValueEquiv I U x k).down)
    rw [restrictedValueEquiv_apply, restrictedValueEquiv_apply]
    apply ULift.ext
    change yonedaEquiv ((coordinateIso I x.unop).inv ≫ (presheafπ₀ I).map (k ≫ g.hom)) =
      ((presheafπ₀ I).map g.hom).app (op ((coordinates I).obj x.unop))
        (yonedaEquiv ((coordinateIso I x.unop).inv ≫ (presheafπ₀ I).map k))
    refine (congrArg CategoryTheory.yonedaEquiv ?_).trans (CategoryTheory.yonedaEquiv_comp _ _)
    exact (congrArg ((coordinateIso I x.unop).inv ≫ ·) ((presheafπ₀ I).map_comp k g.hom)).trans
      (Category.assoc _ _ _).symm

/-- The actual restricted Hom functor is fully faithful on the zero-truncated full
subcategory, including its maps in the larger universe. -/
def restrictedHomFullyFaithful :
    ((truncatedObjectProperty 0 (printedPresheaves (nerve I))).ι ⋙
      restrictedHom (nerve I)).FullyFaithful := by
  have ff : (ordinaryPresheaf I).FullyFaithful := by
    rw [← ordinaryPresheafEquivalence_functor]
    exact (ordinaryPresheafEquivalence I).fullyFaithfulFunctor
  exact (ff.comp ((fullyFaithfulULiftFunctor.{u + 1, u}).whiskeringRight _)).ofIso
    (liftedComparison I).symm

/-- Every small ordinary presheaf on the homotopy category of the nerve is the restricted Hom
presheaf of an actual zero-truncated space-valued presheaf, up to lifting the values. -/
theorem exists_iso_restrictedHom (P : (nerve I).HomotopyCategoryᵒᵖ ⥤ Type u) :
    ∃ U : TruncatedPresheaves I,
      Nonempty ((restrictedHom (nerve I)).obj U.obj ≅ P ⋙ uliftFunctor.{u + 1, u}) := by
  let e := ordinaryPresheafEquivalence I
  let U := e.inverse.obj P
  have h : (ordinaryPresheaf I).obj U ≅ P := by
    rw [← ordinaryPresheafEquivalence_functor]
    exact e.counitIso.app P
  exact ⟨U, ⟨(liftedComparison I).app U ≪≫ Functor.isoWhiskerRight h uliftFunctor.{u + 1, u}⟩⟩

end

end HigherToposTheory.OrdinaryTruncatedPresheaves
