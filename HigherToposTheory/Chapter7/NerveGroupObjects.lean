module

public import HigherToposTheory.Chapter7.OrdinaryGroupObjectsEquivalence
public import HigherToposTheory.Chapter7.EckmannHiltonGroupObjects
public import HigherToposTheory.Chapter6.Hypercoverings
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import all HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter6.RightFibrationLocalizations

/-!
# Group objects of nerves of ordinary categories

For an ordinary category `C` with finite products, the group objects of `N(C)` in the sense of
[HTT Definition 7.2.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=742) are the ordinary
group objects of `C` ([HTT Example 7.2.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=743), April 9,
2017, printed p. 725). This file states this as an equivalence of ∞-categories in both
directions, compatible with underlying objects, and adds the two cases used in the proof of
[HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=746) (printed
pp. 728–729).

* `groupObjectsUnderlying C : Grp(C) ⟶ C` is the functor `U ↦ U([1])`. A functor `f : C ⟶ D` which
  preserves group objects commutes with it (`groupObjectsMap_underlying`). If `f` is a categorical
  equivalence, so is `Grp(C) ⟶ Grp(D)`: this is `isCategoricalEquivalence_groupObjectsMap` in
  `HigherToposTheory.Chapter7.PointedGroupObjects`.
* `nerveGrpToGroupObjects C : N(Grp C) ⟶ Grp(N(C))` and
  `groupObjectsToNerveGrp C : Grp(N(C)) ⟶ N(Grp C)` are categorical equivalences, inverse to each
  other up to homotopy. They commute up to homotopy with the functors to `N(C)`
  (`areHomotopic_nerveGrpToGroupObjects_underlying`,
  `areHomotopic_groupObjectsToNerveGrp_forget`).
* `nerveCommGrpToGroupObjectsGrp C : N(CommGrp C) ⟶ Grp(N(Grp C))` and
  `groupObjectsGrpToNerveCommGrp C` in the other direction are categorical equivalences, compatible
  with the functors to `N(Grp C)`.
* `isCategoricalEquivalence_groupObjectsUnderlying_nerve_commGrp`: the functor
  `Grp(N(CommGrp C)) ⟶ N(CommGrp C)`, `U ↦ U([1])`, is a categorical equivalence.

The first equivalence is the nerve of the bar construction
(`isCategoricalEquivalence_nerveMap_barConstruction`) for the small category `AsSmall C`. The other
two follow from it and from the Eckmann–Hilton equivalences `grpGrpEquivCommGrp` and
`grpCommGrpEquivCommGrp`.

The category `C : Type u` with `Category.{v} C` need not be small; `N(C)` lies in
`SSet.{max u v}`. A cartesian monoidal structure on `C` is assumed. A category with finite products
has one (`CartesianMonoidalCategory.ofHasFiniteProducts`), with a unique braiding. Mathlib's
`nerveMap` needs source and target in the same universes, so the nerve of `Grp C ⥤ C` is
`nerveGrpForget C`; it is `nerveMap (Grp.forget C)` whenever the latter is defined
(`nerveGrpForget_eq_nerveMap`).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

universe v u

namespace HigherToposTheory

noncomputable section

/-! ### Nerves of ordinary functors in arbitrary universes -/

section Nerve

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

private abbrev smallUp (C : Type u) [Category.{v} C] : C ⥤ AsSmall.{0} C := AsSmall.up

private abbrev smallDown (C : Type u) [Category.{v} C] : AsSmall.{0} C ⥤ C := AsSmall.down

private instance (C : Type u) [Category.{v} C] : (smallUp C).IsEquivalence :=
  AsSmall.equiv.isEquivalence_functor

private instance (C : Type u) [Category.{v} C] : (smallDown C).IsEquivalence :=
  AsSmall.equiv.isEquivalence_inverse

/-- The nerve of `C` is isomorphic to the nerve of the small category `AsSmall C`. -/
private def smallNerveIso (C : Type u) [Category.{v} C] : nerve C ≅ nerve (AsSmall.{0} C) :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun := fun x ↦ ((smallUp C).mapComposableArrows n.unop.len).obj x
      invFun := fun x ↦ ((smallDown C).mapComposableArrows n.unop.len).obj x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

private theorem nerveMap_eq_smallNerveIso (F : C ⥤ D) :
    nerveMap F = (smallNerveIso C).hom ≫ nerveMap (smallDown C ⋙ F ⋙ smallUp D) ≫
      (smallNerveIso D).inv :=
  rfl

private theorem nerveMap_comp_eq {E : Type u} [Category.{v} E] (F : C ⥤ D) (G : D ⥤ E) :
    nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G :=
  rfl

private theorem nerveMap_id_eq (C : Type u) [Category.{v} C] : nerveMap (𝟭 C) = 𝟙 (nerve C) :=
  rfl

private theorem isCategoricalEquivalence_of_isIso {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] :
    SimplicialMap.IsCategoricalEquivalence f :=
  SimplicialMap.IsCategoricalEquivalence.of_isIso f

/-- The nerve of an equivalence of ordinary categories is a categorical equivalence. The categories
need not be small. -/
theorem isCategoricalEquivalence_nerveMap_of_isEquivalence_of_category (F : C ⥤ D)
    [F.IsEquivalence] : SimplicialMap.IsCategoricalEquivalence (nerveMap F) := by
  rw [nerveMap_eq_smallNerveIso]
  exact (isCategoricalEquivalence_of_isIso _).comp
    ((isCategoricalEquivalence_nerveMap_of_isEquivalence _).comp
      (isCategoricalEquivalence_of_isIso _))

private theorem areHomotopic_nerveMap_of_iso_small {A B : Type u} [SmallCategory A]
    [SmallCategory B] {F G : A ⥤ B} (e : F ≅ G) : AreHomotopic (nerveMap F) (nerveMap G) := by
  have hcomp {X Y : A ⥤ B} (i : X ≅ Y) :
      HomotopyCategory.homMk (nerve.edgeMk i.hom) ≫ HomotopyCategory.homMk (nerve.edgeMk i.inv) =
        𝟙 _ := by
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff i.hom i.inv (𝟙 X)).2 i.hom_inv_id
    refine (HomotopyCategory.homMk_comp_homMk t).trans ?_
    rw [nerve.edgeMk_id]
    exact HomotopyCategory.homMk_id _
  let a : (HomotopyCategory.mk (nerveEquiv.symm F) : (nerve (A ⥤ B)).HomotopyCategory) ⟶
      HomotopyCategory.mk (nerveEquiv.symm G) := HomotopyCategory.homMk (nerve.edgeMk e.hom)
  let b : (HomotopyCategory.mk (nerveEquiv.symm G) : (nerve (A ⥤ B)).HomotopyCategory) ⟶
      HomotopyCategory.mk (nerveEquiv.symm F) := HomotopyCategory.homMk (nerve.edgeMk e.inv)
  let e' : (HomotopyCategory.mk (nerveEquiv.symm F) : (nerve (A ⥤ B)).HomotopyCategory) ≅
      HomotopyCategory.mk (nerveEquiv.symm G) := ⟨a, b, hcomp e, hcomp e.symm⟩
  have h := (mapHomotopyCategory (nerveFunctorCategoryComparison A B)).mapIso e'
  rw [areHomotopic_iff_functionSpaceIsoClass_eq, ← nerveFunctorCategoryComparison_vertex F,
    ← nerveFunctorCategoryComparison_vertex G]
  refine Quotient.sound ⟨?_⟩
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h

/-- Isomorphic functors between ordinary categories have homotopic nerves. The categories need not
be small. -/
theorem areHomotopic_nerveMap_of_iso {F G : C ⥤ D} (e : F ≅ G) :
    AreHomotopic (nerveMap F) (nerveMap G) := by
  rw [nerveMap_eq_smallNerveIso F, nerveMap_eq_smallNerveIso G]
  exact ((areHomotopic_nerveMap_of_iso_small (Functor.isoWhiskerLeft (smallDown C)
    (Functor.isoWhiskerRight e (smallUp D)))).comp_right _).comp_left _

end Nerve

/-! ### The underlying object of a group object -/

/-- The underlying object of a group object, `Grp(C) ⟶ C`, `U ↦ U([1])`. -/
@[expose] def groupObjectsUnderlying (C : SSet.{u}) : (groupObjects C : SSet.{u}) ⟶ C :=
  (groupObjects C).ι ≫ evalAtDegree C 1

/-- The functor `Grp(C) ⟶ Grp(D)` induced by `f : C ⟶ D` is compatible with the terms of group
objects. -/
@[reassoc]
theorem groupObjectsMap_ι_evalAtDegree {C D : SSet.{u}} (f : C ⟶ D)
    (hf : ∀ U : SimplicialObjectIn C, IsGroupObject U → IsGroupObject (U ≫ f)) (n : ℕ) :
    groupObjectsMap f hf ≫ (groupObjects D).ι ≫ evalAtDegree D n =
      (groupObjects C).ι ≫ evalAtDegree C n ≫ f := by
  rw [groupObjectsMap_ι_assoc, evalAtDegree, ihom_map_comp_evalAtVertex]
  rfl

/-- The functor `Grp(C) ⟶ Grp(D)` induced by `f : C ⟶ D` is compatible with underlying objects. -/
@[reassoc]
theorem groupObjectsMap_underlying {C D : SSet.{u}} (f : C ⟶ D)
    (hf : ∀ U : SimplicialObjectIn C, IsGroupObject U → IsGroupObject (U ≫ f)) :
    groupObjectsMap f hf ≫ groupObjectsUnderlying D = groupObjectsUnderlying C ≫ f :=
  (groupObjectsMap_ι_evalAtDegree f hf 1).trans (Category.assoc _ _ _).symm

/-- Functors `Grp(C) ⟶ Grp(D)` which are induced by inverse isomorphisms are inverse. -/
private theorem groupObjectsMap_hom_inv {C D : SSet.{u}} (e : C ≅ D)
    (h : ∀ U : SimplicialObjectIn C, IsGroupObject U → IsGroupObject (U ≫ e.hom))
    (h' : ∀ U : SimplicialObjectIn D, IsGroupObject U → IsGroupObject (U ≫ e.inv)) :
    groupObjectsMap e.hom h ≫ groupObjectsMap e.inv h' = 𝟙 _ := by
  rw [← cancel_mono (groupObjects C).ι, Category.assoc, groupObjectsMap_ι, groupObjectsMap_ι_assoc,
    ← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.comp_id, Category.id_comp]

private theorem groupObjectsMap_inv_hom {C D : SSet.{u}} (e : C ≅ D)
    (h : ∀ U : SimplicialObjectIn C, IsGroupObject U → IsGroupObject (U ≫ e.hom))
    (h' : ∀ U : SimplicialObjectIn D, IsGroupObject U → IsGroupObject (U ≫ e.inv)) :
    groupObjectsMap e.inv h' ≫ groupObjectsMap e.hom h = 𝟙 _ :=
  groupObjectsMap_hom_inv e.symm h' h

/-! ### Terms of ordinary simplicial objects -/

section Evaluation

variable {C : Type u} [SmallCategory C]

/-- Under `N(Fun(Δᵒᵖ, C)) ≅ Fun(N(Δ)ᵒᵖ, N(C))`, evaluation at `[n]` is the nerve of evaluation at
`[n]`. -/
theorem ordinarySimplicialObjectNerveIso_hom_evalAtDegree (n : ℕ) :
    (ordinarySimplicialObjectNerveIso C).hom ≫ evalAtDegree (nerve C) n =
      nerveMap ((evaluation SimplexCategoryᵒᵖ C).obj (op ⦋n⦌)) := by
  have hv : (SSet.const (simplexVertex.{u} n) : nerve (SimplicialObject C) ⟶ _) ≫
      (nerveOpIso (AsSmall.{u} SimplexCategory)).inv =
        SSet.const (nerveEquiv.symm (op (AsSmall.up.obj ⦋n⦌))) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const
      ((nerveOpIso_inv_app (AsSmall.{u} SimplexCategory) _).trans (ComposableArrows.ext₀ rfl)))
  rw [evalAtDegree, comp_evalAtVertex, uncurry_ordinarySimplicialObjectNerveIso]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveProdComparison _ _ ≫
    nerveMap (ordinarySimplicialObjectEvaluation C)) ((CartesianMonoidalCategory.lift_whiskerRight
      _ _ _).trans (congrArg (CartesianMonoidalCategory.lift · (𝟙 _)) hv))).trans ?_)
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  refine (congrArg ((nerveMap (ordinarySimplicialObjectEvaluation C)).app d)
    (nerveProdComparison_app _ _ d _)).trans ?_
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
  let o : (AsSmall.{u} SimplexCategory)ᵒᵖ := op (AsSmall.up.obj ⦋n⦌)
  let t := (SimplexCategory.toCat.map (d.unop.const ⦋0⦌ 0)).toFunctor
  have ht : (ComposableArrows.mk₀ o).map (t.map f) = 𝟙 o := by
    have h : t.map f = 𝟙 (t.obj i) := by
      change (show (0 : Fin 1) ⟶ 0 from t.map f) = 𝟙 (0 : Fin 1)
      exact Subsingleton.elim _ _
    rw [h]
    exact (ComposableArrows.mk₀ o).map_id _
  change (x.obj i).map (AsSmall.down.op.map ((ComposableArrows.mk₀ o).map (t.map f))) ≫
    (x.map f).app (op ⦋n⦌) = 𝟙 _ ≫ (x.map f).app (op ⦋n⦌) ≫ 𝟙 _
  rw [ht, Category.comp_id]
  exact congrArg (· ≫ (x.map f).app (op ⦋n⦌)) ((x.obj i).map_id _)

variable [CartesianMonoidalCategory C]

/-- The term of degree `1` of the bar construction of `G` is the underlying object of `G`,
naturally in `G`. -/
def barConstructionOneIso :
    barConstruction C ⋙ IsOrdinaryGroupObject.ι ⋙ (evaluation SimplexCategoryᵒᵖ C).obj (op ⦋1⦌) ≅
      Grp.forget C :=
  (Yoneda.fullyFaithful.whiskeringRight (Grp C)).preimageIso
    (Functor.isoWhiskerRight barConstructionCompIso
        ((evaluation SimplexCategoryᵒᵖ (Cᵒᵖ ⥤ Type u)).obj (op ⦋1⦌)) ≪≫
      Functor.isoWhiskerLeft yonedaGrp
        ((Functor.whiskeringRight Cᵒᵖ GrpCat.{u} (Type u)).mapIso groupNerveOneIso))

end Evaluation

/-! ### Group objects of the nerve of an ordinary category -/

section OrdinaryGroupObjects

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

private theorem hasFiniteProducts_asSmall : HasFiniteProducts (AsSmall.{0} C) :=
  ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence AsSmall.equiv.inverse⟩

@[instance_reducible]
private def smallCartesian : CartesianMonoidalCategory (AsSmall.{0} C) :=
  have := hasFiniteProducts_asSmall C
  CartesianMonoidalCategory.ofHasFiniteProducts

attribute [local instance] smallCartesian

@[instance_reducible]
private def smallUpMonoidal : (smallUp C).Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

attribute [local instance] smallUpMonoidal

private instance : (smallUp C).mapGrp.IsEquivalence where
  essSurj := ⟨fun G ↦ Functor.essImage_mapGrp.2 (Functor.EssSurj.mem_essImage (F := smallUp C) G.X)⟩

/-- The bar construction for a category which need not be small. -/
private def smallBar : AsSmall.{0} (Grp C) ⥤
    (IsOrdinaryGroupObject (C := AsSmall.{0} C)).FullSubcategory :=
  smallDown (Grp C) ⋙ (smallUp C).mapGrp ⋙ barConstruction (AsSmall.{0} C)

private instance : (smallBar C).IsEquivalence := by
  unfold smallBar
  infer_instance

/-- **HTT Example 7.2.2.2.** The functor `N(Grp C) ⟶ Grp(N(C))` which takes a group object `G` of
`C` to its bar construction `[n] ↦ Gⁿ`. -/
def nerveGrpToGroupObjects : nerve (Grp C) ⟶ (groupObjects (nerve C) : SSet.{max u v}) :=
  (smallNerveIso (Grp C)).hom ≫ nerveMap (smallBar C) ≫
    (groupObjectsNerveIso (C := AsSmall C)).hom ≫ groupObjectsMap (smallNerveIso C).inv fun U ↦
      (isGroupObject_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _) U).2

/-- The functor `Grp(N(C)) ⟶ N(Grp C)` which takes a group object `U` of `N(C)` to the object
`U([1])` with its group structure. -/
def groupObjectsToNerveGrp : (groupObjects (nerve C) : SSet.{max u v}) ⟶ nerve (Grp C) :=
  groupObjectsMap (smallNerveIso C).hom (fun U ↦
      (isGroupObject_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _) U).2) ≫
    (groupObjectsNerveIso (C := AsSmall C)).inv ≫ nerveMap (smallBar C).inv ≫
      (smallNerveIso (Grp C)).inv

/-- **HTT Example 7.2.2.2.** The functor `N(Grp C) ⟶ Grp(N(C))` is a categorical equivalence. -/
theorem isCategoricalEquivalence_nerveGrpToGroupObjects :
    SimplicialMap.IsCategoricalEquivalence (nerveGrpToGroupObjects C) :=
  (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp
    ((isCategoricalEquivalence_nerveMap_of_isEquivalence _).comp
      ((SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp
        (isCategoricalEquivalence_groupObjectsMap
          (SimplicialMap.IsCategoricalEquivalence.of_isIso _) _)))

/-- The functor `Grp(N(C)) ⟶ N(Grp C)` is a categorical equivalence. -/
theorem isCategoricalEquivalence_groupObjectsToNerveGrp :
    SimplicialMap.IsCategoricalEquivalence (groupObjectsToNerveGrp C) :=
  (isCategoricalEquivalence_groupObjectsMap
      (SimplicialMap.IsCategoricalEquivalence.of_isIso _) _).comp
    ((SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp
      ((isCategoricalEquivalence_nerveMap_of_isEquivalence _).comp
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _)))

/-- `groupObjectsToNerveGrp` is a left inverse of `nerveGrpToGroupObjects` up to homotopy. -/
theorem areHomotopic_nerveGrpToGroupObjects_comp :
    AreHomotopic (nerveGrpToGroupObjects C ≫ groupObjectsToNerveGrp C) (𝟙 (nerve (Grp C))) := by
  have h : nerveGrpToGroupObjects C ≫ groupObjectsToNerveGrp C =
      (smallNerveIso (Grp C)).hom ≫ nerveMap (smallBar C ⋙ (smallBar C).inv) ≫
        (smallNerveIso (Grp C)).inv := by
    rw [nerveGrpToGroupObjects, groupObjectsToNerveGrp, nerveMap_comp_eq]
    simp only [Category.assoc]
    rw [reassoc_of% groupObjectsMap_inv_hom (smallNerveIso C), Iso.hom_inv_id_assoc]
  have h' := ((areHomotopic_nerveMap_of_iso (smallBar C).asEquivalence.unitIso.symm).comp_right
    (smallNerveIso (Grp C)).inv).comp_left (smallNerveIso (Grp C)).hom
  rw [nerveMap_id_eq, Category.id_comp, Iso.hom_inv_id] at h'
  rw [h]
  exact h'

/-- `groupObjectsToNerveGrp` is a right inverse of `nerveGrpToGroupObjects` up to homotopy. -/
theorem areHomotopic_groupObjectsToNerveGrp_comp :
    AreHomotopic (groupObjectsToNerveGrp C ≫ nerveGrpToGroupObjects C)
      (𝟙 (groupObjects (nerve C) : SSet.{max u v})) := by
  let a := groupObjectsMap (smallNerveIso C).hom (fun U ↦
      (isGroupObject_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _) U).2) ≫
    (groupObjectsNerveIso (C := AsSmall C)).inv
  let b := (groupObjectsNerveIso (C := AsSmall C)).hom ≫
    groupObjectsMap (smallNerveIso C).inv fun U ↦
      (isGroupObject_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _) U).2
  have hab : a ≫ b = 𝟙 _ := by
    simp only [a, b, Category.assoc]
    rw [Iso.inv_hom_id_assoc, groupObjectsMap_hom_inv]
  have h : groupObjectsToNerveGrp C ≫ nerveGrpToGroupObjects C =
      a ≫ nerveMap ((smallBar C).inv ⋙ smallBar C) ≫ b := by
    rw [nerveGrpToGroupObjects, groupObjectsToNerveGrp, nerveMap_comp_eq]
    simp only [a, b, Category.assoc, Iso.inv_hom_id_assoc]
  have h' := ((areHomotopic_nerveMap_of_iso (smallBar C).asEquivalence.counitIso).comp_right
    b).comp_left a
  rw [nerveMap_id_eq, Category.id_comp, hab] at h'
  rw [h]
  exact h'

/-- The nerve `N(Grp C) ⟶ N(C)` of the forgetful functor `Grp C ⥤ C`. -/
@[expose] def nerveGrpForget : nerve (Grp C) ⟶ nerve C where
  app n := ↾fun x ↦ ((Grp.forget C).mapComposableArrows n.unop.len).obj x
  naturality _ _ _ := rfl

/-- `nerveGrpForget C` is `nerveMap (Grp.forget C)` when `Grp C` and `C` lie in the same
universe. -/
theorem nerveGrpForget_eq_nerveMap (C : Type (max u v)) [Category.{v} C]
    [CartesianMonoidalCategory C] : nerveGrpForget C = nerveMap (Grp.forget C) :=
  rfl

/-- The functor `N(Grp C) ⟶ Grp(N(C))` is compatible with underlying objects: followed by
`U ↦ U([1])` it is homotopic to the nerve of the forgetful functor `Grp C ⥤ C`. -/
theorem areHomotopic_nerveGrpToGroupObjects_underlying :
    AreHomotopic (nerveGrpToGroupObjects C ≫ groupObjectsUnderlying (nerve C))
      (nerveGrpForget C) := by
  have h : nerveGrpToGroupObjects C ≫ groupObjectsUnderlying (nerve C) =
      (smallNerveIso (Grp C)).hom ≫ nerveMap (smallDown (Grp C) ⋙ (smallUp C).mapGrp ⋙
        barConstruction (AsSmall.{0} C) ⋙ IsOrdinaryGroupObject.ι ⋙
          (evaluation SimplexCategoryᵒᵖ (AsSmall.{0} C)).obj (op ⦋1⦌)) ≫ (smallNerveIso C).inv := by
    rw [nerveGrpToGroupObjects]
    simp only [Category.assoc]
    rw [groupObjectsMap_underlying, groupObjectsUnderlying, groupObjectsNerveIso_hom,
      Category.assoc, groupObjectsNerveHom_ι_assoc,
      reassoc_of% ordinarySimplicialObjectNerveIso_hom_evalAtDegree]
    rfl
  rw [h]
  exact ((areHomotopic_nerveMap_of_iso (Functor.isoWhiskerLeft (smallDown (Grp C))
    (Functor.isoWhiskerLeft (smallUp C).mapGrp barConstructionOneIso))).comp_right _).comp_left _

/-- The functor `Grp(N(C)) ⟶ N(Grp C)` is compatible with underlying objects: followed by the
nerve of the forgetful functor `Grp C ⥤ C` it is homotopic to `U ↦ U([1])`. -/
theorem areHomotopic_groupObjectsToNerveGrp_forget :
    AreHomotopic (groupObjectsToNerveGrp C ≫ nerveGrpForget C)
      (groupObjectsUnderlying (nerve C)) := by
  have h₁ := (areHomotopic_nerveGrpToGroupObjects_underlying C).symm.comp_left
    (groupObjectsToNerveGrp C)
  have h₂ := (areHomotopic_groupObjectsToNerveGrp_comp C).comp_right
    (groupObjectsUnderlying (nerve C))
  rw [Category.id_comp, Category.assoc] at h₂
  exact h₁.trans h₂

end OrdinaryGroupObjects

/-! ### Group objects of `N(Grp C)` and `N(CommGrp C)` -/

section EckmannHilton

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- The functor `N(CommGrp C) ⟶ Grp(N(Grp C))` which takes a commutative group object `A` to `A`,
regarded as a group object of `Grp C`. -/
def nerveCommGrpToGroupObjectsGrp :
    nerve (CommGrp C) ⟶ (groupObjects (nerve (Grp C)) : SSet.{max u v}) :=
  nerveMap grpGrpEquivCommGrp.inverse ≫ nerveGrpToGroupObjects (Grp C)

/-- The functor `Grp(N(Grp C)) ⟶ N(CommGrp C)` which takes a group object `U` of `N(Grp C)` to the
group object `U([1])` of `C`, which is commutative. -/
def groupObjectsGrpToNerveCommGrp :
    (groupObjects (nerve (Grp C)) : SSet.{max u v}) ⟶ nerve (CommGrp C) :=
  groupObjectsToNerveGrp (Grp C) ≫ nerveMap grpGrpEquivCommGrp.functor

/-- For an ordinary category `C` with finite products, `N(CommGrp C) ⟶ Grp(N(Grp C))` is a
categorical equivalence. -/
theorem isCategoricalEquivalence_nerveCommGrpToGroupObjectsGrp :
    SimplicialMap.IsCategoricalEquivalence (nerveCommGrpToGroupObjectsGrp C) :=
  (isCategoricalEquivalence_nerveMap_of_isEquivalence_of_category _).comp
    (isCategoricalEquivalence_nerveGrpToGroupObjects _)

/-- For an ordinary category `C` with finite products, `Grp(N(Grp C)) ⟶ N(CommGrp C)` is a
categorical equivalence. -/
theorem isCategoricalEquivalence_groupObjectsGrpToNerveCommGrp :
    SimplicialMap.IsCategoricalEquivalence (groupObjectsGrpToNerveCommGrp C) :=
  (isCategoricalEquivalence_groupObjectsToNerveGrp _).comp
    (isCategoricalEquivalence_nerveMap_of_isEquivalence_of_category _)

/-- The functor `N(CommGrp C) ⟶ Grp(N(Grp C))` followed by `U ↦ U([1])` is homotopic to the nerve
of the forgetful functor `CommGrp C ⥤ Grp C`. -/
theorem areHomotopic_nerveCommGrpToGroupObjectsGrp_underlying :
    AreHomotopic (nerveCommGrpToGroupObjectsGrp C ≫ groupObjectsUnderlying (nerve (Grp C)))
      (nerveMap (CommGrp.forget₂Grp C)) := by
  rw [nerveCommGrpToGroupObjectsGrp, Category.assoc]
  exact (areHomotopic_nerveGrpToGroupObjects_underlying (Grp C)).comp_left _

/-- The functor `Grp(N(Grp C)) ⟶ N(CommGrp C)` followed by the nerve of the forgetful functor
`CommGrp C ⥤ Grp C` is homotopic to `U ↦ U([1])`. -/
theorem areHomotopic_groupObjectsGrpToNerveCommGrp_forget₂Grp :
    AreHomotopic (groupObjectsGrpToNerveCommGrp C ≫ nerveMap (CommGrp.forget₂Grp C))
      (groupObjectsUnderlying (nerve (Grp C))) := by
  rw [groupObjectsGrpToNerveCommGrp, Category.assoc]
  exact areHomotopic_groupObjectsToNerveGrp_forget (Grp C)

/-- The functor `N(CommGrp C) ⟶ Grp(N(CommGrp C))` which takes a commutative group object `A` to
`A`, regarded as a group object of `CommGrp C`. -/
def nerveCommGrpToGroupObjectsCommGrp :
    nerve (CommGrp C) ⟶ (groupObjects (nerve (CommGrp C)) : SSet.{max u v}) :=
  nerveMap grpCommGrpEquivCommGrp.inverse ≫ nerveGrpToGroupObjects (CommGrp C)

/-- For an ordinary category `C` with finite products, `N(CommGrp C) ⟶ Grp(N(CommGrp C))` is a
categorical equivalence. -/
theorem isCategoricalEquivalence_nerveCommGrpToGroupObjectsCommGrp :
    SimplicialMap.IsCategoricalEquivalence (nerveCommGrpToGroupObjectsCommGrp C) :=
  (isCategoricalEquivalence_nerveMap_of_isEquivalence_of_category _).comp
    (isCategoricalEquivalence_nerveGrpToGroupObjects _)

/-- The functor `N(CommGrp C) ⟶ Grp(N(CommGrp C))` is a section of `U ↦ U([1])` up to homotopy. -/
theorem areHomotopic_nerveCommGrpToGroupObjectsCommGrp_underlying :
    AreHomotopic
      (nerveCommGrpToGroupObjectsCommGrp C ≫ groupObjectsUnderlying (nerve (CommGrp C)))
      (𝟙 (nerve (CommGrp C))) := by
  rw [nerveCommGrpToGroupObjectsCommGrp, Category.assoc]
  exact (areHomotopic_nerveGrpToGroupObjects_underlying (CommGrp C)).comp_left _

/-- For an ordinary category `C` with finite products, the functor
`Grp(N(CommGrp C)) ⟶ N(CommGrp C)`, `U ↦ U([1])`, is a categorical equivalence: a commutative group
object has exactly one group structure in `CommGrp C`. -/
theorem isCategoricalEquivalence_groupObjectsUnderlying_nerve_commGrp :
    SimplicialMap.IsCategoricalEquivalence (groupObjectsUnderlying (nerve (CommGrp C))) := by
  refine SimplicialMap.IsCategoricalEquivalence.of_precomp
    (isCategoricalEquivalence_nerveCommGrpToGroupObjectsCommGrp C) ?_
  refine SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ ?_
  exact categoricalEquivalences_of_areHomotopic
    (areHomotopic_nerveCommGrpToGroupObjectsCommGrp_underlying C).symm
    (MorphismProperty.of_isIso _ _)

end EckmannHilton

end

end HigherToposTheory
