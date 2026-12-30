module

public import HigherToposTheory.Chapter5.CompactProjectiveObjects
public import HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.GeneratedLocalSmallness
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Projective objects and functors to small spaces

[HTT Definition 5.5.8.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=530) (April 9, 2017,
printed p. 512) calls an object `x` of an ∞-category `C` projective if the functor `C ⟶ S`
corepresented by `x` preserves geometric realizations. Here `S` is the ∞-category of small spaces.
HTT uses the ∞-category of large spaces where it wants to allow large mapping spaces, for instance
in Definition 5.3.4.5 of compact objects.

The predicate `IsProjectiveObject` tests the functor `Map(x, -)` with values in the spaces of the
universe of `C`. For `C : SSet.{u + 1}`, with `u`-small colimits, these are the large spaces. This
file compares the two.

* `IsCorepresentedInSmallSpaces x e`: the functor `e : C ⟶ S` to the small spaces is corepresented
  by `x`.
* `exists_isCorepresentedInSmallSpaces_iff`: such an `e` exists if and only if all mapping spaces
  `Map(x, y)` are essentially small.
* `isProjectiveObject_and_isEssentiallySmallSpace_iff`: `x` satisfies the printed definition if and
  only if `x` satisfies `IsProjectiveObject` and all mapping spaces `Map(x, y)` are essentially
  small.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.IndAmbient
open LeanFormalizations.Quasicategories (fullyFaithfulSSetULift quasicategory_ulift_iff
  toKanHomotopyCategory)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev U := SSet.uliftFunctor.{u + 2, u + 1}

/-! ### Essentially small spaces -/

/-- Essential smallness of Kan complexes depends only on the homotopy type. -/
private theorem isEssentiallySmallSpace_of_kanIso {Z Z' : SSet.{u + 1}} [Z.KanComplex]
    [Z'.KanComplex]
    (e : toKanHomotopyCategory.{u + 1}.obj Z ≅ toKanHomotopyCategory.{u + 1}.obj Z')
    (hZ : IsEssentiallySmallSpace.{u} Z) : IsEssentiallySmallSpace.{u} Z' := by
  obtain ⟨K, _, _, f, hf⟩ := hZ
  obtain ⟨g, hg⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory e.hom
  refine ⟨K, inferInstance, inferInstance, f ≫ g,
    simplicialGeometricWeakEquivalences.comp_mem _ _ hf
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map g).2 ?_)⟩
  rw [hg]
  infer_instance

variable {C : SSet.{u + 1}}

/-- The value of a constant map at a vertex. -/
private theorem constant_vertex {X Y : SSet.{u + 2}} (y : Y _⦋0⦌) (w : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋0⦌) w = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [SimplexCategory.const_eq_id, op_id, Y.map_id_apply]

/-- The value at `y` of the functor corepresented by `x`, in the opposite ∞-category. -/
private theorem printedCovariantYonedaRestriction_vertex (x y : C _⦋0⦌) :
    (printedCovariantYonedaRestriction x).app (op ⦋0⦌) (ULift.up y) =
      (printedYonedaEmbedding C.op ≫ evalAtVertex (printedYonedaEvaluationVertex
        (opObjEquiv.symm y : C.op _⦋0⦌)) spaces.{u + 1}).app (op ⦋0⦌)
          (ULift.up (opObjEquiv.symm x)) := by
  rw [comp_evalAtVertex]
  unfold printedYonedaEmbedding
  rw [uncurry_curry]
  unfold printedCovariantYonedaRestriction
  let t : (U.obj C.op.op) _⦋0⦌ := printedYonedaEvaluationVertex (opObjEquiv.symm y : C.op _⦋0⦌)
  let v : (U.obj C.op) _⦋0⦌ := ULift.up (opObjEquiv.symm x)
  let w : (U.obj C.op.op ⊗ U.obj C.op) _⦋0⦌ :=
    ((SSet.const (X := U.obj C.op) t).app (op ⦋0⦌) v, v)
  refine congrArg ((printedYonedaMap C.op).app (op ⦋0⦌)) (ULift.ext (Prod.ext ?_ ?_))
  · have h : ((Functor.LaxMonoidal.μ U C.op.op C.op).app (op ⦋0⦌) w).down.1 =
          ((SSet.const (X := U.obj C.op) t).app (op ⦋0⦌) v).down := by
      have h' := ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_fst U C.op.op C.op) (op ⦋0⦌)) w
      exact congrArg ULift.down h'
    rw [constant_vertex] at h
    refine Eq.trans ?_ h.symm
    rfl
  · have h : ((Functor.LaxMonoidal.μ U C.op.op C.op).app (op ⦋0⦌) w).down.2 = v.down := by
      have h' := ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_snd U C.op.op C.op) (op ⦋0⦌)) w
      exact congrArg ULift.down h'
    refine Eq.trans ?_ h.symm
    change C.op.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
    rw [SimplexCategory.const_eq_id, op_id, C.op.map_id_apply]

variable [C.Quasicategory]

/-- The value at `y` of the functor corepresented by `x` is the space `Map(x, y)`, so both are
essentially small at the same time. -/
private theorem isEssentiallySmallSpace_corepresented_iff (x y : C _⦋0⦌) :
    IsEssentiallySmallSpace.{u} (spaces.vertexEquiv
        ((printedCovariantYonedaRestriction x).app (op ⦋0⦌) (ULift.up y))).obj ↔
      IsEssentiallySmallSpace.{u} (rightMappingSpace x y) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  rw [← isEssentiallySmallSpace_rightMappingSpace_op_iff, printedCovariantYonedaRestriction_vertex]
  let : (rightMappingSpace (C := C.op) (opObjEquiv.symm y) (opObjEquiv.symm x)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  obtain ⟨e⟩ := kanIso_rightMappingSpace_printedYonedaEvaluation (X := C.op)
    (opObjEquiv.symm y) (opObjEquiv.symm x)
  let K := spaces.vertexEquiv ((printedYonedaEmbedding C.op ≫ evalAtVertex
    (printedYonedaEvaluationVertex (opObjEquiv.symm y : C.op _⦋0⦌)) spaces.{u + 1}).app (op ⦋0⦌)
      (ULift.up (opObjEquiv.symm x)))
  let : K.obj.KanComplex := K.property
  exact ⟨isEssentiallySmallSpace_of_kanIso (Z := K.obj) e.symm,
    isEssentiallySmallSpace_of_kanIso (Z' := K.obj) e⟩

/-! ### Functors to small spaces -/

omit [C.Quasicategory] in
/-- A functor `e` from `C : SSet.{u + 1}` to the ∞-category `S` of small spaces is corepresented by
the object `x` if it becomes equivalent to the functor `Map(x, -)` after the inclusion of the small
spaces in the large ones. -/
@[expose] def IsCorepresentedInSmallSpaces (x : C _⦋0⦌) (e : C ⟶ spaces.{u}) : Prop :=
  AreHomotopic ((SSet.uliftFunctor.{u + 2, u + 1}).map e ≫ spacesValueUniverseLift.{u})
    (printedCovariantYonedaRestriction x)

/-- An object `x` corepresents a functor to small spaces if and only if all mapping spaces out of
`x` are essentially small. -/
theorem exists_isCorepresentedInSmallSpaces_iff (x : C _⦋0⦌) :
    (∃ e : C ⟶ spaces.{u}, IsCorepresentedInSmallSpaces x e) ↔
      ∀ y, IsEssentiallySmallSpace.{u} (rightMappingSpace x y) := by
  constructor
  · rintro ⟨e, he⟩ y
    refine (isEssentiallySmallSpace_corepresented_iff x y).1 ?_
    obtain ⟨i⟩ := he.nonempty_vertex_iso (ULift.up y)
    refine isEssentiallySmallSpace_vertexEquiv_of_iso i ?_
    rw [← spacesValueUniverseLiftToEssSmall_ι]
    exact (mem_fullSubcategory_obj_zero _ _).1 (spacesValueUniverseLiftToEssSmall.{u}.app (op ⦋0⦌)
      ((U.map e).app (op ⦋0⦌) (ULift.up y))).property
  · intro h
    have hr : Subcomplex.range (printedCovariantYonedaRestriction x) ≤ essSmallSpaces.{u} :=
      range_le_fullSubcategory_of_vertices _ _ fun y : (U.obj C) _⦋0⦌ ↦
        (isEssentiallySmallSpace_corepresented_iff x y.down).2 (h y.down)
    let : (U.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
    obtain ⟨r, -, hr'⟩ := (categoricalEquivalences_iff_exists_inverse _).1
      categoricalEquivalences_spacesValueUniverseLiftToEssSmall.{u}
    let f := Subcomplex.lift (printedCovariantYonedaRestriction x) hr
    refine ⟨fullyFaithfulSSetULift.preimage (f ≫ r), ?_⟩
    have hf : AreHomotopic ((f ≫ r) ≫ spacesValueUniverseLiftToEssSmall.{u}) f := by
      have := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr').comp_left f
      rwa [Category.comp_id, ← Category.assoc] at this
    have := hf.comp_right essSmallSpaces.{u}.ι
    unfold IsCorepresentedInSmallSpaces
    rw [fullyFaithfulSSetULift.map_preimage]
    rwa [Category.assoc, spacesValueUniverseLiftToEssSmall_ι, Subcomplex.lift_ι] at this

omit [C.Quasicategory] in
/-- The inclusion of the small spaces in the large ones preserves and reflects colimit cones with
small index. -/
private theorem isColimitDiagram_liftCone_comp_iff {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (q : simplicialRightCone K ⟶ spaces.{u}) :
    IsColimitDiagram (liftCone.{u + 1, u + 2} q ≫ spacesValueUniverseLift.{u}) ↔
      IsColimitDiagram q := by
  let : (U.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have : FunctorToTypes.Small.{u} (U.obj K) := small_lift.{u + 1, u + 2, u} K
  rw [← isColimitDiagram_liftCone_iff.{u + 1, u + 2} q]
  refine ⟨fun h ↦ ?_, preservesSmallColimits_spacesValueUniverseLift _⟩
  refine (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (.of_categoricalEquivalences _ categoricalEquivalences_spacesValueUniverseLiftToEssSmall) _).1
      (isColimitDiagram_of_fullSubcategory _ _ ?_)
  rw [← spacesValueUniverseLiftToEssSmall_ι, ← Category.assoc] at h
  exact h

omit [C.Quasicategory] in
/-- Let `e : C ⟶ S` be corepresented by `x`. For a cone `c` in `C` with small index, `e` carries `c`
to a colimit cone of small spaces if and only if `Map(x, -)` carries it to a colimit cone of large
spaces. -/
theorem IsCorepresentedInSmallSpaces.isColimitDiagram_compactTestCone_iff {x : C _⦋0⦌}
    {e : C ⟶ spaces.{u}} (he : IsCorepresentedInSmallSpaces x e) {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (c : simplicialRightCone K ⟶ C) :
    IsColimitDiagram (compactTestCone x c) ↔ IsColimitDiagram (c ≫ e) := by
  rw [← isColimitDiagram_liftCone_comp_iff (c ≫ e)]
  have h : compactTestCone x c = liftCone.{u + 1, u + 2} c ≫ printedCovariantYonedaRestriction x :=
    (Category.assoc _ _ _).symm
  have h' : liftCone.{u + 1, u + 2} (c ≫ e) = liftCone.{u + 1, u + 2} c ≫ U.map e :=
    (congrArg (_ ≫ ·) (U.map_comp c e)).trans (Category.assoc _ _ _).symm
  rw [h, h', Category.assoc]
  exact (isColimitDiagram_iff_of_areHomotopic (he.comp_left _)).symm

/-- **HTT Definition 5.5.8.18 as printed.** Let `C` be an ∞-category in `SSet.{u + 1}`. The object
`x` is projective in the sense of `IsProjectiveObject` and has essentially small mapping spaces
`Map(x, y)` if and only if `C` has geometric realizations of simplicial objects and `x` corepresents
a functor `C ⟶ S` to the small spaces which preserves them. -/
theorem isProjectiveObject_and_isEssentiallySmallSpace_iff (x : C _⦋0⦌) :
    (IsProjectiveObject x ∧ ∀ y, IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) ↔
      AdmitsColimitsIndexedBy realizationShape C ∧ ∃ e : C ⟶ spaces.{u},
        IsCorepresentedInSmallSpaces x e ∧ PreservesColimitsIndexedBy realizationShape e := by
  have hs : ∀ K : SSet.{u + 1}, realizationShape K → FunctorToTypes.Small.{u} K := by
    rintro _ rfl
    exact ProductPreservingLocalization.small_simplexCategoryNerve_op
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨e, he⟩ := (exists_isCorepresentedInSmallSpaces_iff x).2 h
    refine ⟨hx.admits_realizations, e, he, fun K hK c hc ↦ ?_⟩
    have := hs K hK
    exact (he.isColimitDiagram_compactTestCone_iff c).1 (hx.preserves_realizations hK c hc)
  · rintro ⟨hC, e, he, h⟩
    refine ⟨⟨inferInstance, hC, fun K hK c hc ↦ ?_⟩,
      (exists_isCorepresentedInSmallSpaces_iff x).1 ⟨e, he⟩⟩
    have := hs K hK
    exact (he.isColimitDiagram_compactTestCone_iff c).2 (h hK c hc)

end

end HigherToposTheory
