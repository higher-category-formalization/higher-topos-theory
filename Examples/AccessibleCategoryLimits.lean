module

import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter5.AccessibleCategoryLimits
import HigherToposTheory.Chapter5.AccessibleCoproducts
import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
import HigherToposTheory.Chapter5.CompactSets
import HigherToposTheory.Chapter5.IndOrdinaryCategories
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter5.SmallAccessibleIdempotentComplete
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.RestrictedYoneda

/-!
# Examples for HTT Proposition 5.4.7.3

Concrete instances of `Chapter5.AccessibleCategoryLimits`, where `Acc = acc.{u} ⊆
largeCatInfinity.{u}` is the literal replete subcategory of accessible ∞-categories in
`SSet.{u + 1}` and accessible functors. Items 1, 2 and 5 are stated at `u = 0`, items 3 and 4 in
every universe.

1. **A nonconstant countable product.** The family `n ↦ Ind_{ℵ₀}(Δⁿ)` of accessible
   ∞-categories (`isAccessibleQuasicategory_indObjects`) is a countable family of objects of
   `Acc`. It has a product cone in `Acc`, and the inclusion carries it to a product cone in
   `\widehat{Cat}_∞` (`natProduct_in_acc`). Functors into the explicit simplicial product are
   tested by the actual projections (`natProduct_functor_iff`).
2. **The empty product.** `Acc` has a terminal object, preserved by the inclusion
   (`emptyProduct_in_acc`).
3. **The power-set regression.** For `T = N(Set)`, the covariant power set functor `P` is an
   edge of `\widehat{Cat}_∞` between objects of `Acc` that is not an edge of `Acc`
   (`acc_not_full`), so `Acc` is not full. The pairing `(𝟙, P) : T ⟶ T × T` into the product has
   an accessible first projection but is not a morphism of `Acc`, because its second projection
   is `P` (`idPowerSetPairing_not_accessible`); the diagonal is (`diagonal_accessible`). The
   fixture is recreated here from `Examples/AccessibleFunctorsDefinition.lean`.
4. **A pullback along an actual equivalence.** The cospan
   `Ind_{ℵ₀}(N(Fin)) ⟶ N(Set) ⟵ N(Set)`, whose first leg is a categorical equivalence, has a
   pullback in `Acc` preserved by the inclusion (`equivalenceCospan_pullback`).
5. **Towers.** The tower shape `N((ULift ℕ)ᵒᵖ)` is degreewise small, so every tower in `Acc` has
   a limit in `Acc`, and every limit of a tower in `Acc` is a limit in `\widehat{Cat}_∞`
   (`tower_limits_in_acc`).
-/

open CategoryTheory Limits Opposite Presheaf SSet
open HigherToposTheory.AccessibleFunctorsDefinition (SmallSubsets)
open scoped Cardinal Simplicial

namespace HigherToposTheory.Examples.AccessibleCategoryLimits

noncomputable section

/-- The accessible ∞-category `Ind_{ℵ₀}(Δⁿ)` in `SSet.{1}`, as a small quasicategory. -/
def indSimplex (n : ℕ) : SmallQuasicategory.{1} :=
  let : (printedPresheaves (nerve (Fin (n + 1)))).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  ⟨(indObjects (nerve (Fin (n + 1))) Cardinal.aleph0.{0} : SSet.{1}),
    fullSubcategory_quasicategory _⟩

theorem isAccessible_indSimplex (n : ℕ) :
    IsAccessibleQuasicategory.{0, 1} (indSimplex n).1 :=
  isAccessibleQuasicategory_indObjects (nerve (Fin (n + 1))) Cardinal.isRegular_aleph0

/-- The objects `Ind_{ℵ₀}(Δⁿ)` of `Acc`. -/
def indSimplexAcc (n : ULift.{2} ℕ) : (acc.{0} : SSet.{2}) _⦋0⦌ :=
  ⟨catInfinity.vertexEquiv.symm (indSimplex n.down), by
    rw [mem_acc_vertex_iff, Equiv.apply_symm_apply]
    exact isAccessible_indSimplex n.down⟩

/-- **A nonconstant countable product in `Acc`.** The family `n ↦ Ind_{ℵ₀}(Δⁿ)` has a product
cone in `Acc` whose image in `\widehat{Cat}_∞` is a product cone. -/
theorem natProduct_in_acc :
    ∃ q : simplicialLeftCone (nerve (Discrete (ULift.{2} ℕ))) ⟶ acc.{0},
      simplicialLeftConeDiagram.app (nerve (Discrete (ULift.{2} ℕ))) ≫ q =
          discreteDiagram indSimplexAcc ∧
        IsLimitDiagram q ∧ IsLimitDiagram (q ≫ acc.{0}.ι) :=
  exists_preserved_smallProduct_acc (ULift.{2} ℕ) indSimplexAcc

/-- Functors from an accessible ∞-category into the simplicial product of the family
`n ↦ Ind_{ℵ₀}(Δⁿ)` are accessible exactly when their composites with the actual projections
are. -/
theorem natProduct_functor_iff {Z : SSet.{1}} (hZ : IsAccessibleQuasicategory.{0, 1} Z)
    (f : Z ⟶ ∏ᶜ fun n : ULift.{1} ℕ ↦ (indSimplex n.down).1) :
    IsAccessibleFunctor.{0, 1} f ↔
      ∀ n : ULift.{1} ℕ, IsAccessibleFunctor.{0, 1} (f ≫ Pi.π _ n) :=
  isAccessibleFunctor_into_pi_iff (fun n : ULift.{1} ℕ ↦ (indSimplex n.down).1)
    (fun n ↦ (indSimplex n.down).2) hZ f

/-- **The empty product in `Acc`.** `Acc` has a terminal object, and the inclusion carries it to
a terminal object of `\widehat{Cat}_∞`. -/
theorem emptyProduct_in_acc :
    ∃ q : simplicialLeftCone (nerve (Discrete PEmpty.{3})) ⟶ acc.{0},
      simplicialLeftConeDiagram.app (nerve (Discrete PEmpty.{3})) ≫ q =
          discreteDiagram (PEmpty.elim : PEmpty.{3} → (acc.{0} : SSet.{2}) _⦋0⦌) ∧
        IsLimitDiagram q ∧ IsLimitDiagram (q ≫ acc.{0}.ι) :=
  exists_preserved_smallProduct_acc PEmpty.{3} PEmpty.elim

/-- The tower shape `N((ULift ℕ)ᵒᵖ)` is degreewise `0`-small. -/
instance small_nerve_tower : FunctorToTypes.Small.{0} (nerve (ULift.{2} ℕ)ᵒᵖ) := by
  rintro ⟨⟨n⟩⟩
  change Small.{0} (ComposableArrows (ULift.{2} ℕ)ᵒᵖ n)
  apply small_of_injective
    (f := fun f : ComposableArrows (ULift.{2} ℕ)ᵒᵖ n ↦ fun i : Fin (n + 1) ↦ (f.obj i).unop.down)
  intro f g h
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  have hi := congrFun h i
  exact Opposite.unop_injective (ULift.ext hi)

/-- **Towers in `Acc`.** Every tower `N((ULift ℕ)ᵒᵖ) ⟶ Acc` has a limit in `Acc`, and every limit
in `Acc` of a tower is a limit in `\widehat{Cat}_∞`. -/
theorem tower_limits_in_acc (d : nerve (ULift.{2} ℕ)ᵒᵖ ⟶ acc.{0}) :
    (∃ q : simplicialLeftCone (nerve (ULift.{2} ℕ)ᵒᵖ) ⟶ acc.{0},
      simplicialLeftConeDiagram.app _ ≫ q = d ∧ IsLimitDiagram q) ∧
      ∀ q : simplicialLeftCone (nerve (ULift.{2} ℕ)ᵒᵖ) ⟶ acc.{0},
        IsLimitDiagram q → IsLimitDiagram (q ≫ acc.{0}.ι) :=
  ⟨admitsSmallLimitsOfSize_acc d, fun q hq ↦ preservesSmallLimitsOfSize_acc_ι q hq⟩

/-! ### The power-set regression

The fixture below recreates, for `T = N(Set)` with `Set = AsSmall.{u + 1} (Type u)`, the covariant
power set functor `P : T ⟶ T` of `Examples/AccessibleFunctorsDefinition.lean`: `T` is accessible
and `P` is not accessible. Hence `Acc` is not a full subcategory of `\widehat{Cat}_∞`, and maps
into a product in `Acc` are detected by the actual projections: the pairing `(𝟙, P) : T ⟶ T × T`
is a functor between accessible ∞-categories whose first projection is accessible, but it is not
a morphism of `Acc`, because its second projection is `P`. The pairing `(𝟙, 𝟙)` is. -/

section PowerSet

universe v

/-- The `u`-small skeleton of finite sets, with objects `ULift.{u} ℕ` and arbitrary maps
`Fin m → Fin n`. -/
private structure FinCat : Type u where
  val : ULift.{u} ℕ

private instance : SmallCategory FinCat.{u} where
  Hom m n := ULift.{u} (Fin m.val.down → Fin n.val.down)
  id _ := ⟨id⟩
  comp f g := ⟨g.down ∘ f.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The full inclusion of `FinCat.{u}` into `Type u`. -/
private def finInclusion : FinCat.{u} ⥤ Type u where
  obj m := ULift.{u} (Fin m.val.down)
  map f := TypeCat.ofHom fun x ↦ ⟨f.down x.down⟩
  map_id _ := by ext ⟨i⟩; rfl
  map_comp _ _ := by ext ⟨i⟩; rfl

private def finInclusionFullyFaithful : finInclusion.{u}.FullyFaithful where
  preimage f := ⟨fun i ↦ (f ⟨i⟩).down⟩
  map_preimage f := by
    ext ⟨i⟩
    rfl
  preimage_map f := rfl

private def yonedaIsoRestrictedFin :
    (yoneda : FinCat.{u} ⥤ _) ≅ finInclusion.{u} ⋙ restrictedYoneda finInclusion.{u} :=
  NatIso.ofComponents
    (fun A ↦ NatIso.ofComponents
      (fun B ↦ (finInclusionFullyFaithful.homEquiv (X := B.unop) (Y := A)).toIso)
      (fun _ ↦ by ext; rfl))
    (fun _ ↦ by ext; rfl)

private theorem restrictedYonedaFin_preservesFiltered :
    PreservesFilteredColimitsOfSize.{u, u} (restrictedYoneda finInclusion.{u}) where
  preserves_filtered_colimits J _ _ :=
    preservesColimitsOfShape_of_evaluation _ J fun X ↦ by
      have hFin : IsFinitelyPresentable.{u} (finInclusion.{u}.obj X.unop) := by
        change IsFinitelyPresentable.{u} (ULift.{u} (Fin X.unop.val.down))
        exact (isFinitelyPresentable_type_iff_finite _).2 inferInstance
      exact ((isFinitelyPresentable_iff_preservesFilteredColimits
        (X := finInclusion.{u}.obj X.unop)).1 hFin).preserves_filtered_colimits J

private def finsetDiagram (X : Type u) : Finset X ⥤ FinCat.{u} where
  obj A := ⟨⟨Fintype.card A⟩⟩
  map {A B} h :=
    ⟨fun i ↦ Fintype.equivFin B ⟨((Fintype.equivFin A).symm i).1,
      leOfHom h ((Fintype.equivFin A).symm i).2⟩⟩
  map_id A := by
    apply congrArg ULift.up
    funext i
    simp
  map_comp {A B C} f g := by
    apply congrArg ULift.up
    funext i
    simp

private def finsetCocone (X : Type u) : Cocone (finsetDiagram X ⋙ finInclusion.{u}) where
  pt := X
  ι :=
    { app A := TypeCat.ofHom fun x ↦ ((Fintype.equivFin A).symm x.down).1
      naturality A B f := by
        ext ⟨i⟩
        simp [finsetDiagram, finInclusion] }

private def finsetCoconeIsColimit (X : Type u) : IsColimit (finsetCocone X) := by
  classical
  let : IsDirected (Finset X) (· ≤ ·) := ⟨fun A B ↦ ⟨A ∪ B, Finset.subset_union_left,
    Finset.subset_union_right⟩⟩
  let : Nonempty (Finset X) := ⟨∅⟩
  let : CategoryTheory.IsFiltered (Finset X) := inferInstance
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro x
    refine ⟨{x}, ⟨Fintype.equivFin ({x} : Finset X) ⟨x, Finset.mem_singleton_self x⟩⟩, ?_⟩
    change x = ((Fintype.equivFin ({x} : Finset X)).symm
      (Fintype.equivFin ({x} : Finset X) ⟨x, Finset.mem_singleton_self x⟩)).1
    simp
  · intro A x y h
    refine ⟨A, 𝟙 A, ?_⟩
    rw [CategoryTheory.Functor.map_id]
    have hEq : (Fintype.equivFin A).symm x.down = (Fintype.equivFin A).symm y.down :=
      Subtype.ext h
    have hEq' : x.down = y.down := (Fintype.equivFin A).symm.injective hEq
    exact ULift.ext hEq'

private theorem restrictedYonedaFin_isIndObject (X : Type u) :
    CategoryTheory.Limits.IsIndObject ((restrictedYoneda finInclusion.{u}).obj X) := by
  classical
  let : IsDirected (Finset X) (· ≤ ·) := ⟨fun A B ↦ ⟨A ∪ B, Finset.subset_union_left,
    Finset.subset_union_right⟩⟩
  let : Nonempty (Finset X) := ⟨∅⟩
  let : CategoryTheory.IsFiltered (Finset X) := inferInstance
  let : PreservesFilteredColimitsOfSize.{u, u} (restrictedYoneda finInclusion.{u}) :=
    restrictedYonedaFin_preservesFiltered.{u}
  let F := finsetDiagram X
  let e : F ⋙ yoneda ≅ (F ⋙ finInclusion.{u}) ⋙ restrictedYoneda finInclusion.{u} :=
    Functor.isoWhiskerLeft F yonedaIsoRestrictedFin ≪≫ (Functor.associator _ _ _).symm
  let c := (restrictedYoneda finInclusion.{u}).mapCocone (finsetCocone X)
  have hc : IsColimit c := isColimitOfPreserves _ (finsetCoconeIsColimit X)
  exact CategoryTheory.Limits.IsIndObject.mk
    (CategoryTheory.Limits.IndObjectPresentation.ofCocone ((Cocone.precompose e.hom).obj c)
      ((IsColimit.precomposeHomEquiv e c).2 hc))

private def restrictedYonedaFinInd :
    Type u ⥤ ObjectProperty.FullSubcategory (CategoryTheory.Limits.IsIndObject (C := FinCat.{u})) :=
  ObjectProperty.lift _ (restrictedYoneda finInclusion.{u}) restrictedYonedaFin_isIndObject

private def restrictedYonedaFinFullyFaithful :
    (restrictedYoneda finInclusion.{u}).FullyFaithful where
  preimage {X Y} α := TypeCat.ofHom fun x ↦
    ConcreteCategory.hom
      (show ULift.{u} (Fin 1) ⟶ Y from
        α.app (op ⟨⟨1⟩⟩) (TypeCat.ofHom (fun _ : ULift.{u} (Fin 1) ↦ x))) ⟨0⟩
  map_preimage {X Y} α := by
    apply NatTrans.ext
    funext opN
    cases opN with
    | op n =>
      apply ConcreteCategory.hom_ext
      intro g
      apply ConcreteCategory.hom_ext
      rintro ⟨i⟩
      let c : (⟨⟨1⟩⟩ : FinCat.{u}) ⟶ n := ⟨fun _ ↦ i⟩
      have hnat := ConcreteCategory.congr_hom (α.naturality c.op) g
      have hcomp : ((restrictedYoneda finInclusion.{u}).obj X).map c.op g =
          TypeCat.ofHom (fun _ : ULift.{u} (Fin 1) ↦
            ConcreteCategory.hom (show ULift.{u} (Fin n.val.down) ⟶ X from g) ⟨i⟩) := by
        apply ConcreteCategory.hom_ext
        rintro ⟨j⟩
        rfl
      have h0 := ConcreteCategory.congr_hom
        (show (finInclusion.{u}.map c ≫
            (show ULift.{u} (Fin n.val.down) ⟶ Y from α.app (op n) g)) =
          (show ULift.{u} (Fin 1) ⟶ Y from
            α.app (op ⟨⟨1⟩⟩) (((restrictedYoneda finInclusion.{u}).obj X).map c.op g)) from hnat.symm)
        (⟨0⟩ : ULift.{u} (Fin 1))
      rw [hcomp] at h0
      exact h0.symm
  preimage_map {X Y} f := by
    ext x
    rfl

private def typesEquivIndFinCat : Type u ≌ Ind FinCat.{u} := by
  let ff := Functor.FullyFaithful.ofCompFaithful
    (F := restrictedYonedaFinInd.{u}) (G := ObjectProperty.ι _)
    restrictedYonedaFinFullyFaithful
  haveI : restrictedYonedaFinInd.{u}.Full := ff.full
  haveI : restrictedYonedaFinInd.{u}.Faithful := ff.faithful
  haveI : PreservesFilteredColimitsOfSize.{u, u} (restrictedYoneda finInclusion.{u}) :=
    restrictedYonedaFin_preservesFiltered.{u}
  haveI : restrictedYonedaFinInd.{u}.EssSurj := ⟨fun P ↦ by
    obtain ⟨p⟩ := P.property.nonempty_presentation
    let F := p.F ⋙ finInclusion.{u}
    let c := (restrictedYoneda finInclusion.{u}).mapCocone (colimit.cocone F)
    let e : p.F ⋙ yoneda ≅ F ⋙ restrictedYoneda finInclusion.{u} :=
      Functor.isoWhiskerLeft _ yonedaIsoRestrictedFin
    let hc := (IsColimit.precomposeHomEquiv e c).2
      (isColimitOfPreserves (restrictedYoneda finInclusion.{u}) (colimit.isColimit F))
    exact ⟨colimit F, ⟨ObjectProperty.isoMk _ (hc.coconePointUniqueUpToIso p.coconeIsColimit)⟩⟩⟩
  haveI : restrictedYonedaFinInd.{u}.IsEquivalence := {}
  exact restrictedYonedaFinInd.asEquivalence.trans (Ind.equivalence _).symm

private def toNerveHo {J : Type (u + 1)} [SmallCategory J] : J ⥤ (nerve J).HomotopyCategory where
  obj j := HomotopyCategory.mk (nerveEquiv.symm j : (nerve J) _⦋0⦌)
  map f := HomotopyCategory.homMk (nerve.edgeMk f)
  map_id j := (congrArg HomotopyCategory.homMk (nerve.edgeMk_id j)).trans (HomotopyCategory.homMk_id _)
  map_comp f g := (HomotopyCategory.homMk_comp_homMk
    ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some).symm

set_option backward.isDefEq.respectTransparency false in
private theorem isCategoricalEquivalence_nerveMap_of_equiv {A B : Type (u + 1)}
    [SmallCategory A] [SmallCategory B] (F : A ⥤ B) [F.IsEquivalence] :
    SimplicialMap.IsCategoricalEquivalence (nerveMap F) := by
  refine (SimplicialMap.isGeometricEquivalence_iff _).2
    ⟨isFullyFaithful_nerveMap (.ofFullyFaithful F), ?_⟩
  refine ⟨fun Y ↦ ?_⟩
  let b : B := nerveEquiv (HomotopyCategory.objEquiv Y)
  have hb : toNerveHo.obj b = Y := by
    change HomotopyCategory.mk (nerveEquiv.symm (nerveEquiv (HomotopyCategory.objEquiv Y))) = Y
    rw [Equiv.symm_apply_apply]
    exact HomotopyCategory.objEquiv.symm_apply_apply Y
  let a : A := F.objPreimage b
  refine ⟨toNerveHo.obj a, ⟨?_⟩⟩
  exact eqToIso (congrArg HomotopyCategory.mk (nerveMap_app_mk₀ F a)) ≪≫
    toNerveHo.mapIso (F.objObjPreimageIso b) ≪≫ eqToIso hb

/-- `N(Set)` is `ℵ₀`-accessible in the literal `Ind`-presentation sense: it is equivalent to
`Ind_{ℵ₀}(N(Fin))`. -/
theorem isIndKappaAccessible_nerve_type :
    AccessibleCompactEmbedding.IsIndKappaAccessible.{u} (nerve (AsSmall.{u + 1} (Type u)))
      Cardinal.aleph0.{u} := by
  obtain ⟨f, hf⟩ := exists_isCategoricalEquivalence_indObjects_nerve_ind FinCat.{u}
  let E : AsSmall.{u + 1} (Ind FinCat.{u}) ≌ AsSmall.{u + 1} (Type u) :=
    AsSmall.equiv.symm.trans (typesEquivIndFinCat.symm.trans AsSmall.equiv)
  have hE : SSet.categoricalEquivalences (nerveMap E.functor) :=
    (isCategoricalEquivalence_nerveMap_of_equiv E.functor).categoricalEquivalences
  have hLifted : AccessibleCompactEmbedding.IsIndKappaAccessible.{u}
      (nerve (AsSmall.{u + 1} (Type u))) (Cardinal.lift.{u + 1} Cardinal.aleph0.{u}) := by
    rw [Cardinal.lift_aleph0]
    exact ⟨nerve FinCat.{u}, inferInstance, f ≫ nerveMap E.functor,
      SSet.categoricalEquivalences.comp_mem _ _ hf.categoricalEquivalences hE⟩
  exact (isKappaAccessibleQuasicategoryInd_lift_iff _).1 hLifted

/-- `N(Set)` is an accessible ∞-category. -/
theorem isAccessible_nerve_type :
    IsAccessibleQuasicategory.{u, u + 1} (nerve (AsSmall.{u + 1} (Type u))) :=
  IsIndAccessible.isAccessibleQuasicategory
    ⟨Cardinal.aleph0.{u}, Cardinal.isRegular_aleph0, isIndKappaAccessible_nerve_type⟩

private def powerSetFunctor : Type u ⥤ Type u where
  obj X := Set X
  map f := TypeCat.ofHom (Set.image f)
  map_id _ := by
    ext S x
    simp
  map_comp f g := by
    ext S x
    simp

/-- The covariant power set functor lifted to `AsSmall.{u + 1} (Type u)`. -/
private def smallPowerSetFunctor : AsSmall.{u + 1} (Type u) ⥤ AsSmall.{u + 1} (Type u) :=
  AsSmall.down ⋙ powerSetFunctor.{u} ⋙ AsSmall.up

private theorem small_nerve_ulift_poset {P : Type u} [PartialOrder P] :
    FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} P)) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{u} (ComposableArrows (ULift.{u + 1} P) n)
    apply small_of_injective (f := fun (x : ComposableArrows (ULift.{u + 1} P) n)
      (i : Fin (n + 1)) ↦ (x.obj i).down)
    intro x y h
    exact ComposableArrows.ext (fun i ↦ ULift.ext (congrFun h i)) (by subsingleton)

set_option backward.isDefEq.respectTransparency false in
private theorem isKappaFiltered_nerve_smallSubsets {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaFiltered (nerve (ULift.{u + 1} (SmallSubsets κ))) κ := by
  let : Fact κ.IsRegular := ⟨hκ⟩
  rw [isKappaFiltered_nerve_iff hκ]
  intro U hU
  let U₀ : Set (SmallSubsets κ) := ULift.down '' U
  have hU₀ : Cardinal.mk U₀ < κ := by
    have hEq : U₀ ≃ U :=
      { toFun := fun x ↦ ⟨⟨x.1⟩, by obtain ⟨⟨y⟩, hy, rfl⟩ := x.2; exact hy⟩
        invFun := fun x ↦ ⟨x.1.down, ⟨x.1, x.2, rfl⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (hasCardinalLT_iff_cardinal_mk_lt _ _).1 (hU.of_injective hEq hEq.injective)
  let B : Set κ.out := ⋃ (S : U₀), S.1.1
  have hB : HasCardinalLT B κ := by
    have hEach : ∀ S : U₀, Cardinal.mk S.1.1 < κ :=
      fun S ↦ (hasCardinalLT_iff_cardinal_mk_lt _ _).1 S.1.2
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    exact lt_of_le_of_lt (Cardinal.mk_iUnion_le_sum_mk (f := fun S : U₀ ↦ S.1.1))
      (Cardinal.sum_lt_of_isRegular hκ hU₀ hEach)
  refine ⟨⟨⟨B, hB⟩⟩, fun S hS ↦ ?_⟩
  change S.down.1 ⊆ B
  exact Set.subset_iUnion (fun T : U₀ ↦ T.1.1) ⟨S.down, ⟨S, hS, rfl⟩⟩

private theorem nerveMap_comp_eq {A B C : Type (u + 1)} [SmallCategory A] [SmallCategory B]
    [SmallCategory C] (F : A ⥤ B) (G : B ⥤ C) :
    nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) := by
  ext d x
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nerveCoconeDiagram_postcomp {I C D : Type (u + 1)}
    [SmallCategory I] [SmallCategory C] [SmallCategory D]
    {F : I ⥤ C} (c : Cocone F) (G : C ⥤ D) :
    ∃ d : Cocone (F ⋙ G),
      nerveCoconeDiagram d = nerveCoconeDiagram c ≫ nerveMap G ∧
        Nonempty (d ≅ G.mapCocone c) := by
  let q := nerveCoconeDiagram c ≫ nerveMap G
  have hq : simplicialJoinInl (nerve I) Δ[0] ≫ q = nerveMap (F ⋙ G) := by
    dsimp only [q]
    rw [← Category.assoc, nerveCoconeDiagram_inl, nerveMap_comp_eq]
  let x := (simplicialUndercategoryVertexEquiv (nerveMap (F ⋙ G))).symm ⟨q, hq⟩
  obtain ⟨d, hd⟩ := (nerveEquiv.symm.trans
    (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
      ((nerveCoconeIso (F ⋙ G)).hom.app (op ⦋0⦌))))).surjective x
  have hdiag : nerveCoconeDiagram d = q := by
    rw [nerveCoconeDiagram_eq_vertexEquiv]
    have hd' : ((nerveCoconeIso (F ⋙ G)).hom.app (op ⦋0⦌)) (nerveEquiv.symm d) = x := hd
    rw [hd']
    dsimp only [x]
    rw [Equiv.apply_symm_apply]
  have hpt : d.pt = G.obj c.pt := by
    have h1 := congrArg (fun f : (Δ[0] : SSet.{u + 1}) ⟶ nerve D ↦
        nerveEquiv (SSet.yonedaEquiv (X := nerve D) (n := ⦋0⦌) f))
      (show simplicialJoinInr (nerve I) Δ[0] ≫ nerveCoconeDiagram d =
          simplicialJoinInr (nerve I) Δ[0] ≫ nerveCoconeDiagram c ≫ nerveMap G by
        rw [hdiag])
    rw [nerveCoconeDiagram_inr, ← Category.assoc, nerveCoconeDiagram_inr] at h1
    have hL : nerveEquiv (SSet.yonedaEquiv (X := nerve D) (n := ⦋0⦌)
        (SSet.yonedaEquiv.symm (nerveEquiv.symm d.pt : (nerve D) _⦋0⦌))) = d.pt := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hR : nerveEquiv (SSet.yonedaEquiv (X := nerve D) (n := ⦋0⦌)
        (SSet.yonedaEquiv.symm (nerveEquiv.symm c.pt : (nerve C) _⦋0⦌) ≫ nerveMap G)) =
        G.obj c.pt := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (congrArg nerveEquiv (nerveMap_app_mk₀ G c.pt)).trans (Equiv.apply_symm_apply _ _)
    exact hL.symm.trans (h1.trans hR)
  have hleg (i : I) : d.ι.app i ≫ eqToHom hpt = G.map (c.ι.app i) := by
    have h1 := congrArg (SSet.yonedaEquiv (X := nerve D) (n := ⦋1⦌))
      (show ordinaryNerveCoconeLeg i ≫ nerveCoconeDiagram d =
          ordinaryNerveCoconeLeg i ≫ nerveCoconeDiagram c ≫ nerveMap G by
        rw [hdiag])
    rw [nerveCoconeDiagram_leg, ← Category.assoc, SSet.yonedaEquiv_comp,
      nerveCoconeDiagram_leg, nerveMap_app_mk₁] at h1
    rcases d with ⟨pt, ι⟩
    dsimp only at hpt h1 ⊢
    subst hpt
    have h1' : ComposableArrows.mk₁ (ι.app i) = ComposableArrows.mk₁ (G.map (c.ι.app i)) := h1
    have hhom : HEq (ComposableArrows.mk₁ (ι.app i)).hom
        (ComposableArrows.mk₁ (G.map (c.ι.app i))).hom := by
      rw [h1']
    simpa using eq_of_heq hhom
  refine ⟨d, hdiag, ⟨Cocone.ext (eqToIso hpt) fun i ↦ hleg i⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The covariant power set functor on `nerve (AsSmall.{u + 1} (Type u))` is not `κ`-continuous
for any cardinal `κ : Cardinal.{u}`. -/
private theorem not_isSmallKappaContinuous_nerveMap_powerSetFunctor (κ : Cardinal.{u}) :
    ¬ IsSmallKappaContinuous.{u + 1, u, u} (nerveMap smallPowerSetFunctor.{u}) κ := by
  intro hCont
  have hκ : κ.IsRegular := hCont.domain.isRegular
  let I := ULift.{u + 1} (SmallSubsets κ)
  let : FunctorToTypes.Small.{u} (nerve I) := small_nerve_ulift_poset
  have hFilt : IsKappaFiltered (nerve I) κ := isKappaFiltered_nerve_smallSubsets hκ
  let D : I ⥤ Type u :=
    { obj S := S.down.1
      map {S T} h := TypeCat.ofHom (Set.inclusion (show S.down.1 ⊆ T.down.1 from leOfHom (X := I) h))
      map_id _ := by ext; rfl
      map_comp _ _ := by ext; rfl }
  let c : Cocone D :=
    { pt := κ.out
      ι :=
        { app S := TypeCat.ofHom Subtype.val
          naturality _ _ _ := by ext; rfl } }
  have hxSmall (x : κ.out) : HasCardinalLT ({x} : Set κ.out) κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    simpa using lt_of_lt_of_le Cardinal.one_lt_aleph0 hκ.aleph0_le
  have hc : IsColimit c :=
    { desc s := TypeCat.ofHom fun x ↦ s.ι.app ⟨⟨{x}, hxSmall x⟩⟩ ⟨x, Set.mem_singleton x⟩
      fac s S := by
        ext ⟨x, hxS⟩
        have hsub : (⟨⟨{x}, hxSmall x⟩⟩ : I) ≤ S := Set.singleton_subset_iff.2 hxS
        have hnat := ConcreteCategory.congr_hom (s.ι.naturality (homOfLE hsub))
          ⟨x, Set.mem_singleton x⟩
        exact hnat.symm
      uniq s m hm := by
        ext x
        exact ConcreteCategory.congr_hom (hm ⟨⟨{x}, hxSmall x⟩⟩) ⟨x, Set.mem_singleton x⟩ }
  let eqv : Type u ≌ AsSmall.{u + 1} (Type u) := AsSmall.equiv
  let c' : Cocone (D ⋙ eqv.functor) := eqv.functor.mapCocone c
  have hc' : IsColimit c' := isColimitOfPreserves eqv.functor hc
  have hColC : IsColimitDiagram (nerveCoconeDiagram c') :=
    (isColimitDiagram_nerveCoconeDiagram_iff c').2 ⟨hc'⟩
  have hColPow : IsColimitDiagram (nerveCoconeDiagram c' ≫ nerveMap smallPowerSetFunctor.{u}) :=
    hCont.preserves_colimit hFilt (nerveCoconeDiagram c') hColC
  obtain ⟨d, hdEq, ⟨e⟩⟩ := nerveCoconeDiagram_postcomp c' smallPowerSetFunctor.{u}
  rw [← hdEq] at hColPow
  obtain ⟨hd⟩ := (isColimitDiagram_nerveCoconeDiagram_iff d).1 hColPow
  have hMapCol : IsColimit (smallPowerSetFunctor.{u}.mapCocone c') := hd.ofIsoColimit e
  have hTypeCol : IsColimit (eqv.inverse.mapCocone (smallPowerSetFunctor.{u}.mapCocone c')) :=
    isColimitOfPreserves eqv.inverse hMapCol
  classical
  let f : Set κ.out ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ ↦ ⟨false⟩
  let g : Set κ.out ⟶ ULift.{u} Bool := TypeCat.ofHom fun T ↦ ⟨decide (T = Set.univ)⟩
  have hfg : f = g := by
    apply hTypeCol.hom_ext
    intro S
    ext T
    change false = decide (Subtype.val '' T = Set.univ)
    have hne : Subtype.val '' T ≠ Set.univ := by
      intro hUniv
      have hSub : Set.univ ⊆ S.down.1 := by
        rw [← hUniv]
        rintro _ ⟨x, -, rfl⟩
        exact x.2
      have hlt := (hasCardinalLT_iff_cardinal_mk_lt _ _).1 S.down.2
      rw [Set.eq_univ_of_univ_subset hSub, Cardinal.mk_univ, Cardinal.mk_out] at hlt
      exact lt_irrefl κ hlt
    simp [hne]
  have hContr := congrArg (fun h : Set κ.out ⟶ ULift.{u} Bool ↦ (h Set.univ).down) hfg
  simp [f, g] at hContr


private theorem isAccessibleFunctor_eqToHom_conj_iff {A B C D : SSet.{u + 1}} (hA : A = C)
    (hB : D = B) (f : C ⟶ D) :
    IsAccessibleFunctor.{u, u + 1} (eqToHom hA ≫ f ≫ eqToHom hB) ↔
      IsAccessibleFunctor.{u, u + 1} f := by
  subst hA hB
  simp

/-- The covariant power set functor on `N(Set)` is not accessible. -/
theorem not_isAccessibleFunctor_powerSet :
    ¬ IsAccessibleFunctor.{u, u + 1} (nerveMap smallPowerSetFunctor.{u}) := fun ⟨κ, hκ⟩ ↦
  not_isSmallKappaContinuous_nerveMap_powerSetFunctor κ hκ

/-- The two-element family `T, T` with `T = N(Set)`. -/
abbrev typePair : ULift.{u + 1} Bool → SSet.{u + 1} := fun _ ↦ nerve (AsSmall.{u + 1} (Type u))

/-- The pairing `(𝟙, P) : T ⟶ T × T`. -/
def idPowerSetPairing : nerve (AsSmall.{u + 1} (Type u)) ⟶ ∏ᶜ typePair.{u} :=
  Pi.lift fun b ↦ if b.down then nerveMap smallPowerSetFunctor.{u} else 𝟙 _

/-- **Power-set regression.** The pairing `(𝟙, P) : T ⟶ T × T` has an accessible first
projection, but it is not accessible: maps into the product of `Acc` are tested by both actual
projections, and the second one is the power set functor. -/
theorem idPowerSetPairing_not_accessible :
    IsAccessibleFunctor.{u, u + 1} (idPowerSetPairing.{u} ≫ Pi.π typePair.{u} ⟨false⟩) ∧
      ¬ IsAccessibleFunctor.{u, u + 1} idPowerSetPairing.{u} := by
  have hπ (b) : idPowerSetPairing.{u} ≫ Pi.π typePair.{u} b =
      if b.down then nerveMap smallPowerSetFunctor.{u} else 𝟙 _ := Pi.lift_comp_π _ _
  refine ⟨by rw [hπ]; exact IsAccessibleFunctor.id isAccessible_nerve_type, fun h ↦ ?_⟩
  have h' := ((isAccessibleFunctor_into_pi_iff typePair.{u} (fun _ ↦ inferInstance)
    isAccessible_nerve_type idPowerSetPairing.{u}).1 h) ⟨true⟩
  rw [hπ] at h'
  exact not_isAccessibleFunctor_powerSet h'

/-- The diagonal `(𝟙, 𝟙) : T ⟶ T × T` is accessible. -/
theorem diagonal_accessible :
    IsAccessibleFunctor.{u, u + 1}
      (Pi.lift fun _ ↦ 𝟙 _ : nerve (AsSmall.{u + 1} (Type u)) ⟶ ∏ᶜ typePair.{u}) :=
  (isAccessibleFunctor_into_pi_iff typePair.{u} (fun _ ↦ inferInstance)
    isAccessible_nerve_type _).2 fun b ↦ by
      rw [Pi.lift_comp_π]; exact IsAccessibleFunctor.id isAccessible_nerve_type

/-- `T = N(Set)` as a small quasicategory. -/
abbrev typeQ : SmallQuasicategory.{u + 1} := ⟨nerve (AsSmall.{u + 1} (Type u)), inferInstance⟩

/-- **`Acc` is not full.** The power set functor is an edge of `\widehat{Cat}_∞` between two
vertices of `Acc` that is not an edge of `Acc`, while the identity edge is. -/
theorem acc_not_full :
    catInfinity.vertexEquiv.symm typeQ.{u} ∈ acc.{u}.obj (op ⦋0⦌) ∧
      (catInfinity.edgeOfFunctor (C := typeQ.{u}) (D := typeQ.{u}) (𝟙 _)).edge ∈
        acc.{u}.obj (op ⦋1⦌) ∧
      (catInfinity.edgeOfFunctor (C := typeQ.{u}) (D := typeQ.{u})
          (nerveMap smallPowerSetFunctor.{u})).edge ∉ acc.{u}.obj (op ⦋1⦌) := by
  have hV : IsAccessibleQuasicategory.{u, u + 1}
      (catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm typeQ.{u})).1 := by
    rw [Equiv.apply_symm_apply]; exact isAccessible_nerve_type
  refine ⟨(mem_acc_vertex_iff _).2 hV, (mem_acc_edge_iff _).2 ⟨hV, hV, ?_⟩, fun h ↦ ?_⟩
  · rw [catInfinity.edgeFunctor_edgeOfFunctor]
    exact (isAccessibleFunctor_eqToHom_conj_iff _ _ _).2
      (IsAccessibleFunctor.id isAccessible_nerve_type)
  · obtain ⟨-, -, hF⟩ := (mem_acc_edge_iff _).1 h
    rw [catInfinity.edgeFunctor_edgeOfFunctor] at hF
    exact not_isAccessibleFunctor_powerSet ((isAccessibleFunctor_eqToHom_conj_iff _ _ _).1 hF)

/-! ### A pullback along an actual equivalence -/

/-- `Ind_{ℵ₀}(N(Fin))` as a small quasicategory. -/
abbrev indFinQ : SmallQuasicategory.{u + 1} :=
  let : (printedPresheaves (nerve FinCat.{u})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  ⟨(indObjects (nerve FinCat.{u}) Cardinal.aleph0.{u + 1} : SSet.{u + 1}),
    fullSubcategory_quasicategory _⟩

theorem isAccessible_indFinQ : IsAccessibleQuasicategory.{u, u + 1} indFinQ.{u}.1 := by
  have hLifted : AccessibleCompactEmbedding.IsIndKappaAccessible.{u} indFinQ.{u}.1
      (Cardinal.lift.{u + 1} Cardinal.aleph0.{u}) := by
    rw [Cardinal.lift_aleph0]
    exact ⟨nerve FinCat.{u}, inferInstance, 𝟙 _, SSet.categoricalEquivalences.id_mem _⟩
  exact IsIndAccessible.isAccessibleQuasicategory
    ⟨Cardinal.aleph0.{u}, Cardinal.isRegular_aleph0,
      (isKappaAccessibleQuasicategoryInd_lift_iff _).1 hLifted⟩

/-- A categorical equivalence `Ind_{ℵ₀}(N(Fin)) ⟶ N(Set)` (HTT Remark 5.3.5.6 together with
`Set ≃ Ind(Fin)`). -/
theorem exists_indFin_equivalence :
    ∃ g : indFinQ.{u}.1 ⟶ typeQ.{u}.1, SSet.categoricalEquivalences g := by
  obtain ⟨f, hf⟩ := exists_isCategoricalEquivalence_indObjects_nerve_ind FinCat.{u}
  let E : AsSmall.{u + 1} (Ind FinCat.{u}) ≌ AsSmall.{u + 1} (Type u) :=
    AsSmall.equiv.symm.trans (typesEquivIndFinCat.symm.trans AsSmall.equiv)
  exact ⟨f ≫ nerveMap E.functor, SSet.categoricalEquivalences.comp_mem _ _
    hf.categoricalEquivalences
    (isCategoricalEquivalence_nerveMap_of_equiv E.functor).categoricalEquivalences⟩

/-- The categorical equivalence `g : Ind_{ℵ₀}(N(Fin)) ⟶ N(Set)`. -/
def indFinEquivalence : indFinQ.{u}.1 ⟶ typeQ.{u}.1 := exists_indFin_equivalence.choose

theorem categoricalEquivalences_indFinEquivalence :
    SSet.categoricalEquivalences indFinEquivalence.{u} :=
  exists_indFin_equivalence.choose_spec

/-- An edge of `Acc` classified by a functor `f : C ⟶ D` between accessible ∞-categories. -/
def accEdge {C D : SmallQuasicategory.{u + 1}} (hC : IsAccessibleQuasicategory.{u, u + 1} C.1)
    (hD : IsAccessibleQuasicategory.{u, u + 1} D.1) (f : C.1 ⟶ D.1)
    (hf : IsAccessibleFunctor.{u, u + 1} f) : (acc.{u} : SSet.{u + 2}) _⦋1⦌ :=
  ⟨(catInfinity.edgeOfFunctor f).edge, by
    refine (mem_acc_edge_iff _).2 ⟨?_, ?_, ?_⟩
    · rw [Equiv.apply_symm_apply]; exact hC
    · rw [Equiv.apply_symm_apply]; exact hD
    · rw [catInfinity.edgeFunctor_edgeOfFunctor]
      exact (isAccessibleFunctor_eqToHom_conj_iff _ _ _).2 hf⟩

theorem accEdge_target {C D : SmallQuasicategory.{u + 1}} (hC hD) (f : C.1 ⟶ D.1) (hf) :
    (acc.{u} : SSet.{u + 2}).δ (0 : Fin 2) (accEdge hC hD f hf) =
      ⟨catInfinity.vertexEquiv.symm D, by
        rw [mem_acc_vertex_iff, Equiv.apply_symm_apply]; exact hD⟩ :=
  Subtype.ext (catInfinity.edgeOfFunctor f).tgt_eq

/-- The cospan `Ind_{ℵ₀}(N(Fin)) --g--> N(Set) <--𝟙-- N(Set)` in `Acc`, whose first leg is the
categorical equivalence `g`. -/
def equivalenceCospan : (Λ[2, 2] : SSet.{u + 2}) ⟶ acc.{u} :=
  horn₂₂.isPushout.desc
    (SSet.yonedaEquiv.symm (accEdge (C := indFinQ.{u}) (D := typeQ.{u}) isAccessible_indFinQ isAccessible_nerve_type
      indFinEquivalence.{u} (isAccessibleFunctor_of_categoricalEquivalence isAccessible_indFinQ
        categoricalEquivalences_indFinEquivalence)))
    (SSet.yonedaEquiv.symm (accEdge (C := typeQ.{u}) (D := typeQ.{u}) isAccessible_nerve_type
      isAccessible_nerve_type (𝟙 _)
      (IsAccessibleFunctor.id isAccessible_nerve_type))) (by
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ _) =
        SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ _)
      rw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact (accEdge_target _ _ _ _).trans (accEdge_target _ _ _ _).symm)

/-- **A pullback along an actual equivalence.** The cospan `equivalenceCospan` (whose first leg is
the categorical equivalence `Ind_{ℵ₀}(N(Fin)) ⟶ N(Set)`) has a pullback cone in `Acc`, and the
inclusion carries it to a pullback cone in `\widehat{Cat}_∞`. -/
theorem equivalenceCospan_pullback :
    ∃ q : simplicialLeftCone (Λ[2, 2] : SSet.{u + 2}) ⟶ acc.{u},
      simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫ q = equivalenceCospan.{u} ∧
        IsLimitDiagram q ∧ IsLimitDiagram (q ≫ acc.{u}.ι) :=
  exists_preserved_pullback_acc equivalenceCospan

end PowerSet

end

end HigherToposTheory.Examples.AccessibleCategoryLimits
