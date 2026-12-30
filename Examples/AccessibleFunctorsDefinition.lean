module

import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
import HigherToposTheory.Chapter5.CompactSets
import HigherToposTheory.Chapter5.IndOrdinaryCategories
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.RestrictedYoneda

/-!
# Positive and negative witnesses for HTT Definition 5.4.2.5 and Remark 5.4.2.6

1. **Positive ∞-categorical witnesses**: on `Ind_{ℵ₀}(Δ[0])`, the identity functor, the canonical
   inclusion into `P(Δ[0])`, and the evaluation functor into `spaces` are accessible; cardinal
   monotonicity transports `ℵ₀`-continuity to `ℵ₁`-continuity and `comp_max` composes functors
   continuous at distinct regular cardinals; natural equivalences (`AreHomotopic`) preserve
   accessibility.
2. **Remark 5.4.2.6 witness (non-accessible target)**: the constant functor
   `Ind_{ℵ₀}(Δ[0]) ⟶ nerve NoColimitPoset` is accessible while `nerve NoColimitPoset` admits no
   small `κ`-filtered colimits for any regular cardinal `κ` and is therefore not accessible.
3. **Ordinary-category positive and negative witnesses on `nerve (AsSmall (Type u))`**:
   we prove `Type u ≌ Ind FinCat.{u}` and combine with `Ind(N(FinCat)) ≃ N(AsSmall (Ind FinCat))`
   to show that `nerve (AsSmall.{u + 1} (Type u))` is literally accessible
   (`IsAccessible.{u} (nerve (AsSmall.{u + 1} (Type u)))`). Its identity functor is accessible,
   whereas the nerve of the covariant power set functor `X ↦ Set X` fails `κ`-continuity for every
   regular cardinal `κ : Cardinal.{u}` and is therefore a genuinely non-accessible functor between
   accessible ∞-categories.
-/

open CategoryTheory Limits Opposite Presheaf SSet
open HigherToposTheory HigherToposTheory.AccessibleFunctorsDefinition
open scoped Cardinal Simplicial

universe u

namespace HigherToposTheory.Examples.AccessibleFunctorsDefinition

noncomputable section

/-! ### 1. Positive ∞-categorical witnesses and cardinal monotonicity -/

private abbrev indPoint : SSet.{1} :=
  (indObjects (Δ[0] : SSet.{0}) Cardinal.aleph0.{0} : SSet.{1})

/-- The identity functor on `Ind_{ℵ₀}(Δ[0])` is accessible. -/
example : IsAccessibleFunctor.{0} (𝟙 indPoint) :=
  IsAccessibleFunctor.id (IsAccessible.indObjects Δ[0] Cardinal.isRegular_aleph0)

/-- The canonical inclusion `Ind_{ℵ₀}(Δ[0]) ↪ P(Δ[0])` is accessible and satisfies
cardinal monotonicity (`ℵ₀` → `ℵ₁`). -/
example :
    IsAccessibleFunctor.{0} (indObjects (Δ[0] : SSet.{0}) Cardinal.aleph0.{0}).ι ∧
      IsSmallKappaContinuous.{1, 0, 0}
        (indObjects (Δ[0] : SSet.{0}) Cardinal.aleph0.{0}).ι (ℵ₁ : Cardinal.{0}) := by
  have hAcc : IsAccessibleFunctor.{0}
      (indObjects (Δ[0] : SSet.{0}) Cardinal.aleph0.{0}).ι :=
    IsAccessibleFunctor.indObjects_inclusion Δ[0] Cardinal.isRegular_aleph0
  have hCont0 : IsSmallKappaContinuous.{1, 0, 0}
      (indObjects (Δ[0] : SSet.{0}) Cardinal.aleph0.{0}).ι Cardinal.aleph0.{0} :=
    ⟨hasSmallKappaFilteredColimits_indObjects Δ[0] Cardinal.isRegular_aleph0, inferInstance,
      fun hI c hc ↦ isColimitDiagram_indObjects_inclusion hI c hc⟩
  exact ⟨hAcc, isSmallKappaContinuous_of_le hCont0 Cardinal.isRegular_aleph_one
    Cardinal.aleph0_lt_aleph_one.le⟩

/-- Composing an `ℵ₀`-continuous functor with an `ℵ₁`-continuous functor gives an
`ℵ₁`-continuous functor, and evaluation at the unique vertex of `Δ[0]` is accessible. -/
example :
    IsAccessibleFunctor.{0}
        (printedIndEvaluation (C := (Δ[0] : SSet.{0})) Cardinal.aleph0.{0}
          (stdSimplex.obj₀Equiv.symm 0)) ∧
      IsSmallKappaContinuous.{1, 0, 0}
        (𝟙 indPoint ≫
          printedIndEvaluation (C := (Δ[0] : SSet.{0})) Cardinal.aleph0.{0}
            (stdSimplex.obj₀Equiv.symm 0))
        (ℵ₁ : Cardinal.{0}) := by
  let x₀ : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let ev := printedIndEvaluation (C := (Δ[0] : SSet.{0})) Cardinal.aleph0.{0} x₀
  have hAcc : IsAccessibleFunctor.{0} ev :=
    IsAccessibleFunctor.indObjects_evaluation Δ[0] Cardinal.isRegular_aleph0 x₀
  have hId0 : IsSmallKappaContinuous.{1, 0, 0} (𝟙 indPoint) Cardinal.aleph0.{0} :=
    isSmallKappaContinuous_id
      (hasSmallKappaFilteredColimits_indObjects Δ[0] Cardinal.isRegular_aleph0)
  have hEv0 : IsSmallKappaContinuous.{1, 0, 0} ev Cardinal.aleph0.{0} :=
    ⟨hasSmallKappaFilteredColimits_indObjects Δ[0] Cardinal.isRegular_aleph0, inferInstance,
      fun hI c hc ↦ isColimitDiagram_printedIndEvaluation hI c hc x₀⟩
  have hEv1 : IsSmallKappaContinuous.{1, 0, 0} ev (ℵ₁ : Cardinal.{0}) :=
    isSmallKappaContinuous_of_le hEv0 Cardinal.isRegular_aleph_one Cardinal.aleph0_lt_aleph_one.le
  have hComp : IsSmallKappaContinuous.{1, 0, 0} (𝟙 indPoint ≫ ev)
      (max Cardinal.aleph0.{0} (ℵ₁ : Cardinal.{0})) :=
    isSmallKappaContinuous_comp_max hId0 hEv1
  rw [max_eq_right Cardinal.aleph0_lt_aleph_one.le] at hComp
  exact ⟨hAcc, hComp⟩

/-- Accessibility of functors is preserved by natural equivalence (`AreHomotopic`). -/
example {F G : indPoint ⟶ spaces.{0}} (h : AreHomotopic F G)
    (hF : IsAccessibleFunctor.{0} F) : IsAccessibleFunctor.{0} G :=
  hF.of_areHomotopic h

/-! ### 2. Remark 5.4.2.6 witness: accessible functor into a non-accessible quasicategory -/

/-- A concrete accessible functor `Ind_{ℵ₀}(Δ[0]) ⟶ nerve NoColimitPoset` whose target
quasicategory is provably not accessible (admitting no small `κ`-filtered colimits for any
cardinal `κ`). -/
example :
    ∃ F : indPoint ⟶ nerve NoColimitPoset.{0},
      IsAccessibleFunctor.{0} F ∧ ¬ IsAccessible.{0} (nerve NoColimitPoset.{0}) ∧
        ∀ κ : Cardinal.{0},
          ¬ HasSmallKappaFilteredColimits.{1, 0, 0} (nerve NoColimitPoset.{0}) κ := by
  have hEmpty : HasCardinalLT (∅ : Set (Cardinal.aleph0.{0}).out) Cardinal.aleph0.{0} := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    simpa using Cardinal.aleph0_pos
  let y₀ : NoColimitPoset.{0} :=
    ⟨⟨Cardinal.aleph0.{0}, Cardinal.isRegular_aleph0⟩, ⟨∅, hEmpty⟩⟩
  let y₀v : (nerve NoColimitPoset.{0}) _⦋0⦌ := nerveEquiv.symm y₀
  exact ⟨SSet.const y₀v,
    IsAccessibleFunctor.const (IsAccessible.indObjects Δ[0] Cardinal.isRegular_aleph0) y₀v,
    not_isAccessible_nerve_noColimitPoset,
    not_hasSmallKappaFilteredColimits_nerve_noColimitPoset⟩

/-! ### 3. `nerve (AsSmall (Type u))` is accessible, and the power set functor is not -/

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

/-- `nerve (AsSmall.{u + 1} (Type u))` is `ℵ₀`-accessible (in the literal sense of
HTT Definition 5.4.2.1). -/
private theorem isKappaAccessible_nerve_type :
    IsKappaAccessible.{u, u} (nerve (AsSmall.{u + 1} (Type u))) Cardinal.aleph0.{u} := by
  obtain ⟨f, hf⟩ := exists_isCategoricalEquivalence_indObjects_nerve_ind FinCat.{u}
  let E : AsSmall.{u + 1} (Ind FinCat.{u}) ≌ AsSmall.{u + 1} (Type u) :=
    AsSmall.equiv.symm.trans (typesEquivIndFinCat.symm.trans AsSmall.equiv)
  have hE : SSet.categoricalEquivalences (nerveMap E.functor) :=
    (isCategoricalEquivalence_nerveMap_of_equiv E.functor).categoricalEquivalences
  have hLifted : IsKappaAccessible.{u, u + 1}
      (nerve (AsSmall.{u + 1} (Type u))) Cardinal.aleph0.{u + 1} :=
    ⟨inferInstance, Cardinal.isRegular_aleph0, nerve FinCat.{u}, inferInstance,
      f ≫ nerveMap E.functor,
      SSet.categoricalEquivalences.comp_mem _ _ hf.categoricalEquivalences hE⟩
  exact (isKappaAccessible_lift_iff.{u, u, u + 1} (κ := Cardinal.aleph0.{u})).1
    (by simpa [Cardinal.lift_aleph0] using hLifted)

/-- `nerve (AsSmall.{u + 1} (Type u))` is accessible, and its identity functor is accessible. -/
example :
    IsAccessible.{u} (nerve (AsSmall.{u + 1} (Type u))) ∧
      IsAccessibleFunctor.{u} (𝟙 (nerve (AsSmall.{u + 1} (Type u)))) :=
  ⟨⟨Cardinal.aleph0.{u}, isKappaAccessible_nerve_type⟩,
    IsAccessibleFunctor.id ⟨Cardinal.aleph0.{u}, isKappaAccessible_nerve_type⟩⟩

/-- The covariant power set functor `X ↦ Set X`, `f ↦ Set.image f`. -/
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

/-- Negative witness for HTT Definition 5.4.2.5: `nerveMap smallPowerSetFunctor` is a functor
between accessible ∞-categories (`nerve (AsSmall.{u + 1} (Type u))`) that is not `κ`-continuous
for any `u`-small regular cardinal `κ`, hence neither eventually small-`κ`-continuous nor
accessible. -/
example :
    IsAccessible.{u} (nerve (AsSmall.{u + 1} (Type u))) ∧
      ¬ IsEventuallySmallKappaContinuous.{u + 1, u} (nerveMap smallPowerSetFunctor.{u}) ∧
      ¬ IsAccessibleFunctor.{u} (nerveMap smallPowerSetFunctor.{u}) := by
  have hNotEv : ¬ IsEventuallySmallKappaContinuous.{u + 1, u}
      (nerveMap smallPowerSetFunctor.{u}) := by
    rintro ⟨κ, hκ⟩
    exact not_isSmallKappaContinuous_nerveMap_powerSetFunctor κ hκ
  exact ⟨⟨Cardinal.aleph0.{u}, isKappaAccessible_nerve_type⟩, hNotEv, fun h ↦ hNotEv h.2⟩

end

end HigherToposTheory.Examples.AccessibleFunctorsDefinition
