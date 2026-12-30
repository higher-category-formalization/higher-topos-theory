module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter5.AccessibleLocalizationGenerators
import HigherToposTheory.Chapter5.ClassifiedRightExactness
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.LTopSheafAccessibleReflector
import HigherToposTheory.Chapter7.ToposShape.PointInitiality

/-!
# Positive and negative witnesses for the accessible reflector on `LTopᵒᵖ`

This example file uses narrow imports only (never `import HigherToposTheory`) and exercises
`HigherToposTheory.Chapter6.LTopSheafAccessibleReflector` at a symbolic universe `u`:

1. **Essential `(u + 1)`-smallness, small model, and presentability**:
   exercises `isLocallySmallQuasicategory_LTop`, `small_isomorphismClasses_LTop`,
   `isEssentiallySmallQuasicategory_LTop`, `exists_smallModel_LTop`, `rTopSmallModel`,
   `categoricalEquivalences_rTopSmallModelOpEquiv`, `isPresentableQuasicategory_lTopPresheaves`,
   `areHomotopic_lTopYoneda_comp_toModel`, `isPresentableQuasicategory_lTopSheaves`,
   `isIndPresentableQuasicategory_lTopSheaves`, `isQuasicategoryLeftAdjoint_lTopSheafReflector`,
   `exists_unit_lTopSheafReflector`, and `exists_kappaContinuous_lTopSheaves_ι`.
2. **Positive sheaf / `S`-locality witness**:
   `constFinalLTopPresheaf.{u}` (constant at `onePointSpace.{u + 1}`) is an `LTop`-sheaf, hence
   `lTopSheafGenerators`-local (`isLocal_constFinalLTopPresheaf`) via
   `isLocal_lTopSheafGenerators_iff`, `lTopSheafModelGenerators`-local via
   `isLocal_lTopSheafModelGenerators_iff`, and a vertex of
   `LocalEquivalences.localSubcategory lTopSheafGenerators.{u}` via
   `localSubcategory_lTopSheafGenerators_eq`.
3. **Negative non-sheaf contrast & non-trivial reflection**:
   `constEmptyLTopPresheaf.{u}` (constant at `discreteKan PEmpty.{u + 2}`) fails `IsLTopSheaf.{u}`
   on the empty-cone limit in `(U spaces.{u})ᵒᵖ`, hence is **not** `lTopSheafGenerators`-local
   (`not_isLocal_constEmptyLTopPresheaf`). Consequently, its reflection
   `lTopSheaves.{u}.ι(lTopSheafReflector.{u}(constEmptyLTopPresheaf.{u}))` is **not** isomorphic
   to `constEmptyLTopPresheaf.{u}` in `lTopPresheaves.{u}` (`not_iso_reflector_constEmpty`),
   confirming that `lTopSheafReflector.{u}` moves non-sheaves nontrivially into `lTopSheaves.{u}`.
4. **Explicit empty-cone generator witness inverted by `lTopSheafReflector.{u}`**:
   constructing an initial colimit cone `p₀` over `⊥_ SSet.{u}` in `spaces.{u}`, we invoke
   `exists_emptyCone_lTopSheafGenerator`, `lTopSheafGenerators_sound`,
   `isEquivalenceEdge_comp_lTopSheafReflector_iff`, and
   `isLocalEquivalence_lTopSheafGenerators_iff_isEquivalenceEdge` to exhibit a concrete generator
   `g ∈ lTopSheafGenerators.{u}` inverted by `lTopSheafReflector.{u}`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open scoped Simplicial

namespace HigherToposTheory.Examples.LTopSheafAccessibleReflector

universe u

noncomputable section

/-! ### 1. Essential smallness, small model, and accessible reflector witnesses -/

/-- Exercises the essential `(u + 1)`-smallness of `LTop.{u}`, presentability of `lTopPresheaves`
and `lTopSheaves`, and the accessible reflector `lTopSheafReflector.{u}`. -/
theorem example_accessible_reflector_package :
    IsLocallySmallQuasicategory.{u + 1, u + 2} (LTop.{u} : SSet.{u + 2}) ∧
    Small.{u + 1} ((hoFunctor ⋙ isomorphismClasses).obj (LTop.{u} : SSet.{u + 2})) ∧
    IsEssentiallySmallQuasicategory.{u + 1, u + 2} (LTop.{u} : SSet.{u + 2}) ∧
    SSet.categoricalEquivalences rTopSmallModelOpEquiv.{u} ∧
    IsPresentableQuasicategory.{u + 1, u + 2} lTopPresheaves.{u} ∧
    AreHomotopic (lTopYoneda.{u} ≫ lTopPresheavesToModel.{u})
      (printedYonedaEmbedding rTopSmallModel.{u}) ∧
    IsPresentableQuasicategory.{u + 1, u + 2} (lTopSheaves.{u} : SSet.{u + 2}) ∧
    IsIndPresentableQuasicategory.{u + 1, 0} (lTopSheaves.{u} : SSet.{u + 2}) ∧
    IsQuasicategoryLeftAdjoint lTopSheafReflector.{u} lTopSheaves.{u}.ι ∧
    (∃ κ : Cardinal.{u + 1},
      IsSmallKappaContinuous.{u + 2, u + 1, u + 1} lTopSheaves.{u}.ι κ) :=
  ⟨isLocallySmallQuasicategory_LTop.{u},
    small_isomorphismClasses_LTop.{u},
    isEssentiallySmallQuasicategory_LTop.{u},
    categoricalEquivalences_rTopSmallModelOpEquiv.{u},
    isPresentableQuasicategory_lTopPresheaves.{u},
    areHomotopic_lTopYoneda_comp_toModel.{u},
    isPresentableQuasicategory_lTopSheaves.{u},
    isIndPresentableQuasicategory_lTopSheaves.{u},
    isQuasicategoryLeftAdjoint_lTopSheafReflector.{u},
    exists_kappaContinuous_lTopSheaves_ι.{u}⟩

/-! ### 2. Positive `S`-local / sheaf witness -/

/-- The constant functor `LTop.{u} ⟶ spaces.{u + 1}` at the terminal space `onePointSpace`. -/
def constFinalLTopFunctor : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  SSet.const (spaces.ofKan onePointSpace.{u + 1})

/-- The terminal presheaf as a vertex of `lTopPresheaves.{u}`. -/
def constFinalLTopPresheaf : lTopPresheaves.{u} _⦋0⦌ :=
  functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1} constFinalLTopFunctor.{u}

/-- `constFinalLTopFunctor` is a sheaf on `LTop.{u}`. -/
theorem isLTopSheaf_constFinal : IsLTopSheaf.{u} constFinalLTopFunctor.{u} := by
  intro i K _ q hq
  dsimp only [restrictToTopos]
  have hcomp : etaleSliceFamily.{u} i ≫ constFinalLTopFunctor.{u} =
      SSet.const (spaces.ofKan onePointSpace.{u + 1}) :=
    SSet.comp_const _ _
  rw [hcomp]
  exact preservesSmallLimits_const_of_isFinal.{u, u + 2}
    (isFinal_onePointSpace.{u + 1}) q hq

/-- Positive witness: `constFinalLTopPresheaf` is `lTopSheafGenerators`-local,
`lTopSheafModelGenerators`-local on the small model, and lies in `localSubcategory`. -/
theorem isLocal_constFinalLTopPresheaf :
    LocalEquivalences.IsLocal lTopSheafGenerators.{u} constFinalLTopPresheaf.{u} ∧
    LocalEquivalences.IsLocal lTopSheafModelGenerators.{u}
      (lTopPresheavesToModel.{u}.app (op ⦋0⦌) constFinalLTopPresheaf.{u}) ∧
    constFinalLTopPresheaf.{u} ∈
      (LocalEquivalences.localSubcategory lTopSheafGenerators.{u}).obj (op ⦋0⦌) := by
  have hSheaf : IsLTopSheaf.{u}
      ((functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm
        constFinalLTopPresheaf.{u}) := by
    dsimp only [constFinalLTopPresheaf]
    rw [Equiv.symm_apply_apply]
    exact isLTopSheaf_constFinal.{u}
  refine ⟨(isLocal_lTopSheafGenerators_iff _).2 hSheaf,
    (isLocal_lTopSheafModelGenerators_iff _).2 hSheaf, ?_⟩
  rw [localSubcategory_lTopSheafGenerators_eq.{u}]
  exact (mem_lTopSheaves_obj_zero.{u} _).2 hSheaf

/-! ### 3. Negative non-sheaf contrast & non-identity reflection -/

/-- The constant functor `LTop.{u} ⟶ spaces.{u + 1}` at the empty Kan complex. -/
def constEmptyLTopFunctor : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  SSet.const (spaces.ofKan (discreteKan PEmpty.{u + 2}))

/-- The empty-valued constant presheaf as a vertex of `lTopPresheaves.{u}`. -/
def constEmptyLTopPresheaf : lTopPresheaves.{u} _⦋0⦌ :=
  functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1} constEmptyLTopFunctor.{u}

private theorem isFinal_of_iso_local {X Y : SSet.{u + 2}} (e : X ≅ Y) {x : X _⦋0⦌}
    (hx : IsFinal X x) : IsFinal Y (e.hom.app (op ⦋0⦌) x) := by
  intro n f hf
  obtain ⟨g, hg⟩ := hx n (f ≫ e.inv) (by
    change e.inv.app (op ⦋0⦌) (f.app (op ⦋0⦌) (boundaryLastVertex n)) = x
    rw [hf]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x)
  refine ⟨g ≫ e.hom, ?_⟩
  rw [← Category.assoc, hg, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- `constEmptyLTopFunctor` fails `IsLTopSheaf.{u}` on the empty-cone limit in `(U spaces.{u})ᵒᵖ`. -/
theorem not_isLTopSheaf_constEmpty : ¬ IsLTopSheaf.{u} constEmptyLTopFunctor.{u} := by
  intro hSheaf
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  have hLim : UniversalToposSheafMorphisms.PreservesSmallLimits.{u}
      (etaleSliceFunctor isInfinityTopos_spaces.{u} ≫ constEmptyLTopFunctor.{u}) :=
    hSheaf ⟨spaces.{u}, isInfinityTopos_spaces.{u}⟩
  let K : SSet.{u + 2} := (⊥ : (Δ[0] : SSet.{u + 2}).Subcomplex)
  have hKInit : Limits.IsInitial K := SSet.Subcomplex.isInitialBot
  have hEmptySmall : FunctorToTypes.Small.{u} K := fun d ↦ by
    have : IsEmpty (K.obj d) := ⟨fun x ↦ x.2⟩
    exact Small.mk' (Equiv.equivPEmpty.{u + 1} (K.obj d))
  obtain ⟨y, hy⟩ := exists_isFinal_spaces_op.{u}
  let eOp : U.obj spaces.{u}.op ≅ (U.obj spaces.{u}).op :=
    { hom := { app := fun _ ↦ ↾fun x ↦ opObjEquiv.symm (ULift.up (opObjEquiv x.down)) }
      inv := { app := fun _ ↦ ↾fun x ↦ ULift.up (opObjEquiv.symm (opObjEquiv x).down) }
      hom_inv_id := by ext d ⟨x⟩; rfl
      inv_hom_id := by ext d x; rfl }
  have hyLift : IsFinal (U.obj spaces.{u}.op) (ULift.up y) :=
    (isFinal_ulift_iff.{u + 1, u + 2} (x := y)).2 hy
  have hyU : IsFinal (U.obj spaces.{u}).op (eOp.hom.app (op ⦋0⦌) (ULift.up y)) :=
    isFinal_of_iso_local eOp hyLift
  let q : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (U.obj spaces.{u}).op :=
    SSet.const (eOp.hom.app (op ⦋0⦌) (ULift.up y))
  have hq : IsLimitDiagram q :=
    (isLimitDiagram_iff_isFinal_of_isInitial hKInit q).2 (by
      dsimp only [q]
      rw [SSet.comp_const, SSet.yonedaEquiv_const]
      exact hyU)
  have hqImg : IsLimitDiagram
      (q ≫ etaleSliceFunctor isInfinityTopos_spaces.{u} ≫ constEmptyLTopFunctor.{u}) :=
    hLim (K := K) q hq
  have hEmptyFinal : IsFinal spaces.{u + 1} (spaces.ofKan (discreteKan PEmpty.{u + 2})) := by
    have h := (isLimitDiagram_iff_isFinal_of_isInitial hKInit
      (q ≫ etaleSliceFunctor isInfinityTopos_spaces.{u} ≫ constEmptyLTopFunctor.{u})).1 hqImg
    simpa only [constEmptyLTopFunctor, SSet.comp_const, SSet.yonedaEquiv_const] using h
  obtain ⟨iso⟩ := ToposShape.nonempty_iso_of_isFinal (isFinal_onePointSpace.{u + 1}) hEmptyFinal
  obtain ⟨e, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom iso.hom
  let φ : onePointSpace.{u + 1}.obj ⟶ (discreteKan PEmpty.{u + 2}).obj :=
    (eqToHom (by
        change onePointSpace.{u + 1} = spaces.vertexEquiv (spaces.ofKan onePointSpace.{u + 1})
        rw [spaces.vertexEquiv_ofKan]) ≫
      spacesHom e ≫
      eqToHom (by
        change spaces.vertexEquiv (spaces.ofKan (discreteKan PEmpty.{u + 2})) =
          discreteKan PEmpty.{u + 2}
        rw [spaces.vertexEquiv_ofKan])).hom
  exact PEmpty.elim (φ.app (op ⦋0⦌) PUnit.unit)

/-- Negative contrast: `constEmptyLTopPresheaf` is **not** `lTopSheafGenerators`-local. -/
theorem not_isLocal_constEmptyLTopPresheaf :
    ¬ LocalEquivalences.IsLocal lTopSheafGenerators.{u} constEmptyLTopPresheaf.{u} := by
  intro hLoc
  have hSheaf := (isLocal_lTopSheafGenerators_iff constEmptyLTopPresheaf.{u}).1 hLoc
  dsimp only [constEmptyLTopPresheaf] at hSheaf
  rw [Equiv.symm_apply_apply] at hSheaf
  exact not_isLTopSheaf_constEmpty.{u} hSheaf

/-- Moving / non-identity witness: reflecting `constEmptyLTopPresheaf` via `lTopSheafReflector`
yields a sheaf in `lTopSheaves.{u}` that is **not** isomorphic to `constEmptyLTopPresheaf` in
`lTopPresheaves.{u}` (so the unit component at `constEmptyLTopPresheaf` is a genuine non-equivalence
in `stronglySaturatedClosure lTopSheafGenerators.{u}`). -/
theorem not_iso_reflector_constEmpty :
    IsEmpty (HomotopyCategory.mk constEmptyLTopPresheaf.{u} ≅
      HomotopyCategory.mk
        ((lTopSheafReflector.{u} ≫ lTopSheaves.{u}.ι).app (op ⦋0⦌)
          constEmptyLTopPresheaf.{u})) := by
  refine ⟨fun iso ↦ ?_⟩
  have hTgtSheaf : LocalEquivalences.IsLocal lTopSheafGenerators.{u}
      ((lTopSheafReflector.{u} ≫ lTopSheaves.{u}.ι).app (op ⦋0⦌) constEmptyLTopPresheaf.{u}) := by
    have hMem : (lTopSheafReflector.{u} ≫ lTopSheaves.{u}.ι).app (op ⦋0⦌)
        constEmptyLTopPresheaf.{u} ∈ lTopSheaves.{u}.obj (op ⦋0⦌) :=
      (lTopSheafReflector.{u}.app (op ⦋0⦌) constEmptyLTopPresheaf.{u}).property
    exact (isLocal_lTopSheafGenerators_iff _).2 ((mem_lTopSheaves_obj_zero.{u} _).1 hMem)
  exact not_isLocal_constEmptyLTopPresheaf.{u} ((isLocal_iff_of_iso iso).2 hTgtSheaf)

/-! ### 4. Explicit empty-cone generator witness inverted by `lTopSheafReflector.{u}` -/

/-- Constructing an empty colimit cone in `spaces.{u}` yields an explicit generator
`g ∈ lTopSheafGenerators.{u}` which is an `lTopSheafGenerators`-local equivalence and is inverted
by `lTopSheafReflector.{u}`. -/
theorem exists_emptyCone_generator_inverted_by_reflector :
    ∃ g ∈ lTopSheafGenerators.{u},
      LocalEquivalences.IsLocalEquivalence lTopSheafGenerators.{u} g ∧
      IsEquivalenceEdge (g ≫ lTopSheafReflector.{u}) := by
  let K₀ : SSet.{u} := ⊥_ SSet.{u}
  let K₁ : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj K₀
  have hEmpty (d : SimplexCategoryᵒᵖ) (x : K₁.obj d) : False :=
    ((Limits.initialIsInitial (C := SSet.{u})).to
      ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) |>.app d x.down).2
  have hK₁Init : Limits.IsInitial K₁ :=
    Limits.IsInitial.ofUniqueHom (fun _ ↦ {
      app := fun d ↦ ↾fun x ↦ False.elim (hEmpty d x)
      naturality := fun _ _ _ ↦ by ext x; exact False.elim (hEmpty _ x) })
      (fun _ _ ↦ by ext d x; exact False.elim (hEmpty d x))
  have hK₁Small : FunctorToTypes.Small.{u} K₁ :=
    fun _ ↦ small_of_injective (f := ULift.down) ULift.down_injective
  obtain ⟨p₀, -, hp₀⟩ :=
    (InfinityToposIsSemitopos.isPresentableQuasicategory_of_isInfinityTopos
      isInfinityTopos_spaces.{u}).2 (hK₁Init.to spaces.{u})
  obtain ⟨g, hg, -, -, -⟩ := exists_emptyCone_lTopSheafGenerator isInfinityTopos_spaces.{u} p₀ hp₀
  have hMem : g ∈ stronglySaturatedClosure.{u + 2, u + 1} lTopSheafGenerators.{u} :=
    subset_stronglySaturatedClosure _ hg
  have hEq : IsEquivalenceEdge (g ≫ lTopSheafReflector.{u}) :=
    (isEquivalenceEdge_comp_lTopSheafReflector_iff g).2 hMem
  exact ⟨g, hg, (isLocalEquivalence_lTopSheafGenerators_iff_isEquivalenceEdge g).2 hEq, hEq⟩

end

end HigherToposTheory.Examples.LTopSheafAccessibleReflector
