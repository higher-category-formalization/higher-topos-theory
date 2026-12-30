module

public import HigherToposTheory.Chapter5.AccessibleCoproducts
public import HigherToposTheory.Chapter5.CompactYonedaInInd
public import HigherToposTheory.Chapter5.FlatModuleIndCompletion
public import HigherToposTheory.Chapter5.IndOrdinaryCategories
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter5.OrdinaryIndCompletion
import all HigherToposTheory.Chapter5.IndOrdinaryCategories
import HigherToposTheory.Chapter5.CompactIndIdempotentCompletion
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter5.EquationalTheoryIndCategories
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.SlicePresentability
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Flat modules as the literal Book Ind-completion of finite free modules

[HTT Example 5.4.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=442),
April 9, 2017, printed p. 424.

Let `R` be an arbitrary (not necessarily commutative) ring (`Ring R`) and let
`FiniteFreeSkeleton R` be the small category of finite-rank free left `R`-modules
`Fin n →₀ R` (`n : ULift ℕ`), which is equivalent to `FiniteFreeModuleCat R`.

Building on the general-ring Lazard theorem and ordinary Ind-completion equivalence of
`HigherToposTheory.FlatModuleIndCompletion`, this module bridges directly to the Book's
literal quasicategorical definitions:

1. **Ordinary Ind-completion recognition** (`isOrdinaryIndCompletion_finiteFreeToFlat`,
   `isOrdinaryIndCompletion_finiteFreeSkeletonToFlat`): the inclusion of finite free
   `R`-modules into `FlatModuleCat R` satisfies `IsOrdinaryIndCompletion`.
2. **Literal Book `indObjects` equivalence** (`indNerveFiniteFreeToNerveFlat`,
   `indNerveFiniteFreeToNerveFlat_isCategoricalEquivalence`,
   `indNerveFiniteFreeToNerveFlat_yoneda_iso`, `isIndKappaAccessible_nerve_flatModuleCat`,
   `isIndAccessible_nerve_flatModuleCat`): the Book's `indObjects (nerve (FiniteFreeSkeleton R)) ℵ₀`
   (HTT Definition 5.3.5.1) is categorically equivalent to `nerve (FlatModuleCat R)`, identifying
   printed Yoneda vertices with finite-rank free modules, so `nerve (FlatModuleCat R)` is
   literally `ℵ₀`-accessible (`IsIndKappaAccessible`, HTT Definition 5.4.2.1).
3. **Literal Book compact objects** (`isKappaCompactObject_indNerveFiniteFree_iff`,
   `isCompactObject_indNerveFiniteFree_iff`, `isCompactObject_nerve_flatModuleCat_iff`,
   `isCompactObject_nerve_flatModuleCat_iff_isFinitelyPresentable`): using HTT Lemma 5.4.2.4
   (`CompactIndIdempotentCompletion`) and Proposition 5.3.5.5 (`CompactYonedaInInd`), an object
   of `Ind(N(FiniteFreeSkeleton R))` (equivalently, of `nerve (FlatModuleCat R)`) is compact
   (`IsCompactObject` / `IsKappaCompactObject ℵ₀`, HTT Definition 5.3.4.5) if and only if the
   corresponding flat `R`-module is finitely generated and projective.
4. **Compact need not be free** (`firstFactorFlat_isCompactObject_nerve`,
   `exists_compact_indNerveFiniteFree_not_yoneda`,
   `exists_ring_compact_flatModule_not_free`): over any product `A × B` of nontrivial rings,
   the first factor `A × {0}` defines a compact object in `nerve (FlatModuleCat (A × B))` and
   in `Ind(N(FiniteFreeSkeleton (A × B)))` that is finitely generated projective yet neither
   free nor equivalent to any printed Yoneda vertex.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.FlatModuleIndCompletion
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.FlatModulesLiteralInd

noncomputable section

/-! ### 1. Small skeleton of finitely generated free `R`-modules -/

section Skeleton

variable (R : Type u) [Ring R]

/-- The object `Fin n.down →₀ R` inside `FiniteFreeModuleCat R`. -/
abbrev finiteFreeSkeletonObj (n : ULift.{u} ℕ) : FiniteFreeModuleCat.{u} R :=
  ⟨ModuleCat.of R (Fin n.down →₀ R), inferInstance, inferInstance⟩

/-- A `u`-small skeleton of the category of finitely generated free left `R`-modules,
indexed by ranks `ULift.{u} ℕ`. -/
abbrev FiniteFreeSkeleton : Type u :=
  InducedCategory (FiniteFreeModuleCat.{u} R) (finiteFreeSkeletonObj R)

/-- The full and faithful inclusion of the small skeleton into `FiniteFreeModuleCat R`. -/
abbrev finiteFreeSkeletonToFiniteFree :
    FiniteFreeSkeleton R ⥤ FiniteFreeModuleCat.{u} R :=
  inducedFunctor (finiteFreeSkeletonObj R)

/-- The inclusion of the small skeleton into `FlatModuleCat R`. -/
abbrev finiteFreeSkeletonToFlat :
    FiniteFreeSkeleton R ⥤ FlatModuleCat.{u} R :=
  finiteFreeSkeletonToFiniteFree R ⋙ finiteFreeToFlat R

instance : (finiteFreeSkeletonToFiniteFree R).IsEquivalence where
  faithful := inferInstance
  full := inferInstance
  essSurj := ⟨fun F ↦ by
    have : Module.Free R F.obj := F.property.1
    have : Module.Finite R F.obj := F.property.2
    let b := Module.Free.chooseBasis R F.obj
    let eFin := Fintype.equivFin (Module.Free.ChooseBasisIndex R F.obj)
    let eMod : (Fin (Fintype.card (Module.Free.ChooseBasisIndex R F.obj)) →₀ R) ≃ₗ[R] F.obj :=
      (Finsupp.domLCongr eFin.symm).trans b.repr.symm
    let n : FiniteFreeSkeleton R := ULift.up (Fintype.card (Module.Free.ChooseBasisIndex R F.obj))
    refine ⟨n, ⟨ObjectProperty.isoMk _ eMod.toModuleIso⟩⟩⟩

/-- `FiniteFreeModuleCat R ⥤ FlatModuleCat R` satisfies the recognition criterion for
ordinary Ind-completions. -/
theorem isOrdinaryIndCompletion_finiteFreeToFlat :
    IsOrdinaryIndCompletion (finiteFreeToFlat.{u} R) where
  full := inferInstance
  faithful := inferInstance
  isFinitelyPresentable_obj F := finiteFree_isFinitelyPresentable_in_flat R F
  exists_isColimit M := by
    let E := flatModuleIndEquivalence R
    let X := E.functor.obj M
    let p := X.presentation
    let c := colimit.cocone (p.F ⋙ Ind.yoneda)
    let hc : IsColimit c := colimit.isColimit (p.F ⋙ Ind.yoneda)
    let eGen : p.F ⋙ finiteFreeToFlat R ≅ (p.F ⋙ Ind.yoneda) ⋙ E.inverse :=
      Functor.isoWhiskerLeft p.F
        ((Functor.rightUnitor _).symm ≪≫
          Functor.isoWhiskerLeft (finiteFreeToFlat R) E.unitIso ≪≫
          (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (flatModuleIndOnGenerators R).symm E.inverse)
    let ePt : E.inverse.obj c.pt ≅ M :=
      E.inverse.mapIso (Ind.colimitPresentationCompYoneda X) ≪≫ E.unitIso.symm.app M
    let c' : Cocone (p.F ⋙ finiteFreeToFlat R) :=
      ((Cocone.precompose eGen.hom).obj (E.inverse.mapCocone c)).extend ePt.hom
    have hc' : IsColimit c' :=
      IsColimit.extendIso ePt.hom
        ((IsColimit.precomposeHomEquiv eGen _).2 (isColimitOfPreserves E.inverse hc))
    exact ⟨p.I, inferInstance, inferInstance, p.F, c'.ι, ⟨hc'⟩⟩

/-- The small skeleton inclusion `FiniteFreeSkeleton R ⥤ FlatModuleCat R` satisfies
`IsOrdinaryIndCompletion`. -/
theorem isOrdinaryIndCompletion_finiteFreeSkeletonToFlat :
    IsOrdinaryIndCompletion (finiteFreeSkeletonToFlat R) :=
  (isOrdinaryIndCompletion_finiteFreeToFlat R).precomp (finiteFreeSkeletonToFiniteFree R)

end Skeleton

/-! ### 2. Literal Book `indObjects` equivalence `Ind(N(FiniteFreeSkeleton R)) ≃ N(FlatModuleCat R)` -/

section LiteralIndEquivalence

variable (R : Type u) [Ring R]

private abbrev IndFree : SSet.{u + 1} :=
  indObjects (nerve (FiniteFreeSkeleton R)) Cardinal.aleph0.{u + 1}

private instance : (IndFree R).Quasicategory := fullSubcategory_quasicategory _

/-- The nerve of an equivalence of categories is a categorical equivalence. -/
private theorem isCategoricalEquivalence_nerveMap_equiv {A B : Type (u + 1)} [SmallCategory A]
    [SmallCategory B] (F : A ⥤ B) [F.IsEquivalence] :
    SimplicialMap.IsCategoricalEquivalence (nerveMap F) := by
  refine (SimplicialMap.isGeometricEquivalence_iff _).2
    ⟨isFullyFaithful_nerveMap (.ofFullyFaithful F), ⟨fun Y ↦ ?_⟩⟩
  let eA := Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of A)))
  let eB := Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of B)))
  have h : eA.functor ⋙ F = SSet.mapHomotopyCategory (nerveMap F) ⋙ eB.functor :=
    congrArg Cat.Hom.toFunctor (nerveAdjunction.counit.naturality F.toCatHom).symm
  let x := eA.inverse.obj (F.objPreimage (eB.functor.obj Y))
  exact ⟨x, ⟨eB.functor.preimageIso (eqToIso (congrArg (·.obj x) h).symm ≪≫
    F.mapIso (eA.counitIso.app _) ≪≫ F.objObjPreimageIso (eB.functor.obj Y))⟩⟩

/-- Raising morphism universes leaves the nerve of a locally `u`-small category isomorphic. -/
private def nerveRaiseHomsIso (D : Type (u + 1)) [Category.{u} D] :
    nerve (AsSmall.{u + 1, u, u + 1} D) ≅ (nerve D : SSet.{u + 1}) where
  hom := { app := fun _ ↦ ↾fun x ↦ (x ⋙ AsSmall.down : ComposableArrows _ _) }
  inv := { app := fun _ ↦ ↾fun x ↦ (x ⋙ AsSmall.up : ComposableArrows _ _) }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The canonical equivalence between the homotopy category of the Book's
`Ind(N(FiniteFreeSkeleton R))` and `FlatModuleCat R`. -/
def homotopyCategoryIndNerveFiniteFreeEquivalence :
    (indObjects (nerve (FiniteFreeSkeleton R)) Cardinal.aleph0.{u + 1} : SSet.{u + 1}).HomotopyCategory ≌
      FlatModuleCat.{u} R :=
  (homotopyCategoryIndObjectsNerveEquivalence (FiniteFreeSkeleton R)).trans
    (isOrdinaryIndCompletion_finiteFreeSkeletonToFlat R).equivalence.symm

/-- **HTT Example 5.4.2.3 (Part 1)**: the canonical comparison map from the Book's
`indObjects (nerve (FiniteFreeSkeleton R)) ℵ₀` (HTT Definition 5.3.5.1) to
`nerve (FlatModuleCat R)`. -/
def indNerveFiniteFreeToNerveFlat :
    (indObjects (nerve (FiniteFreeSkeleton R)) Cardinal.aleph0.{u + 1} : SSet.{u + 1}) ⟶
      nerve (FlatModuleCat.{u} R) :=
  let E' : _ ≌ AsSmall.{u + 1, u, u + 1} (FlatModuleCat.{u} R) :=
    (homotopyCategoryIndNerveFiniteFreeEquivalence R).trans AsSmall.equiv
  nerveAdjunction.unit.app _ ≫ nerveMap E'.functor ≫ (nerveRaiseHomsIso (FlatModuleCat.{u} R)).hom

/-- **HTT Example 5.4.2.3 (Part 1)**: `indNerveFiniteFreeToNerveFlat R` is a categorical
equivalence between `indObjects (nerve (FiniteFreeSkeleton R)) ℵ₀` and
`nerve (FlatModuleCat R)`. -/
theorem indNerveFiniteFreeToNerveFlat_isCategoricalEquivalence :
    SimplicialMap.IsCategoricalEquivalence (indNerveFiniteFreeToNerveFlat R) := by
  let E' : _ ≌ AsSmall.{u + 1, u, u + 1} (FlatModuleCat.{u} R) :=
    (homotopyCategoryIndNerveFiniteFreeEquivalence R).trans AsSmall.equiv
  exact (isCategoricalEquivalence_nerveUnit_indObjects_nerve (FiniteFreeSkeleton R)).comp
    ((isCategoricalEquivalence_nerveMap_equiv E'.functor).comp (.of_isIso _))

/-- `indNerveFiniteFreeToNerveFlat R` belongs to `SSet.categoricalEquivalences`. -/
theorem indNerveFiniteFreeToNerveFlat_categoricalEquivalences :
    SSet.categoricalEquivalences (indNerveFiniteFreeToNerveFlat R) :=
  (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    (indNerveFiniteFreeToNerveFlat_isCategoricalEquivalence R)

/-- On every vertex `x` of `Ind(N(FiniteFreeSkeleton R))`, the image under
`indNerveFiniteFreeToNerveFlat R` is canonically isomorphic to the object assigned by
`homotopyCategoryIndNerveFiniteFreeEquivalence R`. -/
def indNerveFiniteFreeToNerveFlat_vertex_iso
    (x : (indObjects (nerve (FiniteFreeSkeleton R)) Cardinal.aleph0.{u + 1} : SSet.{u + 1}) _⦋0⦌) :
    nerveEquiv ((indNerveFiniteFreeToNerveFlat R).app (op ⦋0⦌) x) ≅
      (homotopyCategoryIndNerveFiniteFreeEquivalence R).functor.obj (HomotopyCategory.mk x) :=
  eqToIso (congrArg (homotopyCategoryIndNerveFiniteFreeEquivalence R).functor.obj
    (nerveAdjunction_unit_vertex x))

/-- The printed Yoneda vertex `printedIndYonedaVertex` on the nerve of `FiniteFreeSkeleton R`
coincides with `indObjectsNerveYoneda`. -/
theorem printedIndYonedaVertex_eq_indObjectsNerveYoneda (n : FiniteFreeSkeleton R) :
    printedIndYonedaVertex (C := nerve (FiniteFreeSkeleton R))
      Cardinal.isRegular_aleph0.{u + 1} (nerveVertex n) = indObjectsNerveYoneda n :=
  Subtype.ext (printedIndYonedaVertex_ι Cardinal.isRegular_aleph0.{u + 1} (nerveVertex n))

/-- Under `homotopyCategoryIndNerveFiniteFreeEquivalence R`, the printed Yoneda vertex of rank
`n` corresponds to the finite free module `(finiteFreeSkeletonToFlat R).obj n`. -/
theorem nonempty_homotopyCategoryIndNerveFiniteFreeEquivalence_yoneda_iso
    (n : FiniteFreeSkeleton R) :
    Nonempty ((homotopyCategoryIndNerveFiniteFreeEquivalence R).functor.obj
      (HomotopyCategory.mk (printedIndYonedaVertex (C := nerve (FiniteFreeSkeleton R))
        Cardinal.isRegular_aleph0.{u + 1} (nerveVertex n))) ≅
      (finiteFreeSkeletonToFlat R).obj n) := by
  rw [printedIndYonedaVertex_eq_indObjectsNerveYoneda]
  let h := isOrdinaryIndCompletion_finiteFreeSkeletonToFlat R
  obtain ⟨e⟩ := nonempty_homotopyCategoryIndObjectsNerveEquivalence_yoneda_iso n
  exact ⟨h.equivalence.inverse.mapIso (e ≪≫ (h.compEquivalence.app n).symm) ≪≫
    (h.equivalence.unitIso.app ((finiteFreeSkeletonToFlat R).obj n)).symm⟩

/-- Under `indNerveFiniteFreeToNerveFlat R`, the printed Yoneda vertex of rank `n` maps to
an object isomorphic to `(finiteFreeSkeletonToFlat R).obj n`. -/
theorem indNerveFiniteFreeToNerveFlat_yoneda_iso (n : FiniteFreeSkeleton R) :
    Nonempty (nerveEquiv ((indNerveFiniteFreeToNerveFlat R).app (op ⦋0⦌)
      (printedIndYonedaVertex (C := nerve (FiniteFreeSkeleton R))
        Cardinal.isRegular_aleph0.{u + 1} (nerveVertex n))) ≅
      (finiteFreeSkeletonToFlat R).obj n) := by
  obtain ⟨e⟩ := nonempty_homotopyCategoryIndNerveFiniteFreeEquivalence_yoneda_iso R n
  exact ⟨indNerveFiniteFreeToNerveFlat_vertex_iso R _ ≪≫ e⟩

/-- Changing the universe of `ℵ₀` does not change `indObjects C ℵ₀`. -/
private theorem indObjects_aleph0_eq (C : SSet.{u}) :
    indObjects C Cardinal.aleph0.{u} = indObjects C Cardinal.aleph0.{u + 1} := by
  have hiff (F : (printedPresheaves C) _⦋0⦌) :
      IsIndObject C Cardinal.aleph0.{u} F ↔ IsIndObject C Cardinal.aleph0.{u + 1} F := by
    have h := isKappaFiltered_lift_iff.{u + 1, u, u + 1}
      (pullback pointedSpacesProjection (printedPresheafMap C F)).op Cardinal.aleph0.{u}
    rw [Cardinal.lift_aleph0] at h
    exact h.symm
  ext d x
  change (∀ a : ⦋0⦌ ⟶ d.unop, IsIndObject C Cardinal.aleph0.{u} _) ↔
    (∀ a : ⦋0⦌ ⟶ d.unop, IsIndObject C Cardinal.aleph0.{u + 1} _)
  exact forall_congr' fun a ↦ hiff _

/-- **HTT Example 5.4.2.3 & Definition 5.4.2.1**: `nerve (FlatModuleCat R)` is literally
`ℵ₀`-accessible (`IsIndKappaAccessible`). -/
theorem isIndKappaAccessible_nerve_flatModuleCat :
    IsIndKappaAccessible.{u} (nerve (FlatModuleCat.{u} R)) Cardinal.aleph0.{u} := by
  refine ⟨Cardinal.isRegular_aleph0, nerve (FiniteFreeSkeleton R), inferInstance, ?_, ?_⟩
  · exact (eqToIso (congrArg Subcomplex.toSSet
      (indObjects_aleph0_eq (nerve (FiniteFreeSkeleton R))))).hom ≫
        indNerveFiniteFreeToNerveFlat R
  · exact SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso _)
      (indNerveFiniteFreeToNerveFlat_categoricalEquivalences R)

/-- **HTT Example 5.4.2.3 & Definition 5.4.2.1**: `nerve (FlatModuleCat R)` is literally
accessible (`IsIndAccessible`). -/
theorem isIndAccessible_nerve_flatModuleCat :
    IsIndAccessible.{u} (nerve (FlatModuleCat.{u} R)) :=
  ⟨Cardinal.aleph0.{u}, isIndKappaAccessible_nerve_flatModuleCat R⟩

end LiteralIndEquivalence

/-! ### 3. Literal Book compactness characterization (`IsCompactObject` / `IsKappaCompactObject`) -/

section CompactObjects

variable (R : Type u) [Ring R]

/-- **HTT Example 5.4.2.3 (Part 2, in `Ind(N(C₀))`, `κ = ℵ₀`)**: a vertex `x` of
`indObjects (nerve (FiniteFreeSkeleton R)) ℵ₀` is `ℵ₀`-compact (`IsKappaCompactObject`)
if and only if the corresponding flat `R`-module is finitely generated and projective. -/
theorem isKappaCompactObject_indNerveFiniteFree_iff
    (x : (indObjects (nerve (FiniteFreeSkeleton R)) Cardinal.aleph0.{u + 1} : SSet.{u + 1}) _⦋0⦌) :
    IsKappaCompactObject.{u + 1, u + 1, u} Cardinal.aleph0.{u + 1} x ↔
      let M := nerveEquiv ((indNerveFiniteFreeToNerveFlat R).app (op ⦋0⦌) x)
      Module.Finite R M.obj ∧ Module.Projective R M.obj := by
  let E := homotopyCategoryIndNerveFiniteFreeEquivalence R
  let M := nerveEquiv ((indNerveFiniteFreeToNerveFlat R).app (op ⦋0⦌) x)
  let eM : M ≅ E.functor.obj (HomotopyCategory.mk x) :=
    indNerveFiniteFreeToNerveFlat_vertex_iso R x
  change IsKappaCompactObject.{u + 1, u + 1, u} Cardinal.aleph0.{u + 1} x ↔
    Module.Finite R M.obj ∧ Module.Projective R M.obj
  rw [← isFinitelyPresentable_flatModuleCat_iff R M,
    isFinitelyPresentable_flatModuleCat_iff_retract_finiteFree R M]
  constructor
  · intro hx
    let xc : (compactIndObjects (nerve (FiniteFreeSkeleton R))
        Cardinal.aleph0.{u + 1} : SSet.{u + 1}) _⦋0⦌ :=
      ⟨x, (mem_fullSubcategory_obj_zero _ _).2 hx⟩
    obtain ⟨a, ⟨r⟩⟩ := exists_retract_printedCompactIndYonedaVertex
      (nerve (FiniteFreeSkeleton R)) Cardinal.isRegular_aleph0.{u + 1} xc
    let n : FiniteFreeSkeleton R := nerveEquiv a
    have ha : nerveVertex n = a := nerveEquiv.symm_apply_apply a
    let rInd : Retract (HomotopyCategory.mk x)
        (HomotopyCategory.mk (printedIndYonedaVertex (C := nerve (FiniteFreeSkeleton R))
          Cardinal.isRegular_aleph0.{u + 1} (nerveVertex n))) := by
      have hr := r.map (mapHomotopyCategory (compactIndObjects (nerve (FiniteFreeSkeleton R))
        Cardinal.aleph0.{u + 1}).ι)
      have hsrc : (compactIndObjects (nerve (FiniteFreeSkeleton R))
          Cardinal.aleph0.{u + 1}).ι.app (op ⦋0⦌) xc = x := rfl
      have htgt : (compactIndObjects (nerve (FiniteFreeSkeleton R))
          Cardinal.aleph0.{u + 1}).ι.app (op ⦋0⦌)
          (printedCompactIndYonedaVertex (nerve (FiniteFreeSkeleton R))
            Cardinal.isRegular_aleph0.{u + 1} a) =
          printedIndYonedaVertex (C := nerve (FiniteFreeSkeleton R))
            Cardinal.isRegular_aleph0.{u + 1} (nerveVertex n) := by
        rw [ha]
        exact congrArg (fun f ↦ f.app (op ⦋0⦌) (ULift.up a))
          (printedCompactIndYoneda_ι (nerve (FiniteFreeSkeleton R))
            Cardinal.isRegular_aleph0.{u + 1})
      exact (eqToIso (congrArg HomotopyCategory.mk hsrc.symm)).retract.trans
        (hr.trans (eqToIso (congrArg HomotopyCategory.mk htgt)).retract)
    obtain ⟨eY⟩ := nonempty_homotopyCategoryIndNerveFiniteFreeEquivalence_yoneda_iso R n
    refine ⟨(finiteFreeSkeletonToFiniteFree R).obj n, ⟨?_⟩⟩
    exact eM.retract.trans ((rInd.map E.functor).trans eY.retract)
  · rintro ⟨F, ⟨r⟩⟩
    let n : FiniteFreeSkeleton R := (finiteFreeSkeletonToFiniteFree R).objPreimage F
    let eF : (finiteFreeSkeletonToFlat R).obj n ≅ (finiteFreeToFlat R).obj F :=
      (finiteFreeToFlat R).mapIso ((finiteFreeSkeletonToFiniteFree R).objObjPreimageIso F)
    obtain ⟨eY⟩ := nonempty_homotopyCategoryIndNerveFiniteFreeEquivalence_yoneda_iso R n
    let rFlat : Retract (E.functor.obj (HomotopyCategory.mk x))
        (E.functor.obj (HomotopyCategory.mk
          (printedIndYonedaVertex (C := nerve (FiniteFreeSkeleton R))
            Cardinal.isRegular_aleph0.{u + 1} (nerveVertex n)))) :=
      eM.symm.retract.trans (r.trans (eF.symm.retract.trans eY.symm.retract))
    let rInd : Retract (HomotopyCategory.mk x)
        (HomotopyCategory.mk (printedIndYonedaVertex (C := nerve (FiniteFreeSkeleton R))
          Cardinal.isRegular_aleph0.{u + 1} (nerveVertex n))) :=
      (E.unitIso.app _).retract.trans
        ((rFlat.map E.inverse).trans (E.unitIso.symm.app _).retract)
    exact IsKappaCompactObject.of_retract rInd
      (isKappaCompactObject_printedIndYonedaVertex Cardinal.isRegular_aleph0.{u + 1}
        (nerveVertex n))

/-- **HTT Example 5.4.2.3 (Part 2, in `Ind(N(C₀))`, `IsCompactObject`)**: a vertex `x` of
`indObjects (nerve (FiniteFreeSkeleton R)) ℵ₀` is compact (`IsCompactObject`) if and only if
the corresponding flat `R`-module is finitely generated and projective. -/
theorem isCompactObject_indNerveFiniteFree_iff
    (x : (indObjects (nerve (FiniteFreeSkeleton R)) Cardinal.aleph0.{u + 1} : SSet.{u + 1}) _⦋0⦌) :
    IsCompactObject.{u + 1, u} x ↔
      let M := nerveEquiv ((indNerveFiniteFreeToNerveFlat R).app (op ⦋0⦌) x)
      Module.Finite R M.obj ∧ Module.Projective R M.obj :=
  (isCompactObject_iff_isKappaCompactObject.{u + 1, u + 1, u} x).trans
    (isKappaCompactObject_indNerveFiniteFree_iff R x)

/-- An isomorphism in the homotopy category of `nerve D` lifts to an isomorphism in `D`. -/
private theorem nonempty_iso_of_nerve_homotopyCategory_iso {D : Type (u + 1)} [Category.{u} D]
    {X Y : D} (e : HomotopyCategory.mk (nerveVertex X) ≅ HomotopyCategory.mk (nerveVertex Y)) :
    Nonempty (X ≅ Y) := by
  let e' : HomotopyCategory.mk (nerveVertex (AsSmall.up.obj X)) ≅
      HomotopyCategory.mk (nerveVertex (AsSmall.up.obj Y)) :=
    (mapHomotopyCategory (nerveRaiseHomsIso D).inv).mapIso e
  let N := toNerveHomotopyCategory (AsSmall.{u + 1, u, u + 1} D)
  exact ⟨AsSmall.down.mapIso (N.preimageIso e')⟩

/-- An isomorphism in `D` induces an isomorphism in the homotopy category of `nerve D`. -/
private def nerve_homotopyCategory_iso_of_iso {D : Type (u + 1)} [Category.{u} D]
    {X Y : D} (e : X ≅ Y) :
    HomotopyCategory.mk (nerveVertex X) ≅ HomotopyCategory.mk (nerveVertex Y) :=
  let N := toNerveHomotopyCategory (AsSmall.{u + 1, u, u + 1} D)
  (mapHomotopyCategory (nerveRaiseHomsIso D).hom).mapIso (N.mapIso (AsSmall.up.mapIso e))

/-- **HTT Example 5.4.2.3 (Part 2, directly in `nerve (FlatModuleCat R)`)**: an object `M` of
`FlatModuleCat R` is compact (`IsCompactObject`) in the nerve `nerve (FlatModuleCat R)` if and
only if `M` is a finitely generated projective left `R`-module. -/
theorem isCompactObject_nerve_flatModuleCat_iff (M : FlatModuleCat.{u} R) :
    IsCompactObject.{u + 1, u} (nerveVertex M) ↔
      Module.Finite R M.obj ∧ Module.Projective R M.obj := by
  let f := indNerveFiniteFreeToNerveFlat R
  have hf : SSet.categoricalEquivalences f := indNerveFiniteFreeToNerveFlat_categoricalEquivalences R
  rw [isCompactObject_iff_isKappaCompactObject.{u + 1, u + 1, u}]
  constructor
  · intro hM
    obtain ⟨g, hfg, hgf⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf
    have hg : SSet.categoricalEquivalences g :=
      (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩
    let x := g.app (op ⦋0⦌) (nerveVertex M)
    have hx : IsKappaCompactObject.{u + 1, u + 1, u} Cardinal.aleph0.{u + 1} x :=
      isKappaCompactObject_of_categoricalEquivalences hg hM
    have hFP := (isKappaCompactObject_indNerveFiniteFree_iff R x).1 hx
    let M' := nerveEquiv (f.app (op ⦋0⦌) x)
    obtain ⟨eFunc⟩ := Quotient.exact hgf
    have hIsoEval := (mapHomotopyCategory (evalAtVertex (nerveVertex M)
      (nerve (FlatModuleCat.{u} R)))).mapIso eFunc
    have h1 : (evalAtVertex (nerveVertex M) (nerve (FlatModuleCat.{u} R))).app (op ⦋0⦌)
        (functionSpaceVertexEquiv _ _ (g ≫ f)) = nerveVertex M' := by
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      exact (nerveEquiv.symm_apply_apply (f.app (op ⦋0⦌) x)).symm
    have h2 : (evalAtVertex (nerveVertex M) (nerve (FlatModuleCat.{u} R))).app (op ⦋0⦌)
        (functionSpaceVertexEquiv _ _ (𝟙 (nerve (FlatModuleCat.{u} R)))) = nerveVertex M := by
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      rfl
    have hIsoH : HomotopyCategory.mk (nerveVertex M') ≅ HomotopyCategory.mk (nerveVertex M) :=
      eqToIso (congrArg HomotopyCategory.mk h1.symm) ≪≫ hIsoEval ≪≫
        eqToIso (congrArg HomotopyCategory.mk h2)
    obtain ⟨e⟩ := nonempty_iso_of_nerve_homotopyCategory_iso hIsoH
    have : Module.Finite R M'.obj := hFP.1
    have : Module.Projective R M'.obj := hFP.2
    have eLin : M'.obj ≃ₗ[R] M.obj := ((flatInclusion R).mapIso e).toLinearEquiv
    exact ⟨Module.Finite.equiv eLin, Module.Projective.of_equiv eLin⟩
  · intro hM
    let E := homotopyCategoryIndNerveFiniteFreeEquivalence R
    let x := HomotopyCategory.objEquiv (E.inverse.obj M)
    have hIsoM : nerveEquiv (f.app (op ⦋0⦌) x) ≅ M :=
      indNerveFiniteFreeToNerveFlat_vertex_iso R x ≪≫
        E.functor.mapIso (eqToIso (HomotopyCategory.objEquiv.symm_apply_apply _)) ≪≫
        E.counitIso.app M
    have : Module.Finite R M.obj := hM.1
    have : Module.Projective R M.obj := hM.2
    have eLin : M.obj ≃ₗ[R] (nerveEquiv (f.app (op ⦋0⦌) x)).obj :=
      ((flatInclusion R).mapIso hIsoM.symm).toLinearEquiv
    have hx : IsKappaCompactObject.{u + 1, u + 1, u} Cardinal.aleph0.{u + 1} x :=
      (isKappaCompactObject_indNerveFiniteFree_iff R x).2
        ⟨Module.Finite.equiv eLin, Module.Projective.of_equiv eLin⟩
    have hfx : IsKappaCompactObject.{u + 1, u + 1, u} Cardinal.aleph0.{u + 1}
        (f.app (op ⦋0⦌) x) :=
      isKappaCompactObject_of_categoricalEquivalences hf hx
    have hNerve : f.app (op ⦋0⦌) x = nerveVertex (nerveEquiv (f.app (op ⦋0⦌) x)) :=
      (nerveEquiv.symm_apply_apply _).symm
    rw [hNerve] at hfx
    exact IsKappaCompactObject.of_retract
      (nerve_homotopyCategory_iso_of_iso hIsoM.symm).retract hfx

/-- In `nerve (FlatModuleCat R)`, the Book's quasicategorical compactness predicate
`IsCompactObject` agrees with ordinary finite presentability `IsFinitelyPresentable`. -/
theorem isCompactObject_nerve_flatModuleCat_iff_isFinitelyPresentable (M : FlatModuleCat.{u} R) :
    IsCompactObject.{u + 1, u} (nerveVertex M) ↔ IsFinitelyPresentable.{u} M :=
  (isCompactObject_nerve_flatModuleCat_iff R M).trans
    (isFinitelyPresentable_flatModuleCat_iff R M).symm

end CompactObjects

/-! ### 4. Compact objects need not be free (literal Book form) -/

section NonFreeCompact

variable (A B : Type u) [Ring A] [Ring B]

/-- Over any product `A × B` of rings, the first factor `A × {0}` is compact in the Book's
`nerve (FlatModuleCat (A × B))`. -/
theorem firstFactorFlat_isCompactObject_nerve :
    IsCompactObject.{u + 1, u} (nerveVertex (firstFactorFlat A B)) :=
  (isCompactObject_nerve_flatModuleCat_iff (A × B) (firstFactorFlat A B)).2
    ⟨firstFactor_finite A B, firstFactor_projective A B⟩

/-- **HTT Example 5.4.2.3 (Part 3, in `Ind(N(FiniteFreeSkeleton (A × B)))`)**: for any two
nontrivial rings `A` and `B`, there is a vertex `x` of `Ind(N(FiniteFreeSkeleton (A × B)))`
which is natively compact (`IsCompactObject`), maps to an object isomorphic to `A × {0}`
(finitely generated projective, not free), and is not equivalent in the homotopy category to
any printed Yoneda vertex `j(n)` of `FiniteFreeSkeleton (A × B)`. -/
theorem exists_compact_indNerveFiniteFree_not_yoneda [Nontrivial A] [Nontrivial B] :
    ∃ x : (indObjects (nerve (FiniteFreeSkeleton (A × B)))
        Cardinal.aleph0.{u + 1} : SSet.{u + 1}) _⦋0⦌,
      IsCompactObject.{u + 1, u} x ∧
      Nonempty (nerveEquiv ((indNerveFiniteFreeToNerveFlat (A × B)).app (op ⦋0⦌) x) ≅
        firstFactorFlat A B) ∧
      ¬ Module.Free (A × B)
        (nerveEquiv ((indNerveFiniteFreeToNerveFlat (A × B)).app (op ⦋0⦌) x)).obj ∧
      ∀ n : FiniteFreeSkeleton (A × B),
        IsEmpty (HomotopyCategory.mk x ≅
          HomotopyCategory.mk (printedIndYonedaVertex
            (C := nerve (FiniteFreeSkeleton (A × B)))
            Cardinal.isRegular_aleph0.{u + 1} (nerveVertex n))) := by
  let E := homotopyCategoryIndNerveFiniteFreeEquivalence (A × B)
  let x := HomotopyCategory.objEquiv (E.inverse.obj (firstFactorFlat A B))
  have hIso : nerveEquiv ((indNerveFiniteFreeToNerveFlat (A × B)).app (op ⦋0⦌) x) ≅
      firstFactorFlat A B :=
    indNerveFiniteFreeToNerveFlat_vertex_iso (A × B) x ≪≫
      E.functor.mapIso (eqToIso (HomotopyCategory.objEquiv.symm_apply_apply _)) ≪≫
      E.counitIso.app (firstFactorFlat A B)
  have eLin : firstFactorSubmodule A B ≃ₗ[A × B]
      (nerveEquiv ((indNerveFiniteFreeToNerveFlat (A × B)).app (op ⦋0⦌) x)).obj :=
    ((flatInclusion (A × B)).mapIso hIso.symm).toLinearEquiv
  refine ⟨x, ?_, ⟨hIso⟩, ?_, fun n ↦ ⟨fun eYon ↦ ?_⟩⟩
  · exact (isCompactObject_indNerveFiniteFree_iff (A × B) x).2
      ⟨Module.Finite.equiv eLin, Module.Projective.of_equiv eLin⟩
  · intro hfree
    exact firstFactor_not_free A B (Module.Free.of_equiv eLin.symm)
  · obtain ⟨eY⟩ := nonempty_homotopyCategoryIndNerveFiniteFreeEquivalence_yoneda_iso (A × B) n
    have hEss : (finiteFreeToFlat (A × B)).obj ((finiteFreeSkeletonToFiniteFree (A × B)).obj n) ≅
        firstFactorFlat A B :=
      eY.symm ≪≫ E.functor.mapIso eYon.symm ≪≫
        (indNerveFiniteFreeToNerveFlat_vertex_iso (A × B) x).symm ≪≫ hIso
    exact firstFactorFlat_not_mem_essImage_finiteFree A B ⟨_, ⟨hEss⟩⟩

/-- **HTT Example 5.4.2.3 (Part 3, existential form)**: in every universe `u`, there exists a
ring `R` and a compact object `x` of `Ind(N(FiniteFreeSkeleton R))` whose corresponding flat
`R`-module is not free and which is not equivalent to any printed Yoneda vertex. -/
theorem exists_ring_compact_flatModule_not_free :
    ∃ (R : Type u) (_ : Ring R)
      (x : (indObjects (nerve (FiniteFreeSkeleton R))
        Cardinal.aleph0.{u + 1} : SSet.{u + 1}) _⦋0⦌),
      IsCompactObject.{u + 1, u} x ∧
      ¬ Module.Free R
        (nerveEquiv ((indNerveFiniteFreeToNerveFlat R).app (op ⦋0⦌) x)).obj ∧
      ∀ n : FiniteFreeSkeleton R,
        IsEmpty (HomotopyCategory.mk x ≅
          HomotopyCategory.mk (printedIndYonedaVertex
            (C := nerve (FiniteFreeSkeleton R))
            Cardinal.isRegular_aleph0.{u + 1} (nerveVertex n))) := by
  obtain ⟨x, hx, _, hnf, hny⟩ :=
    exists_compact_indNerveFiniteFree_not_yoneda (ULift.{u} ℤ) (ULift.{u} ℤ)
  exact ⟨ULift.{u} ℤ × ULift.{u} ℤ, inferInstance, x, hx, hnf, hny⟩

end NonFreeCompact

end

end HigherToposTheory.FlatModulesLiteralInd
