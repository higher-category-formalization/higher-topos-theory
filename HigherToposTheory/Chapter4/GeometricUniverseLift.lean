module

public import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter3.MarkedAnodyne
import LeanFormalizations.Quasicategories.FilteredUniverse
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.QuasicategoryReplacement
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Geometric weak equivalences and universe lift

The simplicial universe lift carries horn inclusions to horn inclusions
and preserves the colimits in anodyne extensions. For Kan complexes it
preserves and reflects simplicial homotopy inverses, since maps and
cylinder maps between lifted simplicial sets descend. Kan replacement
then transfers the result to arbitrary simplicial sets. For categorical
equivalences, the lift preserves inner anodyne replacements and carries
coherent homotopy inverses to coherent homotopy inverses.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped MonoidalCategory Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private abbrev L : SSet.{u} ⥤ SSet.{max u v} := SSet.uliftFunctor.{v, u}

private theorem uliftWeaklySaturated (P : MorphismProperty SSet.{max u v})
    [P.IsStableUnderCobaseChange] [P.IsStableUnderRetracts]
    [IsStableUnderTransfiniteComposition.{u} P] [IsStableUnderCoproducts.{u} P] : IsWeaklySaturated.{u} (P.inverseImage L.{u, v}) := by
  let : PreservesColimitsOfSize.{u, u} L.{u, v} := by
    unfold L SSet.uliftFunctor
    infer_instance
  let : PreservesColimitsOfSize.{0, 0} L.{u, v} := by
    unfold L SSet.uliftFunctor
    infer_instance
  exact
    { of_isPushout := fun sq h ↦ P.of_isPushout (sq.map L) h
      isStableUnderTransfiniteCompositionOfShape := fun J _ _ _ _ ↦ by
        let : PreservesWellOrderContinuousOfShape J L.{u, v} := ⟨fun _ _ ↦ inferInstance⟩
        rw [isStableUnderTransfiniteCompositionOfShape_iff]
        intro _ _ g hg
        exact P.transfiniteCompositionsOfShape_le J _
          (transfiniteCompositionsOfShape_map_of_preserves J L g hg)
      of_retract := fun h hg ↦ P.of_retract (h.map L) hg
      isStableUnderCoproductsOfShape := fun J ↦ by
        constructor
        intro X Y c₁ c₂ h₁ h₂ g hg φ hφ
        exact IsStableUnderColimitsOfShape.condition (W := P) (X ⋙ L) (Y ⋙ L)
          (L.mapCocone c₁) (L.mapCocone c₂) (isColimitOfPreserves L h₁)
          (isColimitOfPreserves L h₂) (Functor.whiskerRight g L) (fun j ↦ hg j) (L.map φ)
          (fun j ↦ by
            simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← L.map_comp, hφ]) }
private theorem anodyneExtensions_ulift (A B : SSet.{u}) (f : A ⟶ B) (hf : anodyneExtensions f) :
    anodyneExtensions (L.{u, v}.map f) := by
  let W := anodyneExtensions.{max u v}.inverseImage L.{u, v}
  let : IsWeaklySaturated.{u} W := uliftWeaklySaturated anodyneExtensions
  have hJ : SSet.modelCategoryQuillen.J.{u} ≤ W := by
    intro _ _ g hg
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hg
    obtain ⟨n, ⟨i⟩⟩ := hg
    let e : Arrow.mk (L.{u, v}.map (SSet.horn.{u} (n + 1) i).ι) ≅ Arrow.mk (SSet.horn.{max u v} (n + 1) i).ι :=
      Arrow.isoMk (uliftHornIso.{u, v} (n + 1) i) (uliftStdIso.{u, v} ⦋n + 1⦌)
        (uliftHornIso_ι (n + 1) i).symm
    exact (anodyneExtensions.arrow_mk_iso_iff e).2 (anodyneExtensions.horn_ι i)
  have h : anodyneExtensions.{u} ≤ W := by
    rw [anodyneExtensions_eq_retracts_transfiniteCompositions]
    exact retracts_le_iff.mpr (transfiniteCompositions_le_iff.mpr (pushouts_le_iff.mpr (coproducts_le_iff.mpr hJ)))
  exact h f hf

private theorem innerAnodyneExtensions_ulift {A B : SSet.{u}} {f : A ⟶ B}
    (hf : innerAnodyneExtensions f) : innerAnodyneExtensions (L.{u, v}.map f) := by
  let W := innerAnodyneExtensions.{max u v}.inverseImage L.{u, v}
  let : IsWeaklySaturated.{u} W := uliftWeaklySaturated innerAnodyneExtensions
  have hI : innerHornInclusions.{u} ≤ W := by
    intro _ _ g hg
    simp only [innerHornInclusions_eq_iSup, iSup_iff] at hg
    obtain ⟨n, ⟨i, hi, hj⟩⟩ := hg
    let e : Arrow.mk (L.{u, v}.map (SSet.horn.{u} (n + 2) i).ι) ≅
        Arrow.mk (SSet.horn.{max u v} (n + 2) i).ι :=
      Arrow.isoMk (uliftHornIso.{u, v} (n + 2) i) (uliftStdIso.{u, v} ⦋n + 2⦌)
        (uliftHornIso_ι (n + 2) i).symm
    exact (innerAnodyneExtensions.arrow_mk_iso_iff e).2 (innerAnodyneExtensions.horn_ι hi hj)
  have h : innerAnodyneExtensions.{u} ≤ W := by
    rw [innerAnodyneExtensions_eq_retracts_transfiniteCompositions]
    exact retracts_le_iff.mpr (transfiniteCompositions_le_iff.mpr (pushouts_le_iff.mpr (coproducts_le_iff.mpr hI)))
  exact h f hf

private def liftCoherentIso : L.{u, v}.obj coherentIso.{u} ≅ coherentIso.{max u v} := by
  let equiv := WalkingIso.equivBool.{u}.trans (WalkingIso.equivBool.{max u v}).symm
  let forward : WalkingIso.{u} ⥤ WalkingIso.{max u v} :=
    { obj := equiv
      map := fun _ ↦ ⟨⟩ }
  let backward : WalkingIso.{max u v} ⥤ WalkingIso.{u} :=
    { obj := equiv.symm
      map := fun _ ↦ ⟨⟩ }
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ x.down ⋙ forward
      invFun := fun x ↦ ULift.up (x ⋙ backward)
      left_inv := ?_
      right_inv := ?_ }) (by intros; rfl)
  · intro x
    apply ULift.ext
    exact nerve.ext_of_isThin (funext fun j ↦ equiv.symm_apply_apply (x.down.obj j))
  · intro x
    exact nerve.ext_of_isThin (funext fun j ↦ equiv.apply_symm_apply (x.obj j))

open CartesianMonoidalCategory (lift) in
set_option backward.isDefEq.respectTransparency false in
private theorem functionSpaceIsoClass_ulift_eq {X Y : SSet.{u}} [Y.Quasicategory]
    {f g : X ⟶ Y} (h : functionSpaceIsoClass f = functionSpaceIsoClass g) :
    functionSpaceIsoClass (L.{u, v}.map f) = functionSpaceIsoClass (L.{u, v}.map g) := by
  let : (L.{u, v}.obj Y).Quasicategory := (quasicategory_ulift_iff Y).2 inferInstance
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
  let D := Functor.OplaxMonoidal.δ L.{u, v} X coherentIso.{u}
  let T := liftCoherentIso.{u, v}
  let e : L.{u, v}.obj (X ⊗ coherentIso.{u}) ≅ L.{u, v}.obj X ⊗ coherentIso.{max u v} :=
    (Functor.Monoidal.μIso L.{u, v} X coherentIso.{u}).symm ≪≫ (Iso.refl _ ⊗ᵢ T)
  have endpoint (a : coherentIso.{u} _⦋0⦌) (b : coherentIso.{max u v} _⦋0⦌)
      (hab : T.hom.app (op ⦋0⦌) (ULift.up a) = b) :
      L.{u, v}.map (lift (𝟙 X) (SSet.const a)) ≫ e.hom = lift (𝟙 _) (SSet.const b) := by
    change (L.{u, v}.map (lift (𝟙 X) (SSet.const a)) ≫ D) ≫ (𝟙 _ ⊗ₘ T.hom) = _
    rw [Functor.OplaxMonoidal.lift_δ]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        Category.comp_id, CartesianMonoidalCategory.lift_fst, CategoryTheory.Functor.map_id]
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
        CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro x
      change T.hom.app d (ULift.up ((SSet.const a).app d x.down)) = _
      let k : op ⦋0⦌ ⟶ d := (d.unop.const ⦋0⦌ 0).op
      let a' : (L.{u, v}.obj coherentIso.{u}).obj (op ⦋0⦌) := ULift.up a
      have hn := ConcreteCategory.congr_hom (T.hom.naturality k) a'
      change T.hom.app d (ULift.up ((SSet.const a).app d x.down)) =
        (coherentIso.{max u v}.map k) (T.hom.app (op ⦋0⦌) a') at hn
      exact hn.trans (congrArg (fun y ↦ (coherentIso.{max u v}.map k) y) hab)
  refine functionSpaceIsoClass_eq_of_coherentCylinder (e.inv ≫ L.{u, v}.map H) ?_ ?_
  · rw [← endpoint coherentIso.x₀ coherentIso.x₀ rfl, Category.assoc, e.hom_inv_id_assoc,
      ← L.map_comp, h₀]
  · rw [← endpoint coherentIso.x₁ coherentIso.x₁ rfl, Category.assoc, e.hom_inv_id_assoc,
      ← L.map_comp, h₁]

/-- The simplicial universe lift preserves categorical equivalences. -/
theorem categoricalEquivalences_uliftFunctor_map {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : SSet.categoricalEquivalences f) :
    SSet.categoricalEquivalences ((SSet.uliftFunctor.{v, u}).map f) := by
  let R := quasicategoryReplacement.{u}
  let i := quasicategoryReplacementUnit.{u}
  have hX := (innerAnodyneExtensions_ulift.{u, v} (innerAnodyneExtensions_quasicategoryReplacementUnit X)).categoricalEquivalence
  have hY := (innerAnodyneExtensions_ulift.{u, v} (innerAnodyneExtensions_quasicategoryReplacementUnit Y)).categoricalEquivalence
  have hR : categoricalEquivalences (L.{u, v}.map (R.map f)) := by
    let : (L.{u, v}.obj (R.obj X)).Quasicategory := (quasicategory_ulift_iff (R.obj X)).2 inferInstance
    let : (L.{u, v}.obj (R.obj Y)).Quasicategory := (quasicategory_ulift_iff (R.obj Y)).2 inferInstance
    obtain ⟨g, hg, hg'⟩ := (categoricalEquivalences_iff_exists_inverse _).1
      ((categoricalEquivalences_quasicategoryReplacement_map_iff f).2 hf)
    refine (categoricalEquivalences_iff_exists_inverse _).2 ⟨L.{u, v}.map g, ?_, ?_⟩
    · rw [← L.map_comp, ← L.map_id]
      exact functionSpaceIsoClass_ulift_eq hg
    · rw [← L.map_comp, ← L.map_id]
      exact functionSpaceIsoClass_ulift_eq hg'
  apply categoricalEquivalences.of_postcomp _ _ hY
  have h : f ≫ i.app Y = i.app X ≫ R.map f := i.naturality f
  rw [← L.map_comp, h, L.map_comp]
  exact categoricalEquivalences.comp_mem _ _ hX hR

private def liftCylinderIso (X : SSet.{u}) :
    L.{u, v}.obj (X ⊗ Δ[1]) ≅ L.{u, v}.obj X ⊗ Δ[1] :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun z ↦ ⟨ULift.up z.down.1, ULift.up z.down.2.down⟩
      invFun := fun z ↦ ULift.up ⟨z.1.down, ULift.up z.2.down⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

private theorem liftCylinderIso_ι₀ (X : SSet.{u}) :
    L.{u, v}.map (ι₀ : X ⟶ X ⊗ Δ[1]) ≫ (liftCylinderIso.{u, v} X).hom = ι₀ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨z⟩
  rfl

private theorem liftCylinderIso_ι₁ (X : SSet.{u}) :
    L.{u, v}.map (ι₁ : X ⟶ X ⊗ Δ[1]) ≫ (liftCylinderIso.{u, v} X).hom = ι₁ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨z⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem homotopy_ulift_iff {X Y : SSet.{u}} (f g : X ⟶ Y) :
    Nonempty (SSet.Homotopy (L.{u, v}.map f) (L.{u, v}.map g)) ↔ Nonempty (SSet.Homotopy f g) := by
  let e := liftCylinderIso.{u, v} X
  let ff := fullyFaithfulSSetULift.{u, v}
  constructor
  · rintro ⟨H⟩
    let h := ff.preimage (e.hom ≫ H.h)
    have hmap : L.map h = e.hom ≫ H.h := ff.map_preimage _
    refine ⟨⟨h, ff.map_injective ?_, ff.map_injective ?_, ?_⟩⟩
    · rw [CategoryTheory.Functor.map_comp, hmap, ← Category.assoc, liftCylinderIso_ι₀, H.h₀]
      rfl
    · rw [CategoryTheory.Functor.map_comp, hmap, ← Category.assoc, liftCylinderIso_ι₁, H.h₁]
      rfl
    · ext d z
      exact z.1.property.elim
  · rintro ⟨H⟩
    refine ⟨⟨e.inv ≫ L.map H.h, ?_, ?_, ?_⟩⟩
    · rw [← liftCylinderIso_ι₀ X, Category.assoc, e.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp, H.h₀]
      rfl
    · rw [← liftCylinderIso_ι₁ X, Category.assoc, e.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp, H.h₁]
      rfl
    · ext d z
      exact z.1.property.elim

private theorem homotopyInverse_ulift_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    HasSimplicialHomotopyInverse (L.{u, v}.map f) ↔ HasSimplicialHomotopyInverse f := by
  let ff := fullyFaithfulSSetULift.{u, v}
  constructor
  · rintro ⟨g, H, K⟩
    let g₀ := ff.preimage g
    have h : L.map g₀ = g := ff.map_preimage _
    refine ⟨g₀, (homotopy_ulift_iff _ _).1 ?_, (homotopy_ulift_iff _ _).1 ?_⟩
    · have hh : L.map (f ≫ g₀) = L.map f ≫ g := (L.map_comp _ _).trans (congrArg (L.map f ≫ ·) h)
      rw [hh, CategoryTheory.Functor.map_id]
      exact H
    · have hh : L.map (g₀ ≫ f) = g ≫ L.map f := (L.map_comp _ _).trans (congrArg (· ≫ L.map f) h)
      rw [hh, CategoryTheory.Functor.map_id]
      exact K
  · rintro ⟨g, H, K⟩
    refine ⟨L.map g, ?_, ?_⟩
    · simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] using (homotopy_ulift_iff _ _).2 H
    · simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] using (homotopy_ulift_iff _ _).2 K

private theorem geometricWeakEquivalences_ulift_iff_of_kan {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) :
    simplicialGeometricWeakEquivalences (L.{u, v}.map f) ↔ simplicialGeometricWeakEquivalences f := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    isIso_toKanHomotopyCategory_map_iff_of_kan, isIso_toKanHomotopyCategory_map_iff_of_kan]
  exact homotopyInverse_ulift_iff f

private theorem geometricWeakEquivalences_iff_of_square {A B C D : SSet.{u}}
    (f : A ⟶ B) (g : C ⟶ D) (i : A ⟶ C) (j : B ⟶ D) (h : f ≫ j = i ≫ g)
    (hi : simplicialGeometricWeakEquivalences i) (hj : simplicialGeometricWeakEquivalences j) :
    simplicialGeometricWeakEquivalences f ↔ simplicialGeometricWeakEquivalences g := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    dsimp only [W]
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  exact (W.postcomp_iff f j hj).symm.trans (h ▸ W.precomp_iff i g hi)

/-- Simplicial universe lift preserves and reflects geometric weak equivalences. -/
theorem simplicialGeometricWeakEquivalences_uliftFunctor_map_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    simplicialGeometricWeakEquivalences ((SSet.uliftFunctor.{v, u}).map f) ↔
      simplicialGeometricWeakEquivalences f := by
  let : (kanReplacement.obj X).KanComplex := kanComplex_kanReplacement X
  let : (kanReplacement.obj Y).KanComplex := kanComplex_kanReplacement Y
  have h : f ≫ kanReplacementUnit.app Y = kanReplacementUnit.app X ≫ kanReplacement.map f :=
    kanReplacementUnit.naturality f
  have hL : L.map f ≫ L.map (kanReplacementUnit.app Y) = L.map (kanReplacementUnit.app X) ≫
      L.{u, v}.map (kanReplacement.map f) :=
    (L.map_comp _ _).symm.trans ((L.congr_map h).trans (L.map_comp _ _))
  have hx := anodyneExtensions_kanReplacementUnit X
  have hy := anodyneExtensions_kanReplacementUnit Y
  exact (geometricWeakEquivalences_iff_of_square _ _ _ _ hL
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_ulift _ _ _ hx))
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_ulift _ _ _ hy))).trans
      ((geometricWeakEquivalences_ulift_iff_of_kan (kanReplacement.map f)).trans
        (geometricWeakEquivalences_iff_of_square _ _ _ _ h
          (simplicialGeometricWeakEquivalences_of_anodyneExtensions hx)
          (simplicialGeometricWeakEquivalences_of_anodyneExtensions hy)).symm)

end

end HigherToposTheory
