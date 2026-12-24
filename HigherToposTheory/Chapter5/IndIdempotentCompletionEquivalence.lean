module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.IdempotentCompletion
public import HigherToposTheory.Chapter5.IndKanExtension

import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
import HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import HigherToposTheory.Chapter5.IndAmbientArrows
import HigherToposTheory.Chapter5.PointwiseLeftKanRestriction
import HigherToposTheory.Chapter5.SmallFilteredIdempotentCompleteness
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCriterion
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Invariance of Ind-completions under idempotent completion

[HTT Lemma 5.5.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=477)
(April 9, 2017, printed p. 459).

For a regular cardinal `κ` and a functor `f : C ⟶ D` between small quasicategories
exhibiting `D` as an idempotent completion of `C` (`IsIdempotentCompletion f`),
any `κ`-continuous functor `F : Ind_κ(C) ⟶ Ind_κ(D)` whose restriction along
`j_C : C ⟶ Ind_κ(C)` is homotopic to `f` followed by `j_D : D ⟶ Ind_κ(D)` is a
categorical equivalence.

The proof combines:
- existence and homotopy uniqueness of `κ`-continuous extensions along `j_C` from
  HTT Lemma 5.3.5.8 (`IndKanExtension`) and Proposition 4.3.2.15
  (`PointwiseLeftKanRestriction`),
- idempotent completeness of `Ind_κ(C)` and `Ind_κ(D)` from HTT Remark 5.3.1.10
  (`SmallFilteredIdempotentCompleteness`), and
- the universal property of idempotent completions into idempotent-complete targets
  from HTT Proposition 5.1.4.9 (`isCategoricalEquivalence_pre_idempotentCompletion`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

universe u v

noncomputable section

private abbrev liftU := SSet.uliftFunctor.{u + 1, u}

private theorem hasKappaFilteredColimitsIn_of_hasSmall {C : SSet.{u + 1}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u + 1, v, u} C κ) :
    HasKappaFilteredColimitsIn.{u + 1, u, v} C κ :=
  ⟨hC.quasicategory, hC.isRegular, fun {I} hI p ↦ by
    let : FunctorToTypes.Small.{u} (liftU.obj I) := fun _ ↦ small_ulift _
    exact hC.exists_colimit
      ((isKappaFiltered_iff_shared _ _).2
        ((isKappaFiltered_ulift_iff I κ).2 ((isKappaFiltered_iff_shared _ _).1 hI))) p⟩

/-- **HTT Remark 5.3.1.10** for `Ind_κ(C)`: the Ind-completion of every small
quasicategory at a regular cardinal `κ` is idempotent complete. -/
theorem isIdempotentComplete_indObjects (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsIdempotentComplete (indObjects C κ : SSet.{u + 1}) :=
  (hasKappaFilteredColimitsIn_of_hasSmall
    (hasSmallKappaFilteredColimits_indObjects_indKanExtension C κ hκ)).isIdempotentComplete

set_option backward.isDefEq.respectTransparency false in
private theorem isSmallKappaContinuous_id {E : SSet.{u + 1}} {κ : Cardinal.{v}}
    (hE : HasSmallKappaFilteredColimits.{u + 1, v, u} E κ) :
    IsSmallKappaContinuous.{u + 1, v, u} (𝟙 E) κ :=
  ⟨hE, hE.quasicategory, fun _ c hc ↦ by
    simpa only [Category.comp_id] using hc⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isSmallKappaContinuous_comp {A B E : SSet.{u + 1}} {κ : Cardinal.{v}}
    {F : A ⟶ B} {G : B ⟶ E}
    (hF : IsSmallKappaContinuous.{u + 1, v, u} F κ)
    (hG : IsSmallKappaContinuous.{u + 1, v, u} G κ) :
    IsSmallKappaContinuous.{u + 1, v, u} (F ≫ G) κ :=
  ⟨hF.domain, hG.codomain, fun hK c hc ↦ by
    rw [← Category.assoc]
    exact hG.preserves_colimit hK (c ≫ F) (hF.preserves_colimit hK c hc)⟩

private theorem isIdempotentComplete_ulift {D : SSet.{u}} (hD : IsIdempotentComplete D) :
    IsIdempotentComplete (liftU.obj D) := by
  let liftRetractFunctor :
      @CategoryTheory.Functor WalkingRetract WalkingRetract.instCategory.{u}
        WalkingRetract WalkingRetract.instCategory.{u + 1} :=
    { obj := fun x ↦ x
      map := fun {x y} f ↦ match x, y with
        | .X, .X => ULift.up f.down
        | .X, .Y => PUnit.unit
        | .Y, .X => PUnit.unit
        | .Y, .Y => PUnit.unit
      map_id := fun x ↦ by cases x <;> rfl
      map_comp := fun {x y z} _ _ ↦ by cases x <;> cases y <;> cases z <;> rfl }
  let lowerRetractFunctor :
      @CategoryTheory.Functor WalkingRetract WalkingRetract.instCategory.{u + 1}
        WalkingRetract WalkingRetract.instCategory.{u} :=
    { obj := fun x ↦ x
      map := fun {x y} f ↦ match x, y with
        | .X, .X => ULift.up f.down
        | .X, .Y => PUnit.unit
        | .Y, .X => PUnit.unit
        | .Y, .Y => PUnit.unit
      map_id := fun x ↦ by cases x <;> rfl
      map_comp := fun {x y z} _ _ ↦ by cases x <;> cases y <;> cases z <;> rfl }
  have hRetL : liftRetractFunctor ⋙ lowerRetractFunctor =
      @CategoryTheory.Functor.id WalkingRetract WalkingRetract.instCategory.{u} := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun a b f ↦ ?_)
    change lowerRetractFunctor.map (liftRetractFunctor.map f) = 𝟙 _ ≫ f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    cases a <;> cases b <;> rfl
  have hRetR : lowerRetractFunctor ⋙ liftRetractFunctor =
      @CategoryTheory.Functor.id WalkingRetract WalkingRetract.instCategory.{u + 1} := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun a b f ↦ ?_)
    change liftRetractFunctor.map (lowerRetractFunctor.map f) = 𝟙 _ ≫ f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    cases a <;> cases b <;> rfl
  let liftIdemFunctor : WalkingIdempotent.{u} ⥤ WalkingIdempotent.{u + 1} :=
    SingleObj.mapHom _ _ {
      toFun := fun f ↦ ULift.up f.down
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let lowerIdemFunctor : WalkingIdempotent.{u + 1} ⥤ WalkingIdempotent.{u} :=
    SingleObj.mapHom _ _ {
      toFun := fun f ↦ ULift.up f.down
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let liftIdemIso : liftU.obj Idem.{u} ≅ Idem.{u + 1} :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := fun x ↦ x.down ⋙ liftIdemFunctor
        invFun := fun y ↦ ULift.up (y ⋙ lowerIdemFunctor)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })
      (by intros; rfl)
  let liftPlusIso : liftU.obj IdemPlus.{u} ≅ IdemPlus.{u + 1} :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := fun x ↦ x.down ⋙ liftRetractFunctor
        invFun := fun y ↦ ULift.up (y ⋙ lowerRetractFunctor)
        left_inv := fun x ↦ by
          apply ULift.ext
          exact (congrArg (x.down ⋙ ·) hRetL).trans (CategoryTheory.Functor.comp_id _)
        right_inv := fun y ↦
          (congrArg (y ⋙ ·) hRetR).trans (CategoryTheory.Functor.comp_id _) })
      (by intros; rfl)
  have hcomm : liftU.map idemToIdemPlus.{u} ≫ liftPlusIso.hom =
      liftIdemIso.hom ≫ idemToIdemPlus.{u + 1} := by
    ext d x
    rfl
  intro I
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  obtain ⟨R, hR⟩ := hD (ff.preimage (liftIdemIso.hom ≫ I))
  refine ⟨liftPlusIso.inv ≫ liftU.map R, ?_⟩
  apply (cancel_epi liftIdemIso.hom).1
  have h1 : liftIdemIso.hom ≫ idemToIdemPlus.{u + 1} ≫ liftPlusIso.inv =
      liftU.map idemToIdemPlus.{u} := by
    rw [← Category.assoc, ← hcomm, Category.assoc, liftPlusIso.hom_inv_id, Category.comp_id]
  calc
    liftIdemIso.hom ≫ idemToIdemPlus.{u + 1} ≫ liftPlusIso.inv ≫ liftU.map R =
        (liftIdemIso.hom ≫ idemToIdemPlus.{u + 1} ≫ liftPlusIso.inv) ≫ liftU.map R := by
          simp only [Category.assoc]
    _ = liftIdemIso.hom ≫ I := by
          rw [h1, ← Functor.map_comp, hR, ff.map_preimage]

private theorem lift_const_any {T C : SSet.{u}} (x : C _⦋0⦌) :
    liftU.map (SSet.const x : T ⟶ C) = SSet.const (ULift.up x : (liftU.obj C) _⦋0⦌) := by
  ext d a
  rfl

set_option backward.isDefEq.respectTransparency false in
private def liftRightMappingHom {C : SSet.{u}} (x y : C _⦋0⦌) :
    liftU.obj (rightMappingSpace x y) ⟶
      rightMappingSpace (C := liftU.obj C) (ULift.up x) (ULift.up y) :=
  let R := rightMappingSpace x y
  let a := rightMappingSpaceHomEquiv R x y (𝟙 R)
  (rightMappingSpaceHomEquiv (liftU.obj R) (ULift.up x) (ULift.up y)).symm
    ⟨IndAmbient.liftCone.{u, u + 1} (K := R) a.val,
      by
        have h1 := IndAmbient.liftCone_diagram.{u, u + 1} (K := R) a.val
        change simplicialJoinInl (liftU.obj R) (Δ[0] : SSet.{u + 1}) ≫
          IndAmbient.liftCone.{u, u + 1} (K := R) a.val =
          liftU.map (simplicialJoinInl R (Δ[0] : SSet.{u}) ≫ a.val) at h1
        rw [h1, a.property.1, lift_const_any],
      by
        have h2 := IndAmbient.liftCone_point.{u, u + 1} (K := R) a.val
        rw [h2, a.property.2, IndAmbient.lift_const]⟩

set_option backward.isDefEq.respectTransparency false in
private theorem liftRightMappingHom_homEquiv {T C : SSet.{u}} (x y : C _⦋0⦌)
    (g : T ⟶ rightMappingSpace x y) :
    (rightMappingSpaceHomEquiv (liftU.obj T) (ULift.up x) (ULift.up y)
      (liftU.map g ≫ liftRightMappingHom x y)).val =
      IndAmbient.liftCone.{u, u + 1} (rightMappingSpaceHomEquiv T x y g).val := by
  rw [rightMappingSpaceHomEquiv_naturality, liftRightMappingHom, Equiv.apply_symm_apply,
    IndAmbient.liftCone_naturality]
  congr 1
  have h := rightMappingSpaceHomEquiv_naturality x y g (𝟙 (rightMappingSpace x y))
  rw [Category.comp_id] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_liftRightMappingHom {C : SSet.{u}} (x y : C _⦋0⦌) :
    IsIso (liftRightMappingHom x y) := by
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  have hBij (T : SSet.{u}) : Function.Bijective
      (fun g : T ⟶ rightMappingSpace x y ↦ liftU.map g ≫ liftRightMappingHom x y) := by
    refine ⟨?_, ?_⟩
    · intro g₁ g₂ h
      have hVal := congrArg (fun m ↦ (rightMappingSpaceHomEquiv (X := liftU.obj C) (liftU.obj T)
        (ULift.up x) (ULift.up y) m).val) h
      have h1 := liftRightMappingHom_homEquiv x y g₁
      have h2 := liftRightMappingHom_homEquiv x y g₂
      have hLift : IndAmbient.liftCone.{u, u + 1} (rightMappingSpaceHomEquiv T x y g₁).val =
          IndAmbient.liftCone.{u, u + 1} (rightMappingSpaceHomEquiv T x y g₂).val :=
        h1.symm.trans (hVal.trans h2)
      apply (rightMappingSpaceHomEquiv T x y).injective
      apply Subtype.ext
      apply ff.map_injective
      exact (cancel_epi (uliftJoinStdIso.{u, u + 1} T ⦋0⦌).inv).1 hLift
    · intro k
      let a := rightMappingSpaceHomEquiv (X := liftU.obj C) (liftU.obj T) (ULift.up x) (ULift.up y) k
      let a₀ : simplicialRightCone T ⟶ C := IndAmbient.descendCone.{u, u + 1} (J := T) a.val
      have ha₀_inl : simplicialJoinInl T (Δ[0] : SSet.{u}) ≫ a₀ = SSet.const x := by
        apply ff.map_injective
        have h1 := IndAmbient.liftCone_diagram.{u, u + 1} (K := T) a₀
        rw [IndAmbient.liftCone_descendCone] at h1
        exact h1.symm.trans (a.property.1.trans (lift_const_any x).symm)
      have ha₀_inr : simplicialJoinInr T (Δ[0] : SSet.{u}) ≫ a₀ = SSet.const y := by
        apply ff.map_injective
        apply (cancel_epi (uliftStdIso.{u, u + 1} ⦋0⦌).inv).1
        have h2 := IndAmbient.liftCone_point.{u, u + 1} (K := T) a₀
        rw [IndAmbient.liftCone_descendCone] at h2
        rw [← h2, IndAmbient.lift_const]
        exact a.property.2
      let g := (rightMappingSpaceHomEquiv T x y).symm ⟨a₀, ha₀_inl, ha₀_inr⟩
      refine ⟨g, (rightMappingSpaceHomEquiv (X := liftU.obj C) (liftU.obj T)
        (ULift.up x) (ULift.up y)).injective (Subtype.ext ?_)⟩
      rw [liftRightMappingHom_homEquiv]
      dsimp only [g]
      rw [Equiv.apply_symm_apply]
      exact IndAmbient.liftCone_descendCone a.val
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro d
  apply (CategoryTheory.isIso_iff_bijective _).2
  let e := uliftStdIso.{u, u + 1} d.unop
  let m := liftRightMappingHom x y
  let L : (SSet.stdSimplex.obj d.unop ⟶ liftU.obj (rightMappingSpace x y)) ≃
      (SSet.stdSimplex.obj d.unop ⟶ rightMappingSpace x y) :=
    (Iso.homCongr e (Iso.refl _)).symm.trans ff.homEquiv.symm
  let R : (liftU.obj (SSet.stdSimplex.obj d.unop) ⟶
      rightMappingSpace (C := liftU.obj C) (ULift.up x) (ULift.up y)) ≃
      (SSet.stdSimplex.obj d.unop ⟶
      rightMappingSpace (C := liftU.obj C) (ULift.up x) (ULift.up y)) :=
    Iso.homCongr e (Iso.refl _)
  let E : (liftU.obj (rightMappingSpace x y)).obj d ≃
      (SSet.stdSimplex.obj d.unop ⟶ rightMappingSpace x y) :=
    SSet.yonedaEquiv.symm.trans L
  have h (a : (liftU.obj (rightMappingSpace x y)).obj d) :
      SSet.yonedaEquiv (R (liftU.map (E a) ≫ m)) = m.app d a := by
    have hw : e.inv ≫ liftU.map (E a) = SSet.yonedaEquiv.symm a := by
      change e.inv ≫ ff.homEquiv (ff.homEquiv.symm (e.hom ≫ SSet.yonedaEquiv.symm a ≫ 𝟙 _)) = _
      rw [Equiv.apply_symm_apply, Category.comp_id, Iso.inv_hom_id_assoc]
    change SSet.yonedaEquiv ((e.inv ≫ (liftU.map (E a) ≫ m)) ≫ 𝟙 _) = _
    rw [Category.comp_id, ← Category.assoc, hw, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change Function.Bijective (fun a ↦ m.app d a)
  rw [← funext h]
  exact SSet.yonedaEquiv.bijective.comp (R.bijective.comp ((hBij _).comp E.bijective))

private def liftRightMappingIso {C : SSet.{u}} (x y : C _⦋0⦌) :
    liftU.obj (rightMappingSpace x y) ≅
      rightMappingSpace (C := liftU.obj C) (ULift.up x) (ULift.up y) :=
  letI := isIso_liftRightMappingHom x y
  asIso (liftRightMappingHom x y)

set_option backward.isDefEq.respectTransparency false in
private theorem liftRightMappingIso_naturality {C D : SSet.{u}} (f : C ⟶ D) (x y : C _⦋0⦌) :
    liftU.map (rightMappingSpaceMap f x y) ≫
        (liftRightMappingIso (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).hom =
      (liftRightMappingIso x y).hom ≫
        rightMappingSpaceMap (liftU.map f) (ULift.up x) (ULift.up y) := by
  apply (rightMappingSpaceHomEquiv (X := liftU.obj D) (liftU.obj (rightMappingSpace x y))
    (ULift.up (f.app (op ⦋0⦌) x)) (ULift.up (f.app (op ⦋0⦌) y))).injective
  apply Subtype.ext
  have hL : (rightMappingSpaceHomEquiv (X := liftU.obj D) (liftU.obj (rightMappingSpace x y))
      (ULift.up (f.app (op ⦋0⦌) x)) (ULift.up (f.app (op ⦋0⦌) y))
      (liftU.map (rightMappingSpaceMap f x y) ≫
        liftRightMappingHom (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))).val =
      IndAmbient.liftCone.{u, u + 1}
        ((rightMappingSpaceHomEquiv (rightMappingSpace x y) x y (𝟙 _)).val ≫ f) := by
    rw [liftRightMappingHom_homEquiv]
    congr 1
    exact rightMappingSpaceMap_homEquiv f x y (𝟙 _)
  have hR : (rightMappingSpaceHomEquiv (X := liftU.obj D) (liftU.obj (rightMappingSpace x y))
      (ULift.up (f.app (op ⦋0⦌) x)) (ULift.up (f.app (op ⦋0⦌) y))
      (liftRightMappingHom x y ≫
        rightMappingSpaceMap (liftU.map f) (ULift.up x) (ULift.up y))).val =
      IndAmbient.liftCone.{u, u + 1}
        (rightMappingSpaceHomEquiv (rightMappingSpace x y) x y (𝟙 _)).val ≫ liftU.map f := by
    change (rightMappingSpaceHomEquiv (X := liftU.obj D) (liftU.obj (rightMappingSpace x y))
        ((liftU.map f).app (op ⦋0⦌) (ULift.up x)) ((liftU.map f).app (op ⦋0⦌) (ULift.up y))
        (liftRightMappingHom x y ≫
          rightMappingSpaceMap (liftU.map f) (ULift.up x) (ULift.up y))).val = _
    rw [rightMappingSpaceMap_homEquiv]
    have h1 := liftRightMappingHom_homEquiv x y (𝟙 (rightMappingSpace x y))
    rw [liftU.map_id, Category.id_comp] at h1
    rw [h1]
  refine (hL.trans ?_).trans hR.symm
  unfold IndAmbient.liftCone
  rw [liftU.map_comp, Category.assoc]

private def uliftHomotopy {A B : SSet.{u}} {f g : A ⟶ B} (H : SSet.Homotopy f g) :
    SSet.Homotopy (liftU.map f) (liftU.map g) := by
  let eProd : liftU.obj A ⊗ (Δ[1] : SSet.{u + 1}) ⟶ liftU.obj (A ⊗ (Δ[1] : SSet.{u})) :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦ ULift.up (p.1.down, ULift.up p.2.down)
      naturality := by intros; rfl }
  refine
    { h := eProd ≫ liftU.map H.h
      h₀ := ?_
      h₁ := ?_
      rel := ?_ }
  · ext d ⟨a⟩
    have h0 := ConcreteCategory.congr_hom (congr_app H.h₀ d) a
    exact congrArg ULift.up h0
  · ext d ⟨a⟩
    have h1 := ConcreteCategory.congr_hom (congr_app H.h₁ d) a
    exact congrArg ULift.up h1
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _⟩
    exact x.property.elim

private theorem hasSimplicialHomotopyInverse_ulift {A B : SSet.{u}} {f : A ⟶ B}
    (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse (liftU.map f) := by
  obtain ⟨t, ⟨h1⟩, ⟨h2⟩⟩ := hf
  refine ⟨liftU.map t, ⟨?_⟩, ⟨?_⟩⟩
  · rw [← liftU.map_comp, ← liftU.map_id]
    exact uliftHomotopy h1
  · rw [← liftU.map_comp, ← liftU.map_id]
    exact uliftHomotopy h2

private theorem hasSimplicialHomotopyInverse_of_iso_comp {A B C D : SSet.{u}}
    {f : A ⟶ B} {g : C ⟶ D} (eA : A ≅ C) (eB : B ≅ D)
    (hsq : f ≫ eB.hom = eA.hom ≫ g) (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse g := by
  obtain ⟨t, ⟨h1⟩, ⟨h2⟩⟩ := hf
  have hg : g = eA.inv ≫ f ≫ eB.hom := by rw [hsq, Iso.inv_hom_id_assoc]
  have hι₀ {X Y : SSet.{u}} (u : X ⟶ Y) :
      ι₀ ≫ (u ▷ (Δ[1] : SSet.{u})) = u ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [ι₀]
    · ext d x; rfl
  have hι₁ {X Y : SSet.{u}} (u : X ⟶ Y) :
      ι₁ ≫ (u ▷ (Δ[1] : SSet.{u})) = u ≫ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [ι₁]
    · ext d x; rfl
  refine ⟨eB.inv ≫ t ≫ eA.hom, ⟨?_⟩, ⟨?_⟩⟩
  · have hcomp : g ≫ eB.inv ≫ t ≫ eA.hom = eA.inv ≫ (f ≫ t) ≫ eA.hom := by
      rw [hg]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hcomp]
    exact
      { h := (eA.inv ▷ (Δ[1] : SSet.{u})) ≫ h1.h ≫ eA.hom
        h₀ := by
          rw [← Category.assoc, hι₀, Category.assoc, ← Category.assoc ι₀, h1.h₀]
          rfl
        h₁ := by
          rw [← Category.assoc, hι₁, Category.assoc, ← Category.assoc ι₁, h1.h₁,
            Category.id_comp, Iso.inv_hom_id]
          rfl
        rel := by
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
          rintro ⟨x, _⟩; exact x.property.elim }
  · have hcomp : (eB.inv ≫ t ≫ eA.hom) ≫ g = eB.inv ≫ (t ≫ f) ≫ eB.hom := by
      rw [hg]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hcomp]
    exact
      { h := (eB.inv ▷ (Δ[1] : SSet.{u})) ≫ h2.h ≫ eB.hom
        h₀ := by
          rw [← Category.assoc, hι₀, Category.assoc, ← Category.assoc ι₀, h2.h₀]
          rfl
        h₁ := by
          rw [← Category.assoc, hι₁, Category.assoc, ← Category.assoc ι₁, h2.h₁,
            Category.id_comp, Iso.inv_hom_id]
          rfl
        rel := by
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
          rintro ⟨x, _⟩; exact x.property.elim }

private theorem isFullyFaithful_ulift {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : SimplicialMap.IsFullyFaithful f) :
    SimplicialMap.IsFullyFaithful (liftU.map f) := by
  let : (liftU.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (liftU.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).2
  rintro ⟨x⟩ ⟨y⟩
  have hxy : HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y) :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap f).1
      hf x y
  exact hasSimplicialHomotopyInverse_of_iso_comp
    (liftRightMappingIso x y)
    (liftRightMappingIso (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))
    (liftRightMappingIso_naturality f x y)
    (hasSimplicialHomotopyInverse_ulift hxy)

private theorem isIdempotentCompletion_ulift {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : IsIdempotentCompletion f) :
    IsIdempotentCompletion (liftU.map f) where
  isFullyFaithful := isFullyFaithful_ulift hf.isFullyFaithful
  isIdempotentComplete := isIdempotentComplete_ulift hf.isIdempotentComplete
  retractDense := by
    rintro ⟨y⟩
    obtain ⟨x, ⟨ρ⟩⟩ := hf.retractDense y
    exact ⟨ULift.up x, ⟨ρ.map (homotopyCategoryULiftUp.{u + 1} D)⟩⟩

private theorem bijective_indYoneda_hoIsoClasses (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {E : SSet.{u + 1}} (hE : HasSmallKappaFilteredColimits.{u + 1, v, u} E κ) :
    let L : ObjectProperty ((ihom (indObjects C κ : SSet.{u + 1})).obj E).HomotopyCategory :=
      fun x ↦ IsSmallKappaContinuous.{u + 1, v, u}
        ((functionSpaceVertexEquiv _ E).symm (HomotopyCategory.objEquiv x)) κ
    Function.Bijective
      ((hoFunctor ⋙ isomorphismClasses).map
        ((fullSubcategory _ L).ι ≫ (pre (indYonedaEmbedding C κ hκ)).app E)) := by
  let : E.Quasicategory := hE.quasicategory
  let : (liftU.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let P := indYonedaEssentialImageVertices C κ hκ
  let i := (indYonedaEssentialImage C κ hκ).ι
  let q := toIndYonedaEssentialImage C κ hκ
  let L : ObjectProperty ((ihom (indObjects C κ : SSet.{u + 1})).obj E).HomotopyCategory :=
    fun x ↦ IsSmallKappaContinuous.{u + 1, v, u}
      ((functionSpaceVertexEquiv _ E).symm (HomotopyCategory.objEquiv x)) κ
  let M : ObjectProperty ((ihom (indYonedaEssentialImage C κ hκ : SSet.{u + 1})).obj E).HomotopyCategory :=
    ⊤
  let s : (fullSubcategory _ L : SSet.{u + 1}) ⟶ (fullSubcategory _ M : SSet.{u + 1}) :=
    Subcomplex.lift ((fullSubcategory _ L).ι ≫ (pre i).app E)
      (fun _ _ _ ↦ (mem_fullSubcategory_obj M _).2 fun _ ↦ trivial)
  have hs : s ≫ (fullSubcategory _ M).ι = (fullSubcategory _ L).ι ≫ (pre i).app E :=
    Subcomplex.lift_ι _ _
  have htriv : trivialKanFibrations s := by
    refine trivialKanFibrations_restriction_of_isPointwiseLeftKan (Iso.refl _)
      (Category.id_comp i) (fun F ↦ ?_) (fun F₀ _ x ↦ ?_) hs
    · change IsSmallKappaContinuous.{u + 1, v, u}
          ((functionSpaceVertexEquiv _ E).symm (functionSpaceVertexEquiv _ E F)) κ ↔
        FullInclusionKanExtension.IsPointwiseLeftKan P F ∧ True
      rw [Equiv.symm_apply_apply, and_true]
      exact (isPointwiseLeftKan_indYonedaEssentialImage_iff_isSmallKappaContinuous C hκ F).symm
    · obtain ⟨F, hFi, hFpt⟩ :=
        exists_isPointwiseLeftKan_indYonedaEssentialImage C hκ hE F₀
      refine ⟨PointwiseKanExtension.linkEvaluation i (SSet.yonedaEquiv.symm x) ≫ F, ?_, hFpt x⟩
      rw [Iso.refl_inv, Category.id_comp, ← Category.assoc,
        PointwiseKanExtension.linkEvaluation_inl, Category.assoc, hFi]
  have hrlp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp s := by
    rw [SSet.rlp_monomorphisms]
    exact htriv
  have hsBij : Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map s) :=
    SSet.bijective_hoIsoClasses_of_rlp_monomorphisms hrlp
  have hMiso : IsIso (fullSubcategory _ M).ι := by
    have : ∀ d, Function.Bijective ((fullSubcategory _ M).ι.app d) := fun d ↦
      ⟨fun _ _ h ↦ Subtype.ext h,
        fun y ↦ ⟨⟨y, (mem_fullSubcategory_obj M _).2 fun _ ↦ trivial⟩, rfl⟩⟩
    exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d ↦
      (isIso_iff_bijective _).2 (this d)
  have hqCE : SimplicialMap.IsCategoricalEquivalence q :=
    .of_categoricalEquivalences _ (categoricalEquivalences_toIndYonedaEssentialImage C κ hκ)
  have hpreCE : SSet.categoricalEquivalences ((pre q).app E) :=
    (hqCE.functorSimplicialSet_precomp E).categoricalEquivalences
  let : (hoFunctor.map ((pre q).app E)).toFunctor.IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hpreCE
  have hqBij : Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map ((pre q).app E)) :=
    isomorphismClasses.bijective_map_of_isEquivalence _
  have hMBij : Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map (fullSubcategory _ M).ι) :=
    (asIso ((hoFunctor ⋙ isomorphismClasses).map (fullSubcategory _ M).ι)).toEquiv.bijective
  have hfact : (fullSubcategory _ L).ι ≫ (pre (indYonedaEmbedding C κ hκ)).app E =
      s ≫ (fullSubcategory _ M).ι ≫ (pre q).app E := by
    rw [← Category.assoc, hs, Category.assoc, ← toIndYonedaEssentialImage_ι C κ hκ,
      pre_map, NatTrans.comp_app]
  dsimp only
  rw [hfact, Functor.map_comp, Functor.map_comp]
  exact hqBij.comp (hMBij.comp hsBij)

/-- Existence of a `κ`-continuous extension along `j_C : C ⟶ Ind_κ(C)` into any
quasicategory having small `κ`-filtered colimits. -/
theorem exists_isSmallKappaContinuous_of_indYoneda (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {E : SSet.{u + 1}} (hE : HasSmallKappaFilteredColimits.{u + 1, v, u} E κ)
    (g : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ E) :
    ∃ G : (indObjects C κ : SSet.{u + 1}) ⟶ E,
      IsSmallKappaContinuous.{u + 1, v, u} G κ ∧
      AreHomotopic (indYonedaEmbedding C κ hκ ≫ G) g := by
  let : E.Quasicategory := hE.quasicategory
  let L : ObjectProperty ((ihom (indObjects C κ : SSet.{u + 1})).obj E).HomotopyCategory :=
    fun x ↦ IsSmallKappaContinuous.{u + 1, v, u}
      ((functionSpaceVertexEquiv _ E).symm (HomotopyCategory.objEquiv x)) κ
  obtain ⟨z, hz⟩ := (bijective_indYoneda_hoIsoClasses C hκ hE).surjective
    (functionSpaceIsoClass g)
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  let v := HomotopyCategory.objEquiv x
  let G := (functionSpaceVertexEquiv (indObjects C κ : SSet.{u + 1}) E).symm v.val
  have hG : IsSmallKappaContinuous.{u + 1, v, u} G κ :=
    (mem_fullSubcategory_obj_zero L v.val).1 v.property
  refine ⟨G, hG, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ?_⟩
  have hv : (fullSubcategory _ L).ι.app (op ⦋0⦌) v = functionSpaceVertexEquiv _ E G :=
    (Equiv.apply_symm_apply _ _).symm
  let qx : (hoFunctor ⋙ isomorphismClasses).obj (fullSubcategory _ L : SSet.{u + 1}) :=
    Quotient.mk _ x
  have hcls : (hoFunctor ⋙ isomorphismClasses).map (fullSubcategory _ L).ι qx =
      functionSpaceIsoClass G := by
    change Quotient.mk _ (HomotopyCategory.mk ((fullSubcategory _ L).ι.app (op ⦋0⦌) v)) =
      Quotient.mk _ (HomotopyCategory.mk (functionSpaceVertexEquiv _ E G))
    rw [hv]
  rw [← pre_functionSpaceIsoClass, ← hcls]
  exact (ConcreteCategory.congr_hom
    ((hoFunctor ⋙ isomorphismClasses).map_comp (fullSubcategory _ L).ι
      ((pre (indYonedaEmbedding C κ hκ)).app E)) qx).symm.trans hz

/-- Two `κ`-continuous functors out of `Ind_κ(C)` into a target having small
`κ`-filtered colimits are homotopic whenever their restrictions along
`j_C : C ⟶ Ind_κ(C)` are homotopic. -/
theorem areHomotopic_of_isSmallKappaContinuous_indYoneda (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {E : SSet.{u + 1}} (hE : HasSmallKappaFilteredColimits.{u + 1, v, u} E κ)
    {G₁ G₂ : (indObjects C κ : SSet.{u + 1}) ⟶ E}
    (hG₁ : IsSmallKappaContinuous.{u + 1, v, u} G₁ κ)
    (hG₂ : IsSmallKappaContinuous.{u + 1, v, u} G₂ κ)
    (h : AreHomotopic (indYonedaEmbedding C κ hκ ≫ G₁) (indYonedaEmbedding C κ hκ ≫ G₂)) :
    AreHomotopic G₁ G₂ := by
  let : E.Quasicategory := hE.quasicategory
  let L : ObjectProperty ((ihom (indObjects C κ : SSet.{u + 1})).obj E).HomotopyCategory :=
    fun x ↦ IsSmallKappaContinuous.{u + 1, v, u}
      ((functionSpaceVertexEquiv _ E).symm (HomotopyCategory.objEquiv x)) κ
  let v₁ : (fullSubcategory _ L : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ E G₁, (mem_fullSubcategory_obj_zero L _).2 (by
      change IsSmallKappaContinuous.{u + 1, v, u}
        ((functionSpaceVertexEquiv _ E).symm (functionSpaceVertexEquiv _ E G₁)) κ
      rwa [Equiv.symm_apply_apply])⟩
  let v₂ : (fullSubcategory _ L : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ E G₂, (mem_fullSubcategory_obj_zero L _).2 (by
      change IsSmallKappaContinuous.{u + 1, v, u}
        ((functionSpaceVertexEquiv _ E).symm (functionSpaceVertexEquiv _ E G₂)) κ
      rwa [Equiv.symm_apply_apply])⟩
  let q₁ : (hoFunctor ⋙ isomorphismClasses).obj (fullSubcategory _ L : SSet.{u + 1}) :=
    Quotient.mk _ (HomotopyCategory.mk v₁)
  let q₂ : (hoFunctor ⋙ isomorphismClasses).obj (fullSubcategory _ L : SSet.{u + 1}) :=
    Quotient.mk _ (HomotopyCategory.mk v₂)
  have hEq : (hoFunctor ⋙ isomorphismClasses).map
        ((fullSubcategory _ L).ι ≫ (pre (indYonedaEmbedding C κ hκ)).app E) q₁ =
      (hoFunctor ⋙ isomorphismClasses).map
        ((fullSubcategory _ L).ι ≫ (pre (indYonedaEmbedding C κ hκ)).app E) q₂ := by
    rw [Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    change (hoFunctor ⋙ isomorphismClasses).map ((pre (indYonedaEmbedding C κ hκ)).app E)
        (functionSpaceIsoClass G₁) =
      (hoFunctor ⋙ isomorphismClasses).map ((pre (indYonedaEmbedding C κ hκ)).app E)
        (functionSpaceIsoClass G₂)
    rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass]
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h
  have hvEq : q₁ = q₂ := (bijective_indYoneda_hoIsoClasses C hκ hE).injective hEq
  rw [areHomotopic_iff_functionSpaceIsoClass_eq]
  change (hoFunctor ⋙ isomorphismClasses).map (fullSubcategory _ L).ι q₁ =
    (hoFunctor ⋙ isomorphismClasses).map (fullSubcategory _ L).ι q₂
  rw [hvEq]

/-- Existence of the induced `κ`-continuous functor `Ind_κ(f) : Ind_κ(C) ⟶ Ind_κ(D)`
extending `f` followed by `j_D` along `j_C`. -/
theorem exists_indMap {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    ∃ F : (indObjects C κ : SSet.{u + 1}) ⟶ (indObjects D κ : SSet.{u + 1}),
      IsSmallKappaContinuous.{u + 1, v, u} F κ ∧
      AreHomotopic (indYonedaEmbedding C κ hκ ≫ F)
        ((SSet.uliftFunctor.{u + 1, u}).map f ≫ indYonedaEmbedding D κ hκ) :=
  exists_isSmallKappaContinuous_of_indYoneda C hκ
    (hasSmallKappaFilteredColimits_indObjects_indKanExtension D κ hκ)
    ((SSet.uliftFunctor.{u + 1, u}).map f ≫ indYonedaEmbedding D κ hκ)

/-- A chosen `κ`-continuous induced functor `Ind_κ(f) : Ind_κ(C) ⟶ Ind_κ(D)`,
characterized up to homotopy by `indMap_isSmallKappaContinuous` and
`indMap_comp_indYoneda`. -/
def indMap {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    (indObjects C κ : SSet.{u + 1}) ⟶ (indObjects D κ : SSet.{u + 1}) :=
  (exists_indMap f κ hκ).choose

/-- The induced functor `indMap f κ hκ` is `κ`-continuous. -/
theorem indMap_isSmallKappaContinuous {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    IsSmallKappaContinuous.{u + 1, v, u} (indMap f κ hκ) κ :=
  (exists_indMap f κ hκ).choose_spec.1

/-- The induced functor `indMap f κ hκ` agrees with `f` on representables up to
homotopy. -/
theorem indMap_comp_indYoneda {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    AreHomotopic (indYonedaEmbedding C κ hκ ≫ indMap f κ hκ)
      ((SSet.uliftFunctor.{u + 1, u}).map f ≫ indYonedaEmbedding D κ hκ) :=
  (exists_indMap f κ hκ).choose_spec.2

/-- **HTT Lemma 5.5.1.3.** If `f : C ⟶ D` realizes `D` as an idempotent completion
of `C` between small quasicategories and `κ` is a regular cardinal, then every
`κ`-continuous functor `F : Ind_κ(C) ⟶ Ind_κ(D)` representing `Ind_κ(f)` is a
categorical equivalence in `SSet.categoricalEquivalences`. -/
theorem categoricalEquivalences_of_isIdempotentCompletion
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : IsIdempotentCompletion f)
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {F : (indObjects C κ : SSet.{u + 1}) ⟶ (indObjects D κ : SSet.{u + 1})}
    (hF : IsSmallKappaContinuous.{u + 1, v, u} F κ)
    (hcomm : AreHomotopic (indYonedaEmbedding C κ hκ ≫ F)
      ((SSet.uliftFunctor.{u + 1, u}).map f ≫ indYonedaEmbedding D κ hκ)) :
    SSet.categoricalEquivalences F := by
  let : (liftU.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (liftU.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  have hfLift : IsIdempotentCompletion (liftU.map f) := isIdempotentCompletion_ulift hf
  have hIndC := hasSmallKappaFilteredColimits_indObjects_indKanExtension C κ hκ
  have hIndD := hasSmallKappaFilteredColimits_indObjects_indKanExtension D κ hκ
  have hIdemC : IsIdempotentComplete (indObjects C κ : SSet.{u + 1}) :=
    isIdempotentComplete_indObjects C hκ
  have hIdemD : IsIdempotentComplete (indObjects D κ : SSet.{u + 1}) :=
    isIdempotentComplete_indObjects D hκ
  have restr {E : SSet.{u + 1}} [E.Quasicategory] (hE : IsIdempotentComplete E) :
      Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map ((pre (liftU.map f)).app E)) := by
    let : (hoFunctor.map ((pre (liftU.map f)).app E)).toFunctor.IsEquivalence :=
      isEquivalence_hoFunctor_map_of_categoricalEquivalences
        (isCategoricalEquivalence_pre_idempotentCompletion (liftU.map f)
          hfLift.isFullyFaithful hfLift.isIdempotentComplete hE
          hfLift.retractDense).categoricalEquivalences
    exact isomorphismClasses.bijective_map_of_isEquivalence _
  -- Extend `j_C` along `liftU.map f` to `g : liftU.obj D ⟶ Ind_κ(C)`, then along `j_D` to `G`.
  obtain ⟨z, hz⟩ := (restr hIdemC).surjective
    (functionSpaceIsoClass (indYonedaEmbedding C κ hκ))
  obtain ⟨g, rfl⟩ := functionSpaceIsoClass_surjective (liftU.obj D) _ z
  have hg : functionSpaceIsoClass (liftU.map f ≫ g) =
      functionSpaceIsoClass (indYonedaEmbedding C κ hκ) :=
    (pre_functionSpaceIsoClass (liftU.map f) g).symm.trans hz
  obtain ⟨G, hG, hGjD⟩ := exists_isSmallKappaContinuous_of_indYoneda D hκ hIndC g
  have hF_cls : functionSpaceIsoClass (indYonedaEmbedding C κ hκ ≫ F) =
      functionSpaceIsoClass (liftU.map f ≫ indYonedaEmbedding D κ hκ) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hcomm
  have hG_cls : functionSpaceIsoClass (indYonedaEmbedding D κ hκ ≫ G) =
      functionSpaceIsoClass g :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hGjD
  refine (categoricalEquivalences_iff_exists_inverse F).2 ⟨G, ?_, ?_⟩
  · -- Show `F ≫ G ≃ 𝟙 Ind_κ(C)` via uniqueness of `κ`-continuous functors on `Ind_κ(C)`.
    apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
    apply areHomotopic_of_isSmallKappaContinuous_indYoneda C hκ hIndC
      (isSmallKappaContinuous_comp hF hG) (isSmallKappaContinuous_id hIndC)
    rw [areHomotopic_iff_functionSpaceIsoClass_eq, Category.comp_id, ← Category.assoc,
      ← post_functionSpaceIsoClass, hF_cls, post_functionSpaceIsoClass, Category.assoc,
      ← pre_functionSpaceIsoClass, hG_cls, pre_functionSpaceIsoClass, hg]
  · -- Show `G ≫ F ≃ 𝟙 Ind_κ(D)` by cancelling `liftU.map f` then applying uniqueness on `Ind_κ(D)`.
    apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
    apply areHomotopic_of_isSmallKappaContinuous_indYoneda D hκ hIndD
      (isSmallKappaContinuous_comp hG hF) (isSmallKappaContinuous_id hIndD)
    rw [areHomotopic_iff_functionSpaceIsoClass_eq, Category.comp_id]
    apply (restr hIdemD).injective
    have hfg : functionSpaceIsoClass ((liftU.map f ≫ indYonedaEmbedding D κ hκ) ≫ G) =
        functionSpaceIsoClass (indYonedaEmbedding C κ hκ) := by
      rw [Category.assoc, ← pre_functionSpaceIsoClass, hG_cls, pre_functionSpaceIsoClass, hg]
    rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass, ← Category.assoc,
      ← Category.assoc, ← post_functionSpaceIsoClass, hfg, post_functionSpaceIsoClass, hF_cls]

/-- **HTT Lemma 5.5.1.3** in terms of `SimplicialMap.IsCategoricalEquivalence`. -/
theorem isCategoricalEquivalence_of_isIdempotentCompletion
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : IsIdempotentCompletion f)
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {F : (indObjects C κ : SSet.{u + 1}) ⟶ (indObjects D κ : SSet.{u + 1})}
    (hF : IsSmallKappaContinuous.{u + 1, v, u} F κ)
    (hcomm : AreHomotopic (indYonedaEmbedding C κ hκ ≫ F)
      ((SSet.uliftFunctor.{u + 1, u}).map f ≫ indYonedaEmbedding D κ hκ)) :
    SimplicialMap.IsCategoricalEquivalence F :=
  .of_categoricalEquivalences F (categoricalEquivalences_of_isIdempotentCompletion hf hκ hF hcomm)

/-- **HTT Lemma 5.5.1.3** for the chosen induced functor `indMap f κ hκ`. -/
theorem categoricalEquivalences_indMap_of_isIdempotentCompletion
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : IsIdempotentCompletion f)
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    SSet.categoricalEquivalences (indMap f κ hκ) :=
  categoricalEquivalences_of_isIdempotentCompletion hf hκ
    (indMap_isSmallKappaContinuous f κ hκ) (indMap_comp_indYoneda f κ hκ)

/-- **HTT Lemma 5.5.1.3** for `indMap f κ hκ` as a `SimplicialMap.IsCategoricalEquivalence`. -/
theorem isCategoricalEquivalence_indMap_of_isIdempotentCompletion
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : IsIdempotentCompletion f)
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    SimplicialMap.IsCategoricalEquivalence (indMap f κ hκ) :=
  .of_categoricalEquivalences _ (categoricalEquivalences_indMap_of_isIdempotentCompletion hf κ hκ)

end

end HigherToposTheory
