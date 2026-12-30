/-
The Yoneda construction of
`fatJoinOppositeMap` follows `oppositeCylinderHom` and
`isIso_of_oppositeTestEquivs` in `MappingSpaceCylinderOpposite` at that revision.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter4.FatUndercategoryFibres
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import LeanFormalizations.Quasicategories.Cofinality
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import LeanFormalizations.Quasicategories.CategoricalProducts
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import HigherToposTheory.Chapter3.LeftFibrationCotensor
-- The opposite transport of simplicial homotopy inverses is private in Shared.
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
-- Use Keima Akasaka's fiber comparison, as in FatUndercategoryFibres.
import all LeanFormalizations.Quasicategories.KanFiberEquivalence

/-!
# The two Kan mapping objects of a join

[HTT Lemma 4.1.1.5, April 2017, printed pp. 224–225](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=242).

For diagrams `p : K ⟶ C` and `q : L ⟶ C`, the two mapping objects represent
extensions across `(T ⊗ K) ⋆ L` and `K ⋆ (T ⊗ L)`. Each extension has fixed
restrictions along the join inclusions. They are Kan complexes when `C` is a
quasicategory, by the left fibration criterion for section spaces and its
opposite. The fat join comparison gives homotopy equivalences from both to
the common Kan complex of cylinders on `K ⊗ L` with prescribed endpoints.
The representing equivalences commute with every change of test object `T`.
-/

public section

open CategoryTheory CategoryTheory.Limits MorphismProperty MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {K L C : SSet.{u}} (p : K ⟶ C) (q : L ⟶ C)

/-- The mapping object with the free parameter on the right factor of the join. -/
abbrev joinRightMapping : SSet.{u} :=
  sectionSpace (simplicialUndercategoryProjection p) q

/-- The corresponding mapping object for the fat join. -/
abbrev fatJoinRightMapping : SSet.{u} :=
  sectionSpace (fatUndercategoryProjection p) q

/-- The comparison on right-parameter mapping objects induced by the fat join comparison. -/
def joinRightMappingComparison : joinRightMapping p q ⟶ fatJoinRightMapping p q :=
  sectionSpacePostcompose _ _ (fatUndercategoryComparison p)
    (fatUndercategoryComparison_projection p) q

theorem kanComplex_joinRightMapping [C.Quasicategory] :
    (joinRightMapping p q).KanComplex :=
  kanComplex_sectionSpace_left
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection p)) q

theorem kanComplex_fatJoinRightMapping [C.Quasicategory] :
    (fatJoinRightMapping p q).KanComplex :=
  kanComplex_sectionSpace_left
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_fatUndercategoryProjection p)) q

theorem hasSimplicialHomotopyInverse_joinRightMappingComparison [C.Quasicategory] :
    HasSimplicialHomotopyInverse (joinRightMappingComparison p q) := by
  let : ((ihom L).obj C).Quasicategory := inferInstance
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let : (fatUndercategory p).Quasicategory := quasicategory_fatUndercategory p
  have h := core_fiber_comparison_homotopyEquivalence
    (leftFibrations_ihom_map L
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection p)))
    (leftFibrations_ihom_map L
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_fatUndercategoryProjection p)))
    ((ihom L).map (fatUndercategoryComparison p))
    (by rw [← Functor.map_comp, fatUndercategoryComparison_projection])
    (functionSpaceDiagramPoint q)
    ((categoricalEquivalences_fatUndercategoryComparison p).ihom_map L)
  exact h

/-- The ordinary join model represents extensions with both restrictions fixed. -/
private def joinRightMappingHomEquiv_native (T : SSet.{u}) :
    (T ⟶ joinRightMapping p q) ≃ {f : simplicialJoin K (L ⊗ T) ⟶ C //
      simplicialJoinInl K (L ⊗ T) ≫ f = p ∧
      simplicialJoinInr K (L ⊗ T) ≫ f = fst L T ≫ q} :=
  (sectionSpaceHomEquiv _ q T).trans <|
    (((simplicialUndercategoryHomEquiv p (L ⊗ T)).subtypeEquiv
      (q := fun f ↦ simplicialJoinInr K (L ⊗ T) ≫ f.val = fst L T ≫ q)
      (fun f ↦ by rw [simplicialUndercategoryProjection_homEquiv]))).trans
        ⟨fun f ↦ ⟨f.val.val, f.val.property, f.property⟩,
          fun f ↦ ⟨⟨f.val, f.property.1⟩, f.property.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩

private def fatJoinRightMappingHomEquiv (T : SSet.{u}) :
    (T ⟶ fatJoinRightMapping p q) ≃ {f : fatJoin K (L ⊗ T) ⟶ C //
      fatJoinInl K (L ⊗ T) ≫ f = p ∧
      fatJoinInr K (L ⊗ T) ≫ f = fst L T ≫ q} :=
  (sectionSpaceHomEquiv _ q T).trans <|
    (((fatUndercategoryHomEquiv p (L ⊗ T)).subtypeEquiv
      (q := fun f ↦ fatJoinInr K (L ⊗ T) ≫ f.val = fst L T ≫ q)
      (fun f ↦ by rw [fatUndercategoryProjection_homEquiv]))).trans
        ⟨fun f ↦ ⟨f.val.val, f.val.property, f.property⟩,
          fun f ↦ ⟨⟨f.val, f.property.1⟩, f.property.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem joinRightMappingHomEquiv_native_naturality {T U : SSet.{u}} (a : T ⟶ U)
    (f : U ⟶ joinRightMapping p q) :
    (joinRightMappingHomEquiv_native p q T (a ≫ f)).val =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ (L ◁ a)) ≫
        (joinRightMappingHomEquiv_native p q U f).val := by
  change (simplicialUndercategoryHomEquiv p _ (sectionSpaceHomEquiv _ q T (a ≫ f)).val).val = _
  rw [sectionSpaceHomEquiv_comp_parameter, simplicialUndercategoryHomEquiv_naturality]
  rfl

private theorem fatJoinRightMappingHomEquiv_naturality {T U : SSet.{u}} (a : T ⟶ U)
    (f : U ⟶ fatJoinRightMapping p q) :
    (fatJoinRightMappingHomEquiv p q T (a ≫ f)).val =
      fatJoin.map (𝟙 K) (L ◁ a) ≫ (fatJoinRightMappingHomEquiv p q U f).val := by
  change (fatUndercategoryHomEquiv p _ (sectionSpaceHomEquiv _ q T (a ≫ f)).val).val = _
  rw [sectionSpaceHomEquiv_comp_parameter, fatUndercategoryHomEquiv_naturality]
  rfl


private abbrev cylinderTests (T : SSet.{u}) :=
  {f : (Δ[1] : SSet.{u}) ⊗ ((K ⊗ L) ⊗ T) ⟶ C //
    leftCylinderEndpoint 0 _ ≫ f = fst (K ⊗ L) T ≫ fst K L ≫ p ∧
    leftCylinderEndpoint 1 _ ≫ f = fst (K ⊗ L) T ≫ snd K L ≫ q}

/-- Reassociate the cylinder of the fat join with the variables in fixed order. -/
private def rightCylinderIso (K L T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ ((K ⊗ L) ⊗ T) ≅ (K ⊗ (L ⊗ T)) ⊗ Δ[1] :=
  (β_ _ _) ≪≫ ((α_ K L T) ⊗ᵢ Iso.refl _)

private theorem rightCylinderIso_endpoint_zero (K L T : SSet.{u}) :
    leftCylinderEndpoint 0 ((K ⊗ L) ⊗ T) ≫ (rightCylinderIso K L T).hom =
      (α_ K L T).hom ≫ SSet.ι₀ := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨k,l⟩,t⟩
  rfl

private theorem rightCylinderIso_endpoint_one (K L T : SSet.{u}) :
    leftCylinderEndpoint 1 ((K ⊗ L) ⊗ T) ≫ (rightCylinderIso K L T).hom =
      (α_ K L T).hom ≫ SSet.ι₁ := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨k,l⟩,t⟩
  rfl

@[reassoc]
private theorem rightCylinderIso_natural {T U : SSet.{u}} (a : T ⟶ U) :
    Δ[1] ◁ ((K ⊗ L) ◁ a) ≫ (rightCylinderIso K L U).hom =
      (rightCylinderIso K L T).hom ≫ (K ◁ (L ◁ a)) ▷ Δ[1] := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨i,⟨k,l⟩,t⟩
  rfl

private def fatRightTestsEquiv (T : SSet.{u}) :
    {f : fatJoin K (L ⊗ T) ⟶ C //
      fatJoinInl K (L ⊗ T) ≫ f = p ∧
      fatJoinInr K (L ⊗ T) ≫ f = fst L T ≫ q} ≃
      cylinderTests p q T where
  toFun f :=
    ⟨(rightCylinderIso K L T).hom ≫ fatJoinCylinder K (L ⊗ T) ≫ f.val, by
      constructor
      · rw [reassoc_of% (rightCylinderIso_endpoint_zero K L T), ι₀_fatJoinCylinder_assoc,
          f.property.1]
        rfl
      · rw [reassoc_of% (rightCylinderIso_endpoint_one K L T), ι₁_fatJoinCylinder_assoc,
          f.property.2]
        rfl⟩
  invFun d :=
    ⟨fatJoin.desc p ((rightCylinderIso K L T).inv ≫ d.val) (fst L T ≫ q)
      (by
        have h : SSet.ι₀ ≫ (rightCylinderIso K L T).inv =
            (α_ K L T).inv ≫ leftCylinderEndpoint 0 ((K ⊗ L) ⊗ T) := by
          apply (cancel_mono (rightCylinderIso K L T).hom).1
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
            rightCylinderIso_endpoint_zero, Iso.inv_hom_id_assoc]
        rw [← Category.assoc, h, Category.assoc, d.property.1]
        rfl)
      (by
        have h : SSet.ι₁ ≫ (rightCylinderIso K L T).inv =
            (α_ K L T).inv ≫ leftCylinderEndpoint 1 ((K ⊗ L) ⊗ T) := by
          apply (cancel_mono (rightCylinderIso K L T).hom).1
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
            rightCylinderIso_endpoint_one, Iso.inv_hom_id_assoc]
        rw [← Category.assoc, h, Category.assoc, d.property.2]
        rfl),
        fatJoin.inl_desc _ _ _ _ _, fatJoin.inr_desc _ _ _ _ _⟩
  left_inv f := by
    apply Subtype.ext
    apply fatJoin.hom_ext
    · simpa using f.property.1.symm
    · simp
    · simpa using f.property.2.symm
  right_inv d := by
    apply Subtype.ext
    simp

private def fatJoinRightCylinderEquiv (T : SSet.{u}) :
    (T ⟶ fatJoinRightMapping p q) ≃ cylinderTests p q T :=
  (fatJoinRightMappingHomEquiv p q T).trans (fatRightTestsEquiv p q T)

private theorem fatJoinRightCylinderEquiv_natural {T U : SSet.{u}} (a : T ⟶ U)
    (f : U ⟶ fatJoinRightMapping p q) :
    (fatJoinRightCylinderEquiv p q T (a ≫ f)).val =
      Δ[1] ◁ ((K ⊗ L) ◁ a) ≫ (fatJoinRightCylinderEquiv p q U f).val := by
  change (rightCylinderIso K L T).hom ≫ fatJoinCylinder K (L ⊗ T) ≫
    (fatJoinRightMappingHomEquiv p q T (a ≫ f)).val = _
  rw [fatJoinRightMappingHomEquiv_naturality, fatJoin.cylinder_map_assoc, id_tensorHom,
    ← rightCylinderIso_natural_assoc]
  rfl


private def dualParameter (K L T : SSet.{u}) :
    (L.op ⊗ K.op) ⊗ T.op ≅ ((K ⊗ L) ⊗ T).op :=
  (((β_ L.op K.op) ≪≫ Functor.Monoidal.μIso SSet.opFunctor K L) ⊗ᵢ Iso.refl T.op) ≪≫
    Functor.Monoidal.μIso SSet.opFunctor _ _

private def reversedTestShape (K L T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ ((L.op ⊗ K.op) ⊗ T.op) ≅
      ((Δ[1] : SSet.{u}) ⊗ ((K ⊗ L) ⊗ T)).op :=
  (Iso.refl Δ[1] ⊗ᵢ dualParameter K L T) ≪≫ cylinderReverse _

private theorem reversedTestShape_endpoint (K L T : SSet.{u}) (i : Fin 2) :
    leftCylinderEndpoint i _ ≫ (reversedTestShape K L T).hom =
      (dualParameter K L T).hom ≫ SSet.opFunctor.map (leftCylinderEndpoint i.rev _) := by
  change leftCylinderEndpoint i _ ≫ (Δ[1] ◁ (dualParameter K L T).hom) ≫
    (cylinderReverse ((K ⊗ L) ⊗ T)).hom = _
  rw [← cylinderReverse_hom_endpoint, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem reversedTestShape_natural {T U : SSet.{u}} (a : T ⟶ U) :
    Δ[1] ◁ ((L.op ⊗ K.op) ◁ SSet.opFunctor.map a) ≫ (reversedTestShape K L U).hom =
      (reversedTestShape K L T).hom ≫
        SSet.opFunctor.map (Δ[1] ◁ ((K ⊗ L) ◁ a)) := by
  have h : ((L.op ⊗ K.op) ◁ SSet.opFunctor.map a) ≫ (dualParameter K L U).hom =
      (dualParameter K L T).hom ≫ SSet.opFunctor.map ((K ⊗ L) ◁ a) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨l,k⟩,t⟩
    rfl
  change Δ[1] ◁ ((L.op ⊗ K.op) ◁ SSet.opFunctor.map a) ≫
      Δ[1] ◁ (dualParameter K L U).hom ≫ (cylinderReverse ((K ⊗ L) ⊗ U)).hom =
    (Δ[1] ◁ (dualParameter K L T).hom ≫ (cylinderReverse ((K ⊗ L) ⊗ T)).hom) ≫ _
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc,
    cylinderReverse_hom_natural, Category.assoc]

private theorem dualParameter_left (T : SSet.{u}) :
    (dualParameter K L T).hom ≫ SSet.opFunctor.map (fst (K ⊗ L) T ≫ fst K L ≫ p) =
      fst (L.op ⊗ K.op) T.op ≫ snd L.op K.op ≫ SSet.opFunctor.map p := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨l,k⟩,t⟩
  rfl

private theorem dualParameter_right (T : SSet.{u}) :
    (dualParameter K L T).hom ≫ SSet.opFunctor.map (fst (K ⊗ L) T ≫ snd K L ≫ q) =
      fst (L.op ⊗ K.op) T.op ≫ fst L.op K.op ≫ SSet.opFunctor.map q := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨l,k⟩,t⟩
  rfl

private def cylinderTestsOpposite (T : SSet.{u}) :
    cylinderTests p q T ≃
      cylinderTests (SSet.opFunctor.map q) (SSet.opFunctor.map p) T.op := by
  let e : (((Δ[1] : SSet.{u}) ⊗ ((K ⊗ L) ⊗ T)) ⟶ C) ≃
      (((Δ[1] : SSet.{u}) ⊗ ((L.op ⊗ K.op) ⊗ T.op)) ⟶ C.op) :=
    SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.trans
      ((reversedTestShape K L T).symm.homCongr (Iso.refl C.op))
  have he (f : ((Δ[1] : SSet.{u}) ⊗ ((K ⊗ L) ⊗ T)) ⟶ C) :
      e f = (reversedTestShape K L T).hom ≫ SSet.opFunctor.map f := by
    change ((reversedTestShape K L T).hom ≫ SSet.opFunctor.map f) ≫ 𝟙 C.op = _
    rw [Category.comp_id]
  refine e.subtypeEquiv (fun f ↦ ?_)
  change (leftCylinderEndpoint 0 _ ≫ f = _ ∧ leftCylinderEndpoint 1 _ ≫ f = _) ↔
    (leftCylinderEndpoint 0 _ ≫ e f = _ ∧ leftCylinderEndpoint 1 _ ≫ e f = _)
  rw [he, reassoc_of% (reversedTestShape_endpoint K L T (0 : Fin 2)),
    reassoc_of% (reversedTestShape_endpoint K L T (1 : Fin 2)),
    ← Functor.map_comp, ← Functor.map_comp, ← dualParameter_right q, ← dualParameter_left p]
  have h₀ (a b : ((K ⊗ L) ⊗ T) ⟶ C) :
      (dualParameter K L T).hom ≫ SSet.opFunctor.map a =
        (dualParameter K L T).hom ≫ SSet.opFunctor.map b ↔ a = b := by
    rw [cancel_epi]
    exact ⟨SSet.opEquivalence.fullyFaithfulFunctor.map_injective, congrArg SSet.opFunctor.map⟩
  rw [h₀, h₀]
  exact and_comm

private theorem cylinderTestsOpposite_apply (T : SSet.{u}) (f : cylinderTests p q T) :
    (cylinderTestsOpposite p q T f).val =
      (reversedTestShape K L T).hom ≫ SSet.opFunctor.map f.val := by
  change ((reversedTestShape K L T).hom ≫ SSet.opFunctor.map f.val) ≫ 𝟙 _ = _
  simp


private def oppositeFatTests (T : SSet.{u}) :
    (T ⟶ fatJoinRightMapping p q) ≃
      (T.op ⟶ fatJoinRightMapping (SSet.opFunctor.map q) (SSet.opFunctor.map p)) :=
  (fatJoinRightCylinderEquiv p q T).trans <|
    (cylinderTestsOpposite p q T).trans (fatJoinRightCylinderEquiv _ _ T.op).symm

private theorem oppositeFatTests_natural {T U : SSet.{u}} (a : T ⟶ U)
    (f : U ⟶ fatJoinRightMapping p q) :
    oppositeFatTests p q T (a ≫ f) =
      SSet.opFunctor.map a ≫ oppositeFatTests p q U f := by
  apply (fatJoinRightCylinderEquiv _ _ T.op).injective
  apply Subtype.ext
  simp only [oppositeFatTests, Equiv.trans_apply, Equiv.apply_symm_apply]
  change (cylinderTestsOpposite p q T (fatJoinRightCylinderEquiv p q T (a ≫ f))).val = _
  rw [cylinderTestsOpposite_apply, fatJoinRightCylinderEquiv_natural, Functor.map_comp,
    ← Category.assoc, ← reversedTestShape_natural, Category.assoc,
    fatJoinRightCylinderEquiv_natural]
  congr 1
  change (cylinderTestsOpposite p q U (fatJoinRightCylinderEquiv p q U f)).val = _
  rw [Equiv.apply_symm_apply]

private def fatJoinOppositeMap :
    (fatJoinRightMapping p q).op ⟶
      fatJoinRightMapping (SSet.opFunctor.map q) (SSet.opFunctor.map p) :=
  oppositeFatTests p q _ (𝟙 _)

private theorem fatJoinOppositeMap_natural {T : SSet.{u}} (f : T ⟶ fatJoinRightMapping p q) :
    SSet.opFunctor.map f ≫ fatJoinOppositeMap p q = oppositeFatTests p q T f := by
  rw [fatJoinOppositeMap, ← oppositeFatTests_natural, Category.comp_id]

private instance : IsIso (fatJoinOppositeMap p q) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  let A := fatJoinRightMapping p q
  let B := fatJoinRightMapping (SSet.opFunctor.map q) (SSet.opFunctor.map p)
  let e : T ≅ T.op.op := (SSet.opFunctorCompOpFunctorIso.app T).symm
  let preA := (e.homCongr (Iso.refl A.op)).symm
  let preB := (e.homCongr (Iso.refl B)).symm
  let o : (T.op ⟶ A) ≃ (T.op.op ⟶ A.op) := SSet.opEquivalence.fullyFaithfulFunctor.homEquiv
  have mid : Function.Bijective (fun g : T.op.op ⟶ A.op ↦ g ≫ fatJoinOppositeMap p q) := by
    have h := (o.symm.trans (oppositeFatTests p q T.op)).bijective
    have eq (g : T.op.op ⟶ A.op) :
        (o.symm.trans (oppositeFatTests p q T.op)) g = g ≫ fatJoinOppositeMap p q := by
      rw [Equiv.trans_apply, ← fatJoinOppositeMap_natural]
      exact congrArg (· ≫ fatJoinOppositeMap p q) (o.apply_symm_apply g)
    rw [show ⇑(o.symm.trans (oppositeFatTests p q T.op)) = _ from funext eq] at h
    exact h
  have h := (preB.bijective.comp mid).comp preA.symm.bijective
  have eq (g : T ⟶ A.op) : preB (preA.symm g ≫ fatJoinOppositeMap p q) =
      g ≫ fatJoinOppositeMap p q := by
    change e.hom ≫ (e.inv ≫ g ≫ 𝟙 _) ≫ fatJoinOppositeMap p q ≫ 𝟙 _ = _
    simp
  change Function.Bijective (fun g : T ⟶ A.op ↦ preB (preA.symm g ≫ fatJoinOppositeMap p q)) at h
  rw [show (fun g : T ⟶ A.op ↦ preB (preA.symm g ≫ fatJoinOppositeMap p q)) = _ from funext eq] at h
  exact h

/-- The mapping object with the free parameter on the left factor of the join. -/
abbrev joinLeftMapping : SSet.{u} :=
  (joinRightMapping (SSet.opFunctor.map q) (SSet.opFunctor.map p)).op

/-- The common fat-cylinder object for the two ordinary join mapping objects. -/
abbrev joinMappingComparisonTarget : SSet.{u} :=
  (fatJoinRightMapping (SSet.opFunctor.map q) (SSet.opFunctor.map p)).op

/-- Comparison with the common fat-cylinder object for the left-parameter model. -/
def joinLeftMappingComparison : joinLeftMapping p q ⟶ joinMappingComparisonTarget p q :=
  SSet.opFunctor.map (joinRightMappingComparison (SSet.opFunctor.map q) (SSet.opFunctor.map p))

/-- Comparison with the common fat-cylinder object for the right-parameter model. -/
def joinRightMappingToCommon : joinRightMapping p q ⟶ joinMappingComparisonTarget p q :=
  joinRightMappingComparison p q ≫ (SSet.opFunctorCompOpFunctorIso.app _).inv ≫
    SSet.opFunctor.map (fatJoinOppositeMap p q)

theorem kanComplex_joinLeftMapping [C.Quasicategory] :
    (joinLeftMapping p q).KanComplex := by
  let : (SSet.opFunctor.obj C).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  let : (joinRightMapping (SSet.opFunctor.map q) (SSet.opFunctor.map p)).KanComplex :=
    kanComplex_joinRightMapping _ _
  infer_instance

theorem kanComplex_joinMappingComparisonTarget [C.Quasicategory] :
    (joinMappingComparisonTarget p q).KanComplex := by
  let : (SSet.opFunctor.obj C).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  let : (fatJoinRightMapping (SSet.opFunctor.map q) (SSet.opFunctor.map p)).KanComplex :=
    kanComplex_fatJoinRightMapping _ _
  infer_instance

theorem hasSimplicialHomotopyInverse_joinLeftMappingComparison [C.Quasicategory] :
    HasSimplicialHomotopyInverse (joinLeftMappingComparison p q) := by
  let : (SSet.opFunctor.obj C).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  let : (joinLeftMapping p q).KanComplex := kanComplex_joinLeftMapping p q
  let : (joinMappingComparisonTarget p q).KanComplex := kanComplex_joinMappingComparisonTarget p q
  exact hasSimplicialHomotopyInverse_op (hasSimplicialHomotopyInverse_joinRightMappingComparison _ _)

theorem hasSimplicialHomotopyInverse_joinRightMappingToCommon [C.Quasicategory] :
    HasSimplicialHomotopyInverse (joinRightMappingToCommon p q) := by
  open KanHomotopyCategory in
  let A : KanHomotopyCategory.{u} := ⟨_, kanComplex_joinRightMapping p q⟩
  let B : KanHomotopyCategory.{u} := ⟨_, kanComplex_fatJoinRightMapping p q⟩
  let D : KanHomotopyCategory.{u} := ⟨_, kanComplex_joinMappingComparisonTarget p q⟩
  let e : B.obj ≅ D.obj := (SSet.opFunctorCompOpFunctorIso.app _).symm ≪≫
    SSet.opFunctor.mapIso (asIso (fatJoinOppositeMap p q))
  let : IsIso (classOf (X := A) (Y := B) (joinRightMappingComparison p q)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_joinRightMappingComparison p q)
  let : IsIso (classOf (X := B) (Y := D) e.hom) := isIso_kanHomotopyClass_of_isIso _
  apply (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A) (Y := D) _).1
  change IsIso (classOf (X := A) (Y := D) (joinRightMappingComparison p q ≫ e.hom))
  rw [classOf_comp (Y := B)]
  infer_instance


private def probeOppositeEquiv (T A : SSet.{u}) : (T ⟶ A.op) ≃ (T.op ⟶ A) :=
  (SSet.opEquivalence.toAdjunction.homEquiv T A).symm

private theorem probeOppositeEquiv_naturality {T U A : SSet.{u}} (a : T ⟶ U)
    (f : U ⟶ A.op) :
    probeOppositeEquiv T A (a ≫ f) = SSet.opFunctor.map a ≫ probeOppositeEquiv U A f :=
  SSet.opEquivalence.toAdjunction.homEquiv_naturality_left_symm a f

private theorem probeOppositeEquiv_comp {T A B : SSet.{u}} (f : T ⟶ A.op) (g : A ⟶ B) :
    probeOppositeEquiv T B (f ≫ SSet.opFunctor.map g) = probeOppositeEquiv T A f ≫ g :=
  SSet.opEquivalence.toAdjunction.homEquiv_naturality_right_symm f g

private theorem probeOppositeEquiv_doubleOp {T A : SSet.{u}} (f : T ⟶ A) :
    probeOppositeEquiv T A.op (f ≫ (SSet.opFunctorCompOpFunctorIso.app A).inv) =
      SSet.opFunctor.map f := by
  apply (probeOppositeEquiv T A.op).symm.injective
  rw [Equiv.symm_apply_apply]
  change f ≫ (SSet.opFunctorCompOpFunctorIso.app A).inv =
    SSet.opEquivalence.toAdjunction.homEquiv T A.op (SSet.opFunctor.map f)
  exact (SSet.opFunctorCompOpFunctorIso.inv.naturality f).trans
    (SSet.opEquivalence.toAdjunction.homEquiv_unit T A.op (SSet.opEquivalence.functor.map f)).symm

/-- The common mapping object represents cylinder maps with the two constant
diagram restrictions at the ends. -/
def joinMappingComparisonTargetHomEquiv (T : SSet.{u}) :
    (T ⟶ joinMappingComparisonTarget p q) ≃
      {f : (Δ[1] : SSet.{u}) ⊗ ((K ⊗ L) ⊗ T) ⟶ C //
        leftCylinderEndpoint 0 _ ≫ f = fst (K ⊗ L) T ≫ fst K L ≫ p ∧
        leftCylinderEndpoint 1 _ ≫ f = fst (K ⊗ L) T ≫ snd K L ≫ q} :=
  (probeOppositeEquiv T _).trans <|
    (oppositeFatTests p q T).symm.trans (fatJoinRightCylinderEquiv p q T)

private theorem fatJoinRightCylinderEquiv_comparison (T : SSet.{u}) (f : T ⟶ joinRightMapping p q) :
    (fatJoinRightCylinderEquiv p q T (f ≫ joinRightMappingComparison p q)).val =
      (rightCylinderIso K L T).hom ≫ fatJoinCylinder K (L ⊗ T) ≫ fatJoinComparison K (L ⊗ T) ≫
        (joinRightMappingHomEquiv_native p q T f).val := by
  change (rightCylinderIso K L T).hom ≫ fatJoinCylinder K (L ⊗ T) ≫
    (fatUndercategoryHomEquiv p _
      (sectionSpaceHomEquiv _ q T
        (f ≫ sectionSpacePostcompose _ _ (fatUndercategoryComparison p)
          (fatUndercategoryComparison_projection p) q)).val).val = _
  rw [sectionSpaceHomEquiv_comp_postcompose, fatUndercategoryHomEquiv_comparison]
  rfl

theorem joinMappingComparisonTargetHomEquiv_naturality {T U : SSet.{u}} (a : T ⟶ U)
    (f : U ⟶ joinMappingComparisonTarget p q) :
    (joinMappingComparisonTargetHomEquiv p q T (a ≫ f)).val =
      Δ[1] ◁ ((K ⊗ L) ◁ a) ≫ (joinMappingComparisonTargetHomEquiv p q U f).val := by
  let f' := (oppositeFatTests p q U).symm (probeOppositeEquiv U _ f)
  have hf : probeOppositeEquiv U _ f = oppositeFatTests p q U f' :=
    ((oppositeFatTests p q U).apply_symm_apply _).symm
  change (fatJoinRightCylinderEquiv p q T
    ((oppositeFatTests p q T).symm (probeOppositeEquiv T _ (a ≫ f)))).val = _
  rw [probeOppositeEquiv_naturality, hf, ← oppositeFatTests_natural, Equiv.symm_apply_apply,
    fatJoinRightCylinderEquiv_natural]
  rfl

private def reverseProbeProduct (K T : SSet.{u}) : K.op ⊗ T.op ≅ (T ⊗ K).op :=
  (β_ K.op T.op) ≪≫ Functor.Monoidal.μIso SSet.opFunctor T K

private theorem reverseProbeProduct_fst (K T : SSet.{u}) :
    (reverseProbeProduct K T).hom ≫ SSet.opFunctor.map (snd T K) = fst K.op T.op := by
  rfl

private theorem reverseProbeProduct_naturality (K : SSet.{u}) {T U : SSet.{u}} (f : T ⟶ U) :
    K.op ◁ SSet.opFunctor.map f ≫ (reverseProbeProduct K U).hom =
      (reverseProbeProduct K T).hom ≫ SSet.opFunctor.map (f ▷ K) := by
  rfl

private abbrev joinOppositeIso (X Y : SSet.{u}) :
    (simplicialJoin X Y).op ≅ simplicialJoin Y.op X.op :=
  simplicialJoinOpIso X Y

private theorem joinOppositeIso_inl (X Y : SSet.{u}) :
    SSet.opFunctor.map (simplicialJoinInl X Y) ≫ (joinOppositeIso X Y).hom =
      simplicialJoinInr Y.op X.op :=
  simplicialJoinOpIso_inl X Y

private theorem joinOppositeIso_inr (X Y : SSet.{u}) :
    SSet.opFunctor.map (simplicialJoinInr X Y) ≫ (joinOppositeIso X Y).hom =
      simplicialJoinInl Y.op X.op :=
  simplicialJoinOpIso_inr X Y

private theorem joinOppositeIso_naturality {X X' Y Y' : SSet.{u}}
    (a : X ⟶ X') (b : Y ⟶ Y') :
    SSet.opFunctor.map (simplicialJoinBifunctor.map (a ×ₘ b)) ≫ (joinOppositeIso X' Y').hom =
      (joinOppositeIso X Y).hom ≫
        simplicialJoinBifunctor.map (SSet.opFunctor.map b ×ₘ SSet.opFunctor.map a) :=
  simplicialJoinOpIso_naturality a b

private def reverseProbeJoin (K L T : SSet.{u}) :
    simplicialJoin L.op (K.op ⊗ T.op) ≅ (simplicialJoin (T ⊗ K) L).op :=
  simplicialJoinBifunctor.mapIso ((Iso.refl L.op).prod (reverseProbeProduct K T)) ≪≫
    (joinOppositeIso (T ⊗ K) L).symm

private theorem reverseProbeJoin_hom (K L T : SSet.{u}) :
    (reverseProbeJoin K L T).hom =
      simplicialJoinBifunctor.map (𝟙 L.op ×ₘ (reverseProbeProduct K T).hom) ≫
        (joinOppositeIso (T ⊗ K) L).inv :=
  rfl

private theorem reverseProbeJoin_inl (K L T : SSet.{u}) :
    simplicialJoinInl L.op (K.op ⊗ T.op) ≫ (reverseProbeJoin K L T).hom =
      SSet.opFunctor.map (simplicialJoinInr (T ⊗ K) L) := by
  apply (cancel_mono (joinOppositeIso (T ⊗ K) L).hom).1
  rw [Category.assoc, joinOppositeIso_inr, reverseProbeJoin_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, simplicialJoinInl_naturality, Category.id_comp]

private theorem reverseProbeJoin_inr (K L T : SSet.{u}) :
    simplicialJoinInr L.op (K.op ⊗ T.op) ≫ (reverseProbeJoin K L T).hom =
      (reverseProbeProduct K T).hom ≫ SSet.opFunctor.map (simplicialJoinInl (T ⊗ K) L) := by
  apply (cancel_mono (joinOppositeIso (T ⊗ K) L).hom).1
  rw [Category.assoc, Category.assoc, joinOppositeIso_inl, reverseProbeJoin_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinInr_naturality]

private theorem reverseProbeJoin_naturality (K L : SSet.{u}) {T U : SSet.{u}} (a : T ⟶ U) :
    simplicialJoinBifunctor.map (𝟙 L.op ×ₘ (K.op ◁ SSet.opFunctor.map a)) ≫
        (reverseProbeJoin K L U).hom =
      (reverseProbeJoin K L T).hom ≫
        SSet.opFunctor.map (simplicialJoinBifunctor.map ((a ▷ K) ×ₘ 𝟙 L)) := by
  apply (cancel_mono (joinOppositeIso (U ⊗ K) L).hom).1
  simp only [reverseProbeJoin_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    joinOppositeIso_naturality, Iso.inv_hom_id_assoc, ← Functor.map_comp]
  apply congrArg simplicialJoinBifunctor.map
  apply Prod.hom_ext
  · exact rfl
  · exact reverseProbeProduct_naturality K a

private def leftProbeOpposite (T : SSet.{u}) :
    {f : simplicialJoin (T ⊗ K) L ⟶ C //
      simplicialJoinInl (T ⊗ K) L ≫ f = snd T K ≫ p ∧
      simplicialJoinInr (T ⊗ K) L ≫ f = q} ≃
    {f : simplicialJoin L.op (K.op ⊗ T.op) ⟶ C.op //
      simplicialJoinInl L.op (K.op ⊗ T.op) ≫ f = SSet.opFunctor.map q ∧
      simplicialJoinInr L.op (K.op ⊗ T.op) ≫ f = fst K.op T.op ≫ SSet.opFunctor.map p} := by
  let e : (simplicialJoin (T ⊗ K) L ⟶ C) ≃
      (simplicialJoin L.op (K.op ⊗ T.op) ⟶ C.op) :=
    SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.trans
      ((reverseProbeJoin K L T).symm.homCongr (Iso.refl C.op))
  have he (f : simplicialJoin (T ⊗ K) L ⟶ C) :
      e f = (reverseProbeJoin K L T).hom ≫ SSet.opFunctor.map f := by
    change ((reverseProbeJoin K L T).hom ≫ SSet.opFunctor.map f) ≫ 𝟙 _ = _
    simp
  refine e.subtypeEquiv (fun f ↦ ?_)
  change (_ ≫ f = _ ∧ _ ≫ f = _) ↔ (_ ≫ e f = _ ∧ _ ≫ e f = _)
  rw [he, reassoc_of% (reverseProbeJoin_inl K L T),
    reassoc_of% (reverseProbeJoin_inr K L T), ← Functor.map_comp, ← Functor.map_comp]
  have hw : fst K.op T.op ≫ SSet.opFunctor.map p =
      (reverseProbeProduct K T).hom ≫ SSet.opFunctor.map (snd T K ≫ p) := by
    rw [Functor.map_comp, ← Category.assoc, reverseProbeProduct_fst]
  rw [hw]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨congrArg SSet.opFunctor.map h₂, by rw [h₁]⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨SSet.opEquivalence.fullyFaithfulFunctor.map_injective ((cancel_epi (reverseProbeProduct K T).hom).1 h₂),
      SSet.opEquivalence.fullyFaithfulFunctor.map_injective h₁⟩

private theorem leftProbeOpposite_apply (T : SSet.{u})
    (f : {f : simplicialJoin (T ⊗ K) L ⟶ C //
        simplicialJoinInl (T ⊗ K) L ≫ f = snd T K ≫ p ∧
        simplicialJoinInr (T ⊗ K) L ≫ f = q}) :
    (leftProbeOpposite p q T f).val =
      (reverseProbeJoin K L T).hom ≫ SSet.opFunctor.map f.val := by
  change ((reverseProbeJoin K L T).hom ≫ SSet.opFunctor.map f.val) ≫ 𝟙 _ = _
  simp

/-- The left-parameter mapping object represents join extensions with the two
diagram restrictions in HTT Lemma 4.1.1.5. -/
def joinLeftMappingHomEquiv (T : SSet.{u}) :
    (T ⟶ joinLeftMapping p q) ≃ {f : simplicialJoin (T ⊗ K) L ⟶ C //
      simplicialJoinInl (T ⊗ K) L ≫ f = snd T K ≫ p ∧
      simplicialJoinInr (T ⊗ K) L ≫ f = q} :=
  (probeOppositeEquiv T _).trans <|
    (joinRightMappingHomEquiv_native _ _ T.op).trans (leftProbeOpposite p q T).symm

theorem joinLeftMappingHomEquiv_naturality {T U : SSet.{u}} (a : T ⟶ U)
    (f : U ⟶ joinLeftMapping p q) :
    (joinLeftMappingHomEquiv p q T (a ≫ f)).val =
      simplicialJoinBifunctor.map ((a ▷ K) ×ₘ 𝟙 L) ≫ (joinLeftMappingHomEquiv p q U f).val := by
  apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
  change SSet.opFunctor.map _ = SSet.opFunctor.map _
  apply (cancel_epi (reverseProbeJoin K L T).hom).1
  rw [Functor.map_comp, ← Category.assoc, ← reverseProbeJoin_naturality, Category.assoc]
  rw [← leftProbeOpposite_apply, ← leftProbeOpposite_apply]
  simp only [joinLeftMappingHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [probeOppositeEquiv_naturality, joinRightMappingHomEquiv_native_naturality]

private def rightProbeJoin (K L T : SSet.{u}) :
    simplicialJoin K (T ⊗ L) ≅ simplicialJoin K (L ⊗ T) :=
  simplicialJoinBifunctor.mapIso ((Iso.refl K).prod (β_ T L))

private theorem rightProbeJoin_hom (K L T : SSet.{u}) :
    (rightProbeJoin K L T).hom = simplicialJoinBifunctor.map (𝟙 K ×ₘ (β_ T L).hom) :=
  rfl

private theorem braiding_fst (T L : SSet.{u}) :
    (β_ T L).hom ≫ fst L T = snd T L := rfl

private def rightProbeBraiding (T : SSet.{u}) :
    {f : simplicialJoin K (L ⊗ T) ⟶ C //
      simplicialJoinInl K (L ⊗ T) ≫ f = p ∧
      simplicialJoinInr K (L ⊗ T) ≫ f = fst L T ≫ q} ≃
    {f : simplicialJoin K (T ⊗ L) ⟶ C //
      simplicialJoinInl K (T ⊗ L) ≫ f = p ∧
      simplicialJoinInr K (T ⊗ L) ≫ f = snd T L ≫ q} := by
  let e := ((rightProbeJoin K L T).symm.homCongr (Iso.refl C))
  have he (f : simplicialJoin K (L ⊗ T) ⟶ C) : e f = (rightProbeJoin K L T).hom ≫ f := by
    change ((rightProbeJoin K L T).hom ≫ f) ≫ 𝟙 C = _
    exact Category.comp_id _
  refine e.subtypeEquiv (fun f ↦ ?_)
  change (_ ≫ f = _ ∧ _ ≫ f = _) ↔ (_ ≫ e f = _ ∧ _ ≫ e f = _)
  rw [he, rightProbeJoin_hom, ← Category.assoc, simplicialJoinInl_naturality,
    Category.id_comp, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    ← braiding_fst T L, Category.assoc, cancel_epi]

private theorem rightProbeJoin_naturality (K L : SSet.{u}) {T U : SSet.{u}} (a : T ⟶ U) :
    simplicialJoinBifunctor.map (𝟙 K ×ₘ (a ▷ L)) ≫ (rightProbeJoin K L U).hom =
      (rightProbeJoin K L T).hom ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ (L ◁ a)) := by
  simp only [rightProbeJoin_hom, ← Functor.map_comp]
  apply congrArg simplicialJoinBifunctor.map
  apply Prod.hom_ext
  · simp
  · rfl

/-- The right-parameter mapping object represents join extensions with the two
diagram restrictions in HTT Lemma 4.1.1.5. -/
def joinRightMappingHomEquiv (T : SSet.{u}) :
    (T ⟶ joinRightMapping p q) ≃ {f : simplicialJoin K (T ⊗ L) ⟶ C //
      simplicialJoinInl K (T ⊗ L) ≫ f = p ∧
      simplicialJoinInr K (T ⊗ L) ≫ f = snd T L ≫ q} :=
  (joinRightMappingHomEquiv_native p q T).trans (rightProbeBraiding p q T)

/-- The right-join probe reads back the underlying section family with its
parameter factors braided into join order. -/
theorem joinRightMappingHomEquiv_sectionFamily {T : SSet.{u}} (f : T ⟶ joinRightMapping p q) :
    (joinRightMappingHomEquiv p q T f).val =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ (β_ T L).hom) ≫
        (simplicialUndercategoryHomEquiv p (L ⊗ T)
          (sectionSpaceHomEquiv (simplicialUndercategoryProjection p) q T f).val).val := by
  rw [joinRightMappingHomEquiv]
  dsimp only [Equiv.trans_apply, rightProbeBraiding, Equiv.subtypeEquiv_apply,
    joinRightMappingHomEquiv_native, Equiv.coe_fn_mk]
  change ((rightProbeJoin K L T).hom ≫ _) ≫ 𝟙 C = _
  rw [Category.comp_id, rightProbeJoin_hom]
  rfl

theorem joinRightMappingHomEquiv_naturality {T U : SSet.{u}} (a : T ⟶ U)
    (f : U ⟶ joinRightMapping p q) :
    (joinRightMappingHomEquiv p q T (a ≫ f)).val =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ (a ▷ L)) ≫ (joinRightMappingHomEquiv p q U f).val := by
  change ((rightProbeJoin K L T).hom ≫
      (joinRightMappingHomEquiv_native p q T (a ≫ f)).val) ≫ 𝟙 C =
    _ ≫ ((rightProbeJoin K L U).hom ≫ (joinRightMappingHomEquiv_native p q U f).val) ≫ 𝟙 C
  rw [Category.comp_id, Category.comp_id, joinRightMappingHomEquiv_native_naturality,
    ← Category.assoc, ← rightProbeJoin_naturality, Category.assoc]

/-- The cylinder in the ordinary join with the parameter on the right.
At its ends it is the projection to the left or right diagram, respectively. -/
def joinRightMappingCylinder (K L T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ ((K ⊗ L) ⊗ T) ⟶ simplicialJoin K (T ⊗ L) :=
  (rightCylinderIso K L T).hom ≫ fatJoinCylinder K (L ⊗ T) ≫ fatJoinComparison K (L ⊗ T) ≫
    (rightProbeJoin K L T).inv

/-- The right comparison on every test object is precomposition by the cylinder
in the ordinary join. -/
theorem joinRightMappingToCommon_homEquiv (T : SSet.{u}) (f : T ⟶ joinRightMapping p q) :
    (joinMappingComparisonTargetHomEquiv p q T (f ≫ joinRightMappingToCommon p q)).val =
      joinRightMappingCylinder K L T ≫ (joinRightMappingHomEquiv p q T f).val := by
  change (fatJoinRightCylinderEquiv p q T ((oppositeFatTests p q T).symm
    (probeOppositeEquiv T _ (f ≫ joinRightMappingToCommon p q)))).val = _
  have h : f ≫ joinRightMappingToCommon p q =
      ((f ≫ joinRightMappingComparison p q) ≫ (SSet.opFunctorCompOpFunctorIso.app _).inv) ≫
        SSet.opFunctor.map (fatJoinOppositeMap p q) := by
    simp only [joinRightMappingToCommon, Category.assoc]
  rw [h, probeOppositeEquiv_comp, probeOppositeEquiv_doubleOp, fatJoinOppositeMap_natural,
    Equiv.symm_apply_apply, fatJoinRightCylinderEquiv_comparison]
  change _ = (_ ≫ _ ≫ _ ≫ (rightProbeJoin K L T).inv) ≫
    ((rightProbeJoin K L T).hom ≫ (joinRightMappingHomEquiv_native p q T f).val) ≫ 𝟙 C
  simp only [Category.assoc, Category.comp_id, Iso.inv_hom_id_assoc]

private abbrev leftCylinderOppositeMap (K L T : SSet.{u}) :
    ((Δ[1] : SSet.{u}) ⊗ ((K ⊗ L) ⊗ T)).op ⟶ (simplicialJoin (T ⊗ K) L).op :=
  (reversedTestShape K L T).inv ≫ (rightCylinderIso L.op K.op T.op).hom ≫
    fatJoinCylinder L.op (K.op ⊗ T.op) ≫ fatJoinComparison L.op (K.op ⊗ T.op) ≫
    (reverseProbeJoin K L T).hom

/-- The cylinder in the ordinary join with the parameter on the left, obtained
from the right-handed construction by reversing the interval and the join. -/
def joinLeftMappingCylinder (K L T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ ((K ⊗ L) ⊗ T) ⟶ simplicialJoin (T ⊗ K) L :=
  SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.symm (leftCylinderOppositeMap K L T)

private theorem joinLeftMappingCylinder_op (K L T : SSet.{u}) :
    SSet.opFunctor.map (joinLeftMappingCylinder K L T) = leftCylinderOppositeMap K L T :=
  SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.apply_symm_apply _

/-- The left comparison on every test object is precomposition by the reversed
cylinder in the ordinary join. -/
theorem joinLeftMappingComparison_homEquiv (T : SSet.{u}) (f : T ⟶ joinLeftMapping p q) :
    (joinMappingComparisonTargetHomEquiv p q T (f ≫ joinLeftMappingComparison p q)).val =
      joinLeftMappingCylinder K L T ≫ (joinLeftMappingHomEquiv p q T f).val := by
  let g := probeOppositeEquiv T _ (f ≫ joinLeftMappingComparison p q)
  have hg := congrArg (fun x ↦ (fatJoinRightCylinderEquiv _ _ T.op x).val)
    ((oppositeFatTests p q T).apply_symm_apply g)
  change (fatJoinRightCylinderEquiv _ _ T.op
    ((fatJoinRightCylinderEquiv _ _ T.op).symm
      (cylinderTestsOpposite p q T (joinMappingComparisonTargetHomEquiv p q T
        (f ≫ joinLeftMappingComparison p q))))).val =
    (fatJoinRightCylinderEquiv _ _ T.op g).val at hg
  rw [Equiv.apply_symm_apply, cylinderTestsOpposite_apply] at hg
  apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
  change SSet.opFunctor.map _ = SSet.opFunctor.map _
  apply (cancel_epi (reversedTestShape K L T).hom).1
  rw [hg, Functor.map_comp, joinLeftMappingCylinder_op, leftCylinderOppositeMap]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  change (fatJoinRightCylinderEquiv _ _ T.op
    (probeOppositeEquiv T _ (f ≫ SSet.opFunctor.map (joinRightMappingComparison _ _)))).val = _
  rw [probeOppositeEquiv_comp, fatJoinRightCylinderEquiv_comparison, ← leftProbeOpposite_apply]
  simp only [joinLeftMappingHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]

private theorem rightCylinderComparison_naturality
    {K' L' T U : SSet.{u}} (a : K ⟶ K') (b : L ⟶ L') (t : T ⟶ U) :
    Δ[1] ◁ ((a ⊗ₘ b) ⊗ₘ t) ≫ (rightCylinderIso K' L' U).hom ≫
        fatJoinCylinderComparison K' (L' ⊗ U) =
      (rightCylinderIso K L T).hom ≫ fatJoinCylinderComparison K (L ⊗ T) ≫
        simplicialJoinBifunctor.map (a ×ₘ (b ⊗ₘ t)) := by
  have h : Δ[1] ◁ ((a ⊗ₘ b) ⊗ₘ t) ≫ (rightCylinderIso K' L' U).hom =
      (rightCylinderIso K L T).hom ≫ (a ⊗ₘ (b ⊗ₘ t)) ▷ Δ[1] := rfl
  rw [reassoc_of% h, fatJoinCylinderComparison_naturality]

private theorem rightProbeJoin_inv_naturality
    {K' L' T U : SSet.{u}} (a : K ⟶ K') (b : L ⟶ L') (t : T ⟶ U) :
    simplicialJoinBifunctor.map (a ×ₘ (b ⊗ₘ t)) ≫ (rightProbeJoin K' L' U).inv =
      (rightProbeJoin K L T).inv ≫ simplicialJoinBifunctor.map (a ×ₘ (t ⊗ₘ b)) := by
  change simplicialJoinBifunctor.map (a ×ₘ (b ⊗ₘ t)) ≫
      simplicialJoinBifunctor.map (𝟙 K' ×ₘ (β_ U L').inv) =
    simplicialJoinBifunctor.map (𝟙 K ×ₘ (β_ T L).inv) ≫
      simplicialJoinBifunctor.map (a ×ₘ (t ⊗ₘ b))
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg simplicialJoinBifunctor.map
  apply Prod.hom_ext
  · exact (Category.comp_id a).trans (Category.id_comp a).symm
  · rfl

/-- The cylinder underlying the right comparison is natural in both diagrams
and in the parameter. -/
theorem joinRightMappingCylinder_naturality
    {K' L' T U : SSet.{u}} (a : K ⟶ K') (b : L ⟶ L') (t : T ⟶ U) :
    Δ[1] ◁ ((a ⊗ₘ b) ⊗ₘ t) ≫ joinRightMappingCylinder K' L' U =
      joinRightMappingCylinder K L T ≫ simplicialJoinBifunctor.map (a ×ₘ (t ⊗ₘ b)) := by
  simp only [joinRightMappingCylinder, fatJoinCylinder_comparison_assoc, Category.assoc]
  rw [reassoc_of% (rightCylinderComparison_naturality a b t), rightProbeJoin_inv_naturality]

private theorem reversedTestShape_inv_naturality
    {K' L' T U : SSet.{u}} (a : K ⟶ K') (b : L ⟶ L') (t : T ⟶ U) :
    SSet.opFunctor.map (Δ[1] ◁ ((a ⊗ₘ b) ⊗ₘ t)) ≫ (reversedTestShape K' L' U).inv =
      (reversedTestShape K L T).inv ≫
        Δ[1] ◁ ((SSet.opFunctor.map b ⊗ₘ SSet.opFunctor.map a) ⊗ₘ SSet.opFunctor.map t) := by
  have h : ((SSet.opFunctor.map b ⊗ₘ SSet.opFunctor.map a) ⊗ₘ SSet.opFunctor.map t) ≫
        (dualParameter K' L' U).hom =
      (dualParameter K L T).hom ≫ SSet.opFunctor.map ((a ⊗ₘ b) ⊗ₘ t) := rfl
  apply (cancel_mono (reversedTestShape K' L' U).hom).1
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hRev : Δ[1] ◁ ((SSet.opFunctor.map b ⊗ₘ SSet.opFunctor.map a) ⊗ₘ SSet.opFunctor.map t) ≫
        (reversedTestShape K' L' U).hom =
      (reversedTestShape K L T).hom ≫ SSet.opFunctor.map (Δ[1] ◁ ((a ⊗ₘ b) ⊗ₘ t)) := by
    change Δ[1] ◁ _ ≫ Δ[1] ◁ (dualParameter K' L' U).hom ≫ _ =
      (Δ[1] ◁ (dualParameter K L T).hom ≫ _) ≫ _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc,
      cylinderReverse_hom_natural, Category.assoc]
  rw [hRev, Iso.inv_hom_id_assoc]

private theorem reverseProbeJoin_naturality_all
    {K' L' T U : SSet.{u}} (a : K ⟶ K') (b : L ⟶ L') (t : T ⟶ U) :
    simplicialJoinBifunctor.map (SSet.opFunctor.map b ×ₘ
        (SSet.opFunctor.map a ⊗ₘ SSet.opFunctor.map t)) ≫ (reverseProbeJoin K' L' U).hom =
      (reverseProbeJoin K L T).hom ≫
        SSet.opFunctor.map (simplicialJoinBifunctor.map ((t ⊗ₘ a) ×ₘ b)) := by
  apply (cancel_mono (joinOppositeIso (U ⊗ K') L').hom).1
  simp only [reverseProbeJoin_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    joinOppositeIso_naturality, Iso.inv_hom_id_assoc, ← Functor.map_comp]
  apply congrArg simplicialJoinBifunctor.map
  apply Prod.hom_ext
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rfl

/-- The cylinder underlying the left comparison is natural in both diagrams
and in the parameter. -/
theorem joinLeftMappingCylinder_naturality
    {K' L' T U : SSet.{u}} (a : K ⟶ K') (b : L ⟶ L') (t : T ⟶ U) :
    Δ[1] ◁ ((a ⊗ₘ b) ⊗ₘ t) ≫ joinLeftMappingCylinder K' L' U =
      joinLeftMappingCylinder K L T ≫ simplicialJoinBifunctor.map ((t ⊗ₘ a) ×ₘ b) := by
  apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
  change SSet.opFunctor.map _ = SSet.opFunctor.map _
  simp only [Functor.map_comp, joinLeftMappingCylinder_op, leftCylinderOppositeMap,
    fatJoinCylinder_comparison_assoc, Category.assoc]
  rw [reassoc_of% (reversedTestShape_inv_naturality a b t),
    reassoc_of% (rightCylinderComparison_naturality
      (SSet.opFunctor.map b) (SSet.opFunctor.map a) (SSet.opFunctor.map t)),
    reverseProbeJoin_naturality_all]

/-- HTT Lemma 4.1.1.5. The two ordinary join mapping objects are Kan complexes
and have canonical simplicial homotopy equivalences to a common Kan complex. -/
theorem joinParameterMappingComparison [C.Quasicategory] :
    (joinLeftMapping p q).KanComplex ∧ (joinRightMapping p q).KanComplex ∧
    (joinMappingComparisonTarget p q).KanComplex ∧
    HasSimplicialHomotopyInverse (joinLeftMappingComparison p q) ∧
    HasSimplicialHomotopyInverse (joinRightMappingToCommon p q) :=
  ⟨kanComplex_joinLeftMapping p q, kanComplex_joinRightMapping p q,
    kanComplex_joinMappingComparisonTarget p q, hasSimplicialHomotopyInverse_joinLeftMappingComparison p q,
    hasSimplicialHomotopyInverse_joinRightMappingToCommon p q⟩

/-- A map from the left model to the right model can be obtained by following
the left comparison by a simplicial homotopy inverse of the right comparison. -/
theorem exists_joinParameterMappingHomotopyEquivalence [C.Quasicategory] :
    ∃ f : joinLeftMapping p q ⟶ joinRightMapping p q, HasSimplicialHomotopyInverse f := by
  open KanHomotopyCategory in
  let M : KanHomotopyCategory.{u} := ⟨_, kanComplex_joinLeftMapping p q⟩
  let N : KanHomotopyCategory.{u} := ⟨_, kanComplex_joinRightMapping p q⟩
  let A : KanHomotopyCategory.{u} := ⟨_, kanComplex_joinMappingComparisonTarget p q⟩
  obtain ⟨g, hg₁, hg₂⟩ := hasSimplicialHomotopyInverse_joinRightMappingToCommon p q
  let : IsIso (classOf (X := M) (Y := A) (joinLeftMappingComparison p q)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_joinLeftMappingComparison p q)
  let : IsIso (classOf (X := A) (Y := N) g) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 ⟨_, hg₂, hg₁⟩
  refine ⟨joinLeftMappingComparison p q ≫ g,
    (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := M) (Y := N) _).1 ?_⟩
  rw [classOf_comp (Y := A)]
  infer_instance

end

end HigherToposTheory
