module

public import HigherToposTheory.Chapter4.CatInfinityMarkedModel
import all HigherToposTheory.Chapter4.CatInfinityMarkedModel
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import HigherToposTheory.Chapter3.SharpSimplicialCartesianModel
import all HigherToposTheory.Chapter3.SharpSimplicialCartesianModel
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter3.SharpSliceEnrichment
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

/-!
# Simplicial compatibility of the absolute marked model

The absolute sharp tensor, cotensor, and mapping spaces are identified
with the actual constructions over the terminal marked simplicial set.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.MonoidalClosed

universe u

namespace HigherToposTheory.CatInfinityMarkedModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MarkedSSet

local instance : EnrichedOrdinaryCategory SSet.{u} SharpEnrichment.{u} :=
  sharpEnrichedOrdinaryCategory

private abbrev PointSlice := MarkedSSetOver (Δ[0] : SSet.{u})
private abbrev toPoint := overPointFunctor.{u}

/-- Regard the sharp tensor as a bifunctor on absolute marked sets. -/
abbrev absoluteTensor : SharpEnrichment.{u} ⥤ SSet.{u} ⥤ SharpEnrichment.{u} :=
  (sharp.{u} ⋙ curriedTensor MarkedSSet.{u}).flip

/-- The absolute sharp cotensor is the marked exponential by the sharp parameter. -/
abbrev absoluteCotensor : (SSet.{u})ᵒᵖ ⥤ SharpEnrichment.{u} ⥤ SharpEnrichment.{u} :=
  sharp.{u}.op ⋙ MonoidalClosed.internalHom (C := MarkedSSet.{u})

private abbrev absoluteFamily (K : SSet.{u}) (X Y : MarkedSSet.{u}) :=
  sharpMapEquiv K X Y

private theorem absolutePointHom {X Y : MarkedSSet.{u}} (f : X ⟶ Y) :
    eHomEquiv SSet.{u} (C := SharpEnrichment.{u}) f =
      Functor.LaxMonoidal.ε markedCoreFunctor ≫
        markedCoreFunctor.map (eHomEquiv MarkedSSet.{u} f) := by
  apply (cancel_mono (markedCore ((ihom X).obj Y)).ι).1
  change (eHomEquiv MarkedSSet.{u} f).hom =
    (Functor.LaxMonoidal.ε markedCoreFunctor ≫ markedCoreMap (eHomEquiv MarkedSSet.{u} f)) ≫
      (markedCore ((ihom X).obj Y)).ι
  have h : markedCoreMap (eHomEquiv MarkedSSet.{u} f) ≫ (markedCore ((ihom X).obj Y)).ι =
      (markedCore (𝟙_ MarkedSSet.{u})).ι ≫ (eHomEquiv MarkedSSet.{u} f).hom :=
    markedCoreMap_ι _
  rw [Category.assoc, h, ← Category.assoc, core_unit_ι, Category.id_comp]

private theorem absoluteWhiskerLeft (X : MarkedSSet.{u}) {Y Z : MarkedSSet.{u}} (f : Y ⟶ Z) :
    eHomWhiskerLeft SSet.{u} (C := SharpEnrichment.{u}) X f =
      markedCoreMap ((ihom X).map f) := by
  let F := markedCoreFunctor.{u}
  let A := (ihom X).obj Y
  let t := eHomEquiv MarkedSSet.{u} f
  unfold eHomWhiskerLeft
  rw [absolutePointHom]
  change (ρ_ (F.obj A)).inv ≫ F.obj A ◁ (Functor.LaxMonoidal.ε F ≫ F.map t) ≫
      Functor.LaxMonoidal.μ F A _ ≫ F.map (MonoidalClosed.comp X Y Z) = F.map ((ihom X).map f)
  rw [MonoidalCategory.whiskerLeft_comp_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.LaxMonoidal.right_unitality_inv_assoc, ← F.map_comp, ← F.map_comp]
  exact congrArg F.map (MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft MarkedSSet.{u} X f)

private theorem absoluteWhiskerRight {X Y : MarkedSSet.{u}} (f : X ⟶ Y) (Z : MarkedSSet.{u}) :
    eHomWhiskerRight SSet.{u} (C := SharpEnrichment.{u}) f Z =
      markedCoreMap ((pre f).app Z) := by
  let F := markedCoreFunctor.{u}
  let A := (ihom Y).obj Z
  let t := eHomEquiv MarkedSSet.{u} f
  unfold eHomWhiskerRight
  rw [absolutePointHom]
  change (λ_ (F.obj A)).inv ≫ (Functor.LaxMonoidal.ε F ≫ F.map t) ▷ F.obj A ≫
      Functor.LaxMonoidal.μ F _ A ≫ F.map (MonoidalClosed.comp X Y Z) = F.map ((pre f).app Z)
  rw [comp_whiskerRight_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.left_unitality_inv_assoc, ← F.map_comp, ← F.map_comp]
  exact congrArg F.map (MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight MarkedSSet.{u} f Z)

private theorem absoluteFamily_parameter {J K : SSet.{u}} (a : J ⟶ K)
    (X Y : MarkedSSet.{u}) (g : K ⟶ (MarkedSSet.sharpMap X Y : SSet.{u})) :
    absoluteFamily J X Y (a ≫ g) = ((absoluteTensor.obj X).map a) ≫ absoluteFamily K X Y g := by
  let t := coreTranspose g
  change (β_ (sharp.obj J) X).hom ≫ uncurryHom (coreTranspose (a ≫ g)) =
    (sharp.map a ▷ X) ≫ (β_ (sharp.obj K) X).hom ≫ uncurryHom t
  rw [coreTranspose_comp, uncurryHom_comp]
  exact (BraidedCategory.braiding_naturality_left_assoc (sharp.map a) X _).symm

private theorem absoluteFamily_postcomp (K : SSet.{u}) (X : MarkedSSet.{u})
    {Y Z : MarkedSSet.{u}} (f : Y ⟶ Z) (g : K ⟶ (MarkedSSet.sharpMap X Y : SSet.{u})) :
    absoluteFamily K X Z (g ≫ eHomWhiskerLeft SSet.{u} (C := SharpEnrichment.{u}) X f) = absoluteFamily K X Y g ≫ f := by
  let t := coreTranspose g
  rw [absoluteWhiskerLeft]
  change (β_ (sharp.obj K) X).hom ≫ uncurryHom (coreTranspose (g ≫ markedCoreMap ((ihom X).map f))) =
    ((β_ (sharp.obj K) X).hom ≫ uncurryHom t) ≫ f
  rw [coreTranspose_map, Category.assoc]
  exact congrArg ((β_ (sharp.obj K) X).hom ≫ ·)
    (uncurry_natural_right t f)

private theorem absoluteFamily_precomp (K : SSet.{u}) {X Y : MarkedSSet.{u}}
    (f : X ⟶ Y) (Z : MarkedSSet.{u}) (g : K ⟶ (MarkedSSet.sharpMap Y Z : SSet.{u})) :
    absoluteFamily K X Z (g ≫ eHomWhiskerRight SSet.{u} (C := SharpEnrichment.{u}) f Z) =
      (absoluteTensor.map f).app K ≫ absoluteFamily K Y Z g := by
  let t := coreTranspose g
  rw [absoluteWhiskerRight]
  change (β_ (sharp.obj K) X).hom ≫ uncurryHom (coreTranspose (g ≫ markedCoreMap ((pre f).app Z))) =
    (sharp.obj K ◁ f) ≫ (β_ (sharp.obj K) Y).hom ≫ uncurryHom t
  rw [coreTranspose_map]
  change _ ≫ uncurry (t ≫ (pre f).app Z) = _
  rw [uncurry_pre_app]
  exact (BraidedCategory.braiding_naturality_right_assoc (sharp.obj K) f _).symm

private def tensorHomAdjunction (X : SharpEnrichment.{u}) :
    absoluteTensor.obj X ⊣ (eHomFunctor SSet.{u} SharpEnrichment.{u}).obj (op X) :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun K Y ↦ (absoluteFamily K X Y).symm
    homEquiv_naturality_left_symm := by
      intro K L Y f g
      exact absoluteFamily_parameter f X Y g
    homEquiv_naturality_right := by
      intro K Y Z g f
      change MarkedSSet.{u} at X Y Z
      change (absoluteFamily K X Z).symm (g ≫ f) =
        (absoluteFamily K X Y).symm g ≫ eHomWhiskerLeft SSet.{u} (C := SharpEnrichment.{u}) X f
      apply (absoluteFamily K X Z).injective
      rw [Equiv.apply_symm_apply, absoluteFamily_postcomp, Equiv.apply_symm_apply] }

@[simp]
private theorem tensorHomAdjunction_homEquiv (X Y : SharpEnrichment.{u}) (K : SSet.{u}) :
    (tensorHomAdjunction X).homEquiv K Y = (absoluteFamily K X Y).symm :=
  by rw [tensorHomAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- The parametrized tensor adjunction uses the original absolute sharp hom. -/
def absoluteTensorHomAdjunction :
    absoluteTensor.{u} ⊣₂ eHomFunctor SSet.{u} SharpEnrichment.{u} :=
  ParametrizedAdjunction.mk' tensorHomAdjunction (by
    intro X Y f K Z g
    simp only [tensorHomAdjunction_homEquiv]
    change MarkedSSet.{u} at X Y Z
    change (absoluteFamily K X Z).symm ((sharp.obj K ◁ f) ≫ g) =
      (absoluteFamily K Y Z).symm g ≫ eHomWhiskerRight SSet.{u} (C := SharpEnrichment.{u}) f Z
    apply (absoluteFamily K X Z).injective
    rw [Equiv.apply_symm_apply, absoluteFamily_precomp, Equiv.apply_symm_apply]
    rfl)

/-- The parametrized cotensor adjunction is the marked closed adjunction
restricted to the original sharp simplicial parameter. -/
def absoluteTensorCotensorAdjunction :
    absoluteTensor.{u}.flip ⊣₂ absoluteCotensor.{u} :=
  ParametrizedAdjunction.mk' (fun K ↦ by
    change tensorLeft (sharp.obj K) ⊣ ihom (sharp.obj K)
    exact ihom.adjunction _) (by
    intro J K a X Y f
    change MarkedSSet.{u} at X Y
    let g : sharp.obj K ⊗ X ⟶ Y := f
    change curry ((sharp.map a ▷ X) ≫ g) = curry g ≫ (pre (sharp.map a)).app Y
    exact (curry_pre_app (sharp.map a) g).symm)

private def pointMarkedMappingIso (X Y : PointSlice.{u}) :
    markedMapOver X Y ≅ (ihom X.left).obj Y.left := by
  let A := flatMapOver X Y
  let e : (A : SSet.{u}) ≅ ((ihom X.left).obj Y.left).obj :=
    Subcomplex.eqToIso (flatMapOver_eq_top_of_isTerminal stdSimplex.isTerminalObj₀ X Y) ≪≫
      Subcomplex.topIso _
  have he : e.hom = A.ι := rfl
  have h : e.inv ≫ A.ι = 𝟙 _ := he ▸ e.inv_hom_id
  refine ⟨comapHom _ _, ⟨e.inv, ?_⟩, ?_, ?_⟩
  · intro a ha
    change (a ≫ e.inv) ≫ A.ι ∈ ((ihom X.left).obj Y.left).marked
    rwa [Category.assoc, h, Category.comp_id]
  · apply MarkedSSet.hom_ext
    change A.ι ≫ e.inv = 𝟙 _
    rw [← he, e.hom_inv_id]
  · exact MarkedSSet.hom_ext h

/-- The pointed slice sharp hom agrees with the absolute sharp hom,
by the same maps of marked parameter families. -/
def pointSharpMappingIso (X Y : MarkedSSetOver (Δ[0] : SSet.{u})) :
    (sharpMapOver X Y : SSet.{u}) ≅ (MarkedSSet.sharpMap X.left Y.left : SSet.{u}) :=
  markedCoreFunctor.mapIso (pointMarkedMappingIso X Y)

theorem pointSharpMappingIso_family (K : SSet.{u}) (X Y : MarkedSSetOver (Δ[0] : SSet.{u}))
    (a : K ⟶ (sharpMapOver X Y : SSet.{u})) :
    sharpMapEquiv K X.left Y.left (a ≫ (pointSharpMappingIso X Y).hom) =
      (sharpMapOverEquiv K X Y a).val := by
  let t := coreTranspose a
  change (β_ (sharp.obj K) X.left).hom ≫ uncurryHom
    (coreTranspose (a ≫ markedCoreMap (pointMarkedMappingIso X Y).hom)) =
      (β_ (sharp.obj K) X.left).hom ≫ uncurryHom (t ≫ comapHom _ _) ≫ 𝟙 _
  rw [coreTranspose_map, Category.comp_id]
  rfl


private theorem uncurry_markedComp (X Y Z P : MarkedSSet.{u})
    (a : P ⟶ (ihom X).obj Y) (b : P ⟶ (ihom Y).obj Z) :
    uncurry (lift a b ≫ MonoidalClosed.comp X Y Z) =
      lift (uncurry a) (snd X P) ≫ uncurry b := by
  let A := (ihom X).obj Y
  let B := (ihom Y).obj Z
  have h : X ◁ lift a b ≫ (α_ X A B).inv = lift (X ◁ a) (snd X P ≫ b) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [A, B]
    · simp [A, B]
  rw [MonoidalClosed.comp_eq, uncurry_natural_left, uncurry_curry, MonoidalClosed.compTranspose_eq,
    ← Category.assoc, ← Category.assoc, h, Category.assoc, lift_whiskerRight_assoc]
  rw [uncurry_eq b, lift_whiskerLeft_assoc]
  rfl

private theorem absoluteFamily_comp (X Y Z : MarkedSSet.{u}) {K : SSet.{u}}
    (a : K ⟶ (MarkedSSet.sharpMap X Y : SSet.{u}))
    (b : K ⟶ (MarkedSSet.sharpMap Y Z : SSet.{u})) :
    absoluteFamily K X Z (lift a b ≫ eComp SSet.{u} (C := SharpEnrichment.{u}) X Y Z) =
      lift (fst (sharp.obj K) X) (absoluteFamily K X Y a) ≫ absoluteFamily K Y Z b := by
  let F := markedCoreFunctor.{u}
  have h : coreTranspose (lift a b ≫ eComp SSet.{u} (C := SharpEnrichment.{u}) X Y Z) =
      lift (coreTranspose a) (coreTranspose b) ≫ MonoidalClosed.comp X Y Z := by
    change coreTranspose (lift a b ≫ Functor.LaxMonoidal.μ F _ _ ≫
      markedCoreMap (MonoidalClosed.comp X Y Z)) = _
    rw [← Category.assoc, coreTranspose_map, coreTranspose_pair]
  let a' := coreTranspose a
  let b' := coreTranspose b
  change (β_ (sharp.obj K) X).hom ≫ uncurryHom
      (coreTranspose (lift a b ≫ eComp SSet.{u} (C := SharpEnrichment.{u}) X Y Z)) =
    lift (fst (sharp.obj K) X) ((β_ (sharp.obj K) X).hom ≫ uncurryHom a') ≫
      (β_ (sharp.obj K) Y).hom ≫ uncurryHom b'
  refine (congrArg (fun t : sharp.obj K ⟶ (ihom X).obj Z ↦
    (β_ (sharp.obj K) X).hom ≫ uncurryHom t) h).trans ?_
  change (β_ (sharp.obj K) X).hom ≫ uncurry
      (lift a' b' ≫ MonoidalClosed.comp X Y Z) =
    lift (fst (sharp.obj K) X) ((β_ (sharp.obj K) X).hom ≫ uncurry a') ≫
      (β_ (sharp.obj K) Y).hom ≫ uncurry b'
  rw [uncurry_markedComp, ← Category.assoc, ← Category.assoc, comp_lift, braiding_hom_snd]
  congr 1

/-- The identification over the point preserves the original sharp composition. -/
theorem pointSharpMappingIso_comp (X Y Z : MarkedSSetOver (Δ[0] : SSet.{u})) :
    ((pointSharpMappingIso X Y).hom ⊗ₘ (pointSharpMappingIso Y Z).hom) ≫
      eComp SSet.{u} (C := SharpEnrichment.{u}) X.left Y.left Z.left =
        sharpMapOverComp X Y Z ≫ (pointSharpMappingIso X Z).hom := by
  let A : SSet.{u} := sharpMapOver X Y
  let B : SSet.{u} := sharpMapOver Y Z
  let a := fst A B
  let b := snd A B
  have hp : (pointSharpMappingIso X Y).hom ⊗ₘ (pointSharpMappingIso Y Z).hom =
      lift (a ≫ (pointSharpMappingIso X Y).hom) (b ≫ (pointSharpMappingIso Y Z).hom) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [a, b, A, B]
  have hc : sharpMapOverComp X Y Z = lift a b ≫ sharpMapOverComp X Y Z := by
    rw [show lift a b = 𝟙 _ from lift_fst_snd, Category.id_comp]
  apply (absoluteFamily (A ⊗ B) X.left Z.left).injective
  rw [hp, absoluteFamily_comp, pointSharpMappingIso_family, pointSharpMappingIso_family,
    pointSharpMappingIso_family, hc, sharpMapOverEquiv_comp_families]

/-- The pointed slice cotensor has the ordinary marked exponential as its
underlying marked set. The isomorphism is the original first projection. -/
def pointSharpCotensorIso (K : SSet.{u}) (Y : MarkedSSetOver (Δ[0] : SSet.{u})) :
    (sharpCotensorOver K Y).left ≅ (ihom (sharp.obj K)).obj Y.left := by
  let P := sharp.obj (Δ[0] : SSet.{u})
  let H := ihom (sharp.obj K)
  let : H.IsRightAdjoint := (ihom.adjunction (sharp.obj K)).isRightAdjoint
  let h : IsTerminal (H.obj P) := isTerminalSharpPoint.isTerminalObj H
  let g : P ⟶ H.obj P := curry (snd (sharp.obj K) P)
  let e := isTerminalSharpPoint.uniqueUpToIso h
  have hg : g = e.hom := h.hom_ext _ _
  let : IsIso g := hg.symm ▸ e.isIso_hom
  exact asIso (pullback.fst (H.map Y.hom) g)

private theorem pointSharpCotensorIso_hom (K : SSet.{u}) (Y : PointSlice.{u}) :
    (pointSharpCotensorIso K Y).hom =
      pullback.fst ((ihom (sharp.obj K)).map Y.hom) (curry (snd (sharp.obj K) (sharp.obj Δ[0]))) :=
  rfl

private abbrev absoluteTensorUniversal (K : SSet.{u}) (X : MarkedSSet.{u}) :
    K ⟶ (MarkedSSet.sharpMap X (sharp.obj K ⊗ X) : SSet.{u}) :=
  (absoluteFamily K X (sharp.obj K ⊗ X)).symm (𝟙 _)

private theorem absoluteTensorHom_unit (K : SSet.{u}) (X : MarkedSSet.{u}) :
    (absoluteTensorHomAdjunction.adj X).unit.app K = absoluteTensorUniversal K X := by
  let T : MarkedSSet.{u} := sharp.obj K ⊗ X
  let a := tensorHomAdjunction X
  change a.unit.app K = _
  have h : a.unit.app K = a.homEquiv K T (𝟙 T) :=
    (a.homEquiv K T).symm.injective
      ((a.homEquiv_symm_unit K).trans (Equiv.symm_apply_apply _ _).symm)
  exact h.trans (congrArg (fun e ↦ e (𝟙 T)) (tensorHomAdjunction_homEquiv X T K))

private theorem pointTensorUniversal (K : SSet.{u}) (X : PointSlice.{u}) :
    sharpTensorUniversal K X ≫ (pointSharpMappingIso X (sharpTensor K X)).hom =
      absoluteTensorUniversal K X.left := by
  apply (absoluteFamily K X.left (sharp.obj K ⊗ X.left)).injective
  exact (pointSharpMappingIso_family K X (sharpTensor K X) (sharpTensorUniversal K X)).trans
    ((sharpTensorUniversal_family K X).trans (Equiv.apply_symm_apply _ _).symm)

set_option maxHeartbeats 360000 in
private theorem isIso_absoluteTensorComparison (K : SSet.{u}) (X Y : MarkedSSet.{u}) :
    IsIso (curry ((absoluteTensorUniversal K X ⊗ₘ
        𝟙 (MarkedSSet.sharpMap (sharp.obj K ⊗ X) Y : SSet.{u})) ≫
      eComp SSet.{u} (C := SharpEnrichment.{u}) X
        (MonoidalCategory.tensorObj (C := MarkedSSet.{u}) (sharp.obj K) X) Y)) := by
  let X₀ := toPoint.obj X
  let Y₀ := toPoint.obj Y
  let T₀ := sharpTensor K X₀
  let T : MarkedSSet.{u} := sharp.obj K ⊗ X
  let a := pointSharpMappingIso T₀ Y₀
  let b := pointSharpMappingIso X₀ Y₀
  let c := sharpTensorMappingIso K X₀ Y₀
  let e := a.symm ≪≫ c ≪≫ (ihom K).mapIso b
  let H : SSet.{u} := MarkedSSet.sharpMap T Y
  let U := absoluteTensorUniversal K X
  have hu : sharpTensorUniversal K X₀ ≫ (pointSharpMappingIso X₀ T₀).hom = U :=
    pointTensorUniversal K X₀
  have h : uncurry e.hom =
      (U ⊗ₘ 𝟙 H) ≫ eComp SSet.{u} (C := SharpEnrichment.{u}) X T Y := by
    change uncurry ((a.inv ≫ c.hom) ≫ (ihom K).map b.hom) = _
    rw [uncurry_natural_right, uncurry_natural_left]
    have hc : uncurry c.hom = lift (fst _ _ ≫ sharpTensorUniversal K X₀) (snd _ _) ≫
        sharpMapOverComp X₀ T₀ Y₀ := sharpTensorMappingIso_uncurry K X₀ Y₀
    rw [hc, ← Category.assoc (K ◁ a.inv), comp_lift, whiskerLeft_fst_assoc, whiskerLeft_snd,
      Category.assoc]
    have hComp : sharpMapOverComp X₀ T₀ Y₀ ≫ b.hom =
        ((pointSharpMappingIso X₀ T₀).hom ⊗ₘ a.hom) ≫
          eComp SSet.{u} (C := SharpEnrichment.{u}) X T Y :=
      (pointSharpMappingIso_comp X₀ T₀ Y₀).symm
    rw [hComp, ← Category.assoc, lift_map]
    have hFirst : (fst K H ≫ sharpTensorUniversal K X₀) ≫ (pointSharpMappingIso X₀ T₀).hom =
        fst K H ≫ U := (Category.assoc _ _ _).trans (congrArg (fst K H ≫ ·) hu)
    have hSecond : (snd K H ≫ a.inv) ≫ a.hom = snd K H :=
      by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hPair : lift ((fst K H ≫ sharpTensorUniversal K X₀) ≫ (pointSharpMappingIso X₀ T₀).hom)
        ((snd K H ≫ a.inv) ≫ a.hom) = U ⊗ₘ 𝟙 H := by
      rw [hFirst, hSecond]
      simpa only [Category.comp_id] using lift_fst_comp_snd_comp U (𝟙 H)
    exact congrArg (· ≫ eComp SSet.{u} (C := SharpEnrichment.{u}) X T Y) hPair
  have he := congrArg curry h
  rw [curry_uncurry] at he
  exact he ▸ e.isIso_hom

private abbrev absoluteCotensorValue (K : SSet.{u}) (Y : MarkedSSet.{u}) :=
  (ihom (sharp.obj K)).obj Y

private abbrev absoluteCotensorUniversal (K : SSet.{u}) (Y : MarkedSSet.{u}) :
    K ⟶ (MarkedSSet.sharpMap (absoluteCotensorValue K Y) Y : SSet.{u}) :=
  (absoluteFamily K (absoluteCotensorValue K Y) Y).symm ((ihom.ev (sharp.obj K)).app Y)

private theorem absoluteCotensor_evaluation (K : SSet.{u}) (Y : MarkedSSet.{u}) :
    absoluteTensorHomAdjunction.homEquiv
      ((absoluteTensorCotensorAdjunction.adj K).counit.app Y) =
        absoluteCotensorUniversal K Y := by
  change (tensorHomAdjunction (absoluteCotensorValue K Y)).homEquiv K Y
    ((ihom.ev (sharp.obj K)).app Y) = _
  rw [tensorHomAdjunction_homEquiv]
  rfl

private theorem pointCotensorUniversal (K : SSet.{u}) (Y : PointSlice.{u}) :
    sharpCotensorUniversal K Y ≫ (pointSharpMappingIso (sharpCotensorOver K Y) Y).hom =
      absoluteCotensorUniversal K Y.left ≫
        eHomWhiskerRight SSet.{u} (C := SharpEnrichment.{u}) (pointSharpCotensorIso K Y).hom Y.left := by
  let X := sharpCotensorOver K Y
  let d := pointSharpCotensorIso K Y
  apply (absoluteFamily K X.left Y.left).injective
  rw [pointSharpMappingIso_family, absoluteFamily_precomp, Equiv.apply_symm_apply]
  have h := sharpCotensorUniversal_family K Y
  change _ = (sharp.obj K ◁ d.hom) ≫ (ihom.ev (sharp.obj K)).app Y.left
  rw [← uncurry_eq d.hom, pointSharpCotensorIso_hom]
  exact h

private theorem absoluteWhiskerCancel (X Y Z T : SharpEnrichment.{u}) (d : Z ≅ T) :
    (eHomWhiskerLeft SSet.{u} X d.hom ⊗ₘ eHomWhiskerRight SSet.{u} d.inv Y) ≫
      eComp SSet.{u} X T Y = eComp SSet.{u} X Z Y := by
  rw [tensorHom_def']
  exact eHom_whisker_cancel SSet.{u} (X := X) (Y := Z) (Y₁ := T) (Z := Y) d

set_option maxHeartbeats 420000 in
private theorem isIso_absoluteCotensorComparison (K : SSet.{u}) (X Y : MarkedSSet.{u}) :
    IsIso (curry ((β_ K (MarkedSSet.sharpMap X (absoluteCotensorValue K Y) : SSet.{u})).hom ≫
      (MarkedSSet.sharpMap X (absoluteCotensorValue K Y) : SSet.{u}) ◁
        absoluteCotensorUniversal K Y ≫
      eComp SSet.{u} (C := SharpEnrichment.{u}) X (absoluteCotensorValue K Y) Y)) := by
  let X₀ := toPoint.obj X
  let Y₀ := toPoint.obj Y
  let Z₀ := sharpCotensorOver K Y₀
  let Z := absoluteCotensorValue K Y
  let d := pointSharpCotensorIso K Y₀
  let A : SSet.{u} := sharpMapOver X₀ Z₀
  let H₀ : SSet.{u} := MarkedSSet.sharpMap X Z₀.left
  let H : SSet.{u} := MarkedSSet.sharpMap X Z
  let U := absoluteCotensorUniversal K Y
  let p : H₀ ⟶ H := eHomWhiskerLeft SSet.{u} (C := SharpEnrichment.{u}) X d.hom
  let B₀ : SSet.{u} := MarkedSSet.sharpMap Z₀.left Y
  let B : SSet.{u} := MarkedSSet.sharpMap Z Y
  let q : B ⟶ B₀ := eHomWhiskerRight SSet.{u} (C := SharpEnrichment.{u}) d.hom Y
  let r : B₀ ⟶ B := eHomWhiskerRight SSet.{u} (C := SharpEnrichment.{u}) d.inv Y
  let a : A ≅ H := pointSharpMappingIso X₀ Z₀ ≪≫
    ((eHomFunctor SSet.{u} SharpEnrichment.{u}).obj
      (op (show SharpEnrichment.{u} from X))).mapIso d
  let b := pointSharpMappingIso X₀ Y₀
  let c := sharpCotensorMappingIso K X₀ Y₀
  let e := a.symm ≪≫ c ≪≫ (ihom K).mapIso b
  have ha : a.hom = (pointSharpMappingIso X₀ Z₀).hom ≫ p := rfl
  have hv : sharpCotensorUniversal K Y₀ ≫ (pointSharpMappingIso Z₀ Y₀).hom = U ≫ q :=
    pointCotensorUniversal K Y₀
  have hqr : q ≫ r = 𝟙 B := by
    change eHomWhiskerRight SSet.{u} (C := SharpEnrichment.{u}) d.hom Y ≫
      eHomWhiskerRight SSet.{u} (C := SharpEnrichment.{u}) d.inv Y = 𝟙 _
    rw [← eHomWhiskerRight_comp, Iso.inv_hom_id, eHomWhiskerRight_id]
  have hMiddle : (p ⊗ₘ r) ≫ eComp SSet.{u} (C := SharpEnrichment.{u}) X Z Y =
      eComp SSet.{u} (C := SharpEnrichment.{u}) X Z₀.left Y :=
    absoluteWhiskerCancel X Y Z₀.left Z d
  have hPair : (β_ K H).hom ≫ H ◁ U = lift (snd K H) (fst K H ≫ U) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h : uncurry e.hom =
      (β_ K H).hom ≫ H ◁ U ≫ eComp SSet.{u} (C := SharpEnrichment.{u}) X Z Y := by
    let : IsIso (K ◁ a.hom) := inferInstanceAs (IsIso ((tensorLeft K).map a.hom))
    apply (cancel_epi (K ◁ a.hom)).1
    have hLeft : (K ◁ a.hom) ≫ uncurry e.hom = uncurry c.hom ≫ b.hom := by
      change _ ≫ uncurry ((a.inv ≫ c.hom) ≫ (ihom K).map b.hom) = _
      rw [uncurry_natural_right, uncurry_natural_left]
      have hw : K ◁ a.hom ≫ K ◁ a.inv = 𝟙 _ := (tensorLeft K |>.mapIso a).hom_inv_id
      calc
        _ = ((K ◁ a.hom) ≫ (K ◁ a.inv)) ≫ (uncurry c.hom ≫ b.hom) := by
          simp only [Category.assoc]
        _ = _ := by rw [hw, Category.id_comp]
    have hPair' := congrArg (· ≫ eComp SSet.{u} (C := SharpEnrichment.{u}) X Z Y) hPair
    rw [Category.assoc] at hPair'
    rw [hLeft, hPair', ← Category.assoc (K ◁ a.hom), comp_lift, whiskerLeft_snd, whiskerLeft_fst_assoc]
    have hc : uncurry c.hom = lift (snd _ _) (fst _ _ ≫ sharpCotensorUniversal K Y₀) ≫
        sharpMapOverComp X₀ Z₀ Y₀ := sharpCotensorMappingIso_uncurry K X₀ Y₀
    have hComp : sharpMapOverComp X₀ Z₀ Y₀ ≫ b.hom =
        ((pointSharpMappingIso X₀ Z₀).hom ⊗ₘ (pointSharpMappingIso Z₀ Y₀).hom) ≫
          eComp SSet.{u} (C := SharpEnrichment.{u}) X Z₀.left Y :=
      (pointSharpMappingIso_comp X₀ Z₀ Y₀).symm
    rw [hc, Category.assoc, hComp, ← Category.assoc, lift_map, ← hMiddle, ← Category.assoc,
      lift_map, Category.assoc (snd K A), ← ha]
    have hParam : ((fst K A ≫ sharpCotensorUniversal K Y₀) ≫
        (pointSharpMappingIso Z₀ Y₀).hom) ≫ r = fst K A ≫ U := by
      have hvr : (sharpCotensorUniversal K Y₀ ≫ (pointSharpMappingIso Z₀ Y₀).hom) ≫ r = U :=
        (congrArg (· ≫ r) hv).trans ((Category.assoc _ _ _).trans (by rw [hqr, Category.comp_id]))
      calc
        _ = fst K A ≫ ((sharpCotensorUniversal K Y₀ ≫ (pointSharpMappingIso Z₀ Y₀).hom) ≫ r) := by
          simp only [Category.assoc]
        _ = _ := congrArg (fst K A ≫ ·) hvr
    rw [hParam]
  have he := congrArg curry h
  rw [curry_uncurry] at he
  exact he ▸ e.isIso_hom

/-- The tensor and cotensor data for the absolute sharp enrichment, with
universal maps induced by its actual enriched composition. -/
def absoluteSharpTensorCotensor : SimplicialTensorCotensor (C := SharpEnrichment.{u}) where
  tensor := absoluteTensor
  cotensor := absoluteCotensor
  tensorHom := absoluteTensorHomAdjunction
  tensorCotensor := absoluteTensorCotensorAdjunction
  isIso_tensor X Y K := by
    rw [absoluteTensorHom_unit]
    exact isIso_absoluteTensorComparison K X Y
  isIso_cotensor X Y K := by
    rw [absoluteCotensor_evaluation]
    exact isIso_absoluteCotensorComparison K X Y

/-- The original slice pushout square, after forgetting its point map. -/
@[expose] def absoluteTensorPushoutProduct {X Y : SharpEnrichment.{u}} {K L : SSet.{u}}
    (i : X ⟶ Y) (j : K ⟶ L) : absoluteTensor.PushoutObjObj i j := by
  let P := sharpTensorPushoutProduct j (overPointFunctor.map i)
  let Q : (sharp.{u} ⋙ curriedTensor MarkedSSet.{u}).PushoutObjObj j i :=
    { pt := P.pt.left
      inl := P.inl.left
      inr := P.inr.left
      isPushout := P.isPushout.map (Over.forget (sharp.obj (Δ[0] : SSet.{u})))
      ι := P.ι.left
      inl_ι := congrArg Over.Hom.left P.inl_ι
      inr_ι := congrArg Over.Hom.left P.inr_ι }
  exact Q.flip

theorem absoluteTensorPushoutProduct_ι {X Y : SharpEnrichment.{u}} {K L : SSet.{u}}
    (i : X ⟶ Y) (j : K ⟶ L) :
    (absoluteTensorPushoutProduct i j).ι = (sharpTensorPushoutProduct j (overPointFunctor.map i)).ι.left :=
  rfl

private def absolutePushoutProductIso {X Y : SharpEnrichment.{u}} {K L : SSet.{u}}
    [ModelCategory SharpEnrichment.{u}] (i : X ⟶ Y) (j : K ⟶ L) :
    Arrow.mk (Functor.PushoutObjObj.ofHasPushout absoluteTensor i j).ι ≅
      Arrow.mk (absoluteTensorPushoutProduct i j).ι := by
  let P := Functor.PushoutObjObj.ofHasPushout absoluteTensor i j
  let Q := absoluteTensorPushoutProduct i j
  let e := P.isPushout.isoIsPushout _ _ Q.isPushout
  have h : e.hom ≫ Q.ι = P.ι := by
    apply P.hom_ext <;> simp [e]
  exact Arrow.isoMk e (Iso.refl _) (by simpa only [Arrow.mk_hom, Iso.refl_hom, Category.comp_id] using h)

/-- The absolute sharp tensor satisfies the Kan pushout-product axiom for
the original cofibrations and weak equivalences. -/
theorem absoluteTensorPushoutProduct_axiom [ModelCategory SharpEnrichment.{u}]
    (hC : HomotopicalAlgebra.cofibrations SharpEnrichment.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences SharpEnrichment.{u} = absoluteCartesianEquivalences)
    {X Y : SharpEnrichment.{u}} {K L : SSet.{u}} (i : X ⟶ Y) (j : K ⟶ L)
    (hi : Cofibration i) (hj : Mono j) :
    Cofibration (Functor.PushoutObjObj.ofHasPushout absoluteTensor i j).ι ∧
      (WeakEquivalence i ∨ anodyneExtensions j →
        trivialCofibrations SharpEnrichment.{u} (Functor.PushoutObjObj.ofHasPushout absoluteTensor i j).ι) := by
  have hm : MarkedSSet.cofibrations (toPoint.map i).left := by
    change MarkedSSet.cofibrations i
    rw [← hC, ← cofibration_iff]
    exact hi
  obtain ⟨hMono, hEq⟩ := cartesian_sharpTensorPushoutProduct j (toPoint.map i) hm hj
  let P := absoluteTensorPushoutProduct i j
  let a := absolutePushoutProductIso i j
  have hP : HomotopicalAlgebra.cofibrations SharpEnrichment.{u} P.ι := by
    rw [hC, absoluteTensorPushoutProduct_ι]
    exact hMono
  refine ⟨(cofibration_iff _).2 (((HomotopicalAlgebra.cofibrations SharpEnrichment.{u}).arrow_mk_iso_iff a).2 hP),
    fun h ↦ ((trivialCofibrations SharpEnrichment.{u}).arrow_mk_iso_iff a).2 ⟨hP, ?_⟩⟩
  rw [hW]
  let eA : toPoint.obj P.pt ≅ (sharpTensorPushoutProduct j (toPoint.map i)).pt :=
    Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _)
  let eB : toPoint.obj ((absoluteTensor.obj Y).obj L) ≅ sharpTensor L (toPoint.obj Y) :=
    Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _)
  let b : Arrow.mk (toPoint.map P.ι) ≅ Arrow.mk (sharpTensorPushoutProduct j (toPoint.map i)).ι :=
    Arrow.isoMk eA eB (by
      apply Over.OverMorphism.ext
      change P.ι ≫ 𝟙 _ = 𝟙 _ ≫ (sharpTensorPushoutProduct j (toPoint.map i)).ι.left
      rw [Category.comp_id, Category.id_comp, absoluteTensorPushoutProduct_ι])
  change cartesianEquivalences _ (toPoint.map P.ι)
  let : (cartesianEquivalences (Δ[0] : SSet.{u})).RespectsIso :=
    respectsIso_of_isStableUnderComposition (fun _ _ f hf ↦
      haveI : IsIso f := hf
      isCartesianEquivalence_of_isIso f)
  apply ((cartesianEquivalences (Δ[0] : SSet.{u})).arrow_mk_iso_iff b).2
  apply hEq
  rcases h with hw | hj'
  · exact Or.inl (show absoluteCartesianEquivalences i from hW ▸ (weakEquivalence_iff _).1 hw)
  · exact Or.inr ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).1 hj').2

/-- The actual absolute marked model is compatible with its original sharp
simplicial enrichment. -/
theorem absoluteMarked_isSimplicialModelCategory [ModelCategory SharpEnrichment.{u}]
    (hC : HomotopicalAlgebra.cofibrations SharpEnrichment.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences SharpEnrichment.{u} = absoluteCartesianEquivalences) :
    IsSimplicialModelCategory.{u} SharpEnrichment.{u} := by
  refine ⟨absoluteSharpTensorCotensor, ?_, ?_⟩
  · intro X Y K L i j hi hj
    exact (absoluteTensorPushoutProduct_axiom hC hW i j hi hj).1
  · intro X Y K L i j hi hj h
    exact (absoluteTensorPushoutProduct_axiom hC hW i j hi hj).2 h

/-- The same small absolute marked simplicial model presents the original
Cat∞ in its fixed simplicial universe `u + 1`. Its generating classes
are small in the original universe. -/
theorem exists_absoluteSimplicialModelNerveIso :
    ∃ (M : ModelCategory MarkedSSet.{u}) (G : MorphismProperty MarkedSSet.{u}),
      letI : ModelCategory MarkedSSet.{u} := M
      letI : ModelCategory SharpEnrichment.{u} := M
      HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations ∧
      weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences ∧
      fibrations MarkedSSet.{u} = (MarkedSSet.cofibrations ⊓ absoluteCartesianEquivalences).rlp ∧
      (∀ X : MarkedSSet.{u}, IsFibrant X ↔ X.obj.Quasicategory ∧
        ∀ e : (Δ[1] : SSet.{u}) ⟶ X.obj,
          e ∈ X.marked ↔ Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct) ∧
      IsSimplicialModelCategory.{u} SharpEnrichment.{u} ∧
      IsLocallyPresentable.{u} MarkedSSet.{u} ∧
      IsSmall.{u} (cofibrationGenerators : MorphismProperty MarkedSSet.{u}) ∧
      IsSmall.{u} G ∧ cofibrationGenerators.rlp = trivialFibrations MarkedSSet.{u} ∧
      G.rlp = fibrations MarkedSSet.{u} ∧
      Nonempty (catInfinity.{u} ≅ simplicialNerveFunctor.obj simplicialModel.{u}) := by
  obtain ⟨M, hC, hW, hFib, hF, G, hGsmall, hG⟩ := exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory MarkedSSet.{u} := M
  let : ModelCategory SharpEnrichment.{u} := M
  have hI : cofibrationGenerators.rlp = trivialFibrations MarkedSSet.{u} := by
    rw [← rlp_weakSaturation, weakSaturation_cofibrationGenerators, ← hC, cofibrations_rlp]
  exact ⟨M, G, hC, hW, hFib, hF, absoluteMarked_isSimplicialModelCategory hC hW,
    MarkedSSet.isLocallyPresentable, markedCofibrationGenerators_small, hGsmall, hI, hG,
    ⟨nerveIso hC hF⟩⟩

end

end HigherToposTheory.CatInfinityMarkedModel
