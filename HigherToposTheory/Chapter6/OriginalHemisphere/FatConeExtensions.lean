module

import all HigherToposTheory.Chapter6.OriginalHemisphere.FatLimitCompositionWitness
import all HigherToposTheory.Chapter6.OriginalHemisphere.ConstantFatOverFiber
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import all LeanFormalizations.Quasicategories.TriangleSectionFamilies
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter2.LocallyCartesianCriterion
import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import all HigherToposTheory.Chapter1.SimplicialCones
import HigherToposTheory.Chapter4.FatJoinProduct
import HigherToposTheory.Chapter5.ArrowLimits
import LeanFormalizations.Quasicategories.CartesianCoherentSlicePath

/-! The witness of composition read from a literal extension of a fat cone. -/

open CategoryTheory Limits Opposite MorphismProperty MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev point := (Δ[0] : SSet.{u})
private abbrev edge := (Δ[1] : SSet.{u})

/-- The universal cylinder of the fat cone, with its terminal point factor removed. -/
def fatLeftConeCylinder (K : SSet.{u}) : K ⊗ edge ⟶ fatJoin point K :=
  (lift (SSet.stdSimplex.isTerminalObj₀.from K) (𝟙 K) ▷ edge) ≫ fatJoinCylinder point K

private theorem fatLeftConeCylinder_end_zero (K : SSet.{u}) :
    SSet.ι₀ ≫ fatLeftConeCylinder K =
      SSet.stdSimplex.isTerminalObj₀.from K ≫ fatJoinInl point K := by
  rw [fatLeftConeCylinder, SSet.ι₀_comp_assoc, ι₀_fatJoinCylinder, ← Category.assoc,
    CartesianMonoidalCategory.lift_fst]

private theorem fatLeftConeCylinder_end_one (K : SSet.{u}) :
    SSet.ι₁ ≫ fatLeftConeCylinder K = fatJoinInr point K := by
  rw [fatLeftConeCylinder, SSet.ι₁_comp_assoc, ι₁_fatJoinCylinder, ← Category.assoc,
    CartesianMonoidalCategory.lift_snd, Category.id_comp]

private abbrev witnessReorder (K T : SSet.{u}) :
    K ⊗ ((T ⊗ edge) ⊗ edge) ⟶ (T ⊗ (K ⊗ edge)) ⊗ edge :=
  (α_ K (T ⊗ edge) edge).inv ≫ ((α_ K T edge).inv ▷ edge) ≫
    (((β_ K T).hom ▷ edge) ▷ edge) ≫ ((α_ T K edge).hom ▷ edge)

private theorem witnessReorder_end (K T : SSet.{u}) (i : Fin 2) :
    (K ◁ lift (𝟙 (T ⊗ edge)) (SSet.const (stdSimplex.obj₀Equiv.symm i))) ≫
      witnessReorder K T =
      (α_ K T edge).inv ≫ ((β_ K T).hom ▷ edge) ≫ (α_ T K edge).hom ≫
        lift (𝟙 (T ⊗ (K ⊗ edge))) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
  rfl

/-- Uncurrying this map past the outer join inserts the fat cone cylinder
in the last factor and retains every simplex of the probe parameter. -/
private def fatConeExtensionShape (K T : SSet.{u}) :
    fatJoin T edge ⟶ (ihom K).obj (fatJoin T (fatJoin point K)) :=
  fatJoin.desc
    (curry (snd K T ≫ fatJoinInl T (fatJoin point K)))
    (curry (witnessReorder K T ≫
      ((𝟙 T ⊗ₘ fatLeftConeCylinder K) ▷ edge) ≫ fatJoinCylinder T (fatJoin point K)))
    (curry (fatLeftConeCylinder K ≫ fatJoinInr T (fatJoin point K)))
    (by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
        ← Category.assoc, show (K ◁ SSet.ι₀) ≫ witnessReorder K T = _ from witnessReorder_end K T 0]
      simp only [Category.assoc]
      change _ ≫ _ ≫ _ ≫ SSet.ι₀ ≫ _ = _
      rw [SSet.ι₀_comp_assoc, ι₀_fatJoinCylinder]
      rfl)
    (by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
        ← Category.assoc, show (K ◁ SSet.ι₁) ≫ witnessReorder K T = _ from witnessReorder_end K T 1]
      simp only [Category.assoc]
      change _ ≫ _ ≫ _ ≫ SSet.ι₁ ≫ _ = _
      rw [SSet.ι₁_comp_assoc, ι₁_fatJoinCylinder]
      rfl)

/-- Read an actual extension as a composition witness in the original chart. -/
def fatConeExtensionWitness {K T D : SSet.{u}}
    (e : fatJoin T (fatJoin point K) ⟶ D) : fatJoin T edge ⟶ (ihom K).obj D :=
  fatConeExtensionShape K T ≫ (ihom K).map e

/-- Its fixed short leg is the cylinder of the prescribed whole cone. -/
theorem fatConeExtensionWitness_cone {K T D : SSet.{u}}
    (e : fatJoin T (fatJoin point K) ⟶ D) :
    uncurry (fatJoinInr T edge ≫ fatConeExtensionWitness e) =
      fatLeftConeCylinder K ≫ fatJoinInr T (fatJoin point K) ≫ e := by
  rw [fatConeExtensionWitness, ← Category.assoc, uncurry_natural_right, fatConeExtensionShape,
    fatJoin.inr_desc, uncurry_curry, Category.assoc]

/-- The probe vertex of the witness is the specified probe on the left factor. -/
theorem fatConeExtensionWitness_probe {K T D : SSet.{u}}
    (e : fatJoin T (fatJoin point K) ⟶ D) :
    uncurry (fatJoinInl T edge ≫ fatConeExtensionWitness e) =
      snd K T ≫ fatJoinInl T (fatJoin point K) ≫ e := by
  rw [fatConeExtensionWitness, ← Category.assoc, uncurry_natural_right, fatConeExtensionShape,
    fatJoin.inl_desc, uncurry_curry, Category.assoc]

private abbrev witnessFaceReorder (K T : SSet.{u}) :
    K ⊗ (T ⊗ edge) ⟶ (T ⊗ K) ⊗ edge :=
  (α_ K T edge).inv ≫ ((β_ K T).hom ▷ edge)

/-- Restricting the witness to a vertex of the prescribed cone cylinder reads
the corresponding restriction of the very same extension. -/
theorem fatConeExtensionWitness_face {K T D : SSet.{u}}
    (e : fatJoin T (fatJoin point K) ⟶ D) (i : Fin 2) :
    uncurry (((lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm i))) ▷ edge) ≫
      fatJoinCylinder T edge ≫ fatConeExtensionWitness e) =
      witnessFaceReorder K T ≫
        ((𝟙 T ⊗ₘ (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
          fatLeftConeCylinder K)) ▷ edge) ≫ fatJoinCylinder T (fatJoin point K) ≫ e := by
  rw [uncurry_natural_left, fatConeExtensionWitness, ← Category.assoc (fatJoinCylinder T edge),
    uncurry_natural_right, fatConeExtensionShape, fatJoin.cylinder_desc,
    uncurry_curry]
  simp only [← Category.assoc]
  congr 1

/-- The apex short leg is the literal restriction of the extension to the apex,
pulled back across the terminal point projection. -/
theorem fatConeExtensionWitness_apex {K T D : SSet.{u}}
    (e : fatJoin T (fatJoin point K) ⟶ D) :
    uncurry (((lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) ▷ edge) ≫
      fatJoinCylinder T edge ≫ fatConeExtensionWitness e) =
      witnessFaceReorder K T ≫
        ((𝟙 T ⊗ₘ SSet.stdSimplex.isTerminalObj₀.from K) ▷ edge) ≫
          fatJoinCylinder T point ≫ fatJoin.map (𝟙 T) (fatJoinInl point K) ≫ e := by
  rw [fatConeExtensionWitness_face, show lift (𝟙 K)
    (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) = SSet.ι₀ from rfl,
    fatLeftConeCylinder_end_zero, fatJoin.cylinder_map_assoc]
  simp only [← Category.assoc, ← comp_whiskerRight, tensorHom_comp_tensorHom, Category.id_comp]

/-- The long leg is the literal restriction to the base shape. -/
theorem fatConeExtensionWitness_base {K T D : SSet.{u}}
    (e : fatJoin T (fatJoin point K) ⟶ D) :
    uncurry (((lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ▷ edge) ≫
      fatJoinCylinder T edge ≫ fatConeExtensionWitness e) =
      witnessFaceReorder K T ≫
        fatJoinCylinder T K ≫ fatJoin.map (𝟙 T) (fatJoinInr point K) ≫ e := by
  rw [fatConeExtensionWitness_face, show lift (𝟙 K)
    (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) = SSet.ι₁ from rfl,
    fatLeftConeCylinder_end_one, fatJoin.cylinder_map_assoc]

private abbrev witnessFace {T : SSet.{u}} (i : Fin 2) : T ⊗ edge ⟶ fatJoin T edge :=
  (lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ▷ edge) ≫ fatJoinCylinder T edge

private theorem witnessFace_zero {T : SSet.{u}} :
    witnessFace (T := T) 0 =
      (lift (𝟙 T) (SSet.stdSimplex.isTerminalObj₀.from T) ▷ edge) ≫
        fatJoinCylinder T point ≫ fatJoin.map (𝟙 T) firstVertex := by
  rw [fatJoin.cylinder_map, ← Category.assoc, ← comp_whiskerRight]
  rfl

/-- Equalities on the prescribed cone edge and the apex cylinder determine
the same restriction of the entire witness. The constant probe endpoint is
retained as a separate equality. -/
theorem fatLimitWitness_shortLegs {T Q : SSet.{u}} {f g : fatJoin T edge ⟶ Q}
    (hT : fatJoinInl T edge ≫ f = fatJoinInl T edge ≫ g)
    (he : fatJoinInr T edge ≫ f = fatJoinInr T edge ≫ g)
    (ha : witnessFace 0 ≫ f = witnessFace 0 ≫ g) :
    fatLimitCompositionInclusion T ≫ f = fatLimitCompositionInclusion T ≫ g := by
  apply pushout.hom_ext
  · simp only [fatLimitCompositionInclusion, fatJoinPushoutMap, pushout.inl_desc_assoc]
    apply fatJoin.hom_ext
    · simpa only [fatJoin.inl_map_assoc, Category.id_comp] using hT
    · let s := fst T point
      have hs : s ≫ lift (𝟙 T) (SSet.stdSimplex.isTerminalObj₀.from T) = 𝟙 (T ⊗ point) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [s]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      have h := congrArg (fun k ↦ (s ▷ edge) ≫ k) ha
      simpa only [witnessFace_zero, Category.assoc, ← comp_whiskerRight_assoc, hs,
        id_whiskerRight, Category.id_comp] using h
    · simpa only [fatJoin.inr_map_assoc] using congrArg (fun k ↦ firstVertex ≫ k) he
  · simp only [fatLimitCompositionInclusion, fatJoinPushoutMap, pushout.inr_desc_assoc]
    have hi := isIso_fatJoinInr_of_isInitial (initialIsInitial (C := SSet.{u})) edge
    apply (cancel_epi (fatJoinInr (⊥_ SSet.{u}) edge)).1
    simpa only [fatJoin.inr_map_assoc, Category.id_comp] using he

private abbrev witnessLongShape (T : SSet.{u}) : edge ⊗ T ⟶ fatJoin T edge :=
  (β_ edge T).hom ≫ witnessFace 1

@[reassoc]
private theorem witnessLongShape_zero (T : SSet.{u}) :
    leftCylinderEndpoint 0 T ≫ witnessLongShape T = fatJoinInl T edge := by
  rw [witnessLongShape, ← ι₀_braiding_eq_leftCylinderEndpoint,
    Category.assoc, SymmetricCategory.symmetry_assoc]
  rw [witnessFace, SSet.ι₀_comp_assoc, ι₀_fatJoinCylinder, ← Category.assoc,
    CartesianMonoidalCategory.lift_fst, Category.id_comp]

@[reassoc]
private theorem witnessLongShape_one (T : SSet.{u}) :
    leftCylinderEndpoint 1 T ≫ witnessLongShape T =
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : T ⟶ edge) ≫ fatJoinInr T edge := by
  rw [witnessLongShape, ← ι₁_braiding_eq_leftCylinderEndpoint,
    Category.assoc, SymmetricCategory.symmetry_assoc]
  rw [witnessFace, SSet.ι₁_comp_assoc, ι₁_fatJoinCylinder, ← Category.assoc,
    CartesianMonoidalCategory.lift_snd]

/-- The long leg of a witness, with its specified source and target. -/
def fatLimitWitnessLong {T Q : SSet.{u}} (w : fatJoin T edge ⟶ Q)
    {x y : Q _⦋0⦌} (hx : fatJoinInl T edge ≫ w = SSet.const x)
    (hy : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : point ⟶ edge) ≫ fatJoinInr T edge ≫ w =
      SSet.const y) :
    T ⟶ cylinderMappingFiber x y :=
  (cylinderMappingFiberHomEquiv x y).symm ⟨witnessLongShape T ≫ w,
    by rw [← Category.assoc, witnessLongShape_zero, hx],
    by rw [← Category.assoc, witnessLongShape_one, Category.assoc,
      ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from T), Category.assoc, hy, SSet.comp_const]⟩

theorem fatLimitWitnessLong_cylinder {T Q : SSet.{u}} (w : fatJoin T edge ⟶ Q)
    {x y : Q _⦋0⦌} (hx : fatJoinInl T edge ≫ w = SSet.const x)
    (hy : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : point ⟶ edge) ≫ fatJoinInr T edge ≫ w =
      SSet.const y) :
    (cylinderMappingFiberHomEquiv x y (fatLimitWitnessLong w hx hy)).val =
      witnessLongShape T ≫ w := by
  rw [fatLimitWitnessLong, Equiv.apply_symm_apply]

/-- Relative comparison of the two short legs preserves the endpoints of
the long cylinder throughout the homotopy. -/
theorem fatLimitWitnessLong_homotopy {T Q : SSet.{u}} [Q.Quasicategory]
    {f g : fatJoin T edge ⟶ Q} {x y : Q _⦋0⦌}
    (hf₀ : fatJoinInl T edge ≫ f = SSet.const x)
    (hg₀ : fatJoinInl T edge ≫ g = SSet.const x)
    (hf₁ : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : point ⟶ edge) ≫ fatJoinInr T edge ≫ f =
      SSet.const y)
    (hg₁ : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : point ⟶ edge) ≫ fatJoinInr T edge ≫ g =
      SSet.const y)
    (h : fatLimitCompositionInclusion T ≫ f = fatLimitCompositionInclusion T ≫ g) :
    Nonempty (SSet.Homotopy (fatLimitWitnessLong f hf₀ hf₁) (fatLimitWitnessLong g hg₀ hg₁)) := by
  let W := fatJoin T edge
  let I := coherentIso.{u}
  let j := fatLimitCompositionInclusion T
  let F₀ : point ⟶ (ihom W).obj Q := curry (fst W point ≫ f)
  let F₁ : point ⟶ (ihom W).obj Q := curry (fst W point ≫ g)
  have hh : F₀ ≫ (pre j).app Q = F₁ ≫ (pre j).app Q := by
    apply uncurry_injective
    simp only [F₀, F₁, uncurry_pre_app, uncurry_curry,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, j, h]
  obtain ⟨H, h₀, h₁, hH⟩ := exists_fatLimitCompositionWitnessComparison T Q F₀ F₁ hh
  let k : I ⟶ point ⊗ I := lift (SSet.stdSimplex.isTerminalObj₀.from I) (𝟙 _)
  let F := uncurry (k ≫ H)
  have hfix : (j ▷ I) ≫ F = fst _ I ≫ j ≫ f := by
    have hh' : k ≫ H ≫ (pre j).app Q = SSet.stdSimplex.isTerminalObj₀.from I ≫
        F₀ ≫ (pre j).app Q := by
      dsimp only [j]
      rw [hH, CartesianMonoidalCategory.lift_fst_assoc]
    change _ ≫ uncurry (k ≫ H) = _
    rw [← uncurry_pre_app, Category.assoc, hh', ← Category.assoc, uncurry_pre_app,
      uncurry_natural_left]
    dsimp only [F₀]
    rw [uncurry_curry, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
      CartesianMonoidalCategory.whiskerRight_fst_assoc]
  let l := fatJoinInl T edge
  let v : point ⟶ edge := SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
  let r := v ≫ fatJoinInr T edge
  have hleft : (l ▷ I) ≫ F = SSet.const x := by
    let l' := fatJoinInl T point ≫ pushout.inl
      (fatJoin.map (initial.to T) (𝟙 point)) (fatJoin.map (𝟙 (⊥_ SSet.{u})) firstVertex)
    have hl : l' ≫ j = l := by
      dsimp only [l', j, l]
      rw [Category.assoc, show pushout.inl _ _ ≫ fatLimitCompositionInclusion T =
        fatJoin.map (𝟙 T) firstVertex from pushout.inl_desc _ _ _, fatJoin.inl_map, Category.id_comp]
    rw [← hl, comp_whiskerRight, Category.assoc, hfix,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, ← Category.assoc _ j, hl, hf₀,
      SSet.comp_const]
  have hright : (r ▷ I) ≫ F = SSet.const y := by
    let r' := v ≫ fatJoinInr (⊥_ SSet.{u}) edge ≫ pushout.inr
        (fatJoin.map (initial.to T) (𝟙 point)) (fatJoin.map (𝟙 (⊥_ SSet.{u})) firstVertex)
    have hr : r' ≫ j = r := by
      dsimp only [r', j, r]
      rw [Category.assoc, Category.assoc, show pushout.inr _ _ ≫ fatLimitCompositionInclusion T =
        fatJoin.map (initial.to T) (𝟙 edge) from pushout.inr_desc _ _ _, fatJoin.inr_map, Category.id_comp]
    rw [← hr, comp_whiskerRight, Category.assoc, hfix,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, ← Category.assoc _ j, hr]
    dsimp only [r, v]
    rw [Category.assoc, hf₁, SSet.comp_const]
  let J : edge ⊗ (T ⊗ I) ⟶ W ⊗ I := (α_ edge T I).inv ≫ (witnessLongShape T ▷ I)
  have hz : leftCylinderEndpoint 0 (T ⊗ I) ≫ J ≫ F = SSet.const x := by
    change (leftCylinderEndpoint 0 T ▷ I) ≫ (witnessLongShape T ▷ I) ≫ F = _
    rw [← comp_whiskerRight_assoc, witnessLongShape_zero, hleft]
  have ho : leftCylinderEndpoint 1 (T ⊗ I) ≫ J ≫ F = SSet.const y := by
    change (leftCylinderEndpoint 1 T ▷ I) ≫ (witnessLongShape T ▷ I) ≫ F = _
    rw [← comp_whiskerRight_assoc, witnessLongShape_one,
      ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from T)]
    change (((SSet.stdSimplex.isTerminalObj₀.from T) ≫ r) ▷ I) ≫ F = _
    rw [comp_whiskerRight, Category.assoc, hright, SSet.comp_const]
  let G := (cylinderMappingFiberHomEquiv x y).symm ⟨J ≫ F, hz, ho⟩
  have endpoint (a : I _⦋0⦌) (w : fatJoin T edge ⟶ Q)
      (hw : lift (𝟙 point) (SSet.const a) ≫ H = curry (fst W point ≫ w))
      (hw₀ : fatJoinInl T edge ≫ w = SSet.const x)
      (hw₁ : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : point ⟶ edge) ≫ fatJoinInr T edge ≫ w =
        SSet.const y) :
      lift (𝟙 T) (SSet.const a) ≫ G = fatLimitWitnessLong w hw₀ hw₁ := by
    apply (cylinderMappingFiberHomEquiv x y).injective
    apply Subtype.ext
    rw [cylinderMappingFiberHomEquiv_naturality, fatLimitWitnessLong_cylinder]
    change _ ≫ (cylinderMappingFiberHomEquiv x y G).val = _
    rw [show (cylinderMappingFiberHomEquiv x y G).val = J ≫ F from
      congrArg Subtype.val ((cylinderMappingFiberHomEquiv x y).apply_symm_apply _)]
    have e : (edge ◁ lift (𝟙 T) (SSet.const a)) ≫ J =
        witnessLongShape T ≫ lift (𝟙 W) (SSet.const a) := by
      rfl
    rw [← Category.assoc, e, Category.assoc]
    have ee : lift (𝟙 W) (SSet.const a) ≫ F = w := by
      let q := SSet.stdSimplex.isTerminalObj₀.from W
      have hq : lift (𝟙 W) (SSet.const a) ≫ (W ◁ k) =
          lift (𝟙 W) q ≫ (W ◁ lift (𝟙 point) (SSet.const a)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · apply CartesianMonoidalCategory.hom_ext <;> simp [k, q, SSet.comp_const]
      dsimp only [F]
      rw [uncurry_natural_left, ← Category.assoc, hq, Category.assoc,
        ← uncurry_natural_left, hw, uncurry_curry, CartesianMonoidalCategory.lift_fst_assoc,
        Category.id_comp]
    rw [ee]
  exact ⟨homotopyOfCoherentCylinder G (endpoint _ f h₀ hf₀ hf₁) (endpoint _ g h₁ hg₀ hg₁)⟩

/-- Read the long cylinder of a witness between constant diagrams as a family
in the fixed-probe fiber of the original fat overcategory. -/
def fatLimitWitnessFamily {K T D : SSet.{u}} (w : fatJoin T edge ⟶ (ihom K).obj D)
    {x y : D _⦋0⦌}
    (hx : fatJoinInl T edge ≫ w =
      SSet.const (SSet.functionSpaceVertexEquiv K D (SSet.const x)))
    (hy : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : point ⟶ edge) ≫
      fatJoinInr T edge ≫ w = SSet.const (SSet.functionSpaceVertexEquiv K D (SSet.const y))) :
    T ⟶ fatOvercategoryFiber (SSet.const y : K ⟶ D) (SSet.const x) :=
  fatLimitWitnessLong w hx hy ≫ (constantDiagramMappingSpaceIso x y).hom ≫
    (constantFatOverFiberIso x y).inv

/-- On the actual fat fiber, the cylinder of the readout is the uncurried
long leg, after reordering the shape and probe variables. -/
theorem fatLimitWitnessFamily_eq_of_cylinder {K T D : SSet.{u}}
    (w : fatJoin T edge ⟶ (ihom K).obj D) {x y : D _⦋0⦌}
    (hx : fatJoinInl T edge ≫ w =
      SSet.const (SSet.functionSpaceVertexEquiv K D (SSet.const x)))
    (hy : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : point ⟶ edge) ≫
      fatJoinInr T edge ≫ w = SSet.const (SSet.functionSpaceVertexEquiv K D (SSet.const y)))
    (g : T ⟶ fatOvercategoryFiber (SSet.const y : K ⟶ D) (SSet.const x))
    (h : uncurry (witnessFace 1 ≫ w) =
      witnessFaceReorder K T ≫ fatJoinCylinder T K ≫
        (fatOvercategoryHomEquiv _ T (g ≫ pullback.fst _ _)).val) :
    fatLimitWitnessFamily w hx hy = g := by
  apply (cancel_mono (constantFatOverFiberIso x y).hom).1
  apply uncurry_injective
  apply (cylinderMappingFiberHomEquiv x y).injective
  apply Subtype.ext
  simp only [fatLimitWitnessFamily, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    constantDiagramMappingSpaceIso_cylinder, fatLimitWitnessLong_cylinder,
    constantFatOverFiberIso_cylinder]
  change _ ≫ uncurry ((β_ edge T).hom ≫ witnessFace 1 ≫ w) = _
  rw [uncurry_natural_left, h]
  rfl

theorem fatLimitWitnessFamily_homotopy {K T D : SSet.{u}} [D.Quasicategory]
    {f g : fatJoin T edge ⟶ (ihom K).obj D} {x y : D _⦋0⦌}
    (hf₀ : fatJoinInl T edge ≫ f =
      SSet.const (SSet.functionSpaceVertexEquiv K D (SSet.const x)))
    (hg₀ : fatJoinInl T edge ≫ g =
      SSet.const (SSet.functionSpaceVertexEquiv K D (SSet.const x)))
    (hf₁ : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : point ⟶ edge) ≫
      fatJoinInr T edge ≫ f = SSet.const (SSet.functionSpaceVertexEquiv K D (SSet.const y)))
    (hg₁ : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : point ⟶ edge) ≫
      fatJoinInr T edge ≫ g = SSet.const (SSet.functionSpaceVertexEquiv K D (SSet.const y)))
    (h : fatLimitCompositionInclusion T ≫ f = fatLimitCompositionInclusion T ≫ g) :
    Nonempty (SSet.Homotopy (fatLimitWitnessFamily f hf₀ hf₁) (fatLimitWitnessFamily g hg₀ hg₁)) := by
  let : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  obtain ⟨H⟩ := fatLimitWitnessLong_homotopy hf₀ hg₀ hf₁ hg₁ h
  exact KanHomotopyCategory.homotopy_postcomp H ((constantDiagramMappingSpaceIso x y).hom ≫
    (constantFatOverFiberIso x y).inv)

/-- The apex inclusion of the actual fat cone is left anodyne. This follows
by lifting along the first end of the fat cone cylinder and gluing the other
end to the base. -/
theorem leftAnodyneExtensions_fatLeftConeApex (K : SSet.{u}) :
    leftAnodyneExtensions (fatJoinInl point K) := by
  intro X Y q hq
  constructor
  intro a b sq
  let t := SSet.stdSimplex.isTerminalObj₀.from K
  have hι : leftAnodyneExtensions (SSet.ι₀ : K ⟶ K ⊗ edge) := by
    let e := (β_ point K) ≪≫
      (Iso.refl K ⊗ᵢ SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
        CartesianMonoidalCategory.isTerminalTensorUnit) ≪≫ (ρ_ K)
    have he : (SSet.ι₀ : K ⟶ K ⊗ edge) = e.inv ≫ (firstVertex ▷ K) ≫ (β_ edge K).hom := by
      apply CartesianMonoidalCategory.hom_ext
      · rfl
      · rfl
    rw [he]
    exact leftFibrations.llp.comp_mem _ _ (leftFibrations.llp.of_isIso _)
      (leftFibrations.llp.comp_mem _ _
        (leftAnodyneExtensions_whiskerRight (leftAnodyneExtensions_initialVertex 1) K)
        (leftFibrations.llp.of_isIso _))
  have hsq : CommSq (t ≫ a) (SSet.ι₀ : K ⟶ K ⊗ edge) q
      (fatLeftConeCylinder K ≫ b) := by
    constructor
    rw [Category.assoc, sq.w, ← Category.assoc SSet.ι₀, fatLeftConeCylinder_end_zero,
      Category.assoc]
  have hs := (hι q hq).sq_hasLift hsq
  let c := hsq.lift
  have hc₀ : SSet.ι₀ ≫ c = t ≫ a := hsq.fac_left
  have hc₁ : c ≫ q = fatLeftConeCylinder K ≫ b := hsq.fac_right
  have hglue : SSet.ι₀ ≫ (snd point K ▷ edge) ≫ c = fst point K ≫ a := by
    rw [SSet.ι₀_comp_assoc, hc₀, ← Category.assoc]
    exact congrArg (· ≫ a) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  let d := fatJoin.desc a ((snd point K ▷ edge) ≫ c) (SSet.ι₁ ≫ c) hglue
    (by rw [SSet.ι₁_comp_assoc])
  refine ⟨⟨⟨d, fatJoin.inl_desc _ _ _ _ _, ?_⟩⟩⟩
  apply fatJoin.hom_ext
  · rw [fatJoin.inl_desc_assoc, sq.w]
  · rw [fatJoin.cylinder_desc_assoc, Category.assoc, hc₁, fatLeftConeCylinder]
    simp only [Category.assoc, ← comp_whiskerRight_assoc]
    have hh : snd point K ≫ lift (SSet.stdSimplex.isTerminalObj₀.from K) (𝟙 K) =
        𝟙 (point ⊗ K) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [hh, id_whiskerRight, Category.id_comp]
  · rw [fatJoin.inr_desc_assoc, Category.assoc, hc₁, ← Category.assoc,
      fatLeftConeCylinder_end_one]

set_option maxHeartbeats 800000 in
/-- Restriction of the actual fat overcategory along a left-anodyne map of
diagrams is a trivial Kan fibration. -/
theorem rlp_fatOvercategoryRestrict_of_leftAnodyne {K L D : SSet.{u}} [D.Quasicategory]
    (i : K ⟶ L) [Mono i] (hi : leftAnodyneExtensions i) (p : L ⟶ D) :
    (monomorphisms SSet.{u}).rlp
      (fatOvercategoryChange (r := i ≫ p) p i (𝟙 D) (by rw [Category.comp_id])) := by
  let r := fatOvercategoryChange (r := i ≫ p) p i (𝟙 D) (by rw [Category.comp_id])
  intro A B j hj
  have : Mono j := hj
  constructor
  intro f g sq
  let a := (fatOvercategoryHomEquiv p A f).val
  let b := (fatOvercategoryHomEquiv (i ≫ p) B g).val
  have hr : f ≫ r = j ≫ g := sq.w
  have agree : fatJoin.map j (𝟙 K) ≫ b = fatJoin.map (𝟙 A) i ≫ a := by
    have e := congrArg (fun z ↦ (fatOvercategoryHomEquiv (i ≫ p) A z).val) hr
    rw [fatOvercategoryHomEquiv_naturality (i ≫ p) j g] at e
    dsimp only [r] at e
    rw [fatOvercategoryHomEquiv_change p i (𝟙 D) _ f, Category.comp_id] at e
    exact e.symm
  let v := fatJoinPushoutMap j i
  let d := pushout.desc b a agree
  let square : CommSq d v (terminal.from D) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have hh : square.HasLift :=
    (((quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance)
      v (categoricalAnodyneExtensions_fatJoinPushoutMap j i hi)).sq_hasLift square
  let e := square.lift
  have ea : fatJoin.map j (𝟙 L) ≫ e = a := by
    rw [← show pushout.inr _ _ ≫ v = fatJoin.map j (𝟙 L) from pushout.inr_desc _ _ _,
      Category.assoc, square.fac_left]
    exact pushout.inr_desc _ _ _
  have eb : fatJoin.map (𝟙 B) i ≫ e = b := by
    rw [← show pushout.inl _ _ ≫ v = fatJoin.map (𝟙 B) i from pushout.inl_desc _ _ _,
      Category.assoc, square.fac_left]
    exact pushout.inl_desc _ _ _
  have ep : fatJoinInr B L ≫ e = p := by
    have hjr := fatJoin.inr_map j (𝟙 L)
    rw [Category.id_comp] at hjr
    rw [← hjr, Category.assoc, ea]
    exact (fatOvercategoryHomEquiv p A f).property
  let m := (fatOvercategoryHomEquiv p B).symm ⟨e, ep⟩
  have em : (fatOvercategoryHomEquiv p B m).val = e := by
    dsimp only [m]
    rw [Equiv.apply_symm_apply]
  refine CommSq.HasLift.mk' ⟨m, ?_, ?_⟩
  · apply (fatOvercategoryHomEquiv p A).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_naturality, em, ea]
  · apply (fatOvercategoryHomEquiv (i ≫ p) B).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_change p i (𝟙 D) _ m, em, Category.comp_id, eb]

/-- A family of cones indexed by the left factor of the fat join also gives
a product cylinder of fat cones over the same constant base. -/
def fatConeFamilyProduct (K I : SSet.{u}) :
    fatJoin point K ⊗ I ⟶ fatJoin I K :=
  fatJoinTensorComparison point K I ≫ fatJoin.map (snd point I) (fst K I)

/-- Its restriction at a parameter vertex is the actual join restriction. -/
theorem fatConeFamilyProduct_at (K I : SSet.{u}) (v : I _⦋0⦌) :
    lift (𝟙 (fatJoin point K)) (SSet.const v) ≫ fatConeFamilyProduct K I =
      fatJoin.map (SSet.const v : point ⟶ I) (𝟙 K) := by
  rw [fatConeFamilyProduct, ← Category.assoc, fatJoinTensorComparison_atPoint,
    ← fatJoin.map_comp, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst]

/-- Over the diagram shape, the family forgets the cylinder parameter. -/
theorem fatConeFamilyProduct_base (K I : SSet.{u}) :
    (fatJoinInr point K ▷ I) ≫ fatConeFamilyProduct K I = fst K I ≫ fatJoinInr I K := by
  rw [fatConeFamilyProduct, fatJoinTensorComparison_inr_assoc, fatJoin.inr_map]

/-- Fiber restriction over a fixed probe, with its target diagram specified. -/
def fatOvercategoryFiberRestrictTo {K L D : SSet.{u}} (p : L ⟶ D) (i : K ⟶ L)
    (r : K ⟶ D) (h : i ≫ p = r) (x : point ⟶ D) :
    fatOvercategoryFiber p x ⟶ fatOvercategoryFiber r x :=
  kanPullbackMapOver (fatOvercategoryChange (r := r) p i (𝟙 D) (by rw [Category.comp_id, h]))
    ((fatOvercategoryChange_projection p i (𝟙 D) _).trans (Category.comp_id _)) x

abbrev fatOvercategoryFiberRestrict {K L D : SSet.{u}} (p : L ⟶ D) (i : K ⟶ L)
    (x : point ⟶ D) : fatOvercategoryFiber p x ⟶ fatOvercategoryFiber (i ≫ p) x :=
  fatOvercategoryFiberRestrictTo p i (i ≫ p) rfl x

/-- Successive restrictions agree with restriction along the composite. -/
theorem fatOvercategoryFiberRestrict_comp {K L M D : SSet.{u}}
    (p : M ⟶ D) (i : L ⟶ M) (j : K ⟶ L) (r : K ⟶ D)
    (h : j ≫ i ≫ p = r) (x : point ⟶ D) :
    fatOvercategoryFiberRestrict p i x ≫ fatOvercategoryFiberRestrictTo (i ≫ p) j r h x =
      fatOvercategoryFiberRestrictTo p (j ≫ i) r ((Category.assoc j i p).trans h) x := by
  have aux :
      fatOvercategoryChange (r := i ≫ p) p i (𝟙 D) (by rw [Category.comp_id]) ≫
        fatOvercategoryChange (r := r) (i ≫ p) j (𝟙 D) (by rw [Category.comp_id, h]) =
      fatOvercategoryChange (r := r) p (j ≫ i) (𝟙 D)
        (by rw [Category.comp_id, Category.assoc, h]) := by
    apply (fatOvercategoryHomEquiv r _).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_change, Category.comp_id, ← Category.id_comp
      (fatOvercategoryChange (r := i ≫ p) p i (𝟙 D) _), fatOvercategoryHomEquiv_change,
      Category.comp_id, ← Category.id_comp (fatOvercategoryChange (r := r) p (j ≫ i) (𝟙 D) _),
      fatOvercategoryHomEquiv_change, Category.comp_id, ← Category.assoc, ← fatJoin.map_comp,
      Category.id_comp]
  apply pullback.hom_ext
  · simp only [fatOvercategoryFiberRestrict, fatOvercategoryFiberRestrictTo, kanPullbackMapOver,
      Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, aux]
  · simp only [fatOvercategoryFiberRestrict, fatOvercategoryFiberRestrictTo, kanPullbackMapOver,
      Category.assoc, pullback.lift_snd]

theorem rlp_fatOvercategoryFiberRestrict_of_leftAnodyne {K L D : SSet.{u}} [D.Quasicategory]
    (i : K ⟶ L) [Mono i] (hi : leftAnodyneExtensions i) (p : L ⟶ D) (r : K ⟶ D)
    (h : i ≫ p = r) (x : point ⟶ D) :
    (monomorphisms SSet.{u}).rlp (fatOvercategoryFiberRestrictTo p i r h x) := by
  subst r
  let m := fatOvercategoryChange (r := i ≫ p) p i (𝟙 D) (by rw [Category.comp_id])
  exact (monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_vertexFiberMap _ _ m
      ((fatOvercategoryChange_projection p i (𝟙 D) _).trans (Category.comp_id _)) x)
    (rlp_fatOvercategoryRestrict_of_leftAnodyne i hi p)

private theorem leftAnodyne_coherentProductEndpoint (A : SSet.{u})
    (v : SSet.coherentIso.{u} _⦋0⦌)
    (hv : leftAnodyneExtensions (SSet.const v : point ⟶ SSet.coherentIso.{u})) :
    leftAnodyneExtensions (lift (𝟙 A) (SSet.const v)) := by
  let e := (β_ point A) ≪≫
    (Iso.refl A ⊗ᵢ SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
      CartesianMonoidalCategory.isTerminalTensorUnit) ≪≫ (ρ_ A)
  have he : lift (𝟙 A) (SSet.const v) = e.inv ≫
      ((SSet.const v : point ⟶ _) ▷ A) ≫ (β_ SSet.coherentIso A).hom := by
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  rw [he]
  exact leftFibrations.llp.comp_mem _ _ (leftFibrations.llp.of_isIso _)
    (leftFibrations.llp.comp_mem _ _ (leftAnodyneExtensions_whiskerRight hv A)
      (leftFibrations.llp.of_isIso _))

private theorem mono_shapeEndpoint (A : SSet.{u}) (v : SSet.coherentIso.{u} _⦋0⦌) :
    Mono (lift (𝟙 A) (SSet.const v)) :=
  ⟨fun _ _ h ↦ by simpa using congrArg (· ≫ fst A SSet.coherentIso) h⟩

private theorem fatOvercategoryFiberRestrict_square {K L M N D : SSet.{u}}
    (H : N ⟶ D) (i : K ⟶ L) (j : K ⟶ M) (k : L ⟶ N) (l : M ⟶ N)
    (e : i ≫ k = j ≫ l) (x : point ⟶ D) :
    fatOvercategoryFiberRestrict H k x ≫
      fatOvercategoryFiberRestrictTo (k ≫ H) i (j ≫ l ≫ H)
        ((Category.assoc i k H).symm.trans ((congrArg (· ≫ H) e).trans (Category.assoc j l H))) x =
      fatOvercategoryFiberRestrict H l x ≫ fatOvercategoryFiberRestrict (l ≫ H) j x := by
  rw [fatOvercategoryFiberRestrict_comp, fatOvercategoryFiberRestrict_comp]
  have aux (f g : K ⟶ N) (e : f = g) :
      fatOvercategoryFiberRestrictTo H f (g ≫ H) (congrArg (· ≫ H) e) x =
        fatOvercategoryFiberRestrictTo H g (g ≫ H) rfl x := by
    subst g
    rfl
  exact aux _ _ e

set_option maxHeartbeats 300000 in
private theorem fatOvercategoryFiberRestrict_isIso_at_endpoint
    {K L D : SSet.{u}} [D.Quasicategory] (i : K ⟶ L)
    (H : L ⊗ SSet.coherentIso.{u} ⟶ D) (x : point ⟶ D)
    (v : SSet.coherentIso.{u} _⦋0⦌)
    (hv : leftAnodyneExtensions (SSet.const v : point ⟶ SSet.coherentIso.{u})) :
    IsIso (toKanHomotopyCategory.map (fatOvercategoryFiberRestrict H (i ▷ SSet.coherentIso) x)) ↔
      IsIso (toKanHomotopyCategory.map
        (fatOvercategoryFiberRestrict (lift (𝟙 L) (SSet.const v) ≫ H) i x)) := by
  let I := SSet.coherentIso.{u}
  let k := lift (𝟙 K) (SSet.const v)
  let l := lift (𝟙 L) (SSet.const v)
  let R := fatOvercategoryFiberRestrict H (i ▷ I) x
  let S := fatOvercategoryFiberRestrict (l ≫ H) i x
  have : Mono k := mono_shapeEndpoint K v
  have : Mono l := mono_shapeEndpoint L v
  have hi : k ≫ (i ▷ I) = i ≫ l := rfl
  have hEq : k ≫ (i ▷ I) ≫ H = i ≫ l ≫ H :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) hi).trans (Category.assoc _ _ _))
  let A := fatOvercategoryFiberRestrictTo ((i ▷ I) ≫ H) k (i ≫ l ≫ H) hEq x
  let B := fatOvercategoryFiberRestrict H l x
  have hS : R ≫ A = B ≫ S := fatOvercategoryFiberRestrict_square H k i (i ▷ I) l hi x
  let : (fatOvercategoryFiber ((i ▷ I) ≫ H) x).KanComplex := kanComplex_fatOvercategoryFiber _ _
  let : (fatOvercategoryFiber (i ≫ l ≫ H) x).KanComplex := kanComplex_fatOvercategoryFiber _ _
  let : (fatOvercategoryFiber H x).KanComplex := kanComplex_fatOvercategoryFiber _ _
  let : (fatOvercategoryFiber (l ≫ H) x).KanComplex := kanComplex_fatOvercategoryFiber _ _
  have hA : IsIso (toKanHomotopyCategory.map A) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan A).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms A
        (rlp_fatOvercategoryFiberRestrict_of_leftAnodyne k
          (leftAnodyne_coherentProductEndpoint K v hv) _ _ hEq x))
  have hB : IsIso (toKanHomotopyCategory.map B) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan B).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms B
        (rlp_fatOvercategoryFiberRestrict_of_leftAnodyne l
          (leftAnodyne_coherentProductEndpoint L v hv) _ _ rfl x))
  have mapped := congrArg toKanHomotopyCategory.map hS
  simp only [CategoryTheory.Functor.map_comp] at mapped
  change IsIso (toKanHomotopyCategory.map R) ↔ IsIso (toKanHomotopyCategory.map S)
  exact (isIso_comp_right_iff (toKanHomotopyCategory.map R) (toKanHomotopyCategory.map A)).symm.trans
    ((Iff.of_eq (congrArg IsIso mapped)).trans
      (isIso_comp_left_iff (toKanHomotopyCategory.map B) (toKanHomotopyCategory.map S)))

/-- The homotopy class of the restriction at a fixed probe is invertible
at one end of the coherent cone homotopy exactly when it is invertible
at the other end. -/
theorem fatOvercategoryFiberRestrict_isIso_iff_of_coherentCylinder
    {K L D : SSet.{u}} [D.Quasicategory] (i : K ⟶ L)
    (H : L ⊗ SSet.coherentIso.{u} ⟶ D) (x : point ⟶ D) :
    IsIso (toKanHomotopyCategory.map
        (fatOvercategoryFiberRestrict (lift (𝟙 L) (SSet.const SSet.coherentIso.x₀) ≫ H) i x)) ↔
      IsIso (toKanHomotopyCategory.map
        (fatOvercategoryFiberRestrict (lift (𝟙 L) (SSet.const SSet.coherentIso.x₁) ≫ H) i x)) := by
  have hzero := fatOvercategoryFiberRestrict_isIso_at_endpoint i H x _
    (SSet.coherentIso.sourceInclusion_eq_const ▸ leftAnodyneExtensions_coherentSource)
  have hone := fatOvercategoryFiberRestrict_isIso_at_endpoint i H x _
    leftAnodyneExtensions_coherentTarget
  exact hzero.symm.trans hone


private theorem thinFiberRestrict_comp {A B L D : SSet.{u}}
    (q : L ⟶ D) (i : B ⟶ L) (j : A ⟶ B) (r : A ⟶ D)
    (h : j ≫ i ≫ q = r) (x : point ⟶ D) :
    simplicialOvercategoryFiberRestrict (p := q) i rfl x ≫
      simplicialOvercategoryFiberRestrict (p := i ≫ q) j h x =
      simplicialOvercategoryFiberRestrict (p := q) (j ≫ i) ((Category.assoc j i q).trans h) x := by
  apply pullback.hom_ext
  · simp only [Category.assoc, simplicialOvercategoryFiberRestrict_fst,
      simplicialOvercategoryFiberRestrict_fst_assoc]
    apply (simplicialOvercategoryHomEquiv r _).injective
    apply Subtype.ext
    rw [← Category.assoc, simplicialOvercategoryHomEquiv_restrict,
      simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_restrict,
      ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]
  · simp only [Category.assoc, simplicialOvercategoryFiberRestrict_snd]

set_option maxHeartbeats 500000 in
private theorem thinFatFiberRestrict_square {A B D : SSet.{u}}
    (p : B ⟶ D) (i : A ⟶ B) (r : A ⟶ D) (h : i ≫ p = r) (x : point ⟶ D) :
    fatOvercategoryFiberComparison p x ≫ fatOvercategoryFiberRestrictTo p i r h x =
      simplicialOvercategoryFiberRestrict i h x ≫ fatOvercategoryFiberComparison r x := by
  apply pullback.hom_ext
  · simp only [fatOvercategoryFiberRestrictTo, kanPullbackMapOver, Category.assoc,
      pullback.lift_fst, fatOvercategoryFiberComparison_fst_assoc, fatOvercategoryFiberComparison_fst,
      simplicialOvercategoryFiberRestrict_fst_assoc]
    apply (fatOvercategoryHomEquiv r _).injective
    apply Subtype.ext
    rw [← Category.assoc, fatOvercategoryHomEquiv_change, Category.comp_id,
      fatOvercategoryHomEquiv_comparison]
    let Z := simplicialOvercategoryFiber p x
    let u : Z ⟶ simplicialOvercategory p := pullback.fst _ _
    have h₁ := fatOvercategoryHomEquiv_comparison r (u ≫ simplicialOvercategoryRestrict i h)
    have h₂ := simplicialOvercategoryHomEquiv_restrict i h u
    change _ = (fatOvercategoryHomEquiv r Z
      (u ≫ simplicialOvercategoryRestrict i h ≫ fatOvercategoryComparison r)).val
    rw [← Category.assoc u, h₁, h₂]
    exact fatJoinComparison_naturality_assoc (𝟙 Z) i _
  · simp only [fatOvercategoryFiberRestrictTo, kanPullbackMapOver, Category.assoc, pullback.lift_snd,
      fatOvercategoryFiberComparison_snd, simplicialOvercategoryFiberRestrict_snd]

set_option maxHeartbeats 500000 in
/-- For a supplied thin cone, replacing the whole shape by the fat cone
preserves the extension fiber. Both sides restrict by trivial Kan
fibrations to the same apex. -/
theorem thinConeFiberRestrict_fatComparison_isIso {K D : SSet.{u}} [D.Quasicategory]
    (q : simplicialLeftCone K ⟶ D) (x : point ⟶ D) :
    IsIso (toKanHomotopyCategory.map
      (simplicialOvercategoryFiberRestrict (p := q) (fatJoinComparison point K) rfl x)) := by
  let f : fatJoin point K ⟶ simplicialLeftCone K := fatJoinComparison point K
  let a := fatJoinInl point K
  let b := simplicialJoinInl point K
  let s := simplicialOvercategoryFiberRestrict (p := q) f rfl x
  let a' := simplicialOvercategoryFiberRestrict (p := f ≫ q) a rfl x
  have hfa : a ≫ f = b := fatJoinInl_comparison point K
  have hq : b ≫ q = a ≫ f ≫ q :=
    (congrArg (· ≫ q) hfa.symm).trans (Category.assoc a f q)
  let b' := simplicialOvercategoryFiberRestrict (p := q) b hq x
  have ha := trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne a
    (leftAnodyneExtensions_fatLeftConeApex K) (f ≫ q) x
  have hb (r : point ⟶ D) (h : b ≫ q = r) :
      trivialKanFibrations (simplicialOvercategoryFiberRestrict (p := q) b h x) := by
    subst r
    exact trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne b
      (leftAnodyneExtensions_simplicialJoinInl_point K) q x
  have hcomp : s ≫ a' = b' := by
    have hc := thinFiberRestrict_comp q f a _ rfl x
    refine hc.trans ?_
    have aux (b : point ⟶ simplicialLeftCone K) (e : a ≫ f = b) :
        simplicialOvercategoryFiberRestrict (p := q) (a ≫ f) (Category.assoc a f q) x =
          simplicialOvercategoryFiberRestrict (p := q) b
            ((congrArg (· ≫ q) e.symm).trans (Category.assoc a f q)) x := by
      subst b
      rfl
    exact aux b hfa
  have hIso (L M : SSet.{u}) [L.KanComplex] [M.KanComplex] (u : L ⟶ M)
      (hu : trivialKanFibrations u) : IsIso (toKanHomotopyCategory.map u) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan u).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hu))
  let : (simplicialOvercategoryFiber (f ≫ q) x).KanComplex := kanComplex_simplicialOvercategoryFiber _ _
  let : (simplicialOvercategoryFiber (a ≫ f ≫ q) x).KanComplex := kanComplex_simplicialOvercategoryFiber _ _
  let : (simplicialOvercategoryFiber q x).KanComplex := kanComplex_simplicialOvercategoryFiber _ _
  have ha' := hIso _ _ a' ha
  have hb' := hIso _ _ b' (hb _ hq)
  have hsa : IsIso (toKanHomotopyCategory.map s ≫ toKanHomotopyCategory.map a') := by
    rw [← Functor.map_comp, hcomp]
    exact hb'
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map a')

set_option maxHeartbeats 600000 in
/-- Invertibility of the actual fat extension restriction for a thin cone
implies invertibility of the Book's ordinary thin restriction on the same
probe. The two comparisons commute with the base restriction. -/
theorem thinConeFiberRestrict_isIso_of_fat {K D : SSet.{u}} [D.Quasicategory]
    (q : simplicialLeftCone K ⟶ D) (x : point ⟶ D)
    (h : IsIso (toKanHomotopyCategory.map
      (fatOvercategoryFiberRestrict (fatJoinComparison point K ≫ q) (fatJoinInr point K) x))) :
    IsIso (toKanHomotopyCategory.map
      (simplicialOvercategoryFiberRestrict (p := q) (simplicialJoinInr point K) rfl x)) := by
  let f : fatJoin point K ⟶ simplicialLeftCone K := fatJoinComparison point K
  let j := fatJoinInr point K
  let i : K ⟶ simplicialLeftCone K := simplicialJoinInr point K
  let r := i ≫ q
  have e : j ≫ f = i := fatJoinInr_comparison point K
  have hEq : j ≫ f ≫ q = r :=
    (Category.assoc j f q).symm.trans (congrArg (· ≫ q) e)
  let R := fatOvercategoryFiberRestrictTo (f ≫ q) j r hEq x
  let S := simplicialOvercategoryFiberRestrict (p := q) i rfl x
  let T := simplicialOvercategoryFiberRestrict (p := q) f rfl x
  let C := fatOvercategoryFiberComparison (f ≫ q) x
  let E := fatOvercategoryFiberComparison r x
  have hR : IsIso (toKanHomotopyCategory.map R) := by
    have aux (r' : K ⟶ D) (h' : j ≫ f ≫ q = r') : IsIso (toKanHomotopyCategory.map
        (fatOvercategoryFiberRestrictTo (f ≫ q) j r' h' x)) := by
      subst r'
      exact h
    exact aux _ hEq
  have hT : IsIso (toKanHomotopyCategory.map T) := thinConeFiberRestrict_fatComparison_isIso q x
  let : (simplicialOvercategoryFiber (f ≫ q) x).KanComplex := kanComplex_simplicialOvercategoryFiber _ _
  let : (fatOvercategoryFiber (f ≫ q) x).KanComplex := kanComplex_fatOvercategoryFiber _ _
  let : (simplicialOvercategoryFiber r x).KanComplex := kanComplex_simplicialOvercategoryFiber _ _
  let : (fatOvercategoryFiber r x).KanComplex := kanComplex_fatOvercategoryFiber _ _
  have hC : IsIso (toKanHomotopyCategory.map C) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan C).2
      (hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison _ _)
  have hE : IsIso (toKanHomotopyCategory.map E) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan E).2
      (hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison _ _)
  have hcomm : T ≫ C ≫ R = S ≫ E := by
    unfold C R E
    rw [thinFatFiberRestrict_square, ← Category.assoc]
    dsimp only [T]
    rw [thinFiberRestrict_comp q f j r hEq x]
    congr 1
    have aux (i : K ⟶ simplicialLeftCone K) (e : j ≫ f = i) :
        simplicialOvercategoryFiberRestrict (p := q) (j ≫ f) (congrArg (· ≫ q) e) x =
          simplicialOvercategoryFiberRestrict (p := q) i rfl x := by
      subst i
      rfl
    exact aux i e
  have hmapped : IsIso (toKanHomotopyCategory.map S ≫ toKanHomotopyCategory.map E) := by
    rw [← Functor.map_comp, ← hcomm, Functor.map_comp, Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map E)

/-- The Book limit criterion applied to fat extension fibers of a thin cone. -/
theorem isLimitDiagram_of_fatConeFiberRestrict {K D : SSet.{u}} [D.Quasicategory]
    (q : simplicialLeftCone K ⟶ D)
    (h : ∀ x : point ⟶ D, IsIso (toKanHomotopyCategory.map
      (fatOvercategoryFiberRestrict (fatJoinComparison point K ≫ q) (fatJoinInr point K) x))) :
    IsLimitDiagram q := by
  let i : K ⟶ simplicialLeftCone K := simplicialJoinInr point K
  let b := i ≫ q
  let r := simplicialOvercategoryRestrict (p := q) i rfl
  apply (Chapter5.ArrowLimits.isLimitDiagram_iff_trivialKanFibrations_restrict
    (show simplicialJoin point K ⟶ D from q)).2
  change trivialKanFibrations r
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  have : Mono i := LeanFormalizations.Quasicategories.mono_inr _ _
  have hr : rightFibrations r := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryRestrict i rfl)
  have hproj : r ≫ simplicialOvercategoryProjection b = simplicialOvercategoryProjection q :=
    simplicialOvercategoryRestrict_projection i rfl
  apply rlp_monomorphisms_of_rightFibrations_of_rlp_vertexFiberMap _ _ r hproj hr
  intro x
  have : (simplicialOvercategoryFiber b x).KanComplex := kanComplex_simplicialOvercategoryFiber _ _
  have : (simplicialOvercategoryFiber q x).KanComplex := kanComplex_simplicialOvercategoryFiber _ _
  let s := simplicialOvercategoryFiberRestrict (p := q) i rfl x
  have hs : HasSimplicialHomotopyInverse s := (isIso_toKanHomotopyCategory_map_iff_of_kan s).1
    (thinConeFiberRestrict_isIso_of_fat q x (h x))
  have e : vertexFiberMap _ _ r hproj x = s := by
    apply pullback.hom_ext
    · rw [vertexFiberMap, pullback.lift_fst, simplicialOvercategoryFiberRestrict_fst]
    · rw [vertexFiberMap, pullback.lift_snd, simplicialOvercategoryFiberRestrict_snd]
  rw [e]
  exact rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse s
    (by
      rw [← e]
      exact rightFibrations.of_isPullback (isPullback_vertexFiberMap _ _ r hproj x) hr) hs

/-- The fat image of a supplied limiting cone is final over the prescribed
diagram, with the original cone point as its specified representative. -/
theorem isHFinal_fatConeOfLimit {K D : SSet.{u}} [D.Quasicategory]
    (b : K ⟶ D) (q : simplicialJoin point K ⟶ D) (hq : IsLimitDiagram q)
    (hbq : simplicialJoinInr point K ≫ q = b) :
    SimplicialMap.IsHFinal (SSet.yonedaEquiv ((fatOvercategoryHomEquiv b point).symm
      ⟨fatJoinComparison point K ≫ q, by
        rw [← Category.assoc, fatJoinInr_comparison, hbq]⟩)) := by
  let t := (simplicialOvercategoryHomEquiv b point).symm ⟨q, hbq⟩
  have ht : SimplicialMap.IsHFinal (SSet.yonedaEquiv t) := by
    let b' := simplicialJoinInr point K ≫ q
    have aux (b : K ⟶ D) (h : b' = b) :
        SimplicialMap.IsHFinal (SSet.yonedaEquiv
          ((simplicialOvercategoryHomEquiv b point).symm ⟨q, h⟩)) := by
      subst b
      let c := (simplicialOvercategoryVertexEquiv b').symm ⟨q, rfl⟩
      have hc : SimplicialMap.IsHFinal c := (isLimitDiagram_iff_isHFinal q).1 hq
      have e : c = SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv b' point).symm ⟨q, rfl⟩) := by
        apply (simplicialOvercategoryVertexEquiv b').injective
        apply Subtype.ext
        dsimp only [c]
        rw [Equiv.apply_symm_apply, simplicialOvercategoryVertexEquiv_apply_val,
          Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      exact e ▸ hc
    exact aux b hbq
  have hcmp : t ≫ fatOvercategoryComparison b = (fatOvercategoryHomEquiv b point).symm
      ⟨fatJoinComparison point K ≫ q, by rw [← Category.assoc, fatJoinInr_comparison, hbq]⟩ := by
    apply (fatOvercategoryHomEquiv b point).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_comparison, Equiv.apply_symm_apply]
    dsimp only [t]
    rw [Equiv.apply_symm_apply]
  rw [← hcmp, SSet.yonedaEquiv_comp]
  exact (isHFinal_fatOvercategoryComparison_iff b _).2 ht

/-- A fat cone coherently connected to the fat image of a limiting thin cone
is final in the actual fat overcategory. The join homotopy supplies the
specific endpoint identifications. -/
theorem isHFinal_of_fatConeHomotopy {K D : SSet.{u}} [D.Quasicategory]
    (b : K ⟶ D) (q : simplicialJoin point K ⟶ D) (hq : IsLimitDiagram q)
    (hbq : simplicialJoinInr point K ≫ q = b)
    (s : fatJoin point K ⟶ D) (hs : fatJoinInr point K ≫ s = b)
    (H : fatJoin SSet.coherentIso.{u} K ⟶ D)
    (hbH : fatJoinInr SSet.coherentIso K ≫ H = b)
    (h₀ : fatJoin.map (SSet.const SSet.coherentIso.x₀ : point ⟶ _) (𝟙 K) ≫ H =
      fatJoinComparison point K ≫ q)
    (h₁ : fatJoin.map (SSet.const SSet.coherentIso.x₁ : point ⟶ _) (𝟙 K) ≫ H = s) :
    SimplicialMap.IsHFinal (SSet.yonedaEquiv ((fatOvercategoryHomEquiv b point).symm ⟨s, hs⟩)) := by
  let t := (fatOvercategoryHomEquiv b point).symm
    ⟨fatJoinComparison point K ≫ q, by rw [← Category.assoc, fatJoinInr_comparison, hbq]⟩
  have ht' := isHFinal_fatConeOfLimit b q hq hbq
  let F := (fatOvercategoryHomEquiv b SSet.coherentIso).symm ⟨H, hbH⟩
  have hF : (fatOvercategoryHomEquiv b _ F).val = H := by
    dsimp only [F]
    rw [Equiv.apply_symm_apply]
  have e₀ : (SSet.const SSet.coherentIso.x₀ : point ⟶ _) ≫ F = t := by
    apply (fatOvercategoryHomEquiv b point).injective
    apply Subtype.ext
    dsimp only [t]
    rw [fatOvercategoryHomEquiv_naturality, hF, h₀, Equiv.apply_symm_apply]
  have e₁ : (SSet.const SSet.coherentIso.x₁ : point ⟶ _) ≫ F =
      (fatOvercategoryHomEquiv b point).symm ⟨s, hs⟩ := by
    apply (fatOvercategoryHomEquiv b point).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_naturality, hF, h₁, Equiv.apply_symm_apply]
  have v₀ := congrArg (SSet.yonedaEquiv (X := fatOvercategory b)) e₀
  have v₁ := congrArg (SSet.yonedaEquiv (X := fatOvercategory b)) e₁
  simp only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at v₀ v₁
  let : IsIso (SSet.HomotopyCategory.homMk SSet.coherentIso.hom.{u}) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨SSet.coherentIso.invStructHom⟩
  let e : SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) SSet.coherentIso.x₀) ≅
      SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) SSet.coherentIso.x₁) :=
    (SSet.mapHomotopyCategory F).mapIso (asIso (SSet.HomotopyCategory.homMk SSet.coherentIso.hom))
  have hf : SimplicialMap.IsHFinal (F.app (op ⦋0⦌) SSet.coherentIso.x₀) := v₀.symm ▸ ht'
  exact v₁ ▸ (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e).1 hf

/-- Two final fat cones over the same diagram are connected by an actual
coherent isomorphism over that diagram. -/
theorem exists_coherentComparison_of_finalFatCones {K D : SSet.{u}} [D.Quasicategory]
    (b : K ⟶ D) (q r : fatJoin point K ⟶ D)
    (hq : fatJoinInr point K ≫ q = b) (hr : fatJoinInr point K ≫ r = b)
    (fq : SimplicialMap.IsHFinal (SSet.yonedaEquiv ((fatOvercategoryHomEquiv b point).symm ⟨q, hq⟩)))
    (fr : SimplicialMap.IsHFinal (SSet.yonedaEquiv ((fatOvercategoryHomEquiv b point).symm ⟨r, hr⟩))) :
    ∃ H : fatJoin SSet.coherentIso.{u} K ⟶ D,
      fatJoinInr SSet.coherentIso K ≫ H = b ∧
      fatJoin.map (SSet.const SSet.coherentIso.x₀ : point ⟶ _) (𝟙 K) ≫ H = q ∧
      fatJoin.map (SSet.const SSet.coherentIso.x₁ : point ⟶ _) (𝟙 K) ≫ H = r := by
  let A := fatOvercategory b
  let Q := (fatOvercategoryHomEquiv b point).symm ⟨q, hq⟩
  let R := (fatOvercategoryHomEquiv b point).symm ⟨r, hr⟩
  let : A.Quasicategory := quasicategory_fatOvercategory b
  let e := fq.isTerminal_homotopyCategory.some.uniqueUpToIso fr.isTerminal_homotopyCategory.some
  obtain ⟨m, hm₀, hm₁⟩ := exists_coherentIso_of_isomorphic_vertices e
  refine ⟨(fatOvercategoryHomEquiv b _ m).val, (fatOvercategoryHomEquiv b _ m).property, ?_, ?_⟩
  · have h : (SSet.const SSet.coherentIso.x₀ : point ⟶ _) ≫ m = Q := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, hm₀]
    rw [← fatOvercategoryHomEquiv_naturality, h]
    dsimp only [Q]
    rw [Equiv.apply_symm_apply]
  · have h : (SSet.const SSet.coherentIso.x₁ : point ⟶ _) ≫ m = R := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, hm₁]
    rw [← fatOvercategoryHomEquiv_naturality, h]
    dsimp only [R]
    rw [Equiv.apply_symm_apply]

end

end HigherToposTheory
