/-
The cylinder reorder and endpoint calculation use the fat join comparison
in HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion.
-/
module

public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter5.CorepresentingCylinderFamily
public import HigherToposTheory.Chapter3.CartesianExponentials
import LeanFormalizations.Quasicategories.FixedSourceArrows

public section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed Limits Opposite SSet LeanFormalizations.Quasicategories
open scoped CategoryTheory.MonoidalCategory Simplicial

universe u

namespace HigherToposTheory.FunctorAccessibility

noncomputable section

variable {L C : SSet.{u}}

/-- The constant-diagram map into the actual functor simplicial set. -/
def constantDiagramMap (L C : SSet.{u}) : C ⟶ (ihom L).obj C :=
  curry (snd L C)

theorem constantDiagramMap_eval (s : L _⦋0⦌) :
    constantDiagramMap L C ≫ evalAtVertex s C = 𝟙 C := by
  rw [comp_evalAtVertex, constantDiagramMap, uncurry_curry]
  exact lift_snd _ _

variable (p : L ⟶ C)

private abbrev fixedSource := SSet.functionSpaceVertexEquiv L C p

/-- The strict pullback of source-fixed cylinders along the constant-diagram map. -/
abbrev constantDiagramUndercategory :=
  pullback (fixedSourceArrowsTarget (SSet.functionSpaceVertexEquiv L C p)) (constantDiagramMap L C)

private theorem uncurry_constantDiagramMap {T : SSet.{u}} (b : T ⟶ C) :
    uncurry (b ≫ constantDiagramMap L C) = snd L T ≫ b := by
  rw [constantDiagramMap, uncurry_natural_left, uncurry_curry, whiskerLeft_snd]

private theorem cylinderReorder_inl (T : SSet.{u}) :
    (SSet.ι₀ : L ⊗ T ⟶ _) ≫ (cylinderReorder L T).hom = L ◁ leftCylinderEndpoint 0 T := by
  rw [← ι₀_braiding_eq_leftCylinderEndpoint]
  exact cylinderReorder_endpoint L T 0

private theorem cylinderReorder_inr (T : SSet.{u}) :
    (SSet.ι₁ : L ⊗ T ⟶ _) ≫ (cylinderReorder L T).hom = L ◁ leftCylinderEndpoint 1 T := by
  rw [← ι₁_braiding_eq_leftCylinderEndpoint]
  exact cylinderReorder_endpoint L T 1

private abbrev fatProbe {T : SSet.{u}} (a : T ⟶ fatUndercategory p) :=
  fatUndercategoryHomEquiv p T a

private def cylinderProbe {T : SSet.{u}} (a : T ⟶ fatUndercategory p) :
    Δ[1] ⊗ T ⟶ (ihom L).obj C :=
  curry ((cylinderReorder L T).inv ≫ fatJoinCylinder L T ≫ (fatProbe p a).val)

private theorem cylinderProbe_source {T : SSet.{u}} (a : T ⟶ fatUndercategory p) :
    leftCylinderEndpoint 0 T ≫ cylinderProbe p a = SSet.const (fixedSource p) := by
  apply uncurry_injective
  rw [cylinderProbe, uncurry_natural_left, uncurry_curry, const_functionSpaceVertexEquiv_uncurry,
    ← cylinderReorder_inl, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
    ι₀_fatJoinCylinder, Category.assoc, (fatProbe p a).property]

private theorem cylinderProbe_target {T : SSet.{u}} (a : T ⟶ fatUndercategory p) :
    leftCylinderEndpoint 1 T ≫ cylinderProbe p a =
      (a ≫ fatUndercategoryProjection p) ≫ constantDiagramMap L C := by
  apply uncurry_injective
  rw [cylinderProbe, uncurry_natural_left, uncurry_curry, uncurry_constantDiagramMap,
    ← cylinderReorder_inr, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
    ι₁_fatJoinCylinder, Category.assoc, ← fatUndercategoryProjection_homEquiv]

private def toCylinder {T : SSet.{u}} (a : T ⟶ fatUndercategory p) :
    T ⟶ fixedSourceArrows (fixedSource p) :=
  (fixedSourceArrowsHomEquiv (fixedSource p)).symm ⟨cylinderProbe p a, cylinderProbe_source p a⟩

private theorem toCylinder_val {T : SSet.{u}} (a : T ⟶ fatUndercategory p) :
    (fixedSourceArrowsHomEquiv (fixedSource p) (toCylinder p a)).val = cylinderProbe p a :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

private def toConstantDiagramSlice {T : SSet.{u}} (a : T ⟶ fatUndercategory p) :
    T ⟶ constantDiagramUndercategory p :=
  pullback.lift (toCylinder p a) (a ≫ fatUndercategoryProjection p) (by
    rw [← fixedSourceArrowsHomEquiv_target, toCylinder_val, cylinderProbe_target])

private abbrev fromCylinder {T : SSet.{u}} (a : T ⟶ constantDiagramUndercategory p) :=
  fixedSourceArrowsHomEquiv (fixedSource p) (a ≫ pullback.fst _ _)

private theorem fromCylinder_target {T : SSet.{u}} (a : T ⟶ constantDiagramUndercategory p) :
    leftCylinderEndpoint 1 T ≫ (fromCylinder p a).val =
      (a ≫ pullback.snd _ _) ≫ constantDiagramMap L C := by
  rw [fromCylinder, fixedSourceArrowsHomEquiv_target, Category.assoc, pullback.condition, Category.assoc]

private def fromConstantDiagramSlice {T : SSet.{u}} (a : T ⟶ constantDiagramUndercategory p) :
    T ⟶ fatUndercategory p := by
  let g := fromCylinder p a
  let b := a ≫ pullback.snd _ _
  have h₀ : SSet.ι₀ ≫ (cylinderReorder L T).hom ≫ uncurry g.val = fst L T ≫ p := by
    rw [← Category.assoc, cylinderReorder_inl, ← uncurry_natural_left, g.property,
      const_functionSpaceVertexEquiv_uncurry]
  have h₁ : SSet.ι₁ ≫ (cylinderReorder L T).hom ≫ uncurry g.val = snd L T ≫ b := by
    rw [← Category.assoc, cylinderReorder_inr, ← uncurry_natural_left, fromCylinder_target,
      uncurry_constantDiagramMap]
  exact (fatUndercategoryHomEquiv p T).symm ⟨
    fatJoin.desc p ((cylinderReorder L T).hom ≫ uncurry g.val) b h₀ h₁, fatJoin.inl_desc _ _ _ _ _⟩

set_option backward.isDefEq.respectTransparency false in
private def probeEquiv (T : SSet.{u}) :
    (T ⟶ fatUndercategory p) ≃ (T ⟶ constantDiagramUndercategory p) where
  toFun := toConstantDiagramSlice p
  invFun := fromConstantDiagramSlice p
  left_inv a := by
    apply (fatUndercategoryHomEquiv p T).injective
    apply Subtype.ext
    simp only [fromConstantDiagramSlice, Equiv.apply_symm_apply]
    apply fatJoin.hom_ext
    · rw [fatJoin.inl_desc, (fatProbe p a).property]
    · rw [fatJoin.cylinder_desc]
      change (cylinderReorder L T).hom ≫ uncurry (fixedSourceArrowsHomEquiv (fixedSource p)
        (toConstantDiagramSlice p a ≫ pullback.fst _ _)).val = _
      rw [toConstantDiagramSlice, pullback.lift_fst, toCylinder_val, cylinderProbe,
        uncurry_curry, Iso.hom_inv_id_assoc]
    · rw [fatJoin.inr_desc, toConstantDiagramSlice, pullback.lift_snd,
        fatUndercategoryProjection_homEquiv]
  right_inv a := by
    apply pullback.hom_ext
    · rw [toConstantDiagramSlice, pullback.lift_fst]
      apply (fixedSourceArrowsHomEquiv (fixedSource p)).injective
      apply Subtype.ext
      rw [toCylinder_val, cylinderProbe, fatProbe, fromConstantDiagramSlice, Equiv.apply_symm_apply,
        fatJoin.cylinder_desc, Iso.inv_hom_id_assoc, curry_uncurry]
    · rw [toConstantDiagramSlice, pullback.lift_snd, fatUndercategoryProjection_homEquiv,
        fromConstantDiagramSlice, Equiv.apply_symm_apply, fatJoin.inr_desc]

set_option backward.isDefEq.respectTransparency false in
private theorem probeEquiv_naturality {A B : SSet.{u}} (f : A ⟶ B) (a : B ⟶ fatUndercategory p) :
    probeEquiv p A (f ≫ a) = f ≫ probeEquiv p B a := by
  apply pullback.hom_ext
  · simp only [probeEquiv, Equiv.coe_fn_mk, toConstantDiagramSlice, pullback.lift_fst,
      Category.assoc]
    apply (fixedSourceArrowsHomEquiv (fixedSource p)).injective
    apply Subtype.ext
    rw [toCylinder_val, fixedSourceArrowsHomEquiv_naturality, toCylinder_val, cylinderProbe,
      cylinderProbe, fatProbe, fatUndercategoryHomEquiv_naturality, fatJoin.cylinder_map_assoc,
      ← curry_natural_left]
    apply congrArg curry
    simp only [← Category.assoc, cylinderReorder_inv_naturality]
    rfl
  · simp only [probeEquiv, Equiv.coe_fn_mk, toConstantDiagramSlice, pullback.lift_snd,
      Category.assoc]

/-- The fat undercategory of a diagram is the pullback of the fixed-source
cylinder family along the constant-diagram map, over the original category. -/
def fatUndercategoryIsoConstantDiagramSlice :
    fatUndercategory p ≅ constantDiagramUndercategory p :=
  Yoneda.fullyFaithful.preimageIso
    (NatIso.ofComponents (fun T ↦ (probeEquiv p T.unop).toIso)
      (fun f ↦ by ext g; exact probeEquiv_naturality p f.unop g))

@[reassoc (attr := simp)]
theorem fatUndercategoryIsoConstantDiagramSlice_projection :
    (fatUndercategoryIsoConstantDiagramSlice p).hom ≫ pullback.snd _ _ =
      fatUndercategoryProjection p := by
  change toConstantDiagramSlice p (𝟙 _) ≫ pullback.snd _ _ = _
  rw [toConstantDiagramSlice, pullback.lift_snd, Category.id_comp]

end

end HigherToposTheory.FunctorAccessibility
