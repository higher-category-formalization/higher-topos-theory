module

public import HigherToposTheory.Chapter7.HypercoverZeroTensor
public import HigherToposTheory.Chapter7.HypercoverAugmentation
import HigherToposTheory.Chapter1.SimplicialModelMappingComponents
import all HigherToposTheory.Chapter1.SimplicialModelCriterion
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import all HigherToposTheory.Chapter7.HypercoverZeroTensor

/-!
# The local Hom on original zero-tensor classes

The stage of the unpointed [DHI comparison](https://doi.org/10.1017/S0305004103007175),
Theorem 8.6(b) at `Δ[0]`, postcomposes with the original replacement map and
inverts restriction along the original augmentation. The target chart uses the local
model's localization on the tensor of the original representable.
-/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HypercoverZeroTensor

open LocalModelStructure HypercoverFiniteRefinement

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  {P U : Cᵒᵖ ⥤ SSet.{u}} {F G : Cᵒᵖ ⥤ SSet.{u}}

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false

/-- DHI classes of maps from the literal tensor with `Δ[0]`. -/
abbrev ZeroClasses (P F : Cᵒᵖ ⥤ SSet.{u}) :=
  π₀ (simplicialPresheafMappingSpace P (zeroCotensor F))

theorem zeroTensorClass_surjective (P F : Cᵒᵖ ⥤ SSet.{u}) :
    Function.Surjective (zeroTensorClass (P := P) (F := F)) :=
  π₀.mk_surjective.comp
    ((simplicialPresheafMappingVertexEquiv P (zeroCotensor F)).surjective.comp
      (zeroTensorTranspose P F).surjective)

/-- Restriction of classes along a map of the original presheaves. -/
abbrev restrict (p : U ⟶ P) (F : Cᵒᵖ ⥤ SSet.{u}) : ZeroClasses P F → ZeroClasses U F :=
  mapπ₀ (simplicialPresheafMappingPrecomp (zeroCotensor F) p)

theorem restrict_zeroTensorClass (p : U ⟶ P) (f : presheafTensor P Δ[0] ⟶ F) :
    restrict p F (zeroTensorClass f) =
      zeroTensorClass (presheafTensorMapLeft p Δ[0] ≫ f) := by
  let g := zeroTensorTranspose P F f
  have hg : zeroTensorTranspose U F (presheafTensorMapLeft p Δ[0] ≫ f) = p ≫ g :=
    (zeroTensorAdjunction (C := C)).homEquiv_naturality_left p f
  rw [restrict, zeroTensorClass, zeroTensorClass, mapπ₀_mk]
  rw [hg, simplicialPresheafMappingVertexEquiv_apply, simplicialPresheafMappingVertexEquiv_apply]
  apply congrArg (π₀.mk (X := simplicialPresheafMappingSpace U (zeroCotensor F)))
  change presheafTensorMapLeft p Δ[0] ≫ presheafTensorFst P Δ[0] ≫ g =
    presheafTensorFst U Δ[0] ≫ p ≫ g
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun t => t ≫ g) ((tensorZeroIso (C := C)).hom.naturality p)

/-- Postcomposition by the actual map of coefficients, in zero-tensor coordinates. -/
abbrev post (P : Cᵒᵖ ⥤ SSet.{u}) (η : F ⟶ G) : ZeroClasses P F → ZeroClasses P G :=
  mapπ₀ (simplicialPresheafMappingPostcomp P
    (((diagramCotensorBifunctor Cᵒᵖ).obj (op (Δ[0] : SSet.{u}))).map η))

theorem post_zeroTensorClass (η : F ⟶ G) (f : presheafTensor P Δ[0] ⟶ F) :
    post P η (zeroTensorClass f) = zeroTensorClass (f ≫ η) := by
  let g := zeroTensorTranspose P F f
  let k := ((diagramCotensorBifunctor Cᵒᵖ).obj (op (Δ[0] : SSet.{u}))).map η
  have hg : zeroTensorTranspose P G (f ≫ η) = g ≫ k :=
    (zeroTensorAdjunction (C := C)).homEquiv_naturality_right f η
  rw [post, zeroTensorClass, zeroTensorClass, mapπ₀_mk]
  rw [hg, simplicialPresheafMappingVertexEquiv_apply, simplicialPresheafMappingVertexEquiv_apply]
  apply congrArg (π₀.mk (X := simplicialPresheafMappingSpace P (zeroCotensor G)))
  change (presheafTensorFst P Δ[0] ≫ g) ≫ k = presheafTensorFst P Δ[0] ≫ g ≫ k
  exact Category.assoc _ _ _

private abbrev diagramTensors := diagramSimplicialTensorCotensor Cᵒᵖ
private theorem tensorHom_zero {P F : Cᵒᵖ ⥤ SSet.{u}} (x : (simplicialPresheafMappingSpace P F) _⦋0⦌) :
    ((diagramTensors (C := C)).tensorHom.adj P).homEquiv Δ[0] F x = SSet.yonedaEquiv.symm x := by
  apply SSet.yonedaEquiv.injective
  erw [Equiv.apply_symm_apply]

private theorem pointHomEquiv_projection (P : Cᵒᵖ ⥤ SSet.{u}) :
    (diagramTensors (C := C)).pointHomEquiv P P (presheafTensorFst P Δ[0]) = 𝟙 P := by
  apply (eHomEquiv SSet.{u}).injective
  rw [(diagramTensors (C := C)).pointHomEquiv_apply, eHomEquiv_id]
  change _ ≫ ((diagramTensors (C := C)).tensorHom.adj P).homEquiv Δ[0] P
    (presheafTensorFst P Δ[0]) = _
  erw [tensorHom_zero (P := P) (F := P) (presheafTensorFst P Δ[0])]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro v
  apply NatTrans.ext
  funext U
  ext m x
  rfl

private theorem tensorPointIso_hom (P : Cᵒᵖ ⥤ SSet.{u}) :
    ((diagramTensors (C := C)).tensorPointIso P).hom = presheafTensorFst P Δ[0] := by
  apply (cancel_epi ((diagramTensors (C := C)).tensorPointIso P).inv).1
  rw [Iso.inv_hom_id]
  change 𝟙 _ = (diagramTensors (C := C)).pointHomEquiv P _ (𝟙 _) ≫ presheafTensorFst P Δ[0]
  rw [← (diagramTensors (C := C)).pointHomEquiv_naturality_right, Category.id_comp, pointHomEquiv_projection]

private theorem mappingVertexEquiv_vertex [ModelCategory (Cᵒᵖ ⥤ SSet.{u})]
    {P F : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ F) :
    (diagramTensors (C := C)).mappingVertexEquiv P F (simplicialPresheafMappingVertexEquiv P F f) = f := by
  have h := (diagramTensors (C := C)).homEquiv_tensorPoint_of_mappingVertex P F
    (simplicialPresheafMappingVertexEquiv P F f)
  rw [tensorPointIso_hom] at h
  erw [tensorHom_zero] at h
  rw [simplicialPresheafMappingVertexEquiv_apply] at h
  apply (cancel_epi ((diagramTensors (C := C)).tensorPointIso P).hom).1
  rw [tensorPointIso_hom, simplicialPresheafMappingVertexEquiv_apply]
  exact SSet.yonedaEquiv.symm.injective h

variable (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : let := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : let := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)

private theorem zeroCotensor_fibrant (hG : let := M; IsFibrant G) :
    let := M; IsFibrant (zeroCotensor G) := by
  let := M
  let : IsFibrant G := hG
  let i : G ≅ zeroCotensor G := zeroCotensorIso.app G
  exact isFibrant_of_fibration i.inv

include hMcof hMw in
/-- Restriction along the original hypercover augmentation is bijective on classes
into the actual cotensor of a locally fibrant replacement. -/
theorem restrict_bijective {X : C} {p : U ⟶ representableSSet X} (hp : IsHypercover J p)
    (hG : let := M; IsFibrant G) : Function.Bijective (restrict p G) := by
  let := M
  let T := diagramSimplicialTensorCotensor Cᵒᵖ
  let : IsCofibrant U := isCofibrant_of_injectiveCofibrations Cᵒᵖ hMcof U
  let : IsCofibrant (representableSSet X) :=
    isCofibrant_of_injectiveCofibrations Cᵒᵖ hMcof _
  let : IsFibrant (zeroCotensor G) := zeroCotensor_fibrant M hG
  have hw : weakEquivalences _ p := by
    rw [hMw]
    exact hypercover_isLocalEquivalence J hp
  let : IsIso ((weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q.map p) :=
    Localization.inverts _ _ p hw
  have h := (isIso_derivedMappingInto_map_iff T (isModelCompatible_local J M hMcof hMw)
    (zeroCotensor G) p).1 inferInstance
  exact (isIso_iff_bijective (π₀Functor.map _)).1
    (simplicialGeometricWeakEquivalences_invertedBy_components _ h)

variable
  (dM : let := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u}))
    (fibrations (Cᵒᵖ ⥤ SSet.{u}))) (F : Cᵒᵖ ⥤ SSet.{u})

/-- Localized morphisms out of the original zero tensor into the given coefficient. -/
abbrev CoefficientZeroTarget (Y : Cᵒᵖ ⥤ SSet.{u}) :=
  letI := M
  let Q := (weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q
  Q.obj (presheafTensor Y (Δ[0] : SSet.{u})) ⟶ Q.obj F

include hMw in
/-- Localization inverts the unit of the supplied local replacement. -/
private theorem coefficientUnit_isIso : let := M
    IsIso ((weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q.map (coefficientUnit M dM F)) := by
  let := M
  exact Localization.inverts _ (weakEquivalences (Cᵒᵖ ⥤ SSet.{u})) _ (by
    rw [hMw]
    exact coefficientUnit_isLocalEquivalence M dM hMw F)

/-- The actual replacement coordinates in the local Hom. The zero-tensor projection
and its adjoint identify the source and the cotensor of the replacement, respectively. -/
def coefficientTargetChart (Y : Cᵒᵖ ⥤ SSet.{u}) :
    ZeroClasses Y (coefficientReplacement M dM F) ≃ CoefficientZeroTarget M F Y := by
  letI := M
  let Q := (weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q
  let R := coefficientReplacement M dM F
  let η := coefficientUnit M dM F
  let : IsCofibrant Y := isCofibrant_of_injectiveCofibrations Cᵒᵖ hMcof Y
  let : IsFibrant (zeroCotensor R) := zeroCotensor_fibrant M (coefficientReplacement_fibrant M dM F)
  let : IsIso (Q.map η) := coefficientUnit_isIso M hMw dM F
  let T := diagramSimplicialTensorCotensor Cᵒᵖ
  exact (T.mappingComponentsEquivHom (isModelCompatible_local J M hMcof hMw) Y _ Q).trans
    (Iso.homCongr (Q.mapIso (tensorZeroIsoApp Y)).symm
      ((Q.mapIso (zeroCotensorIso.app R)).symm ≪≫ (asIso (Q.map η)).symm))

/-- In localization, the chart on a strict tensor map cancels the original replacement unit. -/
private theorem coefficientTargetChart_zeroTensorClass (f : presheafTensor Y Δ[0] ⟶ coefficientReplacement M dM F) :
    let := M
    let Q := (weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q
    haveI := coefficientUnit_isIso M hMw dM F
    coefficientTargetChart M hMcof hMw dM F Y (zeroTensorClass f) =
      Q.map f ≫ inv (Q.map (coefficientUnit M dM F)) := by
  let := M
  let Q := (weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q
  let R := coefficientReplacement M dM F
  let i := tensorZeroIsoApp Y
  let e : R ≅ zeroCotensor R := zeroCotensorIso.app R
  let : IsIso (Q.map (coefficientUnit M dM F)) := coefficientUnit_isIso M hMw dM F
  have hf : i.hom ≫ i.inv ≫ f = f := Iso.hom_inv_id_assoc i f
  have ht : zeroTensorTranspose Y R f = (i.inv ≫ f) ≫ e.hom :=
    (congrArg (zeroTensorTranspose Y R) hf.symm).trans (transpose_zeroTensorFst (i.inv ≫ f))
  have h : i.hom ≫ zeroTensorTranspose Y R f ≫ e.inv = f := by
    rw [ht, Category.assoc, e.hom_inv_id, Category.comp_id, hf]
  dsimp only
  rw [coefficientTargetChart, zeroTensorClass, Equiv.trans_apply]
  erw [SimplicialTensorCotensor.mappingComponentsEquivHom_mk, mappingVertexEquiv_vertex]
  rw [Iso.homCongr_apply]
  change Q.map i.hom ≫ Q.map (zeroTensorTranspose Y R f) ≫
    Q.map e.inv ≫ inv (Q.map (coefficientUnit M dM F)) = _
  simp only [← Q.map_comp_assoc, h]
  rfl

variable (K : SSet.{u})
variable {X : C} {p : U ⟶ representableSSet X}

/-- The stage map sends the class of the actual tensor map to its local Hom.
It uses the inverse of restriction along the original augmentation after composing
with the same replacement unit. -/
def coefficientZeroStage (hp : IsHypercover J p) :
    ZeroClasses U F → CoefficientZeroTarget M F (representableSSet X) :=
  let h := restrict_bijective M hMcof hMw hp (coefficientReplacement_fibrant M dM F)
  fun c => coefficientTargetChart M hMcof hMw dM F _ <|
    (Equiv.ofBijective _ h).symm (post U (coefficientUnit M dM F) c)

/-- Pulling the stage map back along the original augmentation recovers
postcomposition with the original local replacement unit, on the original tensor. -/
theorem coefficientZeroStage_readback (hp : IsHypercover J p)
    (f : presheafTensor U Δ[0] ⟶ F) :
    restrict p (coefficientReplacement M dM F)
      ((coefficientTargetChart M hMcof hMw dM F (representableSSet X)).symm
        (coefficientZeroStage M hMcof hMw dM F hp (zeroTensorClass f))) =
      zeroTensorClass (f ≫ coefficientUnit M dM F) := by
  rw [coefficientZeroStage, Equiv.symm_apply_apply]
  exact ((Equiv.ofBijective _ (restrict_bijective M hMcof hMw hp
    (coefficientReplacement_fibrant M dM F))).apply_symm_apply _).trans (post_zeroTensorClass _ _)

/-- The stage map is compatible with each strict refinement over the original representable. -/
theorem coefficientZeroStage_refinement {W : Cᵒᵖ ⥤ SSet.{u}} {q : W ⟶ representableSSet X}
    (hp : IsHypercover J p) (hq : IsHypercover J q) (r : W ⟶ U) (hr : r ≫ p = q)
    (c : ZeroClasses U F) :
    coefficientZeroStage M hMcof hMw dM F hq (restrict r F c) =
      coefficientZeroStage M hMcof hMw dM F hp c := by
  obtain ⟨f, rfl⟩ := zeroTensorClass_surjective _ _ c
  let R := coefficientReplacement M dM F
  let E := coefficientTargetChart M hMcof hMw dM F (representableSSet X)
  apply E.symm.injective
  apply (restrict_bijective M hMcof hMw hq (coefficientReplacement_fibrant M dM F)).1
  rw [restrict_zeroTensorClass, coefficientZeroStage_readback]
  have hcomp (z : ZeroClasses (representableSSet X) R) :
      restrict q R z = restrict r R (restrict p R z) := by
    rw [← hr, restrict, simplicialPresheafMappingPrecomp_comp, mapπ₀_comp_apply]
  rw [hcomp, coefficientZeroStage_readback, restrict_zeroTensorClass, Category.assoc]

/-- Composing the stage value with the localized original tensor augmentation gives
the localization of the original strict tensor map. -/
theorem coefficientZeroStage_localized_map (hp : IsHypercover J p)
    (f : presheafTensor U Δ[0] ⟶ F) :
    let := M
    let Q := (weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q
    Q.map (presheafTensorMapLeft p Δ[0]) ≫
      coefficientZeroStage M hMcof hMw dM F hp (zeroTensorClass f) = Q.map f := by
  let := M
  let Q := (weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q
  let E := coefficientTargetChart M hMcof hMw dM F (representableSSet X)
  let η := coefficientUnit M dM F
  let : IsIso (Q.map η) := coefficientUnit_isIso M hMw dM F
  let z := coefficientZeroStage M hMcof hMw dM F hp (zeroTensorClass f)
  obtain ⟨g, hg⟩ := zeroTensorClass_surjective _ _ (E.symm z)
  have hz : z = Q.map g ≫ inv (Q.map η) := by
    calc
      z = E (zeroTensorClass g) := by rw [hg, E.apply_symm_apply]
      _ = _ := coefficientTargetChart_zeroTensorClass M hMcof hMw dM F g
  have he : zeroTensorClass (presheafTensorMapLeft p Δ[0] ≫ g) = zeroTensorClass (f ≫ η) := by
    rw [← restrict_zeroTensorClass, hg]
    exact coefficientZeroStage_readback M hMcof hMw dM F hp f
  change Q.map (presheafTensorMapLeft p Δ[0]) ≫ z = Q.map f
  calc
    _ = Q.map (presheafTensorMapLeft p Δ[0] ≫ g) ≫ inv (Q.map η) := by
      rw [hz, Q.map_comp, Category.assoc]
    _ = coefficientTargetChart M hMcof hMw dM F U (zeroTensorClass (presheafTensorMapLeft p Δ[0] ≫ g)) :=
      (coefficientTargetChart_zeroTensorClass M hMcof hMw dM F _).symm
    _ = Q.map (f ≫ η) ≫ inv (Q.map η) := (congrArg (coefficientTargetChart M hMcof hMw dM F U) he).trans
      (coefficientTargetChart_zeroTensorClass M hMcof hMw dM F _)
    _ = _ := by rw [Q.map_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Localized morphisms out of the original zero tensor into the original constant presheaf. -/
abbrev OriginalZeroTarget (Y : Cᵒᵖ ⥤ SSet.{u}) :=
  CoefficientZeroTarget M (originalCoefficient K) Y

include hMw in
/-- Localization inverts the original unit of the supplied local replacement. -/
theorem originalUnit_isIso : let := M
    IsIso ((weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q.map (originalUnit M dM K)) :=
  coefficientUnit_isIso M hMw dM (originalCoefficient K)

/-- The replacement chart for the original constant coefficient. -/
def targetChart (Y : Cᵒᵖ ⥤ SSet.{u}) :
    ZeroClasses Y (originalReplacement M dM K) ≃ OriginalZeroTarget M K Y :=
  coefficientTargetChart M hMcof hMw dM (originalCoefficient K) Y

/-- In localization, the chart on a strict tensor map cancels the original replacement unit. -/
theorem targetChart_zeroTensorClass (f : presheafTensor Y Δ[0] ⟶ originalReplacement M dM K) :
    let := M
    let Q := (weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q
    haveI := originalUnit_isIso M hMw dM K
    targetChart M hMcof hMw dM K Y (zeroTensorClass f) =
      Q.map f ≫ inv (Q.map (originalUnit M dM K)) :=
  coefficientTargetChart_zeroTensorClass M hMcof hMw dM (originalCoefficient K) f

/-- The stage map for the original constant coefficient. -/
def originalZeroStage (hp : IsHypercover J p) :
    ZeroClasses U (originalCoefficient K) → OriginalZeroTarget M K (representableSSet X) :=
  coefficientZeroStage M hMcof hMw dM (originalCoefficient K) hp

/-- The original augmentation reads back postcomposition by the replacement unit. -/
theorem originalZeroStage_readback (hp : IsHypercover J p)
    (f : presheafTensor U Δ[0] ⟶ originalCoefficient K) :
    restrict p (originalReplacement M dM K)
      ((targetChart M hMcof hMw dM K (representableSSet X)).symm
        (originalZeroStage M hMcof hMw dM K hp (zeroTensorClass f))) =
      zeroTensorClass (f ≫ originalUnit M dM K) :=
  coefficientZeroStage_readback M hMcof hMw dM (originalCoefficient K) hp f

/-- The stage map is compatible with strict refinement. -/
theorem originalZeroStage_refinement {W : Cᵒᵖ ⥤ SSet.{u}} {q : W ⟶ representableSSet X}
    (hp : IsHypercover J p) (hq : IsHypercover J q) (r : W ⟶ U) (hr : r ≫ p = q)
    (c : ZeroClasses U (originalCoefficient K)) :
    originalZeroStage M hMcof hMw dM K hq (restrict r (originalCoefficient K) c) =
      originalZeroStage M hMcof hMw dM K hp c :=
  coefficientZeroStage_refinement M hMcof hMw dM (originalCoefficient K) hp hq r hr c

/-- The localized original tensor augmentation recovers the localized strict map. -/
theorem originalZeroStage_localized_map (hp : IsHypercover J p)
    (f : presheafTensor U Δ[0] ⟶ originalCoefficient K) :
    let := M
    let Q := (weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q
    Q.map (presheafTensorMapLeft p Δ[0]) ≫
      originalZeroStage M hMcof hMw dM K hp (zeroTensorClass f) = Q.map f :=
  coefficientZeroStage_localized_map M hMcof hMw dM (originalCoefficient K) hp f

end

end HigherToposTheory.HypercoverZeroTensor
