module

public import HigherToposTheory.Chapter7.HypercoverMappingTransformations
public import HigherToposTheory.Chapter7.HypercoverAugmentation
public import HigherToposTheory.Chapter6.AdjunctionCounits
public import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import all HigherToposTheory.Chapter1.GeometricKanComparison
import LeanFormalizations.Quasicategories.KanQuillenCriterion
import all HigherToposTheory.Chapter6.LocalModelStructure.FibrantLocality
import all HigherToposTheory.Chapter6.AdjunctionCounits
public import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import HigherToposTheory.Chapter4.SpacesCompositionPrisms
import all HigherToposTheory.Chapter7.HypercoverMappingTransformations
import HigherToposTheory.Chapter7.CoveringNerveSheafCriterion

/-!
# The fixed localization cylinder for the original split hypercovers

The original constant coefficient maps into its chosen local fibrant replacement.
Precomposition by each original augmentation gives a pointwise equivalence into
that same local mapping diagram. Their coherent triangle defines the fixed
comparison cylinder on the completed split index.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HomotopicalAlgebra MorphismProperty LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.StrictHypercoverMapping

open LocalModelStructure

universe u

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

noncomputable section

variable {D : Type*} [Category D] [HasTerminal D] [ModelCategory D]

/-- Factor the unique map to the terminal object, functorially in the original object. -/
def toTerminalArrow : D ⥤ Arrow D where
  obj X := Arrow.mk (terminal.from X)
  map f := Arrow.homMk f (𝟙 _) (terminal.hom_ext _ _)
  map_id X := by ext <;> rfl
  map_comp f g := by ext <;> simp

variable (data : FunctorialFactorizationData (trivialCofibrations D) (fibrations D))

/-- The intermediate object of the functorial factorization of the terminal map. -/
def fibrantReplacement : D ⥤ D :=
  toTerminalArrow ⋙ data.Z

/-- The original trivial-cofibration unit of the functorial fibrant replacement. -/
def fibrantReplacementUnit : 𝟭 D ⟶ fibrantReplacement data where
  app X := data.i.app (toTerminalArrow.obj X)
  naturality _ _ f := data.i.naturality (toTerminalArrow.map f)

theorem fibrantReplacement_isFibrant (X : D) :
    IsFibrant ((fibrantReplacement data).obj X) := by
  rw [isFibrant_iff, fibration_iff]
  let a := toTerminalArrow.obj X
  have h : terminal.from ((fibrantReplacement data).obj X) = data.p.app a :=
    terminal.hom_ext _ _
  rw [h]
  exact data.hp a

theorem fibrantReplacementUnit_weakEquivalence (X : D) :
    WeakEquivalence ((fibrantReplacementUnit data).app X) :=
  (weakEquivalence_iff _).2 (data.hi (toTerminalArrow.obj X)).2

theorem fibrantReplacement_map_weakEquivalence {X Y : D}
    (f : X ⟶ Y) [WeakEquivalence f] :
    WeakEquivalence ((fibrantReplacement data).map f) := by
  have := fibrantReplacementUnit_weakEquivalence data X
  have := fibrantReplacementUnit_weakEquivalence data Y
  have h : (fibrantReplacementUnit data).app X ≫ (fibrantReplacement data).map f =
      f ≫ (fibrantReplacementUnit data).app Y :=
    ((fibrantReplacementUnit data).naturality f).symm
  exact weakEquivalence_of_precomp_of_fac h

end


section

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)


include hMcof hMw in
/-- The original simplicial mapping spaces into a locally fibrant coefficient. -/
theorem mappingPrecomp_of_localEquivalence {U V G : Cᵒᵖ ⥤ SSet.{u}}
    (hG : letI := M; IsFibrant G) {p : U ⟶ V} (hp : IsLocalEquivalence J p) :
    (simplicialPresheafMappingSpace U G).KanComplex ∧
    (simplicialPresheafMappingSpace V G).KanComplex ∧
    simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp G p) := by
  let := M
  let T := diagramSimplicialTensorCotensor Cᵒᵖ
  have hT : T.IsModelCompatible := isModelCompatible_local J M hMcof hMw
  have : IsCofibrant U := isCofibrant_of_injectiveCofibrations Cᵒᵖ hMcof U
  have : IsCofibrant V := isCofibrant_of_injectiveCofibrations Cᵒᵖ hMcof V
  have : IsFibrant G := hG
  have hw : weakEquivalences _ p := by rw [hMw]; exact hp
  have : IsIso ((weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q.map p) :=
    Localization.inverts _ _ p hw
  refine ⟨IsSimplicialModelCategory.kanComplex_eHom ⟨T, hT⟩ U G,
    IsSimplicialModelCategory.kanComplex_eHom ⟨T, hT⟩ V G, ?_⟩
  exact (isIso_derivedMappingInto_map_iff T hT G p).1 inferInstance


end

end HigherToposTheory.StrictHypercoverMapping

namespace HigherToposTheory.HoyoisLocalizedComparison

open HypercoverIndex CoherentHypercoverIndex HypercoverExInfinity
open LocalModelStructure HypercoverFiniteRefinement StrictHypercoverMapping

universe u

attribute [local instance] kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section LocalCoefficient

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

/-- The strict constant simplicial presheaf in Hoyois §5. -/
abbrev constantCoefficient (K : SSet.{u}) : Cᵒᵖ ⥤ SSet.{u} :=
  (Functor.const Cᵒᵖ).obj K

variable (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (replacement : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u}))
    (fibrations (Cᵒᵖ ⥤ SSet.{u})))

/-- Use a single functorial local fibrant replacement on the original constant presheaf. -/
abbrev localCoefficient (K : SSet.{u}) : Cᵒᵖ ⥤ SSet.{u} :=
  let := M
  (fibrantReplacement replacement).obj (constantCoefficient K)

/-- The actual replacement unit of the original coefficient. -/
abbrev coefficientUnit (K : SSet.{u}) :
    constantCoefficient K ⟶ localCoefficient M replacement K :=
  let := M
  (fibrantReplacementUnit replacement).app (constantCoefficient K)

theorem coefficientUnit_naturality {K L : SSet.{u}} (f : K ⟶ L) :
    let := M
    (Functor.const Cᵒᵖ).map f ≫ coefficientUnit M replacement L =
      coefficientUnit M replacement K ≫
        (fibrantReplacement replacement).map ((Functor.const Cᵒᵖ).map f) :=
  let := M
  (fibrantReplacementUnit replacement).naturality ((Functor.const Cᵒᵖ).map f)

include hMw in
theorem coefficientUnit_isLocalEquivalence (K : SSet.{u}) :
    IsLocalEquivalence J (coefficientUnit M replacement K) := by
  let := M
  have h := (weakEquivalence_iff _).1 (fibrantReplacementUnit_weakEquivalence replacement
    (constantCoefficient (C := C) K))
  rw [hMw] at h
  exact h

include hMcof hMw in
/-- The mapping-space precomposition is the original augmentation, in the direction
from the representable to the hypercover in the mapping diagram. -/
theorem augmentation_isWeakEquivalence (a : Index (ObjectClass.split J X)) (K : SSet.{u}) :
    (simplicialPresheafMappingSpace (representableSSet X) (localCoefficient M replacement K)).KanComplex ∧
    (simplicialPresheafMappingSpace a.obj.left (localCoefficient M replacement K)).KanComplex ∧
    simplicialGeometricWeakEquivalences
      (simplicialPresheafMappingPrecomp (localCoefficient M replacement K) a.obj.hom) := by
  have hF : letI := M; IsFibrant (localCoefficient M replacement K) :=
    let := M
    fibrantReplacement_isFibrant replacement _
  obtain ⟨hU, hX, h⟩ := mappingPrecomp_of_localEquivalence J M hMcof hMw hF
    (hypercover_isLocalEquivalence J a.property.1)
  exact ⟨hX, hU, h⟩

end

end LocalCoefficient

section CoherentCospan

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

/-- The literal opposite nerve of the completed original split hypercovers. -/
abbrev comparisonIndex (J : GrothendieckTopology C) (X : C) : SSet.{u + 1} :=
  (IndexNerve (ObjectClass.split J X)).op

private abbrev oppositeChart := (simplicialNerveOppositeIso (KanIndex (ObjectClass.split J X))).hom

/-- The coherent arrow induced by the original coefficient map. -/
def coherentCoefficient {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    comparisonIndex J X ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  oppositeChart ▷ _ ≫ coherentTransformation (coefficientTransformation (A := ObjectClass.split J X) f)

/-- The constant space diagram at the original augmented representable. -/
def augmentationSpaces (P : Cᵒᵖ ⥤ SSet.{u}) : comparisonIndex J X ⟶ spaces.{u} :=
  oppositeChart ≫ SimplicialNerve.map (augmentationSource (A := ObjectClass.split J X) P)

/-- The original augmentations induce this coherent transformation in the contravariant
direction from the constant representable mapping space. -/
def coherentAugmentation (P : Cᵒᵖ ⥤ SSet.{u}) :
    comparisonIndex J X ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  oppositeChart ▷ _ ≫ coherentTransformation (augmentationTransformation (A := ObjectClass.split J X) P)

set_option backward.isDefEq.respectTransparency false

theorem coherentCoefficient_source {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    SSet.ι₀ ≫ coherentCoefficient f = mappingSpaces (A := ObjectClass.split J X) P := by
  unfold coherentCoefficient mappingSpaces
  rw [SSet.ι₀_comp_assoc, coherentTransformation_source]
  rfl

theorem coherentCoefficient_target {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    SSet.ι₁ ≫ coherentCoefficient f = mappingSpaces (A := ObjectClass.split J X) Q := by
  unfold coherentCoefficient mappingSpaces
  rw [SSet.ι₁_comp_assoc, coherentTransformation_target]
  rfl

theorem coherentAugmentation_source (P : Cᵒᵖ ⥤ SSet.{u}) :
    SSet.ι₀ ≫ coherentAugmentation P = augmentationSpaces (J := J) (X := X) P := by
  unfold coherentAugmentation augmentationSpaces
  rw [SSet.ι₀_comp_assoc, coherentTransformation_source]
  rfl

theorem coherentAugmentation_target (P : Cᵒᵖ ⥤ SSet.{u}) :
    SSet.ι₁ ≫ coherentAugmentation P = mappingSpaces (A := ObjectClass.split J X) P := by
  unfold coherentAugmentation mappingSpaces
  rw [SSet.ι₁_comp_assoc, coherentTransformation_target]
  rfl

/-- The target of (5.2) as a Kan complex, using the original augmented representable. -/
def augmentationValue (P : Cᵒᵖ ⥤ SSet.{u}) (X : C) : KanCat.{u} :=
  ⟨exInfinity.obj (simplicialPresheafMappingSpace (representableSSet X) P), kanComplex_exInfinity _⟩

theorem augmentationSpaces_const (P : Cᵒᵖ ⥤ SSet.{u}) :
    augmentationSpaces (J := J) (X := X) P = SSet.const (spaces.ofKan (augmentationValue P X)) := by
  unfold augmentationSpaces
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro s
  change ((oppositeChart.app n s).comp SSet.{u} (augmentationSource (A := ObjectClass.split J X) P)) =
    ((SimplicialThickening.functor
      (SimplexCategory.const n.unop ⦋0⦌ 0).toOrderHom.uliftMap).comp SSet.{u}
      (EnrichedOver.constant SSet.{u} _ (augmentationValue P X)))
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun i j ↦ ?_
  let F := oppositeChart.app n s
  let G := SimplicialThickening.functor.{u}
    (SimplexCategory.const n.unop ⦋0⦌ 0).toOrderHom.uliftMap
  change (F.map i j ≫ toUnit _ ≫ eId SSet.{u} (augmentationValue P X)) ≫ eqToHom rfl =
    (G.map i j ≫ toUnit _ ≫ eId SSet.{u} (augmentationValue P X))
  simp only [eqToHom_refl, Category.comp_id, CartesianMonoidalCategory.comp_toUnit_assoc]

variable (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (replacement : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u}))
    (fibrations (Cᵒᵖ ⥤ SSet.{u})))

/-- The coherent arrow on the literal constant coefficient and its chosen local replacement. -/
abbrev localCoefficientComparison (K : KanCat.{u}) :
    comparisonIndex J X ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  coherentCoefficient (coefficientUnit M replacement K.obj)

/-- The coherent augmentation arrow for that same local replacement. -/
abbrev localAugmentationComparison (K : KanCat.{u}) :
    comparisonIndex J X ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  coherentAugmentation (localCoefficient M replacement K.obj)

private theorem completedWeakEquivalence {A B : SSet.{u}} (f : A ⟶ B)
    (hf : simplicialGeometricWeakEquivalences f) :
    simplicialGeometricWeakEquivalences (exInfinity.map f) := by
  apply simplicialGeometricWeakEquivalences_of_comp
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_exInfinityUnit A))
  rw [← exInfinityUnit.naturality f]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hf
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_exInfinityUnit B))

variable
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) =
    injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = LocalModelStructure.localEquivalences J)

include hMcof hMw in
/-- Each component of the coherent augmentation is an equivalence in the actual space diagram. -/
theorem localAugmentationComparison_isEquivalence (K : KanCat.{u}) :
    EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder
      (localAugmentationComparison (J := J) (X := X) M replacement K) := by
  apply (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff _).2
  intro v
  let E := ForgetEnrichment SSet.{u} (KanIndex (ObjectClass.split J X))ᵒᵖ
  obtain ⟨a, ha⟩ := (simplicialNerveVertexEquiv E).symm.surjective
    ((oppositeChart (J := J) (X := X)).app (op ⦋0⦌) v)
  let b : Index (ObjectClass.split J X) := (show (KanIndex (ObjectClass.split J X))ᵒᵖ from a).unop
  let P := localCoefficient M replacement K.obj
  let p : (augmentationSource (A := ObjectClass.split J X) P).obj a ⟶ (mappingDiagram (A := ObjectClass.split J X) P).obj a :=
    ObjectProperty.homMk (exInfinity.map (simplicialPresheafMappingPrecomp P b.obj.hom))
  have h := (augmentation_isWeakEquivalence M hMcof hMw replacement b K.obj).2.2
  change IsEquivalenceEdge (lift (SSet.const v) (𝟙 _) ≫
    (oppositeChart ▷ _ ≫ coherentTransformation (augmentationTransformation (A := ObjectClass.split J X) P)))
  rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
  erw [← ha]
  exact coherentTransformation_vertical_isEquivalence (augmentationTransformation (A := ObjectClass.split J X) P) a p
    (augmentationTransformation_app P b) (completedWeakEquivalence _ h)

end

end CoherentCospan

section ComparisonCylinder

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
variable (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (replacement : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u}))
    (fibrations (Cᵒᵖ ⥤ SSet.{u})))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = LocalModelStructure.localEquivalences J)

abbrev strictDiagram (K : KanCat.{u}) : comparisonIndex J X ⟶ spaces.{u} :=
  mappingSpaces (constantCoefficient K.obj)

abbrev localDiagram (K : KanCat.{u}) : comparisonIndex J X ⟶ spaces.{u} :=
  mappingSpaces (localCoefficient M replacement K.obj)

abbrev value (K : KanCat.{u}) := spaces.ofKan (augmentationValue
  (localCoefficient M replacement K.obj) (X := X))

def coefficientHomotopy (K : KanCat.{u}) :
    SSet.Homotopy (strictDiagram (J := J) (X := X) K) (localDiagram M replacement K) :=
  simplicialHomotopyOfCylinder (localCoefficientComparison M replacement K)
    (coherentCoefficient_source _) (coherentCoefficient_target _)

def augmentationHomotopy (K : KanCat.{u}) :
    SSet.Homotopy (SSet.const (value M replacement (X := X) K)) (localDiagram (J := J) (X := X) M replacement K) :=
  simplicialHomotopyOfCylinder (localAugmentationComparison M replacement K)
    ((coherentAugmentation_source _).trans (augmentationSpaces_const _)) (coherentAugmentation_target _)

include hMcof hMw in
/-- Invert the actual augmentation and compose with the actual coefficient comparison
in the functor quasicategory. The components satisfy the comparison equation. -/
theorem exists_comparisonCylinder (K : KanCat.{u}) :
    ∃ H : SSet.Homotopy (strictDiagram (J := J) (X := X) K)
        (SSet.const (value M replacement (X := X) K)),
      Nonempty (Edge.CompStruct
        ((functorSimplicialSetEdgeEquiv _ _).symm H)
        ((functorSimplicialSetEdgeEquiv _ _).symm
          (augmentationHomotopy (J := J) (X := X) M replacement K))
        ((functorSimplicialSetEdgeEquiv _ _).symm
          (coefficientHomotopy (J := J) (X := X) M replacement K))) ∧
      ∀ v, homMk (SliceClassification.homEdge H v) ≫
          homMk (SliceClassification.homEdge (augmentationHomotopy (J := J) (X := X) M replacement K) v) =
        homMk (SliceClassification.homEdge (coefficientHomotopy (J := J) (X := X) M replacement K) v) := by
  let A := augmentationHomotopy (J := J) (X := X) M replacement K
  let B := coefficientHomotopy (J := J) (X := X) M replacement K
  have hA := (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff A.h).1
    (localAugmentationComparison_isEquivalence M replacement hMcof hMw K)
  have hi (v : (comparisonIndex J X) _⦋0⦌) :
      IsIso (homMk (SliceClassification.homEdge A v)) := by
    apply isIso_homMk_of_edge_eq (Edge.mk' (cylinderEdge A.h v))
    · apply SSet.yonedaEquiv.symm.injective
      rw [SliceClassification.homEdge_yoneda, Edge.mk'_edge, cylinderEdge, Equiv.symm_apply_apply]
    · exact hA v
  let a := (functorSimplicialSetEdgeEquiv _ _).symm A
  let b := (functorSimplicialSetEdgeEquiv _ _).symm B
  let : (functorSimplicialSet (comparisonIndex J X) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : IsIso (homMk a) := SliceClassification.isIso_homMk_of_homEdge A hi
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (homMk b ≫ inv (homMk a))
  obtain ⟨H, rfl⟩ := (functorSimplicialSetEdgeEquiv _ _).symm.surjective e
  have h : homMk ((functorSimplicialSetEdgeEquiv _ _).symm H) ≫ homMk a = homMk b := by
    rw [he, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
  exact ⟨H, ⟨t⟩, SliceClassification.nonempty_compStruct_homEdge t⟩

/-- The comparison cylinder, using an inverse in the actual functor quasicategory. -/
def comparisonCylinder (K : KanCat.{u}) :
    SSet.Homotopy (strictDiagram (J := J) (X := X) K) (SSet.const (value M replacement (X := X) K)) :=
  (exists_comparisonCylinder M replacement hMcof hMw K).choose

/-- One actual triangle of the functor quasicategory commutes with the original two cylinders. -/
theorem comparisonCylinder_triangle (K : KanCat.{u}) :
    Nonempty (Edge.CompStruct
      ((functorSimplicialSetEdgeEquiv _ _).symm (comparisonCylinder M replacement hMcof hMw K))
      ((functorSimplicialSetEdgeEquiv _ _).symm
        (augmentationHomotopy (J := J) (X := X) M replacement K))
      ((functorSimplicialSetEdgeEquiv _ _).symm
        (coefficientHomotopy (J := J) (X := X) M replacement K))) :=
  (exists_comparisonCylinder M replacement hMcof hMw K).choose_spec.1

theorem comparisonCylinder_component (K : KanCat.{u}) (v : (comparisonIndex J X) _⦋0⦌) :
    homMk (SliceClassification.homEdge (comparisonCylinder M replacement hMcof hMw K) v) ≫
        homMk (SliceClassification.homEdge (augmentationHomotopy (J := J) (X := X) M replacement K) v) =
      homMk (SliceClassification.homEdge (coefficientHomotopy (J := J) (X := X) M replacement K) v) :=
  (exists_comparisonCylinder M replacement hMcof hMw K).choose_spec.2 v


end

end ComparisonCylinder

end HigherToposTheory.HoyoisLocalizedComparison
