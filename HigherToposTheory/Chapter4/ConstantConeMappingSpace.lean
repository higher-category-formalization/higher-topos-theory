module

public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter1.LocalizedKanMaps
import LeanFormalizations.Quasicategories.CategoricalGluing
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Mapping spaces out of a constant diagram

[HTT Corollary 4.4.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=320).
-/

public section

open CategoryTheory Limits Opposite SSet
open CartesianMonoidalCategory MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev edge := (Δ[1] : SSet.{u})

/-- Reorder the shape, parameter, and path direction of a family of arrows. -/
abbrev constantDiagramCylinderReorder (K T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ (K ⊗ T) ≅ K ⊗ ((Δ[1] : SSet.{u}) ⊗ T) :=
  (α_ (Δ[1] : SSet.{u}) K T).symm ≪≫ (β_ (Δ[1] : SSet.{u}) K ⊗ᵢ Iso.refl T) ≪≫ α_ K (Δ[1] : SSet.{u}) T

private theorem constantDiagramCylinderReorder_endpoint (K T : SSet.{u}) (i : Fin 2) :
    leftCylinderEndpoint i (K ⊗ T) ≫ (constantDiagramCylinderReorder K T).hom =
      K ◁ leftCylinderEndpoint i T := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [constantDiagramCylinderReorder, leftCylinderEndpoint]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [constantDiagramCylinderReorder, leftCylinderEndpoint]
    · simp [constantDiagramCylinderReorder, leftCylinderEndpoint]

private theorem constantDiagramCylinderReorder_naturality (K : SSet.{u}) {T U : SSet.{u}} (k : T ⟶ U) :
    edge ◁ (K ◁ k) ≫ (constantDiagramCylinderReorder K U).hom =
      (constantDiagramCylinderReorder K T).hom ≫ K ◁ (edge ◁ k) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [constantDiagramCylinderReorder]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [constantDiagramCylinderReorder]

private theorem uncurry_constantDiagramVertex {K C T : SSet.{u}} (x : C _⦋0⦌) :
    uncurry (SSet.const (SSet.functionSpaceVertexEquiv K C (SSet.const x)) :
      T ⟶ (ihom K).obj C) = SSet.const x := by
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    SSet.stdSimplex.isTerminalObj₀.{u}
  have h : (SSet.const (SSet.functionSpaceVertexEquiv K C (SSet.const x)) :
      (Δ[0] : SSet.{u}) ⟶ _) = e.inv ≫ curry' (SSet.const x : K ⟶ C) := by
    rw [← SSet.yonedaEquiv_symm_zero]
    simp [SSet.functionSpaceVertexEquiv, e]
  let t := SSet.stdSimplex.isTerminalObj₀.from T
  have ht : (SSet.const (SSet.functionSpaceVertexEquiv K C (SSet.const x)) :
      T ⟶ _) = t ≫ SSet.const (SSet.functionSpaceVertexEquiv K C (SSet.const x)) :=
    (SSet.comp_const _ _).symm
  rw [ht, h, uncurry_natural_left, uncurry_natural_left, curry', uncurry_curry,
    ← Category.assoc, ← Category.assoc, SSet.comp_const]

variable {K C : SSet.{u}}

private def constantCylinderHomEquiv (x y : C _⦋0⦌) (T : SSet.{u}) :
    (T ⟶ diagramMappingSpaceToConstant (SSet.const x : K ⟶ C) y) ≃
      (K ⊗ T ⟶ cylinderMappingFiber x y) := by
  let a := SSet.functionSpaceVertexEquiv K C (SSet.const x)
  let b := SSet.functionSpaceVertexEquiv K C (SSet.const y)
  refine (cylinderMappingFiberHomEquiv a b).trans (Equiv.trans ?_
    (cylinderMappingFiberHomEquiv x y).symm)
  refine
    { toFun := fun f ↦ ⟨(constantDiagramCylinderReorder K T).hom ≫ uncurry f.val, ?_, ?_⟩
      invFun := fun f ↦ ⟨curry ((constantDiagramCylinderReorder K T).inv ≫ f.val), ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [← Category.assoc, constantDiagramCylinderReorder_endpoint, ← uncurry_natural_left, f.property.1,
      uncurry_constantDiagramVertex]
  · rw [← Category.assoc, constantDiagramCylinderReorder_endpoint, ← uncurry_natural_left, f.property.2,
      uncurry_constantDiagramVertex]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_constantDiagramVertex,
      ← constantDiagramCylinderReorder_endpoint, Category.assoc, Iso.hom_inv_id_assoc, f.property.1]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_constantDiagramVertex,
      ← constantDiagramCylinderReorder_endpoint, Category.assoc, Iso.hom_inv_id_assoc, f.property.2]
  · intro f
    apply Subtype.ext
    simp [curry_uncurry]
  · intro f
    apply Subtype.ext
    simp [uncurry_curry]

private theorem constantCylinderHomEquiv_value (x y : C _⦋0⦌) {T : SSet.{u}}
    (f : T ⟶ diagramMappingSpaceToConstant (SSet.const x : K ⟶ C) y) :
    (cylinderMappingFiberHomEquiv x y (constantCylinderHomEquiv x y T f)).val =
      (constantDiagramCylinderReorder K T).hom ≫ uncurry (cylinderMappingFiberHomEquiv _ _ f).val := by
  simp only [constantCylinderHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private theorem constantCylinderHomEquiv_naturality (x y : C _⦋0⦌)
    {T U : SSet.{u}} (k : T ⟶ U)
    (f : U ⟶ diagramMappingSpaceToConstant (SSet.const x : K ⟶ C) y) :
    constantCylinderHomEquiv x y T (k ≫ f) =
      (K ◁ k) ≫ constantCylinderHomEquiv x y U f := by
  apply (cylinderMappingFiberHomEquiv x y).injective
  apply Subtype.ext
  rw [constantCylinderHomEquiv_value, cylinderMappingFiberHomEquiv_naturality,
    cylinderMappingFiberHomEquiv_naturality, constantCylinderHomEquiv_value,
    uncurry_natural_left, ← Category.assoc, ← Category.assoc, constantDiagramCylinderReorder_naturality]

/-- The actual cylinder mapping space between constant diagrams is the
simplicial exponential of the mapping space between their two values. -/
def constantDiagramMappingSpaceIso (x y : C _⦋0⦌) :
    diagramMappingSpaceToConstant (SSet.const x : K ⟶ C) y ≅
      (ihom K).obj (cylinderMappingFiber x y) := by
  let A := diagramMappingSpaceToConstant (SSet.const x : K ⟶ C) y
  let B := (ihom K).obj (cylinderMappingFiber x y)
  let e (T : SSet.{u}) : (T ⟶ A) ≃ (T ⟶ B) :=
    (constantCylinderHomEquiv x y T).trans ((ihom.adjunction K).homEquiv T _)
  have natural {T U : SSet.{u}} (k : T ⟶ U) (f : U ⟶ A) :
      e T (k ≫ f) = k ≫ e U f := by
    change curry (constantCylinderHomEquiv x y T (k ≫ f)) =
      k ≫ curry (constantCylinderHomEquiv x y U f)
    rw [constantCylinderHomEquiv_naturality, curry_natural_left]
  let g := (e B).symm (𝟙 B)
  have hg : e B g = 𝟙 B := (e B).apply_symm_apply _
  refine ⟨e A (𝟙 A), g, ?_, ?_⟩
  · apply (e A).injective
    rw [natural, hg, Category.comp_id]
  · rw [← natural, Category.comp_id, hg]

private theorem constantDiagramMappingSpaceIso_uncurry (x y : C _⦋0⦌) {T : SSet.{u}}
    (f : T ⟶ diagramMappingSpaceToConstant (SSet.const x : K ⟶ C) y) :
    uncurry (f ≫ (constantDiagramMappingSpaceIso x y).hom) = constantCylinderHomEquiv x y T f := by
  change uncurry (f ≫ curry (constantCylinderHomEquiv x y _ (𝟙 _))) = _
  rw [← curry_natural_left, uncurry_curry, ← constantCylinderHomEquiv_naturality, Category.comp_id]

/-- Evaluating the exponential comparison uncurries the actual cylinder
in the functor simplicial set at every simplicial parameter. -/
theorem constantDiagramMappingSpaceIso_cylinder (x y : C _⦋0⦌) {T : SSet.{u}}
    (f : T ⟶ diagramMappingSpaceToConstant (SSet.const x : K ⟶ C) y) :
    ((cylinderMappingFiberHomEquiv x y)
      (uncurry (f ≫ (constantDiagramMappingSpaceIso x y).hom))).val =
      (constantDiagramCylinderReorder K T).hom ≫ uncurry (cylinderMappingFiberHomEquiv _ _ f).val := by
  rw [constantDiagramMappingSpaceIso_uncurry, constantCylinderHomEquiv_value]

/-- The comparison from the strict original cone fiber to the entire
exponential, through the fat fiber and the fixed-endpoint cylinder. -/
def constantConeFiberComparison (x y : C _⦋0⦌) :
    simplicialUndercategoryFiber (SSet.const x : K ⟶ C) (SSet.const y) ⟶
      (ihom K).obj (cylinderMappingFiber x y) :=
  fatUndercategoryFiberComparison (SSet.const x) (SSet.const y) ≫
    (fatUndercategoryFiberIsoMappingSpaceToConstant (SSet.const x) y).hom ≫
      (constantDiagramMappingSpaceIso (K := K) x y).hom

private abbrev vertexClasses := SSet.hoFunctor.{u} ⋙ CategoryTheory.isomorphismClasses

private def homotopyClassesEquivFunctionSpace (K M : SSet.{u}) [M.KanComplex] :
    SimplicialHomotopyClasses K M ≃ vertexClasses.obj ((ihom K).obj M) := by
  let f : SimplicialHomotopyClasses K M → vertexClasses.obj ((ihom K).obj M) :=
    Quot.lift (fun a ↦ SSet.functionSpaceIsoClass a)
      (fun a b h ↦ (SSet.functionSpaceIsoClass_eq_iff_homotopy_of_kan a b).2 h)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨a, rfl⟩ := Quot.mk_surjective a
    obtain ⟨b, rfl⟩ := Quot.mk_surjective b
    exact Quot.sound ((SSet.functionSpaceIsoClass_eq_iff_homotopy_of_kan a b).1 hab)
  · intro a
    obtain ⟨g, hg⟩ := SSet.functionSpaceIsoClass_surjective K M a
    exact ⟨Quot.mk _ g, hg⟩

private theorem isIso_map_constantConeFiberComparison [C.Quasicategory] (x y : C _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (constantConeFiberComparison (K := K) x y)) := by
  let p : K ⟶ C := SSet.const x
  let w : (Δ[0] : SSet.{u}) ⟶ C := SSet.const y
  let : (simplicialUndercategoryFiber p w).KanComplex := kanComplex_simplicialUndercategoryFiber p w
  let : (fatUndercategoryFiber p w).KanComplex := kanComplex_fatUndercategoryFiber p w
  have : IsIso (toKanHomotopyCategory.map (fatUndercategoryFiberComparison p w)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison p w)
  simp only [constantConeFiberComparison, Functor.map_comp]
  infer_instance

/-- Equivalence classes of the actual cones to the fixed apex are maps from
the shape into the mapping space in the geometric homotopy category. -/
def constantConeClassesEquiv [C.Quasicategory] (x y : C _⦋0⦌) :
    (SSet.hoFunctor ⋙ CategoryTheory.isomorphismClasses).obj (simplicialUndercategoryFiber (SSet.const x : K ⟶ C) (SSet.const y)) ≃
      (toKanHomotopyCategory.obj K ⟶ toKanHomotopyCategory.obj (cylinderMappingFiber x y)) := by
  let p : K ⟶ C := SSet.const x
  let w : (Δ[0] : SSet.{u}) ⟶ C := SSet.const y
  let : (simplicialUndercategoryFiber p w).KanComplex := kanComplex_simplicialUndercategoryFiber p w
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  let : ((ihom K).obj (cylinderMappingFiber x y)).KanComplex := inferInstance
  let e := constantConeFiberComparison (K := K) x y
  have h := (isIso_toKanHomotopyCategory_map_iff_of_kan e).1
    (isIso_map_constantConeFiberComparison (K := K) x y)
  let a := Equiv.ofBijective (vertexClasses.map e) (bijective_hoIsoClasses_of_kanHomotopyInverse h)
  exact a.trans ((homotopyClassesEquivFunctionSpace K _).symm.trans
    (simplicialHomotopyClassesEquivLocalizedHom toKanHomotopyCategory K _))

/-- The classifying morphism of a specified cone vertex is represented by
uncurrying its image in the exponential. -/
theorem constantConeClassesEquiv_vertex [C.Quasicategory] (x y : C _⦋0⦌)
    (a : (simplicialUndercategoryFiber
      (SSet.const x : K ⟶ C) (SSet.const y)) _⦋0⦌) :
    constantConeClassesEquiv x y (Quotient.mk _ (HomotopyCategory.mk a)) =
      toKanHomotopyCategory.map ((SSet.functionSpaceVertexEquiv K
        (cylinderMappingFiber x y)).symm
          ((constantConeFiberComparison x y).app (op ⦋0⦌) a)) := by
  let g := (SSet.functionSpaceVertexEquiv K (cylinderMappingFiber x y)).symm
    ((constantConeFiberComparison x y).app (op ⦋0⦌) a)
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  change (simplicialHomotopyClassesEquivLocalizedHom toKanHomotopyCategory K _)
    ((homotopyClassesEquivFunctionSpace K _).symm
      (Quotient.mk _ (HomotopyCategory.mk
        ((constantConeFiberComparison x y).app (op ⦋0⦌) a)))) = toKanHomotopyCategory.map g
  have h : homotopyClassesEquivFunctionSpace K _ (Quot.mk _ g) =
      Quotient.mk _ (HomotopyCategory.mk ((constantConeFiberComparison x y).app (op ⦋0⦌) a)) := by
    change Quotient.mk _ (HomotopyCategory.mk
      (SSet.functionSpaceVertexEquiv K _ g)) = _
    rw [Equiv.apply_symm_apply]
  rw [← h, Equiv.symm_apply_apply, simplicialHomotopyClassesEquivLocalizedHom_mk]

/-- The homotopy-category map out of the original apex is induced by the
actual composition map for the supplied cone, expressed in the exponential. -/
def constantConeMappingSpaceComposition [C.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) {x : C _⦋0⦌}
    (h : colimitConeDiagram q = SSet.const x) (z : C _⦋0⦌) :
    leftMappingSpace (colimitConeApex q) z ⟶ (ihom K).obj (cylinderMappingFiber x z) :=
  colimitMappingSpaceComposition q z ≫
    (eqToIso (congrArg (fun p ↦ diagramMappingSpaceToConstant p z) h)).hom ≫
      (constantDiagramMappingSpaceIso (K := K) x z).hom

/-- On every parameter, the map to the exponential is the uncurried
long edge of the original precomposition family. The first leg is the
given cone and the second is the constant family of maps out of its apex. -/
theorem exists_constantConeMappingSpaceCompositionWitness [C.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) {x : C _⦋0⦌}
    (hx : colimitConeDiagram q = SSet.const x) (z : C _⦋0⦌) {T : SSet.{u}}
    (f : T ⟶ leftMappingSpace (colimitConeApex q) z) :
    ∃ w : fatJoin (Δ[1] : SSet.{u}) T ⟶ (ihom K).obj C,
      fatJoinInl Δ[1] T ≫ w = colimitConeNaturalTransformation q ∧
      fatJoinInr Δ[1] T ≫ w = SSet.const (SSet.functionSpaceVertexEquiv K C (SSet.const z)) ∧
      fatEdgeCylinder 1 T ≫ w =
        curry (snd K (Δ[1] ⊗ T) ≫ colimitConeApexMappingCylinder q z f) ∧
      (cylinderMappingFiberHomEquiv x z
        (uncurry (f ≫ constantConeMappingSpaceComposition q hx z))).val =
        (constantDiagramCylinderReorder K T).hom ≫ uncurry (fatEdgeCylinder 0 T ≫ w) := by
  obtain ⟨w, h₀, h₁, hs, hl⟩ := exists_colimitMappingSpaceCompositionWitness q z f
  refine ⟨w, h₀, h₁, hs, ?_⟩
  have compare (p : K ⟶ C) (hp : p = SSet.const x) (g : T ⟶ diagramMappingSpaceToConstant p z) :
      (cylinderMappingFiberHomEquiv x z
        (uncurry (g ≫ (eqToIso (congrArg (fun p ↦ diagramMappingSpaceToConstant p z) hp)).hom ≫
          (constantDiagramMappingSpaceIso x z).hom))).val =
        (constantDiagramCylinderReorder K T).hom ≫
          uncurry (cylinderMappingFiberHomEquiv _ _ g).val := by
    subst p
    simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp]
    exact constantDiagramMappingSpaceIso_cylinder x z g
  rw [hl, constantConeMappingSpaceComposition, ← Category.assoc]
  exact compare (colimitConeDiagram q) hx (f ≫ colimitMappingSpaceComposition q z)

/-- HTT Corollary 4.4.4.9, colimit criterion on the supplied cone. -/
theorem isColimitDiagram_iff_constantConeMappingSpaceComposition [C.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) {x : C _⦋0⦌}
    (h : colimitConeDiagram q = SSet.const x) :
    IsColimitDiagram q ↔ ∀ z : C _⦋0⦌,
      IsIso (toKanHomotopyCategory.map (constantConeMappingSpaceComposition q h z)) := by
  rw [isColimitDiagram_iff_hasSimplicialHomotopyInverse_colimitMappingSpaceComposition]
  apply forall_congr'
  intro z
  let : (leftMappingSpace (colimitConeApex q) z).KanComplex :=
    leftMappingSpace_kanComplex _ _
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : (diagramMappingSpaceToConstant (colimitConeDiagram q) z).KanComplex :=
    cylinderMappingFiber_kanComplex _ _
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan]
  simp only [constantConeMappingSpaceComposition, Functor.map_comp]
  rw [isIso_comp_right_iff]

end

end HigherToposTheory
