module

public import HigherToposTheory.Chapter4.CoherentRealizationProducts
public import HigherToposTheory.Chapter5.CoherentCollageCylinder
public import LeanFormalizations.Quasicategories.CovariantMappingSimplexFibers
public import LeanFormalizations.Quasicategories.CovariantMappingSimplexInitialCylinder
public import LeanFormalizations.Quasicategories.CovariantMappingSimplexMarkedEdgeCoordinates

import HigherToposTheory.Chapter4.NecklaceHomCategory
import HigherToposTheory.Chapter3.CoherentRealizationCobaseChange
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all LeanFormalizations.Quasicategories.SimplicialEnrichedCollage
import LeanFormalizations.Quasicategories.CovariantMappingSimplexCategoricalEquivalence
import LeanFormalizations.Quasicategories.CovariantMappingSimplexFirstTransition

/-!
# The initial transition in the covariant mapping simplex

The covariant form of [HTT Lemma 3.2.2.9, pp. 182–183]
(https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=200) uses the cylinder over
the full initial edge. The first-coface approximation transports the original
realized precomposition map to the whole initial cylinder. The corrected
enriched pushout replaces that cylinder by the identity collage, where the
induced precomposition is the identity on the mixed Hom into the target
block. Cobase change along the realized inclusion gives full faithfulness
of the lower leg after making the first transition monic. A pointwise
categorical equivalence of diagrams transfers the conclusion to the original
edge and target vertex.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift toUnit)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open SimplicialThickening (pathVertex)
open SimplicialComponents
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace CovariantMappingSimplexMixedHoms

local notation "R" => coherentRealization
local notation "V" => coherentRealizationVerticesIso
local notation "C[" X "]" => (coherentRealization.obj X)
local notation "ℌ" => realizedHom coherentRealization coherentRealizationVerticesIso
local notation "ρ" => realizedHomMap coherentRealization coherentRealizationVerticesIso
local notation "v" => vertex coherentRealization coherentRealizationVerticesIso

/-- The vertex of the standard interval with the given ordinal label. -/
abbrev intervalVertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- The standard realization comparison reads the actual ordinal label of an interval vertex. -/
private theorem interval_realizedVertex (i : Fin 2) :
    (coherentRealizationStdSimplexIso.{u}.hom.app ⦋1⦌).obj (v (intervalVertex i)) =
      ⟨⟨i⟩⟩ := by
  let j := (coherentRealizationStdSimplexIso.{u}.hom.app ⦋1⦌).obj (v (intervalVertex i))
  change j = _
  suffices hj : j.as.down = i by
    exact congrArg (fun r : Fin 2 ↦
      (⟨⟨r⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2)))) hj
  have h := coherentRealizationObjectsIso_stdSimplex ⦋1⦌ (v (intervalVertex.{u} i))
  have hv : (coherentRealizationObjectsIso.hom.app (Δ[1] : SSet.{u})) (v (intervalVertex i)) = intervalVertex i :=
    ConcreteCategory.congr_hom (coherentRealizationObjectsIso.inv_hom_id_app (Δ[1] : SSet.{u})) (intervalVertex i)
  rw [hv] at h
  exact SimplexCategory.congr_toOrderHom_apply (stdSimplex.objEquiv.symm.injective h.symm) 0

private theorem interval_realizedVertex_inv (i : Fin 2) :
    (coherentRealizationStdSimplexIso.{u}.inv.app ⦋1⦌).obj ⟨⟨i⟩⟩ = v (intervalVertex i) := by
  rw [← interval_realizedVertex i]
  exact congrArg (fun f : C[(Δ[1] : SSet.{u})] ⟶ C[(Δ[1] : SSet.{u})] ↦ f.obj (v (intervalVertex i)))
    ((coherentRealizationStdSimplexIso.app ⦋1⦌).hom_inv_id)

private def intervalPoint : (𝟙_ SSet.{u}) ⟶ ℌ (intervalVertex 0) (intervalVertex 1) :=
  (pathVertex (J := ULift.{u} (Fin 2)) (i := ⟨⟨0⟩⟩) (j := ⟨⟨1⟩⟩) (by decide)) ≫
    homMap (coherentRealizationStdSimplexIso.inv.app ⦋1⦌)
      (interval_realizedVertex_inv 0) (interval_realizedVertex_inv 1)

/-- The two actual endpoint vertices of a simplicial edge. -/
abbrev edgeVertex {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2) : X _⦋0⦌ :=
  e.app (op ⦋0⦌) (intervalVertex i)

/-- Realize the interval's forward arrow along the original edge. -/
def realizedEdge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    (𝟙_ SSet.{u}) ⟶ ℌ (edgeVertex e 0) (edgeVertex e 1) :=
  intervalPoint ≫ ρ e rfl rfl

/-- Precomposition by the realized edge on the two actual coherent Hom simplicial sets. -/
def edgePrecomp {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) (y : X _⦋0⦌) :
    ℌ (edgeVertex e 1) y ⟶ ℌ (edgeVertex e 0) y :=
  lift (toUnit _ ≫ realizedEdge e) (𝟙 _) ≫ eComp SSet.{u} _ _ _

/-- The underlying map of simplicial sets is the indicated enriched composition. -/
theorem edgePrecomp_eq {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) (y : X _⦋0⦌) :
    edgePrecomp e y = lift (toUnit _ ≫ realizedEdge e) (𝟙 _) ≫ eComp SSet.{u} _ _ _ := by
  unfold edgePrecomp
  rfl

/-- The edge point maps to the point of the composite edge. -/
theorem realizedEdge_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    realizedEdge e ≫ ρ f (x := edgeVertex e 0) (y := edgeVertex e 1) rfl rfl =
      realizedEdge (e ≫ f) := by
  rw [realizedEdge, realizedEdge, Category.assoc, realizedHomMap_comp R V rfl]

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition by the realized edge commutes with the actual maps on both Homs. -/
theorem edgePrecomp_naturality {X Y : SSet.{u}} (f : X ⟶ Y)
    (e : (Δ[1] : SSet.{u}) ⟶ X) (y : X _⦋0⦌) :
    edgePrecomp e y ≫ ρ f (x := edgeVertex e 0) (y := y) rfl rfl =
      ρ f (x := edgeVertex e 1) (y := y) rfl rfl ≫
        edgePrecomp (e ≫ f) (f.app _ y) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro z
  have h := realizedHomMap_app_eComp_app f (x := edgeVertex e 0) (y := edgeVertex e 1)
    (z := y) rfl rfl rfl ((realizedEdge e).app n PUnit.unit) z
  have hp := ConcreteCategory.congr_hom (NatTrans.congr_app (realizedEdge_naturality f e) n) PUnit.unit
  change _ = (eComp SSet.{u} (v (edgeVertex (e ≫ f) 0)) (v (edgeVertex (e ≫ f) 1))
    (v (f.app _ y))).app n ((realizedEdge (e ≫ f)).app n PUnit.unit,
      (ρ f (x := edgeVertex e 1) (y := y) rfl rfl).app n z)
  exact h.trans (congrArg (fun a ↦ (eComp SSet.{u} (v (edgeVertex (e ≫ f) 0))
    (v (edgeVertex (e ≫ f) 1)) (v (f.app _ y))).app n
    (a, (ρ f (x := edgeVertex e 1) (y := y) rfl rfl).app n z)) hp)

/-- The actual inclusion of the first-coface tail. -/
abbrev tailCoface (n : ℕ) : ⦋n⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.δ (0 : Fin (n + 2))

/-- The two initial vertices joined by the first edge. -/
abbrev initialBaseEdge (n : ℕ) : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _)

/-- The marked initial edge in the given mapping simplex. -/
abbrev markedInitialEdge {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u}) (x : (A.obj 0) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ covariantMappingSimplex A :=
  (covariantMappingSimplexMarkedEdgeEquiv A (initialBaseEdge n) x).val

/-- The source is the original vertex in the initial fiber. -/
theorem markedInitialEdge_source {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u}) (x : (A.obj 0) _⦋0⦌) :
    edgeVertex (markedInitialEdge A x) 0 =
      (⟨SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0, x⟩ : (covariantMappingSimplex A) _⦋0⦌) := by
  have h := covariantMappingSimplexMarkedEdgeEquiv_source A (initialBaseEdge n) x
  have hv : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)) = intervalVertex.{u} 0 := by
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) =
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    rw [SSet.yonedaEquiv_map]
    apply congrArg stdSimplex.objEquiv.symm
    exact SimplexCategory.Hom.ext_zero_left _ _ (by decide)
  rw [SSet.yonedaEquiv_comp, hv] at h
  exact h

/-- The target is the image under the actual first transition of the diagram. -/
theorem markedInitialEdge_target {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u}) (x : (A.obj 0) _⦋0⦌) :
    edgeVertex (markedInitialEdge A x) 1 =
      (⟨SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 1,
        (A.map (homOfLE (Fin.zero_le (1 : Fin (n + 2))))).app (op ⦋0⦌) x⟩ :
        (covariantMappingSimplex A) _⦋0⦌) := by
  have h := covariantMappingSimplexMarkedEdgeEquiv_target A (initialBaseEdge n) x
  have hv : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)) = intervalVertex.{u} 1 := by
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) =
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    rw [SSet.yonedaEquiv_map]
    apply congrArg stdSimplex.objEquiv.symm
    exact SimplexCategory.Hom.ext_zero_left _ _ (by decide)
  rw [SSet.yonedaEquiv_comp, hv] at h
  exact h

/-- Place a vertex of the initial fiber in the actual full cylinder. -/
def cylinderEdge {X : SSet.{u}} (x : X _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ X ⊗ (Δ[1] : SSet.{u}) :=
  lift (SSet.const x) (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
/-- The edge represented in the whole cylinder is the exact marked edge of the full mapping simplex. -/
theorem cylinderEdge_comparison {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u})
    (x : (A.obj 0) _⦋0⦌) :
    cylinderEdge x ≫ covariantMappingSimplexInitialCylinderMap A ≫
      covariantMappingSimplexInitialEdgeComparison A = markedInitialEdge A x := by
  rw [covariantMappingSimplexInitialCylinderMap_comparison, markedInitialEdge,
    covariantMappingSimplexMarkedEdgeEquiv_apply_val]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  change (covariantMappingSimplexInitialProductMap A).app (op ⦋1⦌)
    (((A.obj 0 ◁ stdSimplex.map (initialBaseEdge n)).app (op ⦋1⦌))
      (SSet.yonedaEquiv (cylinderEdge x))) = _
  change (covariantMappingSimplexInitialProductMap A).app (op ⦋1⦌)
    (((SSet.const x).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _))),
      (stdSimplex.map (initialBaseEdge n)).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _))) = _
  rw [← stdSimplex.objEquiv_symm_comp, Category.id_comp, covariantMappingSimplexInitialProductMap_app,
    Equiv.apply_symm_apply]
  refine Sigma.ext rfl (heq_of_eq ?_)
  have h : homOfLE (Fin.zero_le ((initialBaseEdge n).toOrderHom 0)) = 𝟙 (0 : Fin (n + 2)) :=
    Subsingleton.elim _ _
  change (A.map (homOfLE (Fin.zero_le ((initialBaseEdge n).toOrderHom 0)))).app (op ⦋1⦌)
    ((SSet.const x).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _))) = (A.obj 0).σ 0 x
  rw [h, A.map_id, SSet.id_app]
  change (A.obj 0).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x =
    (A.obj 0).map (SimplexCategory.σ (0 : Fin 1)).op x
  exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ (A.obj 0).map f.op x) (Subsingleton.elim _ _)

open SimplicialEnrichedCollage

private abbrev intervalProjection (X : SSet.{u}) :
    C[X ⊗ (Δ[1] : SSet.{u})] ⟶ enrichedCollageInterval :=
  coherentRealization.map (snd X Δ[1]) ≫ coherentRealizationStdSimplexIso.hom.app ⦋1⦌

private theorem identityProductExists (C : SmallSimplicialCategory.{u}) {D : SmallSimplicialCategory.{u}}
    (F : D ⟶ C) (G : D ⟶ enrichedCollageInterval) :
    ∃! H : D ⟶ simplicialCollage (𝟙 C),
      H ≫ identityCollageCategoryProjection C = F ∧
        H ≫ identityCollageIntervalProjection C = G :=
  existsUnique_identityCollageProduct C F G

private abbrev collageProductSnd (X : SSet.{u}) :
    simplicialCollage (𝟙 C[X]) ⟶ C[(Δ[1] : SSet.{u})] :=
  identityCollageIntervalProjection C[X] ≫ coherentRealizationStdSimplexIso.inv.app ⦋1⦌

private def identityCollageProduct (X : SSet.{u}) :
    IsLimit (BinaryFan.mk (identityCollageCategoryProjection C[X]) (collageProductSnd X)) := by
  let e := coherentRealizationStdSimplexIso.{u}.app ⦋1⦌
  let ex {D : SmallSimplicialCategory.{u}} (f : D ⟶ C[X]) (g : D ⟶ C[(Δ[1] : SSet.{u})]) :=
    identityProductExists C[X] f (g ≫ e.hom)
  refine BinaryFan.IsLimit.mk _ (fun f g ↦ (ex f g).exists.choose)
    (fun f g ↦ (ex f g).exists.choose_spec.1) ?_ ?_
  · intro D f g
    change _ ≫ identityCollageIntervalProjection C[X] ≫ e.inv = _
    rw [← Category.assoc, (ex f g).exists.choose_spec.2, Category.assoc, e.hom_inv_id]
    exact Category.comp_id g
  · intro D f g h h₁ h₂
    refine (ex f g).unique ⟨h₁, ?_⟩ (ex f g).exists.choose_spec
    change h ≫ identityCollageIntervalProjection C[X] ≫ e.inv = g at h₂
    rw [← h₂, ← Category.assoc h, Category.assoc, e.inv_hom_id, Category.comp_id]

private def identityCollageProductIso (X : SSet.{u}) :
    simplicialCollage (𝟙 C[X]) ≅ SimplicialCategoryProduct.obj C[X] C[(Δ[1] : SSet.{u})] :=
  (identityCollageProduct X).conePointUniqueUpToIso (SimplicialCategoryProduct.isLimit _ _)

/-- The actual coherent realization of the full cylinder maps to the identity collage by
its original simplicial projections. -/
def cylinderComparison (X : SSet.{u}) :
    C[X ⊗ (Δ[1] : SSet.{u})] ⟶ simplicialCollage (𝟙 C[X]) :=
  (identityProductExists C[X] (coherentRealization.map (fst X Δ[1])) (intervalProjection X)).exists.choose

private theorem cylinderComparison_fst (X : SSet.{u}) :
    cylinderComparison X ≫ identityCollageCategoryProjection C[X] = coherentRealization.map (fst X Δ[1]) :=
  (identityProductExists C[X] (coherentRealization.map (fst X Δ[1])) (intervalProjection X)).exists.choose_spec.1

private theorem cylinderComparison_snd (X : SSet.{u}) :
    cylinderComparison X ≫ identityCollageIntervalProjection C[X] = intervalProjection X :=
  (identityProductExists C[X] (coherentRealization.map (fst X Δ[1])) (intervalProjection X)).exists.choose_spec.2

set_option backward.isDefEq.respectTransparency false in
private theorem cylinderComparison_comp_productIso (X : SSet.{u}) :
    cylinderComparison X ≫ (identityCollageProductIso X).hom =
      coherentRealizationProductComparison X Δ[1] := by
  let Q := SimplicialCategoryProduct.isLimit C[X] C[(Δ[1] : SSet.{u})]
  let e := coherentRealizationStdSimplexIso.{u}.app ⦋1⦌
  apply BinaryFan.IsLimit.hom_ext Q
  · have h : (identityCollageProductIso X).hom ≫ SimplicialCategoryProduct.π₁ C[X] C[(Δ[1] : SSet.{u})] =
        identityCollageCategoryProjection C[X] :=
      (identityCollageProduct X).conePointUniqueUpToIso_hom_comp Q ⟨.left⟩
    rw [BinaryFan.mk_fst, Category.assoc, h, cylinderComparison_fst,
      coherentRealizationProductComparison_π₁]
  · have h : (identityCollageProductIso X).hom ≫ SimplicialCategoryProduct.π₂ C[X] C[(Δ[1] : SSet.{u})] =
        collageProductSnd X :=
      (identityCollageProduct X).conePointUniqueUpToIso_hom_comp Q ⟨.right⟩
    rw [BinaryFan.mk_snd, Category.assoc, h, collageProductSnd, ← Category.assoc,
      cylinderComparison_snd, coherentRealizationProductComparison_π₂]
    change (_ ≫ e.hom) ≫ e.inv = _
    rw [Category.assoc, e.hom_inv_id, Category.comp_id]

private theorem isGeometricEquivalence_of_iso {C D : SmallSimplicialCategory.{u}} (e : C ≅ D) :
    SimplicialFunctor.IsGeometricEquivalence e.hom := by
  apply (SimplicialFunctor.isGeometricEquivalence_iff _).2
  constructor
  · rw [SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory]
    intro a b
    have := EndpointChain.homMap_isIso e a b
    infer_instance
  · apply CategoryTheory.Functor.essSurj_of_surj
    intro y
    exact ⟨e.inv.obj y, congrArg (fun f : D ⟶ D ↦ f.obj y) e.inv_hom_id⟩

/-- The top arrow of the corrected whole-cylinder square is a geometric equivalence. -/
theorem cylinderComparison_isGeometricEquivalence (X : SSet.{u}) :
    SimplicialFunctor.IsGeometricEquivalence (cylinderComparison X) := by
  let e := identityCollageProductIso X
  have he := isGeometricEquivalence_of_iso e
  have h := SimplicialFunctor.postcomp_geometricEquivalence_iff (cylinderComparison X) e.hom he
  refine (SimplicialFunctor.isGeometricEquivalence_iff _).2 ((and_congr h.1 h.2).1 ?_)
  apply (SimplicialFunctor.isGeometricEquivalence_iff _).1
  change SimplicialFunctor.IsGeometricEquivalence (cylinderComparison X ≫ e.hom)
  rw [cylinderComparison_comp_productIso]
  exact isofibrationKernel.coherentRealizationProductComparison_isGeometricEquivalence X Δ[1]

private theorem constantEdge_vertex {X : SSet.{u}} (x : X _⦋0⦌) (i : Fin 2) :
    edgeVertex (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) i = x := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [h, op_id, X.map_id]
  rfl

private theorem realizedEdge_const {X : SSet.{u}} (x : X _⦋0⦌) :
    intervalPoint ≫ ρ (SSet.const x) (constantEdge_vertex x 0) (constantEdge_vertex x 1) =
      eId SSet.{u} (v x) := by
  let j : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  let z := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  let a : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  have h (i : Fin 2) : edgeVertex j i = z :=
    stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  have hz : a.app _ z = x := constantEdge_vertex x 0
  have hf : j ≫ a = SSet.const x := SSet.comp_const _ _
  rw [← realizedHomMap_comp R V hf (h 0) (h 1) hz hz, ← Category.assoc]
  have hpoint : intervalPoint ≫ ρ j (h 0) (h 1) = eId SSet.{u} (v z) := by
    let e := coherentRealizationStdSimplexIso.{u}.app ⦋0⦌
    have := EndpointChain.homMap_isIso e (v z) (v z)
    apply (cancel_mono (e.hom.map (v z) (v z))).1
    let b := e.hom.obj (v z)
    have : Subsingleton (SimplicialThickening.Path b.as b.as) := inferInstance
    exact SimplicialThickening.hom_ext_of_subsingleton (i := b) (j := b) _ _
  rw [hpoint, realizedHomMap_eId]

private abbrev cylinderBridge {X : SSet.{u}} (x : X _⦋0⦌) :
    C[(Δ[1] : SSet.{u})] ⟶ simplicialCollage (𝟙 C[X]) :=
  coherentRealization.map (cylinderEdge x) ≫ cylinderComparison X

private theorem cylinderBridge_fst {X : SSet.{u}} (x : X _⦋0⦌) :
    cylinderBridge x ≫ identityCollageCategoryProjection C[X] =
      coherentRealization.map (SSet.const x) := by
  rw [cylinderBridge, Category.assoc, cylinderComparison_fst, ← coherentRealization.map_comp,
    cylinderEdge, CartesianMonoidalCategory.lift_fst]

private theorem cylinderBridge_snd {X : SSet.{u}} (x : X _⦋0⦌) :
    cylinderBridge x ≫ identityCollageIntervalProjection C[X] =
      coherentRealizationStdSimplexIso.hom.app ⦋1⦌ := by
  rw [cylinderBridge, Category.assoc, cylinderComparison_snd, intervalProjection, ← Category.assoc,
    ← coherentRealization.map_comp, cylinderEdge, CartesianMonoidalCategory.lift_snd,
    coherentRealization.map_id, Category.id_comp]

private theorem identityCollage_obj_ext {C : SmallSimplicialCategory.{u}}
    {a b : simplicialCollage (𝟙 C)}
    (h₀ : (identityCollageCategoryProjection C).obj a = (identityCollageCategoryProjection C).obj b)
    (h₁ : (identityCollageIntervalProjection C).obj a = (identityCollageIntervalProjection C).obj b) :
    a = b := by
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl h₀
  · exact absurd (show (0 : Fin 2) = 1 from congrArg (fun x ↦ x.as.down) h₁) (by decide)
  · exact absurd (show (1 : Fin 2) = 0 from congrArg (fun x ↦ x.as.down) h₁) (by decide)
  · exact congrArg Sum.inr h₀

private theorem cylinderBridge_source {X : SSet.{u}} (x : X _⦋0⦌) :
    (cylinderBridge x).obj (v (intervalVertex 0)) = source (𝟙 C[X]) (v x) := by
  apply identityCollage_obj_ext
  · change (cylinderBridge x ≫ identityCollageCategoryProjection C[X]).obj _ = v x
    rw [cylinderBridge_fst, vertex_map R V]
    exact congrArg (fun z : X _⦋0⦌ ↦ v z) (constantEdge_vertex x 0)
  · change (cylinderBridge x ≫ identityCollageIntervalProjection C[X]).obj _ = ⟨⟨0⟩⟩
    rw [cylinderBridge_snd, interval_realizedVertex]

private theorem cylinderBridge_target {X : SSet.{u}} (x : X _⦋0⦌) :
    (cylinderBridge x).obj (v (intervalVertex 1)) = target (𝟙 C[X]) (v x) := by
  apply identityCollage_obj_ext
  · change (cylinderBridge x ≫ identityCollageCategoryProjection C[X]).obj _ = v x
    rw [cylinderBridge_fst, vertex_map R V]
    exact congrArg (fun z : X _⦋0⦌ ↦ v z) (constantEdge_vertex x 1)
  · change (cylinderBridge x ≫ identityCollageIntervalProjection C[X]).obj _ = ⟨⟨1⟩⟩
    rw [cylinderBridge_snd, interval_realizedVertex]

set_option backward.isDefEq.respectTransparency false in
private theorem cylinderBridge_point {X : SSet.{u}} (x : X _⦋0⦌) :
    intervalPoint ≫ homMap (cylinderBridge x) (cylinderBridge_source x) (cylinderBridge_target x) =
      mixedEdge (𝟙 C[X]) (v x) := by
  let G := identityCollageCategoryProjection C[X]
  have h := homMap_comp (cylinderBridge_fst x) (cylinderBridge_source x) (cylinderBridge_target x)
    (show G.obj (source (𝟙 C[X]) (v x)) = v x from rfl)
    (show G.obj (target (𝟙 C[X]) (v x)) = v x from rfl)
    ((vertex_map R V _ _).trans (congrArg (fun z : X _⦋0⦌ ↦ v z) (constantEdge_vertex x 0)))
    ((vertex_map R V _ _).trans (congrArg (fun z : X _⦋0⦌ ↦ v z) (constantEdge_vertex x 1)))
  have hmap : homMap G
      (show G.obj (source (𝟙 C[X]) (v x)) = v x from rfl)
      (show G.obj (target (𝟙 C[X]) (v x)) = v x from rfl) = 𝟙 _ := by
    change 𝟙 _ ≫ eqToHom _ = 𝟙 _
    simp
  rw [hmap, Category.comp_id] at h
  rw [h]
  exact realizedEdge_const x

private theorem cylinderComparison_endpoint_obj (X : SSet.{u}) (i : Fin 2) (a : C[X]) :
    (intervalProjection X).obj ((coherentRealization.map (coherentCylinderEndpoint X i)).obj a) = ⟨⟨i⟩⟩ := by
  obtain ⟨x, rfl⟩ := coherentRealization_vertex_surjective X a
  change (coherentRealizationStdSimplexIso.hom.app ⦋1⦌).obj
    ((coherentRealization.map (snd X Δ[1])).obj ((coherentRealization.map (coherentCylinderEndpoint X i)).obj (v x))) = _
  rw [vertex_map R V, vertex_map R V]
  have h : (snd X (Δ[1] : SSet.{u})).app (op ⦋0⦌)
      ((coherentCylinderEndpoint X i).app (op ⦋0⦌) x) = intervalVertex i := rfl
  rw [h]
  exact interval_realizedVertex i

private theorem cylinderComparison_final_snd (X : SSet.{u}) :
    coherentRealization.map (coherentCylinderEndpoint X 1) ≫ intervalProjection X =
      targetInclusion (𝟙 C[X]) ≫ identityCollageIntervalProjection C[X] := by
  refine EnrichedFunctor.ext SSet.{u} (cylinderComparison_endpoint_obj X 1) ?_
  intro a b
  exact interval_hom_ext _ _

/-- On the end used to glue the cylinder to the tail, the comparison is the actual
target inclusion into the identity collage. -/
theorem cylinderComparison_final (X : SSet.{u}) :
    coherentRealization.map (coherentCylinderEndpoint X 1) ≫ cylinderComparison X =
      targetInclusion (𝟙 C[X]) := by
  have h₁ : coherentRealization.map (coherentCylinderEndpoint X 1) ≫ coherentRealization.map (fst X Δ[1]) = 𝟙 C[X] := by
    rw [← coherentRealization.map_comp, coherentCylinderEndpoint, CartesianMonoidalCategory.lift_fst, coherentRealization.map_id]
  have h₂ : (targetInclusion (𝟙 C[X]) : C[X] ⟶ _) ≫
      identityCollageCategoryProjection C[X] = 𝟙 C[X] := by
    apply EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl)
    intro a b
    change (𝟙 _ ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _
    simp
  apply (identityProductExists C[X] (𝟙 C[X])
    (coherentRealization.map (coherentCylinderEndpoint X 1) ≫ intervalProjection X)).unique
  · rw [Category.assoc, cylinderComparison_fst, Category.assoc, cylinderComparison_snd]
    exact ⟨h₁, rfl⟩
  · exact ⟨h₂, (cylinderComparison_final_snd X).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The strict pushout replacing the identity collage's target copy by the tail. -/
theorem isPushout_identityCollage {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) :
    @IsPushout SmallSimplicialCategory.{u} _ C (simplicialCollage (𝟙 C)) D (simplicialCollage F)
      (targetInclusion (𝟙 C)) F (identityCollageMap F) (targetInclusion F) := by
  have h : @CommSq SmallSimplicialCategory.{u} _ C (simplicialCollage (𝟙 C)) D (simplicialCollage F)
      (targetInclusion (𝟙 C)) F (identityCollageMap F) (targetInclusion F) :=
    ⟨targetInclusion_comp_identityCollageMap F⟩
  refine IsPushout.of_isColimit' h (PushoutCocone.IsColimit.mk _ ?_ ?_ ?_ ?_)
  · intro s
    exact (existsUnique_endpointPushout F s.inl s.inr s.condition).exists.choose
  · intro s
    exact (existsUnique_endpointPushout F s.inl s.inr s.condition).exists.choose_spec.1
  · intro s
    exact (existsUnique_endpointPushout F s.inl s.inr s.condition).exists.choose_spec.2
  · intro s g hg₁ hg₂
    exact (existsUnique_endpointPushout F s.inl s.inr s.condition).unique
      ⟨hg₁, hg₂⟩ (existsUnique_endpointPushout F s.inl s.inr s.condition).exists.choose_spec

variable {X T P : SSet.{u}} {f : X ⟶ T}
  {c : X ⊗ (Δ[1] : SSet.{u}) ⟶ P} {t : T ⟶ P}

set_option backward.isDefEq.respectTransparency false in
/-- The enriched comparison replaces the full cylinder by the product cylinder
while leaving its attaching tail as the actual target block. -/
def cylinderReplacement
    (h : IsPushout (coherentCylinderEndpoint X 1) f c t) : C[P] ⟶ simplicialCollage (coherentRealization.map f) :=
  (coherentRealization.map_isPushout h).desc (cylinderComparison X ≫ identityCollageMap (coherentRealization.map f))
    (targetInclusion (coherentRealization.map f)) (by
      rw [← Category.assoc, cylinderComparison_final]
      exact (isPushout_identityCollage (coherentRealization.map f)).w)

set_option backward.isDefEq.respectTransparency false in
/-- The replacement comparison agrees with the identity-collage map on the whole edge cylinder. -/
theorem cylinderReplacement_cylinder
    (h : IsPushout (coherentCylinderEndpoint X 1) f c t) :
    coherentRealization.map c ≫ cylinderReplacement h = cylinderComparison X ≫ identityCollageMap (coherentRealization.map f) :=
  (coherentRealization.map_isPushout h).inl_desc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The replacement comparison includes the actual realized tail as the target block. -/
theorem cylinderReplacement_tail
    (h : IsPushout (coherentCylinderEndpoint X 1) f c t) :
    coherentRealization.map t ≫ cylinderReplacement h = targetInclusion (coherentRealization.map f) :=
  (coherentRealization.map_isPushout h).inr_desc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The corrected second pushout of HTT Lemma 3.2.2.9 uses the whole edge cylinder. -/
theorem isPushout_cylinderReplacement
    (h : IsPushout (coherentCylinderEndpoint X 1) f c t) :
    IsPushout (cylinderComparison X) (coherentRealization.map c)
      (identityCollageMap (coherentRealization.map f)) (cylinderReplacement h) := by
  have houter : IsPushout (coherentRealization.map (coherentCylinderEndpoint X 1) ≫ cylinderComparison X)
      (coherentRealization.map f) (identityCollageMap (coherentRealization.map f)) (coherentRealization.map t ≫ cylinderReplacement h) := by
    rw [cylinderComparison_final, cylinderReplacement_tail]
    exact isPushout_identityCollage (coherentRealization.map f)
  exact houter.of_left (cylinderReplacement_cylinder h).symm (coherentRealization.map_isPushout h)

/-- An invertible attaching map gives a geometric equivalence on the bottom of the
corrected square. This covers the entire cylinder over an identity transition. -/
theorem cylinderReplacement_isGeometricEquivalence_of_isIso
    (h : IsPushout (coherentCylinderEndpoint X 1) f c t) [IsIso f] :
    SimplicialFunctor.IsGeometricEquivalence (cylinderReplacement h) := by
  have hc : IsIso c := h.isIso_inl_of_isIso
  let C := coherentRealization.map c
  let F : simplicialCollage (𝟙 C[X]) ⟶ simplicialCollage (coherentRealization.map f) :=
    identityCollageMap (coherentRealization.map f)
  have hC : SimplicialFunctor.IsGeometricEquivalence C :=
    isGeometricEquivalence_of_iso (asIso C)
  have hIsoF : IsIso F := (isPushout_identityCollage (coherentRealization.map f)).isIso_inl_of_isIso
  have hF : SimplicialFunctor.IsGeometricEquivalence F :=
    isGeometricEquivalence_of_iso (asIso F)
  have hin := SimplicialFunctor.precomp_geometricEquivalence_iff C (cylinderReplacement h) hC
  have hout := SimplicialFunctor.postcomp_geometricEquivalence_iff (cylinderComparison X) F hF
  apply (SimplicialFunctor.isGeometricEquivalence_iff _).2
  apply (and_congr hin.1 hin.2).1
  apply (SimplicialFunctor.isGeometricEquivalence_iff _).1
  change SimplicialFunctor.IsGeometricEquivalence (C ≫ cylinderReplacement h)
  rw [cylinderReplacement_cylinder]
  apply (SimplicialFunctor.isGeometricEquivalence_iff _).2
  exact (and_congr hout.1 hout.2).2
    ((SimplicialFunctor.isGeometricEquivalence_iff _).1 (cylinderComparison_isGeometricEquivalence X))

private theorem homMap_eComp {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    {a b c : C} {a' b' c' : D} (ha : F.obj a = a') (hb : F.obj b = b') (hc : F.obj c = c') :
    eComp SSet.{u} a b c ≫ homMap F ha hc =
      (homMap F ha hb ⊗ₘ homMap F hb hc) ≫ eComp SSet.{u} a' b' c' := by
  subst ha hb hc
  simpa only [homMap, eqToHom_refl, Category.comp_id] using F.map_comp a b c

set_option backward.isDefEq.respectTransparency false in
private theorem cylinderReplacement_bridge
    (h : IsPushout (coherentCylinderEndpoint X 1) f c t) (x : X _⦋0⦌) :
    coherentRealization.map (cylinderEdge x ≫ c) ≫ cylinderReplacement h =
      cylinderBridge x ≫ identityCollageMap (coherentRealization.map f) := by
  rw [coherentRealization.map_comp, Category.assoc, cylinderReplacement_cylinder, cylinderBridge,
    Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- If the bottom map in the whole-cylinder replacement is geometrically fully faithful on
the two Homs, the edge acts by a weak equivalence on the original realized Homs. -/
theorem cylinderEdge_precomp_weakEquivalence_of_fullyFaithful
    (h : IsPushout (coherentCylinderEndpoint X 1) f c t)
    (hff : SimplicialFunctor.IsFullyFaithful (cylinderReplacement h))
    (x : X _⦋0⦌) (y : T _⦋0⦌) :
    simplicialGeometricWeakEquivalences (edgePrecomp (cylinderEdge x ≫ c) (t.app _ y)) := by
  let g := cylinderReplacement h
  let F := coherentRealization.map f
  let e := cylinderEdge x ≫ c
  let a := v (edgeVertex e 0)
  let b := v (edgeVertex e 1)
  let d := v (t.app (op ⦋0⦌) y)
  have hb₀ : (identityCollageMap F).obj (source (𝟙 C[X]) (v x)) = source F (v x) := rfl
  have hb₁ : (identityCollageMap F).obj (target (𝟙 C[X]) (v x)) = target F (F.obj (v x)) := rfl
  have hl := cylinderReplacement_bridge h x
  have ha : g.obj a = source F (v x) := by
    change g.obj (v (edgeVertex e 0)) = _
    rw [← vertex_map R V e]
    change (coherentRealization.map e ≫ g).obj _ = _
    rw [hl]
    exact (congrArg (identityCollageMap F).obj (cylinderBridge_source x)).trans hb₀
  have hb : g.obj b = target F (F.obj (v x)) := by
    change g.obj (v (edgeVertex e 1)) = _
    rw [← vertex_map R V e]
    change (coherentRealization.map e ≫ g).obj _ = _
    rw [hl]
    exact (congrArg (identityCollageMap F).obj (cylinderBridge_target x)).trans hb₁
  have hd : g.obj d = target F (v y) := by
    change g.obj (v (t.app _ y)) = _
    rw [← vertex_map R V t]
    exact congrArg (fun q : C[T] ⟶ simplicialCollage F ↦ q.obj (v y))
      (cylinderReplacement_tail h)
  have hp : realizedEdge e ≫ homMap g ha hb = mixedEdge F (v x) := by
    have hca : (coherentRealization.map e ≫ g).obj (v (intervalVertex 0)) = source F (v x) :=
      (congrArg g.obj (vertex_map R V e (intervalVertex 0))).trans ha
    have hcb : (coherentRealization.map e ≫ g).obj (v (intervalVertex 1)) = target F (F.obj (v x)) :=
      (congrArg g.obj (vertex_map R V e (intervalVertex 1))).trans hb
    have hm₁ := homMap_comp (F := coherentRealization.map e) (G := g) rfl
      (vertex_map R V e (intervalVertex 0)) (vertex_map R V e (intervalVertex 1)) ha hb hca hcb
    have hm₂ := homMap_comp (C := simplicialCollage F) (F := cylinderBridge x)
      (G := (identityCollageMap F : simplicialCollage (𝟙 C[X]) ⟶ simplicialCollage F)) hl.symm
      (cylinderBridge_source x) (cylinderBridge_target x) hb₀ hb₁ hca hcb
    rw [realizedEdge, Category.assoc]
    change intervalPoint ≫ (homMap (coherentRealization.map e)
      (vertex_map R V e (intervalVertex 0)) (vertex_map R V e (intervalVertex 1)) ≫ homMap g ha hb) = _
    rw [hm₁]
    change intervalPoint ≫ homMap (coherentRealization.map e ≫ g) hca hcb = _
    rw [← hm₂, ← Category.assoc, cylinderBridge_point]
    change mixedEdge (𝟙 C[X]) (v x) ≫
      ((identityCollageMap F).map (source (𝟙 C[X]) (v x)) (target (𝟙 C[X]) (v x)) ≫ 𝟙 _) = _
    rw [Category.comp_id]
    exact mixedEdge_identityCollageMap F (v x)
  have hh : edgePrecomp e (t.app _ y) ≫ homMap g ha hd =
      homMap g hb hd ≫ 𝟙 _ := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro z
    change (b ⟶[SSet.{u}] d).obj k at z
    have hh := congr($(homMap_eComp g ha hb hd).app k ((realizedEdge e).app k PUnit.unit, z))
    have hh' := ConcreteCategory.congr_hom (NatTrans.congr_app hp k) PUnit.unit
    have hi := ConcreteCategory.congr_hom (NatTrans.congr_app (mixedEdge_precomp F (v x) (v y)) k)
      ((homMap g hb hd).app k z)
    change _ = (homMap g hb hd).app k z
    exact hh.trans ((congrArg (fun w ↦ (eComp SSet.{u} (source F (v x)) (target F (F.obj (v x)))
      (target F (v y))).app k (w, (homMap g hb hd).app k z)) hh').trans hi)
  let L := toKanHomotopyCategory
  have hff' := (SimplicialFunctor.isFullyFaithful_iff L _).1 hff
  have hIso {a b : C[P]} {a' b' : simplicialCollage F} (ha : g.obj a = a') (hb : g.obj b = b') :
      IsIso (L.map (homMap g ha hb)) := by
    subst ha hb
    have := hff' a b
    simpa only [homMap, eqToHom_refl, Category.comp_id] using this
  let _ := hIso ha hd
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  change IsIso (L.map (edgePrecomp e (t.app _ y)))
  rw [← isIso_comp_right_iff _ (L.map (homMap g ha hd)), ← L.map_comp, hh, Category.comp_id]
  exact hIso hb hd

-- The cylinder and the tail enter the approximation by its original two legs.

variable {n : ℕ}

/-- The covariant mapping simplex of the literal first-coface restriction. -/
abbrev tail (A : Fin (n + 2) ⥤ SSet.{u}) :=
  covariantMappingSimplex ((tailCoface n).toOrderHom.toFunctor ⋙ A)

/-- The attachment is the first transition followed by the inclusion of the first fiber
of the literal tail. -/
def tailAttachment (A : Fin (n + 2) ⥤ SSet.{u}) : A.obj 0 ⟶ tail A :=
  lift (A.map (homOfLE (Fin.zero_le ((tailCoface n).toOrderHom 0))))
    (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1)))) ≫
      covariantMappingSimplexInitialProductMap ((tailCoface n).toOrderHom.toFunctor ⋙ A)

/-- The literal first-coface tail maps into the entire-edge approximation. -/
abbrev tailInclusion (A : Fin (n + 2) ⥤ SSet.{u}) :
    tail A ⟶ covariantMappingSimplexInitialEdgeApproximation A :=
  pushout.inr _ _

private theorem terminalCoordinate (X : SSet.{u}) :
    IsIso (fst X (Δ[0] : SSet.{u})) :=
  (BinaryFan.isLimit_iff_isIso_fst stdSimplex.isTerminalObj₀ (BinaryFan.mk _ _)).1
    ⟨CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual initial-edge approximation, with its endpoint domain identified with the initial fiber. -/
theorem isPushout_initialCylinder (A : Fin (n + 2) ⥤ SSet.{u}) :
    IsPushout (coherentCylinderEndpoint (A.obj 0) 1) (tailAttachment A)
      (covariantMappingSimplexInitialCylinderMap A) (tailInclusion A) := by
  let X := A.obj 0
  let _ := terminalCoordinate X
  apply (isPushout_covariantMappingSimplexInitialEdgeCylinder A).of_iso
    (asIso (fst X (Δ[0] : SSet.{u}))) (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp only [Iso.refl_hom, Category.comp_id, asIso_hom]
    apply CartesianMonoidalCategory.hom_ext
    · simp [coherentCylinderEndpoint, X]
    · simp only [coherentCylinderEndpoint, Category.assoc, CartesianMonoidalCategory.lift_snd,
        SSet.comp_const]
      change snd X (Δ[0] : SSet.{u}) ≫ stdSimplex.δ (0 : Fin 2) =
        SSet.const (intervalVertex 1)
      have hconst : snd X (Δ[0] : SSet.{u}) = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hconst, SSet.const_comp]
      rfl
  · simp only [Iso.refl_hom, Category.comp_id, asIso_hom, tailAttachment, ← Category.assoc]
    congr 1
  · simp
  · simp

/-- The corrected enriched comparison on the actual initial-edge approximation. -/
abbrev initialCylinderReplacement (A : Fin (n + 2) ⥤ SSet.{u}) :=
  cylinderReplacement (isPushout_initialCylinder A)

/-- The precise cobase-change square in the monic case. Its top arrow is the
geometric comparison for the entire cylinder and the original cylinder
inclusion before realization is monic. -/
theorem initialCylinderReplacement_square (A : Fin (n + 2) ⥤ SSet.{u})
    [Mono (A.map (homOfLE (Fin.zero_le (1 : Fin (n + 2)))))] :
    Mono (covariantMappingSimplexInitialCylinderMap A) ∧
      SimplicialFunctor.IsGeometricEquivalence (cylinderComparison (A.obj 0)) ∧
      IsPushout (cylinderComparison (A.obj 0))
        (coherentRealization.map (covariantMappingSimplexInitialCylinderMap A))
        (identityCollageMap (coherentRealization.map (tailAttachment A)))
        (initialCylinderReplacement A) :=
  ⟨mono_covariantMappingSimplexInitialCylinderMap A, cylinderComparison_isGeometricEquivalence _,
    isPushout_cylinderReplacement (isPushout_initialCylinder A)⟩

/-- On the tail, the comparison to the full mapping simplex is the literal first coface. -/
theorem tailInclusion_comparison (A : Fin (n + 2) ⥤ SSet.{u}) :
    tailInclusion A ≫ covariantMappingSimplexInitialEdgeComparison A =
      covariantMappingSimplexMap A (tailCoface n) :=
  covariantMappingSimplexInitialEdgeComparison_inr A

/-- Full faithfulness transfers the weak equivalence of actual edge-precomposition maps
in either direction. -/
theorem edgePrecomp_weakEquivalence_iff_of_fullyFaithful {X Y : SSet.{u}}
    (f : X ⟶ Y) (hf : SimplicialMap.IsFullyFaithful f)
    (e : (Δ[1] : SSet.{u}) ⟶ X) (y : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (edgePrecomp e y) ↔
      simplicialGeometricWeakEquivalences (edgePrecomp (e ≫ f) (f.app _ y)) := by
  let L := toKanHomotopyCategory
  have hff := (SimplicialMap.isFullyFaithful_iff L f).1 hf
  let _ := hff (edgeVertex e 0) y
  let _ := hff (edgeVertex e 1) y
  have h := congrArg L.map (edgePrecomp_naturality f e y)
  rw [L.map_comp, L.map_comp] at h
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  change IsIso (L.map _) ↔ IsIso (L.map _)
  rw [← isIso_comp_right_iff _ (L.map (ρ f (x := edgeVertex e 0) (y := y) rfl rfl)),
    h, isIso_comp_left_iff]

/-- The inner-anodyne first comparison transports the source lemma to the actual full-edge
approximation. In particular, the transported map has the original marked edge and tail vertex. -/
theorem markedInitialEdge_weakEquivalence_iff_approximation
    (A : Fin (n + 2) ⥤ SSet.{u}) (x : (A.obj 0) _⦋0⦌) (y : (tail A) _⦋0⦌) :
    simplicialGeometricWeakEquivalences
        (edgePrecomp (markedInitialEdge A x) ((covariantMappingSimplexMap A (tailCoface n)).app _ y)) ↔
      simplicialGeometricWeakEquivalences
        (edgePrecomp (cylinderEdge x ≫ covariantMappingSimplexInitialCylinderMap A)
          ((tailInclusion A).app _ y)) := by
  let m := covariantMappingSimplexInitialEdgeComparison A
  have hm : SimplicialMap.IsCategoricalEquivalence m :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (innerAnodyneExtensions_covariantMappingSimplexInitialEdgeComparison A).categoricalEquivalence
  have hff : SimplicialMap.IsFullyFaithful m := (SimplicialFunctor.isGeometricEquivalence_iff _).1
    ((SimplicialMap.isCategoricalEquivalence_iff_simplicial _).1 hm) |>.1
  have h := edgePrecomp_weakEquivalence_iff_of_fullyFaithful m hff
    (cylinderEdge x ≫ covariantMappingSimplexInitialCylinderMap A) ((tailInclusion A).app _ y)
  rw [Category.assoc, cylinderEdge_comparison] at h
  change _ ↔ simplicialGeometricWeakEquivalences
    (edgePrecomp (markedInitialEdge A x) ((tailInclusion A ≫ m).app _ y)) at h
  rw [tailInclusion_comparison] at h
  exact h.symm

/-- The lower comparison in the corrected whole-cylinder pushout is the remaining
full-faithfulness input for the initial marked-edge Hom equivalence. -/
theorem markedInitialEdge_weakEquivalence_of_replacement_fullyFaithful
    (A : Fin (n + 2) ⥤ SSet.{u})
    (hff : SimplicialFunctor.IsFullyFaithful (initialCylinderReplacement A))
    (x : (A.obj 0) _⦋0⦌) (y : (tail A) _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (edgePrecomp (markedInitialEdge A x) ((covariantMappingSimplexMap A (tailCoface n)).app _ y)) :=
  (markedInitialEdge_weakEquivalence_iff_approximation A x y).2
    (cylinderEdge_precomp_weakEquivalence_of_fullyFaithful (isPushout_initialCylinder A) hff x y)

set_option backward.isDefEq.respectTransparency false in
/-- A diagram comparison preserves the actual marked initial edge, with its exact initial vertex. -/
theorem markedInitialEdge_diagramMap {A B : Fin (n + 2) ⥤ SSet.{u}} (η : A ⟶ B)
    (x : (A.obj 0) _⦋0⦌) :
    markedInitialEdge A x ≫ covariantMappingSimplexDiagramMap η =
      markedInitialEdge B ((η.app 0).app (op ⦋0⦌) x) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, markedInitialEdge,
    covariantMappingSimplexMarkedEdgeEquiv_apply_val, Equiv.apply_symm_apply, markedInitialEdge,
    covariantMappingSimplexMarkedEdgeEquiv_apply_val, Equiv.apply_symm_apply]
  refine Sigma.ext rfl (heq_of_eq ?_)
  change (η.app 0).app (op ⦋1⦌) ((A.obj 0).σ 0 x) =
    (B.obj 0).σ 0 ((η.app 0).app (op ⦋0⦌) x)
  exact ConcreteCategory.congr_hom ((η.app 0).naturality (SimplexCategory.σ (0 : Fin 1)).op) x

/-- Objectwise categorical comparison preserves and reflects the mixed-Hom equivalence,
with the original edge and literal tail map on the left side. -/
theorem markedInitialEdge_weakEquivalence_iff_diagramMap
    {A B : Fin (n + 2) ⥤ SSet.{u}} (η : A ⟶ B) (hη : ∀ i, SSet.categoricalEquivalences (η.app i))
    (x : (A.obj 0) _⦋0⦌) (y : (tail A) _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (edgePrecomp (markedInitialEdge A x) ((covariantMappingSimplexMap A (tailCoface n)).app _ y)) ↔
    simplicialGeometricWeakEquivalences
      (edgePrecomp (markedInitialEdge B ((η.app 0).app _ x))
        ((covariantMappingSimplexMap B (tailCoface n)).app _
          ((covariantMappingSimplexDiagramMap (Functor.whiskerLeft
            (tailCoface n).toOrderHom.toFunctor η)).app _ y))) := by
  let m := covariantMappingSimplexDiagramMap η
  have hm := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_covariantMappingSimplexDiagramMap η hη)
  have hff : SimplicialMap.IsFullyFaithful m := (SimplicialFunctor.isGeometricEquivalence_iff _).1
    ((SimplicialMap.isCategoricalEquivalence_iff_simplicial _).1 hm) |>.1
  have he := edgePrecomp_weakEquivalence_iff_of_fullyFaithful m hff
    (markedInitialEdge A x) ((covariantMappingSimplexMap A (tailCoface n)).app _ y)
  rw [show markedInitialEdge A x ≫ m = _ from markedInitialEdge_diagramMap η x] at he
  change _ ↔ simplicialGeometricWeakEquivalences (edgePrecomp _
    ((covariantMappingSimplexMap A (tailCoface n) ≫ m).app _ y)) at he
  rw [covariantMappingSimplexMap_diagramMap] at he
  exact he

private theorem surjective_vertices_of_rlp_monomorphisms {X Y : SSet.{u}} (p : X ⟶ Y)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp p) :
    Function.Surjective (p.app (op ⦋0⦌)) := by
  intro y
  let b := SSet.yonedaEquiv.symm y
  let sq : CommSq (initial.to X) (initial.to (Δ[0] : SSet.{u})) p b :=
    ⟨initialIsInitial.hom_ext _ _⟩
  have hp : HasLiftingProperty (initial.to (Δ[0] : SSet.{u})) p :=
    h _ (inferInstanceAs (Mono (initial.to (Δ[0] : SSet.{u}))))
  obtain ⟨l⟩ := (hp.sq_hasLift sq).exists_lift
  refine ⟨SSet.yonedaEquiv l.l, ?_⟩
  rw [← SSet.yonedaEquiv_comp, l.fac_right, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem surjective_tailDiagramMap_vertices {A B : Fin (n + 2) ⥤ SSet.{u}} (η : B ⟶ A)
    (hη : ∀ i, (MorphismProperty.monomorphisms SSet.{u}).rlp (η.app i)) :
    Function.Surjective ((covariantMappingSimplexDiagramMap
      (Functor.whiskerLeft (tailCoface n).toOrderHom.toFunctor η)).app (op ⦋0⦌)) := by
  rintro ⟨f, y⟩
  obtain ⟨z, hz⟩ := surjective_vertices_of_rlp_monomorphisms
    (η.app ((tailCoface n).toOrderHom (f.toOrderHom 0))) (hη _) y
  exact ⟨⟨f, z⟩, Sigma.ext rfl (heq_of_eq hz)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_tailVertex (A : Fin (n + 2) ⥤ SSet.{u})
    (y : (covariantMappingSimplex A) _⦋0⦌)
    (hy : stdSimplex.obj₀Equiv ((covariantMappingSimplexProjection A).app (op ⦋0⦌) y) ≠ 0) :
    ∃ z : (tail A) _⦋0⦌, (covariantMappingSimplexMap A (tailCoface n)).app (op ⦋0⦌) z = y := by
  rcases y with ⟨f, y⟩
  have hn : f.toOrderHom 0 ≠ 0 := by
    intro h
    apply hy
    change (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm f)).toOrderHom 0 = 0
    simpa only [Equiv.apply_symm_apply] using h
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero hn
  let g := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
  have hgf : g ≫ tailCoface n = f := by
    apply SimplexCategory.Hom.ext_zero_left
    change i.succ = f.toOrderHom 0
    exact hi
  subst f
  exact ⟨⟨g, y⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem markedInitialEdge_weakEquivalence_of_monoCase
    (A : Fin (n + 2) ⥤ SSet.{u})
    (hMonoCase : ∀ (B : Fin (n + 2) ⥤ SSet.{u}),
      Mono (B.map (homOfLE (Fin.zero_le (1 : Fin (n + 2))))) →
      SimplicialFunctor.IsFullyFaithful (initialCylinderReplacement B))
    (x : (A.obj 0) _⦋0⦌) (y : (covariantMappingSimplex A) _⦋0⦌)
    (hy : stdSimplex.obj₀Equiv ((covariantMappingSimplexProjection A).app (op ⦋0⦌) y) ≠ 0) :
    simplicialGeometricWeakEquivalences (edgePrecomp (markedInitialEdge A x) y) := by
  obtain ⟨y, rfl⟩ := exists_tailVertex A y hy
  obtain ⟨B, η, hMono, hLift, _, _⟩ := exists_mono_firstTransition_covariantMappingSimplex A
  obtain ⟨x', hx⟩ := surjective_vertices_of_rlp_monomorphisms (η.app 0) (hLift 0) x
  obtain ⟨y', hy⟩ := surjective_tailDiagramMap_vertices η hLift y
  have h := (markedInitialEdge_weakEquivalence_iff_diagramMap η
    (fun i ↦ categoricalEquivalence_of_rlp_monomorphisms (hLift i)) x' y').1
      (markedInitialEdge_weakEquivalence_of_replacement_fullyFaithful B (hMonoCase B hMono) x' y')
  rwa [hx, hy] at h

set_option backward.isDefEq.respectTransparency false in
/-- The original first marked edge of an arbitrary covariant mapping simplex
induces a geometric weak equivalence by precomposition into any vertex
outside the initial fiber. This is the covariant form of HTT Lemma 3.2.2.9. -/
theorem markedInitialEdge_weakEquivalence
    (A : Fin (n + 2) ⥤ SSet.{u})
    (x : (A.obj 0) _⦋0⦌) (y : (covariantMappingSimplex A) _⦋0⦌)
    (hy : stdSimplex.obj₀Equiv ((covariantMappingSimplexProjection A).app (op ⦋0⦌) y) ≠ 0) :
    simplicialGeometricWeakEquivalences (edgePrecomp (markedInitialEdge A x) y) := by
  refine markedInitialEdge_weakEquivalence_of_monoCase A (fun B hB ↦ ?_) x y hy
  let _ := hB
  obtain ⟨hMono, hEq, hSquare⟩ := initialCylinderReplacement_square B
  let _ := hMono
  exact ((SimplicialFunctor.isGeometricEquivalence_iff _).1
    (CoherentRealizationCobaseChange.isGeometricEquivalence_of_realizedMonoCobaseChange
      (covariantMappingSimplexInitialCylinderMap B) IsPushout.of_id_snd hSquare.flip hEq)).1

set_option backward.isDefEq.respectTransparency false in
/-- For a diagram on the walking arrow, the tail attachment is the first transition
followed by the dimension-zero fiber identification. -/
theorem tailAttachment_walkingArrow (A : Fin 2 ⥤ SSet.{u}) :
    tailAttachment A = A.map (homOfLE (Fin.zero_le (1 : Fin 2))) ≫
      (covariantMappingSimplexZeroIso ((tailCoface 0).toOrderHom.toFunctor ⋙ A)).inv := by
  let B := (tailCoface 0).toOrderHom.toFunctor ⋙ A
  let f := A.map (homOfLE (Fin.zero_le (1 : Fin 2)))
  ext d x
  change (covariantMappingSimplexInitialProductMap B).app d
    (f.app d x, (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :
      (A.obj 0) ⟶ Δ[0]).app d x) = (covariantMappingSimplexZeroIso B).inv.app d (f.app d x)
  rw [covariantMappingSimplexInitialProductMap_app, covariantMappingSimplexZeroIso_inv_app]
  let z := stdSimplex.objEquiv ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :
    (A.obj 0) ⟶ Δ[0]).app d x)
  have h : z = SimplexCategory.const d.unop ⦋0⦌ 0 := Subsingleton.elim _ _
  change (⟨z, (B.map (homOfLE (Fin.zero_le (z.toOrderHom 0)))).app d (f.app d x)⟩ :
    (covariantMappingSimplex B).obj d) = ⟨SimplexCategory.const d.unop ⦋0⦌ 0, f.app d x⟩
  rw [h]
  refine Sigma.ext rfl (heq_of_eq ?_)
  have hf : homOfLE (Fin.zero_le ((SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom 0)) =
      𝟙 (0 : Fin 1) := Subsingleton.elim _ _
  rw [hf, B.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- An invertible transition on the walking arrow satisfies the mixed-Hom conclusion
for every vertex of the actual second fiber. -/
theorem markedInitialEdge_weakEquivalence_walkingArrow
    (A : Fin 2 ⥤ SSet.{u}) [IsIso (A.map (homOfLE (Fin.zero_le (1 : Fin 2))))]
    (x : (A.obj 0) _⦋0⦌) (y : (tail A) _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (edgePrecomp (markedInitialEdge A x) ((covariantMappingSimplexMap A (tailCoface 0)).app _ y)) := by
  have h : IsIso (tailAttachment A) := by
    rw [tailAttachment_walkingArrow]
    let f := A.map (homOfLE (Fin.zero_le (1 : Fin 2)))
    let e := covariantMappingSimplexZeroIso ((tailCoface 0).toOrderHom.toFunctor ⋙ A)
    let _ : IsIso f := inferInstanceAs (IsIso (A.map (homOfLE (Fin.zero_le (1 : Fin 2)))))
    change IsIso (f ≫ e.inv)
    infer_instance
  apply markedInitialEdge_weakEquivalence_of_replacement_fullyFaithful A _ x y
  exact ((SimplicialFunctor.isGeometricEquivalence_iff _).1
    (cylinderReplacement_isGeometricEquivalence_of_isIso (isPushout_initialCylinder A))).1

end CovariantMappingSimplexMixedHoms

end

end HigherToposTheory
