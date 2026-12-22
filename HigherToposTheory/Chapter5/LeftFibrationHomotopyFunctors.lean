module

public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter4.CovariantHomActionIso
public import HigherToposTheory.Chapter4.HomotopyCategoryInternalHom
public import HigherToposTheory.Chapter5.LeftFibrationTransport
import all HigherToposTheory.Chapter5.LeftFibrationTransport
public import HigherToposTheory.Chapter5.SpaceTensorAmbientEnrichment
import all HigherToposTheory.Chapter5.SpaceTensorCotensorTransport
public import HigherToposTheory.Chapter5.SpaceTensors

/-!
# The enriched functor of a left fibration

[HTT Notation 4.4.4.8, p. 301](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=319) uses
the `H`-enriched functor `hC ⟶ H` that corresponds to a left fibration `q : E ⟶ C`. Its value at
`y` is the fibre of `q` over `y`, and the mapping spaces of `C` act by transport of the fibres.

For a diagram `p : K ⟶ C`, the functor `F_p` corresponds to the left fibration `C^{p/} ⟶ C` of
Section 4.2.1, which is `fatUndercategoryProjection p`. For a vertex `x`, the functor `F_x` is
corepresented by `x`. For the constant diagram at `x`, the fibre of `C^{p/}` over `y` is
isomorphic to the simplicial set of maps from `K` to the fibre of `C^{x/}` over `y`
(`fatUndercategoryConstFiberIso`). These isomorphisms induce an isomorphism of `H`-enriched
functors from `F_p` to `Map(x, -) ^ [K]`.

The left fibration `C_{p/} ⟶ C` of Section 1.2.9 gives an isomorphic functor
(`simplicialUndercategoryHomotopyActionIso`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open Functor.LaxMonoidal Functor.OplaxMonoidal
open MonoidalClosed (curry uncurry uncurry_curry curry_uncurry)
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalClosed

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "v" => SimplicialMap.homotopyEnrichmentVertex

variable {C E E' K : SSet.{u}}

section Transport

variable {q : E ⟶ C} (hq : leftFibrations q)

/-- Transport of fibres as an action in the homotopy category of spaces. -/
def geometricFibreTransport (y z : C _⦋0⦌) :
    (Q).obj (vertexFibre q y) ⊗ (Q).obj (cylinderMappingFiber y z) ⟶
      (Q).obj (vertexFibre q z) :=
  μ Q _ _ ≫ (Q).map (vertexFibreTransport hq y z)

/-- The constant edge at a vertex as a point of a mapping space. -/
def geometricConstantCylinder (y : C _⦋0⦌) : 𝟙_ H ⟶ (Q).obj (cylinderMappingFiber y y) :=
  ε Q ≫ (Q).map (constantCylinder (𝟙_ SSet.{u}) y)

theorem geometricFibreTransport_constant (y : C _⦋0⦌) :
    (Q).obj (vertexFibre q y) ◁ geometricConstantCylinder y ≫ geometricFibreTransport hq y y =
      (ρ_ _).hom := by
  have h : vertexFibre q y ◁ constantCylinder (𝟙_ SSet.{u}) y ≫ vertexFibreTransport hq y y =
      (ρ_ _).hom ≫ CartesianMonoidalCategory.lift (𝟙 _) (constantCylinder _ y) ≫
        vertexFibreTransport hq y y := by
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id, rightUnitor_hom]
    · rw [whiskerLeft_snd, Category.assoc, lift_snd, comp_constantCylinder, comp_constantCylinder]
  rw [geometricConstantCylinder, geometricFibreTransport, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, μ_natural_right_assoc, ← Functor.map_comp, h, Functor.map_comp,
    vertexFibreTransport_constant, CategoryTheory.Functor.map_id, Category.comp_id,
    Functor.LaxMonoidal.right_unitality]

theorem geometricFibreTransport_comp [C.Quasicategory] (x y z : C _⦋0⦌) :
    (Q).obj (vertexFibre q x) ◁ geometricCylinderPostcomposition x y z ≫
        geometricFibreTransport hq x z =
      (α_ _ _ _).inv ≫ geometricFibreTransport hq x y ▷ _ ≫ geometricFibreTransport hq y z := by
  let A := vertexFibre q x
  let B := cylinderMappingFiber x y
  let B' := cylinderMappingFiber y z
  have h := vertexFibreTransport_comp hq (fst A (B ⊗ B')) (snd A (B ⊗ B') ≫ fst B B')
    (snd A (B ⊗ B') ≫ snd B B')
  have h₁ : CartesianMonoidalCategory.lift (fst A (B ⊗ B'))
      (CartesianMonoidalCategory.lift (snd A (B ⊗ B') ≫ fst B B') (snd A (B ⊗ B') ≫ snd B B') ≫
        cylinderPostcomposition x y z) = A ◁ cylinderPostcomposition x y z := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, whiskerLeft_fst]
    · rw [lift_snd, whiskerLeft_snd, ← comp_lift, lift_fst_snd, Category.comp_id]
  have h₂ : CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (fst A (B ⊗ B')) (snd A (B ⊗ B') ≫ fst B B') ≫
        vertexFibreTransport hq x y) (snd A (B ⊗ B') ≫ snd B B') =
      (α_ A B B').inv ≫ vertexFibreTransport hq x y ▷ B' := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, whiskerRight_fst, ← Category.assoc]
      congr 1
    · rw [lift_snd, Category.assoc, whiskerRight_snd, associator_inv_snd]
  rw [h₁, h₂] at h
  simp only [geometricFibreTransport, geometricCylinderPostcomposition,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [μ_natural_right_assoc, μ_natural_left_assoc, ← Functor.map_comp, ← Functor.map_comp, h,
    Category.assoc, Functor.map_comp, ← Functor.LaxMonoidal.associativity_inv_assoc]

end Transport

section FixedSource

/-- For the arrows with source `x`, transport of fibres is composition of mapping spaces. -/
theorem geometricFibreTransport_fixedSource [C.Quasicategory] (x y z : C _⦋0⦌) :
    geometricFibreTransport (leftFibrations_fixedSourceArrowsTarget x) y z ≫
        (Q).map (fixedSourceTargetFiberIso x z).hom =
      (Q).map (fixedSourceTargetFiberIso x y).hom ▷ _ ≫ geometricCylinderPostcomposition x y z := by
  let hq := leftFibrations_fixedSourceArrowsTarget x
  let A := vertexFibre (fixedSourceArrowsTarget x) y
  let L := (VertexFibreTransport.nonempty hq (fst A (cylinderMappingFiber y z)) (snd _ _)).some
  let l : CylinderTargetLift
      (fst A (cylinderMappingFiber y z) ≫ (fixedSourceTargetFiberIso x y).hom)
      (snd _ _) :=
    { lift := L.lift
      target := L.target
      source := by
        rw [L.source, Category.assoc, cylinderToFixedSource, Iso.hom_inv_id_assoc] }
  have hl : l.result = vertexFibreTransport hq y z ≫ (fixedSourceTargetFiberIso x z).hom := rfl
  let : (cylinderMappingFiber x z).KanComplex := cylinderMappingFiber_kanComplex x z
  have h := (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2
    ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 l.result_class)
  have h' : CartesianMonoidalCategory.lift
      (fst A (cylinderMappingFiber y z) ≫ (fixedSourceTargetFiberIso x y).hom) (snd _ _) =
      (fixedSourceTargetFiberIso x y).hom ▷ cylinderMappingFiber y z := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, whiskerRight_fst]
    · rw [lift_snd, whiskerRight_snd]
  rw [hl, h'] at h
  rw [geometricFibreTransport, geometricCylinderPostcomposition, Category.assoc,
    ← Functor.map_comp, h, μ_natural_left_assoc, ← Functor.map_comp]

/-- The identity of the enriched homotopy category is the constant edge. -/
theorem eId_ambientEnrichedHomIso [C.Quasicategory] (y : C _⦋0⦌) :
    eId H (v C y) ≫ (ambientEnrichedHomIso y y).hom = geometricConstantCylinder y := by
  let M := (Q).obj (cylinderMappingFiber y y)
  let e : 𝟙_ H ⟶ M := eId H (v C y) ≫ (ambientEnrichedHomIso y y).hom
  let d : 𝟙_ H ⟶ M := geometricConstantCylinder y
  let m : M ⊗ M ⟶ M := geometricCylinderPostcomposition y y y
  have he : (λ_ M).inv ≫ e ▷ M ≫ m = 𝟙 M := by
    apply (cancel_epi (ambientEnrichedHomIso y y).hom).1
    have h := ambientEnrichedHomIso_comp y y y
    rw [Category.comp_id, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      comp_whiskerRight, Category.assoc]
    rw [tensorHom_def, Category.assoc] at h
    rw [← h]
    exact e_id_comp_assoc H (v C y) (v C y) _
  have hd : (ρ_ M).inv ≫ M ◁ d ≫ m = 𝟙 M := by
    let i := (Q).mapIso (fixedSourceTargetFiberIso y y)
    apply (cancel_epi i.hom).1
    have h := geometricFibreTransport_constant (leftFibrations_fixedSourceArrowsTarget y) y
    have h' := geometricFibreTransport_fixedSource y y y
    rw [Category.comp_id, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    change _ ≫ _ ≫ (Q).map (fixedSourceTargetFiberIso y y).hom ▷ _ ≫
      geometricCylinderPostcomposition y y y = _
    rw [← h', reassoc_of% h, Iso.inv_hom_id_assoc]
    rfl
  change e = d
  calc e = e ≫ (ρ_ M).inv ≫ M ◁ d ≫ m := by rw [hd, Category.comp_id]
    _ = (ρ_ _).inv ≫ (e ⊗ₘ d) ≫ m := by
      rw [rightUnitor_inv_naturality_assoc, tensorHom_def, Category.assoc]
    _ = d ≫ (λ_ M).inv ≫ e ▷ M ≫ m := by
      rw [leftUnitor_inv_naturality_assoc, tensorHom_def', Category.assoc, unitors_inv_equal]
    _ = d := by rw [he, Category.comp_id]

end FixedSource

private theorem conjugate_action {V : Type*} [Category* V] [MonoidalCategory V]
    {A A' A₀ B B₀ D D' D₀ : V} (act : A ⊗ B ⟶ D) (a : A ⟶ A') (d : D ⟶ D') (i : A₀ ≅ A')
    (j : B₀ ≅ B) (k : D₀ ≅ D') (m : A' ⊗ B ⟶ D') (c : A₀ ⊗ B₀ ⟶ D₀)
    (h : act ≫ d = a ▷ B ≫ m) (h' : c ≫ k.hom = (i.hom ⊗ₘ j.hom) ≫ m) :
    act ≫ d ≫ k.inv = (a ≫ i.inv) ▷ B ≫ A₀ ◁ j.inv ≫ c := by
  have hc : c = (i.hom ⊗ₘ j.hom) ≫ m ≫ k.inv := by
    rw [← Category.assoc, ← h', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% h, hc, tensorHom_def', Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]

section Functor

variable [C.Quasicategory]

/-- The objects of the enriched homotopy category are the vertices. -/
def homotopyEnrichmentVertexEquiv (C : SSet.{u}) :
    C _⦋0⦌ ≃ SimplicialMap.homotopyEnrichment C where
  toFun := v C
  invFun := coherentRealizationObjectsIso.hom.app C
  left_inv x := Iso.inv_hom_id_app_apply coherentRealizationObjectsIso C x
  right_inv x := Iso.hom_inv_id_app_apply coherentRealizationObjectsIso C x

omit [C.Quasicategory] in
theorem homotopyEnrichmentVertexEquiv_apply (y : C _⦋0⦌) :
    homotopyEnrichmentVertexEquiv C y = v C y := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The functor `hC ⟶ H` corresponding to a left fibration `q : E ⟶ C`: its values are the
fibres, on which the mapping spaces of `C` act by transport. -/
def leftFibrationHomotopyAction {q : E ⟶ C} (hq : leftFibrations q) :
    CovariantHomAction H (SimplicialMap.homotopyEnrichment C) :=
  CovariantHomAction.ofLabels (homotopyEnrichmentVertexEquiv C)
    (fun y ↦ (Q).obj (vertexFibre q y))
    (fun y z ↦ (Q).obj (vertexFibre q y) ◁ (ambientEnrichedHomIso y z).hom ≫
      geometricFibreTransport hq y z)
    (fun y ↦ by
      change _ ◁ eId H (v C y) ≫ _ = _
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, eId_ambientEnrichedHomIso,
        geometricFibreTransport_constant])
    (fun x y z ↦ by
      change _ ◁ eComp H (v C x) (v C y) (v C z) ≫ _ = _
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ambientEnrichedHomIso_comp,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, geometricFibreTransport_comp,
        tensorHom_def]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_inv_naturality_middle_assoc]
      rfl)

/-- The value at a vertex is the fibre. -/
def leftFibrationHomotopyActionObjIso {q : E ⟶ C} (hq : leftFibrations q) (y : C _⦋0⦌) :
    (leftFibrationHomotopyAction hq).obj (v C y) ≅ (Q).obj (vertexFibre q y) :=
  CovariantHomAction.ofLabelsObjIso (φ := homotopyEnrichmentVertexEquiv C) y

/-- The mapping spaces act by transport of the fibres. -/
@[reassoc]
theorem leftFibrationHomotopyAction_act {q : E ⟶ C} (hq : leftFibrations q) (y z : C _⦋0⦌) :
    (leftFibrationHomotopyAction hq).act (v C y) (v C z) ≫
        (leftFibrationHomotopyActionObjIso hq z).hom =
      (leftFibrationHomotopyActionObjIso hq y).hom ▷ _ ≫
        (Q).obj (vertexFibre q y) ◁ (ambientEnrichedHomIso y z).hom ≫
          geometricFibreTransport hq y z :=
  CovariantHomAction.ofLabels_act (φ := homotopyEnrichmentVertexEquiv C) y z

/-- Fibrewise isomorphisms that commute with transport give an isomorphism of functors. -/
def leftFibrationHomotopyActionIsoMk {q : E ⟶ C} (hq : leftFibrations q)
    {G : CovariantHomAction H (SimplicialMap.homotopyEnrichment C)}
    (e : ∀ y, (Q).obj (vertexFibre q y) ≅ G.obj (v C y))
    (he : ∀ y z, geometricFibreTransport hq y z ≫ (e z).hom =
      (e y).hom ▷ _ ≫ G.obj (v C y) ◁ (ambientEnrichedHomIso y z).inv ≫
        G.act (v C y) (v C z)) :
    (leftFibrationHomotopyAction hq).Iso G :=
  CovariantHomAction.Iso.ofLabels (homotopyEnrichmentVertexEquiv C)
    (fun y ↦ leftFibrationHomotopyActionObjIso hq y ≪≫ e y) (fun y z ↦ by
      change (leftFibrationHomotopyAction hq).act (v C y) (v C z) ≫
        (leftFibrationHomotopyActionObjIso hq z).hom ≫ (e z).hom =
          ((leftFibrationHomotopyActionObjIso hq y).hom ≫ (e y).hom) ▷ _ ≫
            G.act (v C y) (v C z)
      rw [leftFibrationHomotopyAction_act_assoc, he, comp_whiskerRight, Category.assoc,
        whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp])

theorem leftFibrationHomotopyActionIsoMk_app {q : E ⟶ C} (hq : leftFibrations q)
    {G : CovariantHomAction H (SimplicialMap.homotopyEnrichment C)}
    (e : ∀ y, (Q).obj (vertexFibre q y) ≅ G.obj (v C y))
    (he : ∀ y z, geometricFibreTransport hq y z ≫ (e z).hom =
      (e y).hom ▷ _ ≫ G.obj (v C y) ◁ (ambientEnrichedHomIso y z).inv ≫
        G.act (v C y) (v C z)) (y : C _⦋0⦌) :
    (leftFibrationHomotopyActionIsoMk hq e he).app (v C y) =
      leftFibrationHomotopyActionObjIso hq y ≪≫ e y :=
  CovariantHomAction.Iso.ofLabels_app (homotopyEnrichmentVertexEquiv C) _ _ y

/-- A map of left fibrations over `C` that is an equivalence on fibres gives an isomorphism
of the corresponding functors. -/
def leftFibrationHomotopyActionMapIso {q : E ⟶ C} {q' : E' ⟶ C} (hq : leftFibrations q)
    (hq' : leftFibrations q') (g : E ⟶ E') (hg : g ≫ q' = q)
    (h : ∀ y, IsIso ((Q).map (vertexFibreMap g hg y))) :
    (leftFibrationHomotopyAction hq).Iso (leftFibrationHomotopyAction hq') :=
  leftFibrationHomotopyActionIsoMk hq
    (fun y ↦ @asIso _ _ _ _ _ (h y) ≪≫ (leftFibrationHomotopyActionObjIso hq' y).symm)
    (fun y z ↦ by
      apply (cancel_mono (leftFibrationHomotopyActionObjIso hq' z).hom).1
      have hm := vertexFibreTransport_map hq hq' g hg y z
      simp only [Category.assoc, Iso.trans_hom, asIso_hom, Iso.symm_hom, Iso.inv_hom_id,
        Category.comp_id, comp_whiskerRight]
      rw [leftFibrationHomotopyAction_act, whisker_exchange_assoc, inv_hom_whiskerRight_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, geometricFibreTransport,
        geometricFibreTransport, Category.assoc, ← Functor.map_comp, hm, Functor.map_comp,
        μ_natural_left_assoc])

theorem leftFibrationHomotopyActionMapIso_app_hom {q : E ⟶ C} {q' : E' ⟶ C}
    (hq : leftFibrations q) (hq' : leftFibrations q') (g : E ⟶ E') (hg : g ≫ q' = q)
    (h : ∀ y, IsIso ((Q).map (vertexFibreMap g hg y))) (y : C _⦋0⦌) :
    ((leftFibrationHomotopyActionMapIso hq hq' g hg h).app (v C y)).hom =
      (leftFibrationHomotopyActionObjIso hq y).hom ≫ (Q).map (vertexFibreMap g hg y) ≫
        (leftFibrationHomotopyActionObjIso hq' y).inv := by
  rw [leftFibrationHomotopyActionMapIso, leftFibrationHomotopyActionIsoMk_app]
  rfl

/-- The arrows with source `x` correspond to the functor `Map(x, -)`. -/
def fixedSourceHomotopyActionIso (x : C _⦋0⦌) :
    (leftFibrationHomotopyAction (leftFibrations_fixedSourceArrowsTarget x)).Iso
      (CovariantHomAction.homOutOf (V := SimplicialGeometricHomotopyCategory.{u}) (v C x)) :=
  leftFibrationHomotopyActionIsoMk _
    (fun y ↦ (Q).mapIso (fixedSourceTargetFiberIso x y) ≪≫ (ambientEnrichedHomIso x y).symm)
    (fun y z ↦
      conjugate_action _ _ _ (ambientEnrichedHomIso x y) (ambientEnrichedHomIso y z)
        (ambientEnrichedHomIso x z) (geometricCylinderPostcomposition x y z) _
        (geometricFibreTransport_fixedSource x y z) (ambientEnrichedHomIso_comp x y z))

end Functor

section Cotensor

/-- For a Kan complex `Y`, the image of `Y ^ A` in `H` is the internal Hom. -/
def geometricFunctionComplexIso (A Y : SSet.{u}) [Y.KanComplex] :
    (Q).obj ((ihom A).obj Y) ≅ (ihom ((Q).obj A)).obj ((Q).obj Y) :=
  have : IsIso (curry (geometricEvaluation A Y)) := by
    apply isIso_of_yoneda_map_bijective
    intro X
    constructor
    · intro f g h
      apply (bijective_whiskerLeft_geometricEvaluation A Y X).1
      apply MonoidalClosed.curry_injective
      simpa only [MonoidalClosed.curry_natural_left] using h
    · intro g
      obtain ⟨f, hf⟩ := (bijective_whiskerLeft_geometricEvaluation A Y X).2 (uncurry g)
      refine ⟨f, ?_⟩
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, uncurry_curry]
      exact hf
  asIso (curry (geometricEvaluation A Y))

theorem whiskerLeft_geometricFunctionComplexIso_ev (A Y : SSet.{u}) [Y.KanComplex] :
    (Q).obj A ◁ (geometricFunctionComplexIso A Y).hom ≫ (ihom.ev _).app _ =
      geometricEvaluation A Y := by
  change _ ◁ curry (geometricEvaluation A Y) ≫ _ = _
  rw [← MonoidalClosed.uncurry_eq, uncurry_curry]

/-- The comparison with the internal Hom is natural for maps of Kan complexes. -/
@[reassoc]
theorem geometricFunctionComplexIso_naturality (A : SSet.{u}) {Y Z : SSet.{u}} [Y.KanComplex]
    [Z.KanComplex] (f : Y ⟶ Z) :
    (Q).map ((ihom A).map f) ≫ (geometricFunctionComplexIso A Z).hom =
      (geometricFunctionComplexIso A Y).hom ≫ (ihom ((Q).obj A)).map ((Q).map f) := by
  have h : geometricEvaluation A Y = μ Q A _ ≫ (Q).map ((ihom.ev A).app Y) := by
    have h := whiskerLeft_map_geometricEvaluation (𝟙 ((ihom A).obj Y))
    rwa [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
    whiskerLeft_geometricFunctionComplexIso_ev, ihom.ev_naturality, ← Category.assoc,
    whiskerLeft_geometricFunctionComplexIso_ev, whiskerLeft_map_geometricEvaluation,
    MonoidalClosed.uncurry_eq, ihom.ev_naturality, Functor.map_comp, h, Category.assoc]

variable {q : E ⟶ C} (hq : leftFibrations q)

private theorem uncurry_cotensorFibreIso {B : SSet.{u}} {y : C _⦋0⦌}
    (a : B ⟶ vertexFibre (leftFibrationCotensorProjection q K) y) :
    uncurry (a ≫ (leftFibrationCotensorFibreIso q K (SSet.const y)).hom) ≫
        vertexFibreInclusion q y =
      uncurry (a ≫ vertexFibreInclusion (leftFibrationCotensorProjection q K) y ≫
        cotensorFst q K) := by
  rw [← MonoidalClosed.uncurry_natural_right, Category.assoc,
    leftFibrationCotensorFibreIso_hom_fst]

/-- Transport in a cotensor is pointwise transport. -/
theorem vertexFibreTransport_cotensor (y z : C _⦋0⦌) :
    (Q).map (uncurry (vertexFibreTransport (leftFibrations_cotensor hq K) y z ≫
        (leftFibrationCotensorFibreIso q K (SSet.const z)).hom)) =
      (Q).map ((α_ _ _ _).inv ≫
        uncurry (leftFibrationCotensorFibreIso q K (SSet.const y)).hom ▷ _ ≫
          vertexFibreTransport hq y z) := by
  let hq' := leftFibrations_cotensor hq K
  let F := vertexFibre (leftFibrationCotensorProjection q K) y
  let M := cylinderMappingFiber y z
  let L := (VertexFibreTransport.nonempty hq' (fst F M) (snd _ _)).some
  let i (y : C _⦋0⦌) := (leftFibrationCotensorFibreIso q K (SSet.const y : Δ[0] ⟶ C)).hom
  let l : VertexFibreTransport q (uncurry (fst F M ≫ i y)) (snd K (F ⊗ M) ≫ snd F M) :=
    { lift := leftFibrationCotensorUncurryCylinder q L.lift
      target := by
        rw [leftFibrationCotensorUncurryCylinder_target q L.lift _ L.target,
          cylinderFamilyPrism_precomp]
      source := by
        rw [uncurry_cotensorFibreIso, ← Category.assoc (fst F M), ← L.source,
          leftFibrationCotensorUncurryCylinder]
        rw [← Category.assoc,
          show SSet.ι₀ ≫ (α_ K (F ⊗ M) (Δ[1] : SSet.{u})).hom = K ◁ SSet.ι₀ from rfl,
          ← MonoidalClosed.uncurry_natural_left, Category.assoc] }
  have hl : l.result = uncurry (L.result ≫ i z) := by
    apply vertexFibre_hom_ext
    rw [l.result_inclusion, uncurry_cotensorFibreIso, ← Category.assoc L.result,
      L.result_inclusion]
    change SSet.ι₁ ≫ leftFibrationCotensorUncurryCylinder q L.lift = _
    rw [leftFibrationCotensorUncurryCylinder]
    rw [← Category.assoc,
      show SSet.ι₁ ≫ (α_ K (F ⊗ M) (Δ[1] : SSet.{u})).hom = K ◁ SSet.ι₁ from rfl,
      ← MonoidalClosed.uncurry_natural_left, Category.assoc]
  have h := l.result_class hq
  rw [hl] at h
  refine h.trans (congrArg (Q).map ?_)
  rw [← Category.assoc (α_ _ _ _).inv]
  congr 1

variable [C.Quasicategory]

/-- Transport of fibres in terms of the action on the values. -/
theorem leftFibrationHomotopyActionObjIso_inv_act (y z : C _⦋0⦌) :
    (leftFibrationHomotopyActionObjIso hq y).inv ▷ _ ≫ _ ◁ (ambientEnrichedHomIso y z).inv ≫
        (leftFibrationHomotopyAction hq).act (v C y) (v C z) =
      geometricFibreTransport hq y z ≫ (leftFibrationHomotopyActionObjIso hq z).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, leftFibrationHomotopyAction_act,
    whisker_exchange_assoc, inv_hom_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

omit [C.Quasicategory] in
private theorem geometricFibreTransport_cotensor (y z : C _⦋0⦌)
    [(vertexFibre q y).KanComplex] [(vertexFibre q z).KanComplex] :
    (Q).obj K ◁ (geometricFibreTransport (leftFibrations_cotensor hq K) y z ≫
        (Q).map (leftFibrationCotensorFibreIso q K (SSet.const z)).hom ≫
          (geometricFunctionComplexIso K (vertexFibre q z)).hom) ≫ (ihom.ev _).app _ =
      (α_ _ _ _).inv ≫
        ((Q).obj K ◁ ((Q).map (leftFibrationCotensorFibreIso q K (SSet.const y)).hom ≫
          (geometricFunctionComplexIso K (vertexFibre q y)).hom) ≫ (ihom.ev _).app _) ▷ _ ≫
        geometricFibreTransport hq y z := by
  have h := vertexFibreTransport_cotensor (K := K) hq y z
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_geometricFunctionComplexIso_ev]
  rw [whiskerLeft_map_geometricEvaluation, whiskerLeft_map_geometricEvaluation,
    geometricFibreTransport, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    μ_natural_right_assoc, ← Functor.map_comp, ← MonoidalClosed.uncurry_natural_left, h,
    geometricFibreTransport, comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
    ← Functor.map_comp, Functor.map_comp, ← Functor.LaxMonoidal.associativity_inv_assoc]

/-- The cotensor `q ^ K` over `C` corresponds to the functor `y ↦ [K, E_y]`. -/
def cotensorHomotopyActionIso (K : SSet.{u}) :
    (leftFibrationHomotopyAction (leftFibrations_cotensor hq K)).Iso
      ((leftFibrationHomotopyAction hq).cotensor ((Q).obj K)) :=
  have (y : C _⦋0⦌) : (vertexFibre q y).KanComplex := kanComplex_vertexFibre hq y
  leftFibrationHomotopyActionIsoMk _
    (fun y ↦ (Q).mapIso (leftFibrationCotensorFibreIso q K (SSet.const y)) ≪≫
      geometricFunctionComplexIso K (vertexFibre q y) ≪≫
      (ihom ((Q).obj K)).mapIso (leftFibrationHomotopyActionObjIso hq y).symm)
    (fun y z ↦ by
      have h := CovariantHomAction.comp_ihomMap_eq_cotensorAct ((Q).obj K)
        (leftFibrationHomotopyAction hq) (geometricFibreTransport_cotensor (K := K) hq y z)
        (leftFibrationHomotopyActionObjIso_inv_act hq y z)
      simp only [Category.assoc] at h
      simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc] using! h)

theorem cotensorHomotopyActionIso_app_hom (K : SSet.{u}) (y : C _⦋0⦌)
    [(vertexFibre q y).KanComplex] :
    ((cotensorHomotopyActionIso hq K).app (v C y)).hom =
      (leftFibrationHomotopyActionObjIso (leftFibrations_cotensor hq K) y).hom ≫
        (Q).map (leftFibrationCotensorFibreIso q K (SSet.const y)).hom ≫
          (geometricFunctionComplexIso K (vertexFibre q y)).hom ≫
            (ihom ((Q).obj K)).map (leftFibrationHomotopyActionObjIso hq y).inv := by
  rw [cotensorHomotopyActionIso, leftFibrationHomotopyActionIsoMk_app]
  rfl

end Cotensor

section Undercategories

variable [C.Quasicategory]

/-- **HTT Notation 4.4.4.8.** The functor `F_p : hC ⟶ H` of a diagram `p : K ⟶ C`, which
corresponds to the left fibration `C^{p/} ⟶ C`. -/
@[expose] def undercategoryHomotopyAction (p : K ⟶ C) :
    CovariantHomAction H (SimplicialMap.homotopyEnrichment C) :=
  leftFibrationHomotopyAction ((isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_fatUndercategoryProjection p))

/-- **HTT Notation 4.4.4.8.** The functor `F_p` as an `H`-enriched functor. -/
@[expose] def undercategoryHomotopyFunctor (p : K ⟶ C) :
    EnrichedFunctor SimplicialGeometricHomotopyCategory.{u} (SimplicialMap.homotopyEnrichment C)
      SimplicialGeometricHomotopyCategory.{u} :=
  covariantHomActionEquiv.symm (undercategoryHomotopyAction p)

/-- `F_p(y)` is the fibre of `C^{p/}` over `y`. -/
def undercategoryHomotopyActionObjIso (p : K ⟶ C) (y : C _⦋0⦌) :
    (undercategoryHomotopyAction p).obj (v C y) ≅
      (Q).obj (fatUndercategoryFiber p (SSet.const y)) :=
  leftFibrationHomotopyActionObjIso _ y

/-- The functor `hC ⟶ H` of a diagram `p`, defined with the left fibration `C_{p/} ⟶ C`. -/
@[expose] def simplicialUndercategoryHomotopyAction (p : K ⟶ C) :
    CovariantHomAction H (SimplicialMap.homotopyEnrichment C) :=
  leftFibrationHomotopyAction ((isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection p))

/-- The comparison `C_{p/} ⟶ C^{p/}` identifies the two functors of a diagram. -/
def simplicialUndercategoryHomotopyActionIso (p : K ⟶ C) :
    (simplicialUndercategoryHomotopyAction p).Iso (undercategoryHomotopyAction p) :=
  leftFibrationHomotopyActionMapIso _ _ (fatUndercategoryComparison p)
    (fatUndercategoryComparison_projection p) (fun y ↦ by
      have h : vertexFibreMap (fatUndercategoryComparison p)
          (fatUndercategoryComparison_projection p) y =
          fatUndercategoryFiberComparison p (SSet.const y) := by
        apply vertexFibre_hom_ext
        rw [vertexFibreMap_inclusion]
        exact (fatUndercategoryFiberComparison_fst p _).symm
      rw [h]
      let := kanComplex_simplicialUndercategoryFiber p (SSet.const y)
      let := kanComplex_fatUndercategoryFiber p (SSet.const y)
      exact Localization.inverts Q simplicialGeometricWeakEquivalences _
        (simplicialGeometricWeakEquivalences_of_homotopyInverse
          (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison p _)))

private def pointIso (x : C _⦋0⦌) :
    fatUndercategory (SSet.const x : Δ[0] ⟶ C) ≅ fixedSourceArrows x :=
  fatUndercategoryPointIso (SSet.const x) ≪≫
    eqToIso (congrArg fixedSourceArrows (SSet.yonedaEquiv_const x))

omit [C.Quasicategory] in
private theorem pointIso_target (x : C _⦋0⦌) :
    (pointIso x).hom ≫ fixedSourceArrowsTarget x = fatUndercategoryProjection (SSet.const x) := by
  have h {z : C _⦋0⦌} (hz : z = x) :
      eqToHom (congrArg fixedSourceArrows hz) ≫ fixedSourceArrowsTarget x =
        fixedSourceArrowsTarget z := by
    subst hz
    exact Category.id_comp _
  rw [pointIso, Iso.trans_hom, eqToIso.hom, Category.assoc,
    h (SSet.yonedaEquiv_const x), fatUndercategoryPointIso_hom_target]

/-- The fibre of `C^{x/}` over `y` is the fibre of the arrows with source `x`. -/
private def pointFibreIso (x y : C _⦋0⦌) :
    fatUndercategoryFiber (SSet.const x : Δ[0] ⟶ C) (SSet.const y) ≅
      vertexFibre (fixedSourceArrowsTarget x) y :=
  vertexFibreMapIso (pointIso x) (pointIso_target x) y

private def constantFibreCotensorIso (K : SSet.{u}) (x y : C _⦋0⦌) :
    fatUndercategoryFiber (SSet.const x : K ⟶ C) (SSet.const y) ≅
      vertexFibre (leftFibrationCotensorProjection (fixedSourceArrowsTarget x) K) y :=
  vertexFibreMapIso ((Over.forget C).mapIso (fatConstantConeCotensorIso (K := K) x))
    (Over.w (fatConstantConeCotensorIso (K := K) x).hom) y

omit [C.Quasicategory] in
/-- The isomorphism of simplicial sets in HTT Notation 4.4.4.8: for the constant diagram
`p : K ⟶ C` at `x`, the fibre of `C^{p/}` over `y` is the simplicial set of maps from `K` to the
fibre of `C^{x/}` over `y`. Here `C` can be any simplicial set. -/
def fatUndercategoryConstFiberIso (K : SSet.{u}) (x y : C _⦋0⦌) :
    fatUndercategoryFiber (SSet.const x : K ⟶ C) (SSet.const y) ≅
      (ihom K).obj (fatUndercategoryFiber (SSet.const x : Δ[0] ⟶ C) (SSet.const y)) :=
  constantFibreCotensorIso K x y ≪≫
    leftFibrationCotensorFibreIso (fixedSourceArrowsTarget x) K (SSet.const y) ≪≫
    (ihom K).mapIso (pointFibreIso x y).symm

/-- For a vertex `x`, the functor `F_x` of `C^{x/} ⟶ C` is `Map(x, -)`. -/
def undercategoryHomotopyActionVertexIso (x : C _⦋0⦌) :
    (undercategoryHomotopyAction (SSet.const x : Δ[0] ⟶ C)).Iso
      (CovariantHomAction.homOutOf (V := SimplicialGeometricHomotopyCategory.{u}) (v C x)) :=
  (leftFibrationHomotopyActionMapIso _ (leftFibrations_fixedSourceArrowsTarget x) _
    (pointIso_target x) (fun y ↦ inferInstanceAs (IsIso ((Q).map (pointFibreIso x y).hom)))).trans
    (fixedSourceHomotopyActionIso x)

/-- The functor `F_x` is corepresented by `x` and the point of `F_x(x)` that corresponds to the
identity. -/
theorem undercategoryHomotopyFunctor_vertex_isCorepresentedBy (x : C _⦋0⦌) :
    IsEnrichedCorepresentedBy (undercategoryHomotopyFunctor (SSet.const x : Δ[0] ⟶ C)) (v C x)
      (eId SimplicialGeometricHomotopyCategory.{u} (v C x) ≫
        ((undercategoryHomotopyActionVertexIso x).app (v C x)).inv) := by
  refine (isEnrichedCorepresentedBy_symm_iff _ _).2 ?_
  refine ((undercategoryHomotopyActionVertexIso x).isCorepresentedBy_comp_inv_iff _).2 ?_
  exact CovariantHomAction.homOutOf_isCorepresentedBy _

/-- For the constant diagram at `x`, the functor `F_p` is `Map(x, -) ^ [K]`, by an isomorphism
that commutes with the action of all mapping spaces of `C`. -/
def undercategoryHomotopyActionConstIso (K : SSet.{u}) (x : C _⦋0⦌) :
    (undercategoryHomotopyAction (SSet.const x : K ⟶ C)).Iso
      ((CovariantHomAction.homOutOf (V := SimplicialGeometricHomotopyCategory.{u})
        (v C x)).cotensor ((Q).obj K)) :=
  (leftFibrationHomotopyActionMapIso _
    (leftFibrations_cotensor (leftFibrations_fixedSourceArrowsTarget x) K) _
    (Over.w (fatConstantConeCotensorIso (K := K) x).hom)
    (fun y ↦ inferInstanceAs (IsIso ((Q).map (constantFibreCotensorIso K x y).hom)))).trans
    ((cotensorHomotopyActionIso _ K).trans ((fixedSourceHomotopyActionIso x).cotensor _))

/-- For the constant diagram at `x`, the values of `F_p` are `Map(x, y) ^ [K]`. -/
def undercategoryHomotopyActionConstObjIso (K : SSet.{u}) (x y : C _⦋0⦌) :
    (undercategoryHomotopyAction (SSet.const x : K ⟶ C)).obj (v C y) ≅
      (ihom ((Q).obj K)).obj (homotopyMappingSpace C x y) :=
  (undercategoryHomotopyActionConstIso K x).app (v C y)

private theorem cancel_middle {V : Type*} [Category* V] {A B D D' M N P R : V} (a : A ⟶ B)
    (b : B ⟶ D) (i : D' ≅ D) (c : D ⟶ M) (d : M ⟶ N) (e : N ⟶ P) (f : P ⟶ R) :
    (a ≫ b ≫ i.inv) ≫ (i.hom ≫ c ≫ d ≫ e) ≫ f = a ≫ b ≫ c ≫ d ≫ e ≫ f := by
  simp

/-- The isomorphism `F_p ≅ Map(x, -) ^ [K]` is induced by the isomorphisms of fibres
`fatUndercategoryConstFiberIso`. So these isomorphisms are natural in `H`, as stated in HTT
Notation 4.4.4.8. -/
theorem undercategoryHomotopyActionConstIso_app (K : SSet.{u}) (x y : C _⦋0⦌)
    [(fatUndercategoryFiber (SSet.const x : Δ[0] ⟶ C) (SSet.const y)).KanComplex] :
    ((undercategoryHomotopyActionConstIso K x).app (v C y)).hom =
      (undercategoryHomotopyActionObjIso (SSet.const x : K ⟶ C) y).hom ≫
        (Q).map (fatUndercategoryConstFiberIso K x y).hom ≫
          (geometricFunctionComplexIso K _).hom ≫
            (ihom ((Q).obj K)).map ((undercategoryHomotopyActionObjIso _ y).inv ≫
              ((undercategoryHomotopyActionVertexIso x).app (v C y)).hom) := by
  let : (vertexFibre (fixedSourceArrowsTarget x) y).KanComplex :=
    kanComplex_vertexFibre (leftFibrations_fixedSourceArrowsTarget x) y
  have h₁ : ((undercategoryHomotopyActionConstIso K x).app (v C y)).hom =
      (undercategoryHomotopyActionObjIso (SSet.const x : K ⟶ C) y).hom ≫
        (Q).map (constantFibreCotensorIso K x y).hom ≫
          (Q).map (leftFibrationCotensorFibreIso (fixedSourceArrowsTarget x) K
            (SSet.const y)).hom ≫
          (geometricFunctionComplexIso K (vertexFibre (fixedSourceArrowsTarget x) y)).hom ≫
            (ihom ((Q).obj K)).map ((leftFibrationHomotopyActionObjIso
              (leftFibrations_fixedSourceArrowsTarget x) y).inv ≫
                ((fixedSourceHomotopyActionIso x).app (v C y)).hom) := by
    change ((leftFibrationHomotopyActionMapIso _ _ _ _ _).app (v C y)).hom ≫
      ((cotensorHomotopyActionIso _ K).app (v C y)).hom ≫
        (((fixedSourceHomotopyActionIso x).cotensor ((Q).obj K)).app (v C y)).hom = _
    rw [CovariantHomAction.Iso.cotensor_app_hom, leftFibrationHomotopyActionMapIso_app_hom,
      cotensorHomotopyActionIso_app_hom,
      Functor.map_comp]
    exact cancel_middle _ _ (leftFibrationHomotopyActionObjIso _ y) _ _ _ _
  have h₂ : (undercategoryHomotopyActionObjIso _ y).inv ≫
      ((undercategoryHomotopyActionVertexIso x).app (v C y)).hom =
        (Q).map (pointFibreIso x y).hom ≫ (leftFibrationHomotopyActionObjIso
          (leftFibrations_fixedSourceArrowsTarget x) y).inv ≫
            ((fixedSourceHomotopyActionIso x).app (v C y)).hom := by
    change _ ≫ ((leftFibrationHomotopyActionMapIso _ _ _ _ _).app (v C y)).hom ≫
      ((fixedSourceHomotopyActionIso x).app (v C y)).hom = _
    rw [leftFibrationHomotopyActionMapIso_app_hom, undercategoryHomotopyActionObjIso]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  rw [h₁, h₂, (ihom ((Q).obj K)).map_comp ((Q).map _), fatUndercategoryConstFiberIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp, Category.assoc]
  have h₃ : (Q).map ((ihom K).map (pointFibreIso x y).inv) ≫
      (Q).map ((ihom K).map (pointFibreIso x y).hom) = 𝟙 _ :=
    ((Q).mapIso ((ihom K).mapIso (pointFibreIso x y))).inv_hom_id
  rw [← geometricFunctionComplexIso_naturality_assoc, reassoc_of% h₃]

end Undercategories

end

end HigherToposTheory
