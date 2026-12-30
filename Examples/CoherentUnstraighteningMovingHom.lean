module

import HigherToposTheory.Chapter4.CoherentUnstraighteningHomGluing
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import HigherToposTheory.Chapter2.HomotopicMorphisms
import all HigherToposTheory.Chapter2.CoherentUnstraighteningRightFibration
import all HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import all LeanFormalizations.Quasicategories.KanReplacement

/-!
# A moving enriched map over the walking arrow

Tensor a projectively cofibrant cover of the terminal diagram with the walking
isomorphism. The forward edge gives a family of maps to that tensor. Its two
endpoints remain distinct on the original unstraightened Hom over the walking
arrow, even though they lie in the same component. The same family over the inner
two-horn is recovered from its restrictions to the two edges, and the
restrictions distinguish its endpoints.
-/

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits MonoidalCategory
  SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen SimplicialUnstraightening

noncomputable section

namespace CoherentUnstraighteningMovingHomExample

set_option backward.isDefEq.respectTransparency false

variable {S : SSet.{0}}

local notation "B" => coherentRealization.obj S
local notation "D" => SimplicialPresheafDiagram B
private abbrev I := (SSet.coherentIso : SSet.{0})
local notation "φ" => 𝟙 B
local notation "Un" => coherentUnstraighteningFunctor φ
private abbrev edge : (Δ[1] : SSet.{0}) ⟶ I := SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge
local notation "E" => coherentUnstraighteningEnrichedFunctor φ

private theorem tensor_cofibrant (F : D) (hF : SimplicialPresheafDiagram.ProjectivelyCofibrant B F) :
    SimplicialPresheafDiagram.ProjectivelyCofibrant B (F.tensorObject I) := by
  let := kanQuillenModelCategory.{0}
  let := SimplicialPresheafDiagram.projectiveModelCategory B
  let : IsCofibrant I := (cofibration_iff _).2 (show Mono (initial.to I) from inferInstance)
  exact (SimplicialPresheafDiagram.projectiveModelCategory_isCofibrant_iff B _).1
    (IsQuillenAdjunction.isCofibrant_obj (SimplicialPresheafDiagram.isQuillenAdjunction_tensorHom F hF) I)

private theorem interval_vertices_ne :
    (SSet.coherentIso.x₀ : I _⦋0⦌) ≠ SSet.coherentIso.x₁ := by
  intro h
  exact Bool.false_ne_true (congrArg (fun v : I _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) h)

private def moving (F : D) : (Δ[1] : SSet.{0}) ⟶
    SimplicialPresheaf.enrichedMapping F.presheaf (F.tensorObject I).presheaf :=
  SimplicialPresheafDiagram.tensorMappingHomEquiv F (F.tensorObject I) _
    (SimplicialPresheafDiagram.tensorMap (𝟙 F) edge)

private theorem moving_endpoint (F : D) (i : Fin 2) :
    SSet.stdSimplex.δ i ≫ moving F =
      SimplicialPresheafDiagram.tensorMappingHomEquiv F (F.tensorObject I) _
        (SimplicialPresheafDiagram.tensorMap (𝟙 F) (SSet.stdSimplex.δ i ≫ edge)) := by
  rw [moving, ← SimplicialPresheafDiagram.tensorMappingHomEquiv_parameter]
  congr 1
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.tensorMap_component,
    SimplicialPresheafDiagram.tensorMap_component, SimplicialPresheafDiagram.tensorMap_component,
    tensorHom_comp_tensorHom, SimplicialPresheafDiagram.component_id, Category.id_comp]

private theorem output_moves (F : D) (hF : ∀ x, (F.presheaf.value x).KanComplex)
    (x : B) (v : (F.presheaf.value x) _⦋0⦌) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ moving F ≫ (E).map F (F.tensorObject I) ≠
    SSet.stdSimplex.δ (0 : Fin 2) ≫ moving F ≫ (E).map F (F.tensorObject I) := by
  intro h
  let := hF
  let P := (Un).obj F
  let c := (coherentStraighteningAdjunction φ).counit.app F
  let t := coherentStraighteningTensorMate P (Δ[0] : SSet.{0}) ≫
    SimplicialPresheafDiagram.tensorMap c (𝟙 (Δ[0] : SSet.{0}))
  have ht : simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component t x) := by
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.tensorMap_component]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (coherentStraighteningTensorMate_weakEquivalence P _ x)
      (simplicialGeometricWeakEquivalences_tensor _ _
        (coherentStraighteningCounit_component_weakEquivalence F x)
        (simplicialGeometricWeakEquivalences.id_mem _))
  let := simplicialGeometricWeakEquivalences_invertedBy_components _ ht
  let e := (isIso_iff_bijective (π₀Functor.map (SimplicialPresheafDiagram.component t x))).1 inferInstance
  obtain ⟨a, _⟩ := e.2 (π₀.mk (X := (F.tensorObject (Δ[0] : SSet.{0})).presheaf.value x)
    ⟨v, SSet.stdSimplex.obj₀Equiv.symm 0⟩)
  obtain ⟨w, rfl⟩ := π₀.mk_surjective a
  simp only [← Category.assoc, moving_endpoint] at h
  have htensor (i : Fin 2) := coherentUnstraighteningEnrichedHom_tensorMate (S := S)
    (G := F.tensorObject I)
    (SimplicialPresheafDiagram.tensorMap (𝟙 F) (SSet.stdSimplex.δ i ≫ edge))
  dsimp only at htensor
  have he := (htensor 1).symm.trans ((congrArg (fun f ↦
    ((coherentStraighteningAdjunction φ).homEquiv _ _).symm
      (sliceSimplicialMappingHomEquiv P ((Un).obj (F.tensorObject I)) _ f)) h).trans (htensor 0))
  have hv := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun f ↦ SimplicialPresheafDiagram.component f x) he)
      (Opposite.op ⦋0⦌)) w
  simp only [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.tensorMap_component,
    SimplicialPresheafDiagram.component_id, id_tensorHom,
    SSet.Edge.δ_one_yonedaEquiv_symm, SSet.Edge.δ_zero_yonedaEquiv_symm] at hv
  exact interval_vertices_ne (congrArg Prod.snd hv)

private theorem exists_moving_diagram (x : B) : ∃ F : D,
    SimplicialPresheafDiagram.ProjectivelyCofibrant B F ∧
    (∀ y, (F.presheaf.value y).KanComplex) ∧
    Nonempty ((F.presheaf.value x) _⦋0⦌) := by
  let T := SimplicialPresheafDiagram.terminalDiagram B
  let hT := CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{0})
  have hTKan (x : B) : (T.presheaf.value x).KanComplex := by
    change (𝟙_ SSet.{0}).KanComplex
    have : IsIso (terminal.from (𝟙_ SSet.{0})) := isIso_of_isTerminal hT terminalIsTerminal _
    infer_instance
  obtain ⟨F, p, hC, hF, hp⟩ := SimplicialPresheafDiagram.exists_projectiveCofibrantCover B T hTKan
  let sq : CommSq (initial.to (F.presheaf.value x)) (initial.to (Δ[0] : SSet.{0}))
      (SimplicialPresheafDiagram.component p x) (hT.from _) := ⟨initialIsInitial.hom_ext _ _⟩
  let := (hp x _ inferInstance).sq_hasLift sq
  exact ⟨F, hC, hF, ⟨SSet.yonedaEquiv sq.lift⟩⟩

private theorem tensor_kan (F : D) (hF : ∀ x, (F.presheaf.value x).KanComplex) (x : B) :
    ((F.tensorObject I).presheaf.value x).KanComplex := by
  let := hF x
  let : I.KanComplex := coherentIso_kanComplex
  exact kanComplex_tensor (F.presheaf.value x) I

private abbrev S₁ := (Δ[1] : SSet.{0})
local notation "B₁" => coherentRealization.obj S₁
local notation "E₁" => coherentUnstraighteningEnrichedFunctor (𝟙 B₁)

example : ∃ F : SimplicialPresheafDiagram B₁,
    SimplicialPresheafDiagram.ProjectivelyCofibrant B₁ F ∧
    SimplicialPresheafDiagram.ProjectivelyCofibrant B₁ (F.tensorObject I) ∧
    (∀ x, (F.presheaf.value x).KanComplex) ∧
    (∀ x, ((F.tensorObject I).presheaf.value x).KanComplex) ∧
    simplicialGeometricWeakEquivalences ((E₁).map F (F.tensorObject I)) ∧
    SSet.stdSimplex.δ (1 : Fin 2) ≫ moving F ≫ (E₁).map F (F.tensorObject I) ≠
      SSet.stdSimplex.δ (0 : Fin 2) ≫ moving F ≫ (E₁).map F (F.tensorObject I) := by
  let x : B₁ := (coherentRealizationStdSimplexIso.{0}.inv.app ⦋1⦌).obj ⟨⟨0⟩⟩
  obtain ⟨F, hC, hF, ⟨v⟩⟩ := exists_moving_diagram x
  exact ⟨F, hC, tensor_cofibrant F hC, hF, tensor_kan F hF,
    coherentUnstraighteningEnrichedFunctor_map_weakEquivalence F _ hC hF (tensor_kan F hF),
    output_moves F hF x v⟩

private abbrev H := (Λ[2, 1] : SSet.{0})
local notation "U" => coherentUnstraighteningRightFibrationFunctor H
private abbrev j := horn₂₁.ι₀₁.{0}
private abbrev b := horn₂₁.ι₁₂.{0}
private abbrev d₀ := stdSimplex.{0}.δ (0 : Fin 2)
private abbrev d₁ := stdSimplex.{0}.δ (1 : Fin 2)

-- Glue an actual moving edge over the two edges of the inner horn.
example : ∃ (F G : ProjectivelyBifibrantCoherentDiagrams H)
    (a : SimplicialPresheaf.ParameterizedTransformation F.val.presheaf G.val.presheaf Δ[1]),
    let P := ((U).obj F).val
    let Q := ((U).obj G).val
    let v := coherentUnstraighteningEnrichedHomOnBaseChange F G j a
    let w := coherentUnstraighteningEnrichedHomOnBaseChange F G b a
    Fibration (sliceEnrichedMappingRestrictionTo P Q b d₁ horn₂₁.isPushout.w.symm) ∧
    (∃ c, (coherentUnstraighteningEnrichedHom_isPullback F G horn₂₁.isPushout).lift v w c =
      SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv a ≫ (U).map F G) ∧
    (d₀ ≫ v ≠ d₁ ≫ v ∨ d₀ ≫ w ≠ d₁ ≫ w) := by
  let x := (coherentRealization.map j).obj
    ((coherentRealizationStdSimplexIso.{0}.inv.app ⦋1⦌).obj ⟨⟨0⟩⟩)
  obtain ⟨F, hC, hF, ⟨z⟩⟩ := exists_moving_diagram x
  let F' : ProjectivelyBifibrantCoherentDiagrams H := ⟨F, hC, hF⟩
  let G' : ProjectivelyBifibrantCoherentDiagrams H :=
    ⟨F.tensorObject I, tensor_cofibrant F hC, tensor_kan F hF⟩
  let a : SimplicialPresheaf.ParameterizedTransformation F'.val.presheaf G'.val.presheaf Δ[1] :=
    SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv.symm (moving F)
  refine ⟨F', G', a, coherentUnstraighteningEnrichedHom_gluing_fibration F' G' horn₂₁.isPushout,
    coherentUnstraighteningEnrichedHom_glue_parameter F' G' horn₂₁.isPushout a, ?_⟩
  by_contra! h
  let m := SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv a ≫ (U).map F' G'
  apply output_moves F hF x z
  have he : d₀ ≫ m = d₁ ≫ m := by
    apply (coherentUnstraighteningEnrichedHom_isPullback F' G' horn₂₁.isPushout).hom_ext
    · have hj : m ≫ sliceEnrichedMappingRestriction ((U).obj F').val ((U).obj G').val j = _ :=
        coherentUnstraighteningEnrichedHom_restrict_parameter F' G' j a
      rw [Category.assoc d₀, Category.assoc d₁, hj]
      exact h.1
    · have hb : m ≫ sliceEnrichedMappingRestriction ((U).obj F').val ((U).obj G').val b = _ :=
        coherentUnstraighteningEnrichedHom_restrict_parameter F' G' b a
      rw [Category.assoc d₀, Category.assoc d₁, hb]
      exact h.2
  let e := (coherentUnstraighteningEnrichedFunctor (𝟙 (coherentRealization.obj H))).map F (F.tensorObject I)
  change d₀ ≫ (SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv a ≫ e) =
    d₁ ≫ (SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv a ≫ e) at he
  simpa only [a, Equiv.apply_symm_apply] using he.symm

end CoherentUnstraighteningMovingHomExample
