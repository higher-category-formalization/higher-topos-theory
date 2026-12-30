module

public import HigherToposTheory.Chapter4.FirstFiberWeakEquivalence
public import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
public import HigherToposTheory.Chapter2.CoherentDiagramProjective
import all HigherToposTheory.Chapter2.CoherentFirstFiberComparison
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
import HigherToposTheory.Chapter2.OrdinalFirstFiberMate
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.CoherentUnstraighteningTrivialFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Detecting equivalences under coherent straightening adjunction

The arbitrary-base first-fiber comparison and its adjunction equation identify
weak equivalences out of straightening with pointwise equivalences into
unstraightening, when the source is a right fibration and the diagram is
objectwise Kan.
-/

public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {S : SSet.{u}}

local notation "Un" => coherentUnstraighteningFunctor (𝟙 (coherentRealization.obj S))
local notation "adj" => coherentStraighteningAdjunction (𝟙 (coherentRealization.obj S))

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_component_iff_isIso_fiber {X : SSet.{u}}
    {p : X ⟶ S} (hp : rightFibrations p)
    (F : SimplicialPresheafDiagram (coherentRealization.obj S))
    [∀ b, (F.presheaf.value b).KanComplex] (m : Over.mk p ⟶ (Un).obj F) (s : S _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (SimplicialPresheafDiagram.component
      (((adj).homEquiv (Over.mk p) F).symm m)
      (coherentUnstraighteningLabel (𝟙 (coherentRealization.obj S)) s))) ↔
    IsIso (toKanHomotopyCategory.map (coherentFirstFiberMap s m)) := by
  let φ := 𝟙 (coherentRealization.obj S)
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_coherentFirstFiberComparison p hp s)
  let c := SimplicialPresheafDiagram.component (((adj).homEquiv (Over.mk p) F).symm m)
    (coherentUnstraighteningLabel φ s)
  change IsIso (toKanHomotopyCategory.map c) ↔ _
  have hm := coherentFirstFiberComparison_mate (p := p) φ s F m
  change _ = coherentFirstFiberComparison p φ s ≫ c at hm
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map (coherentFirstFiberComparison p φ s)),
    ← Functor.map_comp, ← hm, coherentRightMappingAdjunction_isIso_kanClass_iff,
    Functor.map_comp, isIso_comp_right_iff]

private theorem firstFiberMap_eq_strictFiberMap {P Q : Over S} (m : P ⟶ Q) (s : S _⦋0⦌) :
    coherentFirstFiberMap s m = strictFiberMap m (SSet.const s) := by
  apply pullback.hom_ext
  · rw [firstFiberMap_fst, strictFiberMap, vertexFiberMap, pullback.lift_fst]
  · change _ = vertexFiberMap _ _ _ _ _ ≫ pullback.snd _ _
    rw [vertexFiberMap, pullback.lift_snd]
    exact pullback.lift_snd _ _ _

/-- The actual adjunction detects pointwise weak equivalences on the original diagrams and
right fibrations over any simplicial base. -/
theorem coherentStraighteningAdjoint_pointwiseEquivalence_iff
    {P : Over S} (hP : rightFibrations P.hom)
    (F : SimplicialPresheafDiagram (coherentRealization.obj S)) [∀ b, (F.presheaf.value b).KanComplex]
    (m : P ⟶ (Un).obj F) :
    RightFibrationPointwiseEquivalence m ↔
      ∀ b, simplicialGeometricWeakEquivalences
        (SimplicialPresheafDiagram.component (((adj).homEquiv P F).symm m) b) := by
  obtain ⟨X, p, rfl⟩ := Over.mk_surjective P
  have hQ : rightFibrations ((Un).obj F).hom := (isRightFibration_iff_rightFibrations _).1
    (coherentUnstraighteningFunctor_isRightFibration _ F)
  have h (s : S _⦋0⦌) :
      HasSimplicialHomotopyInverse (strictFiberMap m (SSet.const s)) ↔
        simplicialGeometricWeakEquivalences
          (SimplicialPresheafDiagram.component (((adj).homEquiv _ F).symm m)
            (coherentUnstraighteningLabel (𝟙 (coherentRealization.obj S)) s)) := by
    have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have : (strictFiber (Over.mk p) (SSet.const s)).KanComplex :=
      kanComplex_pullback_of_rightFibrations p hP _
    have : (strictFiber ((Un).obj F) (SSet.const s)).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ hQ _
    rw [← isIso_toKanHomotopyCategory_map_iff_of_kan,
      ← firstFiberMap_eq_strictFiberMap, ← isIso_component_iff_isIso_fiber (p := p) hP,
      simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  constructor
  · intro hm b
    let s := coherentRealizationObjectsIso.app S |>.hom b
    have hs : coherentUnstraighteningLabel (𝟙 (coherentRealization.obj S)) s = b := by
      change (coherentRealizationObjectsIso.app S).inv s = b
      exact ConcreteCategory.congr_hom (coherentRealizationObjectsIso.app S).hom_inv_id b
    rw [← hs]
    exact (h s).1 (hm _)
  · intro hm v
    have hv : SSet.const (SSet.yonedaEquiv v) = v := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
    rw [← hv]
    exact (h _).2 (hm _)

/-- The counit on the literal unstraightening of an objectwise Kan diagram is a pointwise
weak equivalence on its original values. -/
theorem coherentStraighteningCounit_component_weakEquivalence
    (F : SimplicialPresheafDiagram (coherentRealization.obj S)) [∀ b, (F.presheaf.value b).KanComplex]
    (b : coherentRealization.obj S) :
    simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component ((adj).counit.app F) b) := by
  have hQ : rightFibrations ((Un).obj F).hom := (isRightFibration_iff_rightFibrations _).1
    (coherentUnstraighteningFunctor_isRightFibration _ F)
  have hId : RightFibrationPointwiseEquivalence (𝟙 ((Un).obj F)) := by
    intro v
    have he : strictFiberMap (𝟙 ((Un).obj F)) v = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [strictFiberMap, vertexFiberMap]
    change HasSimplicialHomotopyInverse (strictFiberMap (𝟙 ((Un).obj F)) v)
    rw [he]
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (MorphismProperty.of_isIso _ _)
  have h := (coherentStraighteningAdjoint_pointwiseEquivalence_iff hQ F (𝟙 _)).1 hId b
  rwa [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp] at h


/-- Every right fibration over the original simplicial set is equivalent over that set
to the literal coherent unstraightening of a projectively cofibrant Kan-valued diagram. -/
theorem coherentUnstraightening_essentiallySurjective (P : Over S)
    (hP : rightFibrations P.hom) :
    ∃ (F : SimplicialPresheafDiagram (coherentRealization.obj S)) (m : (Un).obj F ⟶ P),
      SimplicialPresheafDiagram.ProjectivelyCofibrant _ F ∧
      (∀ b, (F.presheaf.value b).KanComplex) ∧
      HasSimplicialHomotopyInverseOver m := by
  let D := (coherentStraighteningFunctor (𝟙 (coherentRealization.obj S))).obj P
  obtain ⟨F, q, hF, hKan, hq⟩ := SimplicialPresheafDiagram.exists_projectiveCofibrantCover _
    D.kanReplacement D.kanReplacement_value_kanComplex
  let : ∀ b, (F.presheaf.value b).KanComplex := hKan
  let : ∀ b, (D.kanReplacement.presheaf.value b).KanComplex := D.kanReplacement_value_kanComplex
  let f := (adj).homEquiv P D.kanReplacement D.kanReplacementUnit
  let g := (Un).map q
  have hf : RightFibrationPointwiseEquivalence f := by
    apply (coherentStraighteningAdjoint_pointwiseEquivalence_iff hP _ f).2
    dsimp only [f]
    rw [Equiv.symm_apply_apply]
    exact D.kanReplacementUnit_component_weakEquivalence
  have hg : (MorphismProperty.monomorphisms SSet.{u}).rlp g.left :=
    coherentUnstraightening_rlp_monomorphisms _ q hq
  have hU (G : SimplicialPresheafDiagram (coherentRealization.obj S))
      [∀ b, (G.presheaf.value b).KanComplex] : rightFibrations ((Un).obj G).hom :=
    (isRightFibration_iff_rightFibrations _).1 (coherentUnstraighteningFunctor_isRightFibration _ G)
  let sq : CommSq (initial.to ((Un).obj F).left) (initial.to P.left) g.left f.left :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let := (hg _ inferInstance).sq_hasLift sq
  let m : P ⟶ (Un).obj F := Over.homMk sq.lift (by
    rw [← Over.w g, ← Category.assoc, sq.fac_right, Over.w f])
  have hm : m ≫ g = f := Over.OverMorphism.ext sq.fac_right
  have hg' := contravariantHEquivalences_of_rlp_monomorphisms g hg
  have hf' := contravariantHEquivalences_of_rightFibrationPointwiseEquivalence f hP (hU _) hf
  have hm' : contravariantHEquivalences S m := by
    have he : contravariantHEquivalences S (m ≫ g) := hm ▸ hf'
    exact contravariantHEquivalences_of_postcomp hg' he
  have hm'' := rightFibrationPointwiseEquivalence_of_contravariantHEquivalences m hP (hU F) hm'
  obtain ⟨m', hm₁, hm₂⟩ := (rightFibrationPointwiseEquivalence_tfae m hP (hU F)).out 1 2 |>.mp hm''
  exact ⟨F, m', hF, hKan, m, hm₂, hm₁⟩

end

end HigherToposTheory
