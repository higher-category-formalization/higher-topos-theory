module

public import HigherToposTheory.Chapter4.CoherentStraighteningTensorMate
public import HigherToposTheory.Chapter2.CoherentDiagramEnrichedHom
public import HigherToposTheory.Chapter2.ContravariantEnrichedHom
public import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
import all HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import all HigherToposTheory.Chapter2.CoherentUnstraighteningRightFibration
import all HigherToposTheory.Chapter2.CoherentDiagramProjective
import all HigherToposTheory.Chapter2.CoherentUnstraighteningEnrichment

/-!
# Coherent unstraightening is an equivalence onto right fibrations

[HTT Proposition 2.2.3.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=101).
The tensor adjunctions represent the original enriched Homs in the model
localizations. On each parameter the actual Hom map is precomposition by
the straightening tensor mate and the tensored counit, followed by the
localized coherent straightening adjunction.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.Straightening
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod SimplicialUnstraightening

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {S : SSet.{u}}

local notation "φ" => 𝟙 (coherentRealization.obj S)
local notation "St" => coherentStraighteningFunctor φ
local notation "Un" => coherentUnstraighteningFunctor φ
local notation "adj" => coherentStraighteningAdjunction φ
local notation "D" => SimplicialPresheafDiagram (coherentRealization.obj S)
local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

private theorem projective_isFibrant (G : D)
    (hG : ∀ b, (G.presheaf.value b).KanComplex) :
    let := SimplicialPresheafDiagram.projectiveModelCategory (coherentRealization.obj S)
    IsFibrant G := by
  let := SimplicialPresheafDiagram.projectiveModelCategory (coherentRealization.obj S)
  apply (isFibrant_iff_of_isTerminal (SimplicialPresheafDiagram.toTerminalDiagram G)
    (SimplicialPresheafDiagram.terminalDiagramIsTerminal _)).2
  apply (fibration_iff _).2
  intro b
  apply (SSet.modelCategoryQuillen.fibration_iff _).1
  let hT := CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u})
  exact (isFibrant_iff_of_isTerminal _ hT).1 (hG b)

private theorem slice_isCofibrant [ModelCategory (Over S)]
    (hC : cofibrations (Over S) = contravariantCofibrations S) (A : Over S) :
    IsCofibrant A := by
  let I : Over S := Over.mk (initial.to S)
  let hI : IsInitial I := IsInitial.ofUniqueHom
    (fun A ↦ Over.homMk (initial.to A.left) (initialIsInitial.hom_ext _ _))
    (fun A f ↦ Over.OverMorphism.ext (initialIsInitial.hom_ext _ _))
  apply (isCofibrant_iff_of_isInitial (hI.to A) hI).2
  rw [cofibration_iff, hC, contravariantCofibrations_iff]
  have h : (hI.to A).left = initial.to A.left := initialIsInitial.hom_ext _ _
  rw [h]
  infer_instance

/-- The original enriched Hom map is a weak homotopy equivalence on projectively
bifibrant diagrams over the coherent realization of any base. -/
theorem coherentUnstraighteningEnrichedFunctor_map_weakEquivalence (F G : D)
    (hF : SimplicialPresheafDiagram.ProjectivelyCofibrant _ F)
    (hFKan : ∀ b, (F.presheaf.value b).KanComplex)
    (hGKan : ∀ b, (G.presheaf.value b).KanComplex) :
    simplicialGeometricWeakEquivalences ((coherentUnstraighteningEnrichedFunctor φ).map F G) := by
  obtain ⟨M, hC, hW, _, q, hq⟩ := exists_coherentStraighteningQuillenEquivalence_id S
  let := M
  let := SimplicialPresheafDiagram.projectiveModelCategory (coherentRealization.obj S)
  let := kanQuillenModelCategory.{u}
  let : IsFibrant F := projective_isFibrant F hFKan
  let : IsFibrant G := projective_isFibrant G hGKan
  let P := (Un).obj F
  let R := (Un).obj G
  let : IsCofibrant P := slice_isCofibrant hC P
  let : IsFibrant R := IsQuillenAdjunction.isFibrant_obj q G
  let qa := SimplicialPresheafDiagram.isQuillenAdjunction_tensorHom F hF
  let qb := isQuillenAdjunction_sliceTensorHom P hC hW
    SSet.modelCategoryQuillen.cofibrations_eq rfl
  let c := (adj).counit.app F
  have hc : WeakEquivalence c := by
    have hh := (hq P F (𝟙 P)).1 inferInstance
    rw [Adjunction.homEquiv_counit, (St).map_id, Category.id_comp] at hh
    exact hh
  let m := (coherentUnstraighteningEnrichedFunctor φ).map F G
  suffices hm : WeakEquivalence m from (weakEquivalence_iff _).1 hm
  apply (weakEquivalence_iff_localization_isIso _).2
  apply isIso_of_cofibrant_test
  intro K hK
  let : IsCofibrant ((sliceSimplicialTensor S K).obj P) := slice_isCofibrant hC _
  let : IsFibrant (SimplicialPresheaf.enrichedMapping F.presheaf G.presheaf) :=
    IsQuillenAdjunction.isFibrant_obj qa G
  let t := coherentStraighteningTensorMate P K ≫ SimplicialPresheafDiagram.tensorMap c (𝟙 K)
  have ht : WeakEquivalence t := by
    apply (weakEquivalence_iff _).2
    change SimplicialPresheafDiagram.projectiveWeakEquivalences _ t
    intro x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.tensorMap_component]
    have hwc : SimplicialPresheafDiagram.projectiveWeakEquivalences _ c :=
      (weakEquivalence_iff _).1 hc
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (coherentStraighteningTensorMate_weakEquivalence P K x)
      (simplicialGeometricWeakEquivalences_tensor _ _ (hwc x) (simplicialGeometricWeakEquivalences.id_mem _))
  let : IsIso ((Q[D]).map t) := (weakEquivalence_iff_localization_isIso _).1 ht
  let e := (localizedHomEquiv qa K G).symm.trans
    ((Iso.homCongr (asIso ((Q[D]).map t)).symm (Iso.refl _)).trans
      ((localizedHomEquiv q ((sliceSimplicialTensor S K).obj P) G).trans
        (localizedHomEquiv qb K R)))
  suffices he : (fun g : (Q[SSet.{u}]).obj K ⟶ (Q[SSet.{u}]).obj
      (SimplicialPresheaf.enrichedMapping F.presheaf G.presheaf) ↦
      g ≫ (Q[SSet.{u}]).map m) = e from he ▸ e.bijective
  funext g
  obtain ⟨f, rfl⟩ := map_surjective_of_isLocalization (Q[SSet.{u}]) K _ g
  let v := (SimplicialPresheafDiagram.tensorMappingHomEquiv F G K).symm f
  have hv : localizedHomEquiv qa K G ((Q[D]).map v) = (Q[SSet.{u}]).map f := by
    rw [localizedHomEquiv_map, SimplicialPresheafDiagram.tensorHomAdjunction_homEquiv]
    exact congrArg ((Q[SSet.{u}]).map) (Equiv.apply_symm_apply _ _)
  rw [← hv]
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
  change _ = localizedHomEquiv qb K R
    (localizedHomEquiv q ((sliceSimplicialTensor S K).obj P) G
      ((Q[D]).map t ≫ (Q[D]).map v ≫ 𝟙 _))
  rw [Category.comp_id, ← (Q[D]).map_comp, hv, localizedHomEquiv_map q,
    localizedHomEquiv_map qb, ← (Q[SSet.{u}]).map_comp]
  congr 1
  rw [sliceTensorHomAdjunction_homEquiv]
  apply (Equiv.eq_symm_apply (sliceSimplicialMappingHomEquiv P R K)).2
  apply ((adj).homEquiv _ _).symm.injective
  have h := coherentUnstraighteningEnrichedHom_tensorMate (S := S) v
  dsimp only at h
  rw [show SimplicialPresheafDiagram.tensorMappingHomEquiv F G K v = f from Equiv.apply_symm_apply _ _] at h
  exact h.trans ((Category.assoc _ _ _).symm.trans (Equiv.symm_apply_apply _ _).symm)

/-- HTT Proposition 2.2.3.11. The original coherent unstraightening on projectively
bifibrant diagrams takes values in right fibrations over the original base, is
a weak homotopy equivalence on each enriched Hom, and is essentially surjective
with simplicial homotopy inverses over that base. -/
theorem coherentUnstraightening_rightFibration_equivalence (S : SSet.{u}) :
    let B := coherentRealization.obj S
    let U := coherentUnstraighteningFunctor (𝟙 B)
    (∀ F : SimplicialPresheafDiagram B,
      (∀ b, (F.presheaf.value b).KanComplex) → rightFibrations (U.obj F).hom) ∧
    (∀ F G : SimplicialPresheafDiagram B,
      SimplicialPresheafDiagram.ProjectivelyCofibrant B F →
      SimplicialPresheafDiagram.ProjectivelyCofibrant B G →
      (∀ b, (F.presheaf.value b).KanComplex) →
      (∀ b, (G.presheaf.value b).KanComplex) →
      simplicialGeometricWeakEquivalences ((coherentUnstraighteningEnrichedFunctor (𝟙 B)).map F G)) ∧
    (∀ P : Over S, rightFibrations P.hom →
      ∃ (F : SimplicialPresheafDiagram B) (m : U.obj F ⟶ P),
        SimplicialPresheafDiagram.ProjectivelyCofibrant B F ∧
        (∀ b, (F.presheaf.value b).KanComplex) ∧ HasSimplicialHomotopyInverseOver m) := by
  dsimp only
  refine ⟨?_, ?_, fun P hP ↦ coherentUnstraightening_essentiallySurjective P hP⟩
  · intro F hF
    let := hF
    exact (isRightFibration_iff_rightFibrations _).1
      (coherentUnstraighteningFunctor_isRightFibration _ F)
  · intro F G hF _ hFKan hGKan
    exact coherentUnstraighteningEnrichedFunctor_map_weakEquivalence F G hF hFKan hGKan

/-- The full simplicial category of projectively bifibrant diagrams. -/
@[expose] def ProjectivelyBifibrantCoherentDiagrams (S : SSet.{u}) :=
  {F : SimplicialPresheafDiagram (coherentRealization.obj S) //
    SimplicialPresheafDiagram.ProjectivelyCofibrant _ F ∧
      ∀ b, (F.presheaf.value b).KanComplex}

/-- The full simplicial category of right fibrations over the original base. -/
@[expose] def CoherentUnstraighteningRightFibrations (S : SSet.{u}) :=
  {P : Over S // rightFibrations P.hom}

instance (S : SSet.{u}) : EnrichedCategory SSet.{u} (ProjectivelyBifibrantCoherentDiagrams S) where
  Hom F G := F.val ⟶[SSet.{u}] G.val
  id F := eId SSet.{u} F.val
  comp F G H := eComp SSet.{u} F.val G.val H.val
  id_comp F G := e_id_comp SSet.{u} F.val G.val
  comp_id F G := e_comp_id SSet.{u} F.val G.val
  assoc F G H I := e_assoc SSet.{u} F.val G.val H.val I.val

instance (S : SSet.{u}) : EnrichedCategory SSet.{u} (CoherentUnstraighteningRightFibrations S) where
  Hom P Q := P.val ⟶[SSet.{u}] Q.val
  id P := eId SSet.{u} P.val
  comp P Q R := eComp SSet.{u} P.val Q.val R.val
  id_comp P Q := e_id_comp SSet.{u} P.val Q.val
  comp_id P Q := e_comp_id SSet.{u} P.val Q.val
  assoc P Q R T := e_assoc SSet.{u} P.val Q.val R.val T.val

/-- The restriction of the original enriched functor to the two full simplicial categories. -/
@[expose] def coherentUnstraighteningRightFibrationFunctor (S : SSet.{u}) :
    EnrichedFunctor SSet.{u} (ProjectivelyBifibrantCoherentDiagrams S)
      (CoherentUnstraighteningRightFibrations S) where
  obj F := ⟨(coherentUnstraighteningFunctor (𝟙 (coherentRealization.obj S))).obj F.val,
    (coherentUnstraightening_rightFibration_equivalence S).1 F.val F.property.2⟩
  map F G := (coherentUnstraighteningEnrichedFunctor (𝟙 (coherentRealization.obj S))).map F.val G.val
  map_id F := (coherentUnstraighteningEnrichedFunctor (𝟙 (coherentRealization.obj S))).map_id F.val
  map_comp F G H :=
    (coherentUnstraighteningEnrichedFunctor (𝟙 (coherentRealization.obj S))).map_comp F.val G.val H.val

open LeanFormalizations.Quasicategories.SimplicialComponents in
private def rightFibrationHomClass {P Q : CoherentUnstraighteningRightFibrations S}
    (f : P.val ⟶ Q.val) : of P ⟶ of Q :=
  homMk (sliceZeroHomEquiv P.val Q.val f)

open LeanFormalizations.Quasicategories.SimplicialComponents in
private theorem rightFibrationHomClass_comp {P Q R : CoherentUnstraighteningRightFibrations S}
    (f : P.val ⟶ Q.val) (g : Q.val ⟶ R.val) :
    rightFibrationHomClass f ≫ rightFibrationHomClass g = rightFibrationHomClass (f ≫ g) := by
  have h : (eComp SSet.{u} P Q R).app (Opposite.op ⦋0⦌)
      (sliceZeroHomEquiv P.val Q.val f, sliceZeroHomEquiv Q.val R.val g) =
      sliceZeroHomEquiv P.val R.val (f ≫ g) := by
    apply Subtype.ext
    change CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _ ≫ f.left)
      (CartesianMonoidalCategory.snd _ _) ≫ CartesianMonoidalCategory.fst _ _ ≫ g.left =
      CartesianMonoidalCategory.fst _ _ ≫ (f.left ≫ g.left)
    rw [CartesianMonoidalCategory.lift_fst_assoc, Category.assoc]
  exact (homMk_comp (x := P) (y := Q) (z := R) _ _).trans (congrArg homMk h)

open LeanFormalizations.Quasicategories.SimplicialComponents in
private theorem rightFibrationHomClass_eq_of_homotopic
    {P Q : CoherentUnstraighteningRightFibrations S} {f g : P.val ⟶ Q.val}
    (h : SimplicialHomotopicOver f g) : rightFibrationHomClass f = rightFibrationHomClass g := by
  obtain ⟨H, hH⟩ := h
  apply SSet.π₀.sound
  refine ⟨⟨H.h, hH⟩, ?_, ?_⟩
  · apply Subtype.ext
    change P.val.left ◁ SSet.stdSimplex.δ 1 ≫ H.h =
      CartesianMonoidalCategory.fst _ _ ≫ f.left
    have hl : P.val.left ◁ SSet.stdSimplex.δ 1 =
        CartesianMonoidalCategory.fst _ _ ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hl, Category.assoc, H.h₀]
  · apply Subtype.ext
    change P.val.left ◁ SSet.stdSimplex.δ 0 ≫ H.h =
      CartesianMonoidalCategory.fst _ _ ≫ g.left
    have hl : P.val.left ◁ SSet.stdSimplex.δ 0 =
        CartesianMonoidalCategory.fst _ _ ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [hl, Category.assoc, H.h₁]

open LeanFormalizations.Quasicategories.SimplicialComponents in
private theorem rightFibrationHomClass_id (P : CoherentUnstraighteningRightFibrations S) :
    rightFibrationHomClass (𝟙 P.val) = 𝟙 (of P) := by
  have h : sliceZeroHomEquiv P.val P.val (𝟙 P.val) =
      (eId SSet.{u} P).app (Opposite.op ⦋0⦌) PUnit.unit := by
    apply Subtype.ext
    exact Category.comp_id _
  exact (congrArg homMk h).trans (homMk_id P)

open LeanFormalizations.Quasicategories.SimplicialComponents in
/-- HTT Proposition 2.2.3.11 in the Book's geometric equivalence criterion
for simplicial categories. -/
theorem coherentUnstraighteningRightFibrationFunctor_isEquivalence (S : SSet.{u}) :
    EnrichedEquivalence.IsEquivalence
      (simplicialGeometricHomotopyFunctor (coherentUnstraighteningRightFibrationFunctor S)) := by
  apply (SimplicialFunctor.isGeometricEquivalence_iff _).2
  constructor
  · intro F G
    exact simplicialGeometricWeakEquivalences.Q_inverts _
      (coherentUnstraighteningEnrichedFunctor_map_weakEquivalence
        F.val G.val F.property.1 F.property.2 G.property.2)
  · constructor
    intro P
    let Q : CoherentUnstraighteningRightFibrations S := P
    obtain ⟨F, f, hC, hF, g, h₀, h₁⟩ :=
      coherentUnstraightening_essentiallySurjective Q.val Q.property
    let A : ProjectivelyBifibrantCoherentDiagrams S := ⟨F, hC, hF⟩
    let J := (coherentUnstraighteningRightFibrationFunctor S).obj A
    refine ⟨of A, ⟨{ hom := rightFibrationHomClass (P := J) (Q := Q) f
                     inv := rightFibrationHomClass (P := Q) (Q := J) g
                     hom_inv_id := ?_
                     inv_hom_id := ?_ }⟩⟩
    · change rightFibrationHomClass (P := J) (Q := Q) f ≫
        rightFibrationHomClass (P := Q) (Q := J) g = 𝟙 (of J)
      exact (rightFibrationHomClass_comp (P := J) (Q := Q) (R := J) f g).trans
        ((rightFibrationHomClass_eq_of_homotopic h₀).trans (rightFibrationHomClass_id J))
    · change rightFibrationHomClass (P := Q) (Q := J) g ≫
        rightFibrationHomClass (P := J) (Q := Q) f = 𝟙 (of Q)
      exact (rightFibrationHomClass_comp (P := Q) (Q := J) (R := Q) g f).trans
        ((rightFibrationHomClass_eq_of_homotopic h₁).trans (rightFibrationHomClass_id Q))

end

end HigherToposTheory
