module

import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerLocalizedPresentation
import HigherToposTheory.Chapter1.AllCofibrantLeftProper
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelInput
import HigherToposTheory.Chapter1.InjectiveDiagramModel
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
A moving cocone in the Kan–Quillen model. The first map selects a Boolean,
and the second includes the two points into three. The composite is the
leg at zero of the top cocone, and varies with the selected Boolean.
Dually we check reflection on an injectively fibrant diagram whose
nonidentity arrow collapses two distinct vertices.
-/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open scoped Simplicial MonoidalClosed SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.WeakExponentialBifibrantCoconeComparison

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

private instance : IsLocallyPresentable.{0} SSet.{0} :=
  ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, inferInstance⟩

private instance : IsSmall.{0} modelCategoryQuillen.I.{0} := isSmall_ofHoms _
private instance : IsSmall.{0} modelCategoryQuillen.J.{0} := by
  unfold modelCategoryQuillen.J
  infer_instance

private theorem hI : modelCategoryQuillen.I.rlp = trivialFibrations SSet.{0} := by
  rw [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms]

private theorem hG : modelCategoryQuillen.J.rlp = fibrations SSet.{0} :=
  modelCategoryQuillen.fibrations_eq.symm

private abbrev discrete (X : Type) : SSet.{0} := (SimplicialObject.const (Type 0)).obj X

private def select (b : Bool) : discrete PUnit ⟶ discrete Bool where
  app _ := ↾fun _ ↦ b
  naturality _ _ _ := rfl

private def includeTwo : discrete Bool ⟶ discrete (Option Bool) where
  app _ := ↾fun b ↦ some b
  naturality _ _ _ := rfl

private abbrev moving (b : Bool) : Fin 3 ⥤ SSet.{0} := ComposableArrows.mk₂ (select b) includeTwo
private abbrev zero : BelowTop (Fin 3) := ⟨0, by decide⟩
private abbrev base (b : Bool) := belowTopInclusion ⋙ moving b
private abbrev c (b : Bool) := topCocone (moving b)

example : (c false).ι.app zero ≠ (c true).ι.app zero := by
  intro h
  have bad : some false = some true := congrArg (fun f : discrete PUnit ⟶ discrete (Option Bool) ↦
    f.app (op ⦋0⦌) PUnit.unit) h
  cases bad

private abbrev r := bifibrantRealization hI hG
private abbrev B := bifibrantReplacement hI hG

example (b : Bool) : realizeFunctor.{1,0,0} (lower.{0,1} ⋙ base b) r =
    (raisedNerveIso _).hom ≫ bifibrantDiagramNerve (base b ⋙ B) :=
  realizeFunctor_bifibrantRealization hI hG _

example (b : Bool) : realizeCocone.{1,0,0} ((c b).whisker lower.{0,1}) r =
    simplicialRightConeFunctor.map (raisedNerveIso _).hom ≫
      bifibrantCoconeNerve (B.mapCocone (c b)) :=
  realizeCocone_bifibrantRealization hI hG _

example (b : Bool) : IsColimitDiagram (realizeCocone.{1,0,0} ((c b).whisker lower.{0,1}) r) ↔
    IsColimitDiagram (bifibrantCoconeNerve (B.mapCocone (c b))) :=
  isColimitDiagram_bifibrantRealization_iff hI hG _

example (b : Bool) :
    (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫
      realizeCocone.{1,0,0} ((c b).whisker lower.{0,1}) r)).obj ⟨⟨0⟩⟩ =
        ULift.up (B.obj (discrete (Option Bool))) :=
  realizeCocone_bifibrantRealization_apex hI hG (c b)

example (b : Bool) :
    ordinaryNerveCoconeLeg (ULift.up.{1} zero) ≫
      realizeCocone.{1,0,0} ((c b).whisker lower.{0,1}) r =
    ((coherentNerveEdgeEquiv (C := bifibrantSimplicialCategory.{0,1,0,0} SSet.{0})
      (ULift.up (B.obj (discrete PUnit))) (ULift.up (B.obj (discrete (Option Bool))))).symm
        (ULift.up ((eHomEquiv SSet.{0} (B.map (select b ≫ includeTwo)).hom).app
          (op ⦋0⦌) PUnit.unit))).val :=
  realizeCocone_bifibrantRealization_leg hI hG (c b) zero

/-! The previous two-leg example is not a colimit cocone. Instead take the
first arrow and its terminal cocone. The lifts below work in any model
category, without assuming that the *replaced* arrow is a cofibration. -/

private theorem projective_arrow {M : Type 1} [Category.{0} M] [ModelCategory M]
    {X Y : M} (i : X ⟶ Y) [IsCofibrant X] [Cofibration i] :
    ProjectivelyCofibrant (ComposableArrows.mk₁ i) := by
  refine (projectiveCofibrations_iff _).2 fun {A B} p hp hw ↦ ⟨fun {_ b} _ ↦ ?_⟩
  have hf := (projectiveFibrations_iff _).1 hp
  have he := (diagramWeakEquivalences_iff _).1 hw
  let sq₀ : CommSq (initial.to (A.obj 0)) (initial.to X) (p.app 0) (b.app 0) :=
    ⟨initial.hom_ext _ _⟩
  let a := homOfLE (show (0 : Fin 2) ≤ 1 by decide)
  let sq₁ : CommSq (sq₀.lift ≫ A.map a) i (p.app 1) (b.app 1) :=
    ⟨by rw [Category.assoc, p.naturality, ← Category.assoc, sq₀.fac_right]; exact (b.naturality a).symm⟩
  let l : ComposableArrows.mk₁ i ⟶ A := ComposableArrows.homMk₁ sq₀.lift sq₁.lift sq₁.fac_left
  exact ⟨⟨{ l := l, fac_left := initialIsInitial.hom_ext _ _,
            fac_right := ComposableArrows.hom_ext₁ sq₀.fac_right sq₁.fac_right }⟩⟩

private abbrev firstArrow (b : Bool) : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ (select b)
private abbrev terminalCocone (b : Bool) :=
  coconeOfDiagramTerminal (Fin.isTerminalLast 1) (firstArrow b)

private instance selectMono (b : Bool) : Mono (select b) := by
  constructor
  intro T f g _
  ext n x
  exact PUnit.ext _ _

private theorem firstArrow_projective (b : Bool) : ProjectivelyCofibrant (firstArrow b) := by
  let : IsCofibrant (discrete PUnit) := by
    rw [isCofibrant_iff, modelCategoryQuillen.cofibration_iff]
    infer_instance
  let : Cofibration (select b) := by
    rw [modelCategoryQuillen.cofibration_iff]
    infer_instance
  exact projective_arrow (select b)

private theorem terminal_desc {M : Type 1} [Category.{0} M] [ModelCategory M]
    (F : Fin 2 ⥤ M) : WeakEquivalence (colimit.desc F
      (coconeOfDiagramTerminal (Fin.isTerminalLast 1) F)) := by
  let e := (colimit.isColimit F).coconePointUniqueUpToIso
    (colimitOfDiagramTerminal (Fin.isTerminalLast 1) F)
  exact (inferInstance : WeakEquivalence e.hom)

example (b : Bool) : ∃ (P : Fin 2 ⥤ SSet.{0})
    (p : P ⟶ firstArrow b ⋙ (cofReplacement hI ⋙ fibReplacement hG)),
    projectiveCofibrations (Fin 2) SSet ((Functor.isInitialConst _ initialIsInitial).to P) ∧
    (∀ j, IsCofibrant (P.obj j) ∧ IsFibrant (P.obj j)) ∧
    (∀ j, Fibration (p.app j) ∧ WeakEquivalence (p.app j)) ∧
    WeakEquivalence (colimit.desc P ((Cocone.precompose p).obj
      ((cofReplacement hI ⋙ fibReplacement hG).mapCocone (terminalCocone b)))) :=
  exists_projective_cocone_comparison hI hG (terminalCocone b)
    (firstArrow_projective b) (terminal_desc _)

example (b : Bool) (hM : IsSimplicialModelCategory.{0} SSet.{0})
    (test : OriginalModelSmallColimits.ProjectiveColimitNerveTest SSet.{0}) :
    IsColimitDiagram (realizeCocone.{1,0,0} ((terminalCocone b).whisker lower.{0,1}) r) :=
  isColimitDiagram_bifibrantRealization_of_projectiveColimitNerveTest hI hG hM test
    (terminalCocone b) (firstArrow_projective b) (terminal_desc _)

/-! For the opposite variance take the collapse from two points to one.
The injective replacement still identifies two distinct vertices, since
the replacement inclusion is pointwise monic. Its cone at the initial
index is a genuine limit. -/

private def collapse : discrete Bool ⟶ discrete PUnit where
  app _ := ↾fun _ ↦ PUnit.unit
  naturality _ _ _ := rfl

private abbrev stepOp : op (1 : Fin 2) ⟶ op (0 : Fin 2) :=
  (homOfLE (show (0 : Fin 2) ≤ 1 by decide)).op

private theorem movingInjective : ∃ F : (Fin 2)ᵒᵖ ⥤ SSet.{0},
    IsInjectivelyFibrant F ∧ ¬ Mono (F.map stepOp) := by
  let D : (Fin 2)ᵒᵖ ⥤ SSet.{0} := (ComposableArrows.mk₁ collapse.op).leftOp
  obtain ⟨N, _, _, _, _, hC, _, hFib, _⟩ :=
    exists_injectiveDiagramModelCategory (Fin 2)ᵒᵖ SSet _ _ hI hG
  let : ModelCategory ((Fin 2)ᵒᵖ ⥤ SSet.{0}) := N
  let d := factorizationData (trivialCofibrations ((Fin 2)ᵒᵖ ⥤ SSet.{0}))
    (fibrations ((Fin 2)ᵒᵖ ⥤ SSet.{0})) (terminal.from D)
  let : IsFibrant d.Z := (fibration_iff _).2 (by
    rw [Subsingleton.elim (terminal.from d.Z) d.p]; exact d.hp)
  refine ⟨d.Z, OriginalModelSmallColimits.isInjectivelyFibrant_of_isFibrant hFib d.Z, ?_⟩
  intro hm
  have hi : Mono (d.i.app (op 1)) := (modelCategoryQuillen.cofibration_iff _).1
    ((injectiveCofibrations_iff _).1 (hC ▸ d.hi.1) _)
  have e : select false = select true := by
    apply (cancel_mono (d.i.app (op 1))).1
    apply (cancel_mono (d.Z.map stepOp)).1
    rw [Category.assoc, Category.assoc, ← d.i.naturality, ← Category.assoc, ← Category.assoc]
    rfl
  exact Bool.false_ne_true (congrArg (fun f : discrete PUnit ⟶ discrete Bool ↦
    f.app (op ⦋0⦌) PUnit.unit) e)

private abbrev F := movingInjective.choose
private abbrev cone := coneOfDiagramInitial (Fin.isTerminalLast 1).op F

example : ¬ Mono (cone.π.app (op 0)) := movingInjective.choose_spec.2

example : WeakEquivalence (limit.lift F cone) := by
  let e := (limitOfDiagramInitial (Fin.isTerminalLast 1).op F).conePointUniqueUpToIso
    (limit.isLimit F)
  exact (inferInstance : WeakEquivalence e.hom)

example : realizeCone.{1,0,0} (cone.whisker lower.{0,1}.op) r =
    simplicialLeftConeFunctor.map (raisedOppositeNerveIso (Fin 2)).hom ≫
      bifibrantConeNerve (B.mapCone cone) :=
  realizeCone_bifibrantRealization hI hG cone

example : ∃ (P : (Fin 2)ᵒᵖ ⥤ SSet.{0})
    (i : F ⋙ (cofReplacement hI ⋙ fibReplacement hG) ⟶ P),
    IsInjectivelyFibrant P ∧ (∀ j, IsCofibrant (P.obj j) ∧ IsFibrant (P.obj j)) ∧
    (∀ j, WeakEquivalence (i.app j)) ∧
    (IsHomotopyLimit ((Cone.postcompose i).obj
      ((cofReplacement hI ⋙ fibReplacement hG).mapCone cone)) → WeakEquivalence (limit.lift F cone)) :=
  exists_injective_cone_comparison hI hG cone movingInjective.choose_spec.1

/-! Check the forward test on the actual replacement, then reflect the
resulting limit diagram. No limit-diagram premise is supplied here. -/

private theorem realized_limit (hM : IsSimplicialModelCategory.{0} SSet.{0})
    (test : OriginalModelSmallColimits.InjectiveLimitNerveTest SSet.{0}) :
    IsLimitDiagram (realizeCone.{1,0,0} (cone.whisker lower.{0,1}.op) r) := by
  obtain ⟨P, i, hP, hB, hi, _⟩ :=
    exists_injective_cone_comparison hI hG cone movingInjective.choose_spec.1
  apply (isLimitDiagram_realizeCone_iff_of_pointwiseWeakEquivalence hI hG hM cone i hB hi).2
  apply test _ P hP hB
  let R : InjectiveFibrantReplacement P :=
    ⟨P, 𝟙 P, (diagramWeakEquivalences_iff _).2 (fun _ ↦ inferInstance), hP⟩
  refine ⟨R, ?_⟩
  let e := (limit.isLimit P).conePointUniqueUpToIso (limitOfDiagramInitial (Fin.isTerminalLast 1).op P)
  let := hi (op 1)
  apply weakEquivalence_of_postcomp_of_fac (g := e.hom) (fg := i.app (op 1))
  change limit.lift P ((Cone.postcompose R.hom).obj ((Cone.postcompose i).obj
    ((cofReplacement hI ⋙ fibReplacement hG).mapCone cone))) ≫ limit.π P (op 1) = i.app (op 1)
  rw [limit.lift_π]
  let L := cofReplacement hI ⋙ fibReplacement hG
  change (L.map (F.map (𝟙 (op 1))) ≫ i.app (op 1)) ≫ 𝟙 _ = _
  rw [F.map_id, L.map_id, Category.id_comp, Category.comp_id]

example (hM : IsSimplicialModelCategory.{0} SSet.{0})
    (test : OriginalModelSmallColimits.InjectiveLimitNerveTest SSet.{0}) :
    WeakEquivalence (limit.lift F cone) :=
  weakEquivalence_lift_of_strictLimitReflection hI hG hM
    (strictLimitReflection_of_injectiveLimitNerveTest hM test) cone movingInjective.choose_spec.1
    (realized_limit hM test)

example (hM : IsSimplicialModelCategory.{0} SSet.{0})
    (colimTest : OriginalModelSmallColimits.ProjectiveColimitNerveTest SSet.{0})
    (limTest : OriginalModelSmallColimits.InjectiveLimitNerveTest SSet.{0})
    (d : ModelDiagram (Fin 3) SSet.{0}) : ModelConeTransfer.{0,1,0,0} d r :=
  ModelConeTransfer.of_nerveTests hI hG hM colimTest limTest d

/-! Change of model on the same two diagrams. Take the right adjoint
`X ↦ Δ[0] ⊗ X`, so the adjunction unit actually inserts a coordinate.
Neither transfer below assumes a nerve recognition test. -/

open MonoidalCategory

private abbrev G := tensorUnitLeft SSet.{0}
private abbrev unitAdj : 𝟭 SSet.{0} ⊣ G :=
  Adjunction.id.ofNatIsoRight (leftUnitorNatIso SSet.{0}).symm

private theorem unitQuillen : IsQuillenAdjunction unitAdj :=
  ⟨fun _ _ _ h ↦ h, fun _ _ _ h ↦ h⟩

private theorem unitCriterion : unitQuillen.WeakEquivalenceCriterion := by
  intro X Y _ _ f
  rw [Adjunction.homEquiv_counit]
  have e : unitAdj.counit.app Y = (λ_ Y).hom := by
    simp [unitAdj, Adjunction.ofNatIsoRight_counit]
  rw [e, weakEquivalence_postcomp_iff]
  rfl

private abbrev H := fibReplacement hG ⋙ G

example (b : Bool) : ModelIsHomotopyColimit (H.mapCocone (terminalCocone b)) := by
  apply ModelIsHomotopyColimit.quillen_map unitQuillen unitCriterion hI hG hI hG
  refine ⟨firstArrow b, 𝟙 _, firstArrow_projective b,
    (diagramWeakEquivalences_iff _).2 (fun _ ↦ inferInstance), ?_⟩
  have e : colimit.desc (firstArrow b) ((Cocone.precompose (𝟙 (firstArrow b))).obj
      (terminalCocone b)) = colimit.desc (firstArrow b) (terminalCocone b) := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc, colimit.ι_desc]
    exact Category.id_comp _
  rw [e]
  exact terminal_desc _

example : IsHomotopyLimit cone := by
  apply isHomotopyLimit_of_quillen_map unitQuillen unitCriterion hI hG hI hG
  obtain ⟨R⟩ := exists_injectiveFibrantReplacement hI hG (F ⋙ H)
  refine ⟨R, ?_⟩
  let e := (limit.isLimit R.diagram).conePointUniqueUpToIso
    (limitOfDiagramInitial (Fin.isTerminalLast 1).op R.diagram)
  let := (diagramWeakEquivalences_iff _).1 R.weakEquivalence (op 1)
  apply weakEquivalence_of_postcomp_of_fac (g := e.hom) (fg := R.hom.app (op 1))
  change limit.lift R.diagram ((Cone.postcompose R.hom).obj (H.mapCone cone)) ≫
    limit.π R.diagram (op 1) = _
  rw [limit.lift_π]
  change H.map (F.map (𝟙 (op 1))) ≫ R.hom.app (op 1) = _
  rw [F.map_id, H.map_id, Category.id_comp]

example (b : Bool) : WeakEquivalence ((quillenComparison hG hI unitAdj).app
    (terminalCocone b).pt) :=
  quillenComparison_weakEquivalence unitQuillen unitCriterion hG hI _

example (b : Bool) :
    (λ_ ((cofReplacement hI).obj (H.obj (discrete PUnit)))).inv ≫
      G.map ((quillenComparison hG hI unitAdj).app (discrete PUnit)) ≫ H.map (select b) =
    (cofReplacement hI).map (H.map (select b)) ≫ (cofProjection hI).app (H.obj (discrete Bool)) := by
  have e : ∀ X, unitAdj.unit.app X = (λ_ X).inv := by
    intro X
    simp [unitAdj, Adjunction.ofNatIsoRight_unit]
  rw [← e, ← Category.assoc]
  refine (congrArg (· ≫ H.map (select b)) (unit_quillenComparison hG hI unitAdj (discrete PUnit))).trans ?_
  exact ((cofProjection hI).naturality (H.map (select b))).symm

example (b : Bool) : realizeFunctor.{1,0,0} (lower.{0,1} ⋙ base b)
    (quillenRealization hG hI hG G) =
    realizeFunctor.{1,0,0} ((lower.{0,1} ⋙ base b) ⋙ H) r :=
  realizeFunctor_quillenRealization hG hI hG _

example (i : Fin 2) : WeakEquivalence (H.map (stdSimplex.δ i)) := by
  apply (weakEquivalence_quillen_map_iff unitQuillen unitCriterion hG _).2
  exact (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_stdSimplex _)

example (hM : IsSimplicialModelCategory.{0} SSet.{0}) (b : Bool) :
    IsIso (HomotopyCategory.homMk (Edge.mk' ((quillenRealization hG hI hG G).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (AsSmall.up.map (select b)))))) ↔ WeakEquivalence (select b) :=
  quillenRealization_isIso_iff unitQuillen unitCriterion hG hI hG hM (select b)

/-! Run the localization with the same adjunction, without assuming a
model structure for the detected class. Push an endpoint inclusion out
along either endpoint of a second interval. -/

private local instance allCof (X : SSet.{0}) : IsCofibrant X := by
  rw [isCofibrant_iff, modelCategoryQuillen.cofibration_iff]
  infer_instance

private local instance endpointCof (i : Fin 2) : Cofibration (stdSimplex.δ (n := 0) i :
    (Δ[0] : SSet.{0}) ⟶ Δ[1]) := by
  rw [modelCategoryQuillen.cofibration_iff]
  infer_instance

private theorem proper : IsLeftProper SSet.{0} :=
  isLeftProper_of_all_cofibrant _ (fun _ ↦ inferInstance)

private theorem surjective : HomotopicallySurjective hI unitAdj := by
  intro Y _
  let := cofReplacement_cofibrant hI (G.obj Y)
  exact (unitCriterion _ Y ((cofProjection hI).app (G.obj Y))).1 (cofProjection_trivial hI _).2

private abbrev W := presentationEquivalences hI (𝟭 SSet.{0})

private theorem detected : W = weakEquivalences SSet.{0} := by
  apply le_antisymm _ (le_presentationEquivalences unitQuillen hI)
  intro X Y f hf
  exact (weakEquivalence_iff f).1
    ((presentationEquivalences_iff_of_cofibrant unitQuillen hI f).1 hf)

example (i j : Fin 2) : W (pushout.inl (stdSimplex.δ i) (stdSimplex.δ j)) := by
  apply ((presentationEquivalences_cobaseChange unitQuillen hI proper).isStableUnderCobaseChangeAlong
    (stdSimplex.δ i) (mem_cofibrations _)).of_isPushout (IsPushout.of_hasPushout _ _)
  exact le_presentationEquivalences unitQuillen hI _ (simplicialGeometricWeakEquivalences_stdSimplex _)

example (i j : Fin 2) : trivialCofibrations SSet.{0}
    ((𝟭 SSet.{0}).map (pushout.inl (stdSimplex.δ i) (stdSimplex.δ j))) := by
  have hi : W (stdSimplex.δ j) :=
    le_presentationEquivalences unitQuillen hI _ (simplicialGeometricWeakEquivalences_stdSimplex _)
  exact (trivialCofibrations _).of_isPushout ((IsPushout.of_hasPushout _ _).map (𝟭 SSet.{0}))
    (map_trivialCofibration_of_presentationEquivalences unitQuillen hI proper _
      (mem_cofibrations _) hi)

example (i : Fin 2) : ∃ m : ModelCategory SSet.{0}, letI := m
    weakEquivalences SSet.{0} = W ∧ WeakEquivalence (stdSimplex.δ i) ∧
    ∃ q : @IsQuillenAdjunction _ _ _ _ m kanQuillenModelCategory _ _ unitAdj,
      @IsQuillenAdjunction.WeakEquivalenceCriterion _ _ _ _ m kanQuillenModelCategory _ _ unitAdj q := by
  have hw : IsWeaklySaturated.{0} (cofibrations SSet.{0} ⊓ W) := by
    rw [detected]
    change IsWeaklySaturated.{0} (trivialCofibrations SSet.{0})
    rw [← fibrations_llp]
    infer_instance
  have hi : W (stdSimplex.δ i) :=
    le_presentationEquivalences unitQuillen hI _ (simplicialGeometricWeakEquivalences_stdSimplex _)
  obtain ⟨m, _, _, hW, _, _, eqv⟩ := exists_localizedQuillenEquivalence_of_generators
    unitQuillen hI hI hG proper surjective hw
  refine ⟨m, hW, ?_, eqv⟩
  rw [weakEquivalence_iff, hW]
  exact hi

/-! Now derive saturation from simplicial compatibility, *without* rewriting
`W` by `detected`. Both endpoint parameters vary. -/

variable (T : SimplicialTensorCotensor (C := SSet.{0})) (hT : T.IsModelCompatible)

include hT in
example (i j : Fin 2) : trivialCofibrations SSet.{0}
    ((𝟭 SSet.{0}).map (T.pushoutProduct (stdSimplex.δ (n := 0) i) (stdSimplex.δ (n := 0) j))) := by
  let : WeakEquivalence ((𝟭 SSet.{0}).map (stdSimplex.δ (n := 0) i)) :=
    (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_stdSimplex _)
  exact map_pushoutProduct_of_cofibrant unitQuillen T hT _ _

include hT in
example (i j : Fin 2) : IsDerivedLocalEquivalence T hT (presentationTests unitQuillen T hT)
    ((weakEquivalences SSet.{0}).Q.map (pushout.inl (stdSimplex.δ i) (stdSimplex.δ j))) := by
  apply (presentationEquivalences_iff_derivedLocal unitQuillen T hT hI _).1
  exact le_presentationEquivalences unitQuillen hI _
    ((trivialCofibrations SSet.{0}).of_isPushout (IsPushout.of_hasPushout _ _)
      ⟨mem_cofibrations _, simplicialGeometricWeakEquivalences_stdSimplex _⟩).2

/-! Unlike an interval endpoint, `select b` need not be anodyne. Thus
triviality here uses the model-variable side of the pushout-product. -/

include hT in
example (b : Bool) (i : Fin 2) : HasLiftingProperty (stdSimplex.δ (n := 0) i)
    (T.cotensorComparison (select b) (terminal.from (B.obj (discrete Bool)).obj)) := by
  have hp : (cofibrations SSet.{0} ⊓ W).rlp (terminal.from (B.obj (discrete Bool)).obj) := by
    rw [detected]
    change (trivialCofibrations _).rlp _
    rw [trivialCofibrations_rlp]
    exact mem_fibrations _
  exact presentationEquivalences_cotensorComparison unitQuillen hI T hT proper _ _ hp _
    ⟨mem_cofibrations _, le_presentationEquivalences unitQuillen hI _
      (simplicialGeometricWeakEquivalences_stdSimplex _)⟩

include hT in
example (b : Bool) (i : Fin 2) : ∃ m : ModelCategory SSet.{0}, letI := m
    T.IsModelCompatible ∧ weakEquivalences SSet.{0} = W ∧ WeakEquivalence (stdSimplex.δ i) ∧
    @trivialCofibrations SSet.{0} _ m.categoryWithCofibrations m.categoryWithWeakEquivalences _ _
      (T.pushoutProduct (stdSimplex.δ (n := 0) i) (select b)) := by
  have hi : W (stdSimplex.δ i) :=
    le_presentationEquivalences unitQuillen hI _ (simplicialGeometricWeakEquivalences_stdSimplex _)
  have hprod := presentationEquivalences_pushoutProduct unitQuillen hI T hT proper _
    ⟨mem_cofibrations _, hi⟩ (select b)
  obtain ⟨m, _, compat, hC, hW, _⟩ := exists_simplicialLocalizedQuillenEquivalence
    unitQuillen hI hI hG T hT proper surjective
  refine ⟨m, compat, hW, ?_, ?_⟩
  · rw [weakEquivalence_iff, hW]
    exact hi
  · simp only [trivialCofibrations, hC, hW]
    exact hprod

/-! Realize both interval endpoints and the moving discrete arrow without
invoking either of the two recognition tests. -/

include hT in
example (i : Fin 2) (b : Bool) :
    ∃ (C : SSet.{1}) (r : ModelNerve.{1,0,0} SSet.{0} ⟶ C), C.Quasicategory ∧
      IsIso (HomotopyCategory.homMk (Edge.mk' (r.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (AsSmall.up.map (stdSimplex.δ (n := 0) i)))))) ∧
      (IsIso (HomotopyCategory.homMk (Edge.mk' (r.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (AsSmall.up.map (select b)))))) ↔ WeakEquivalence (select b)) := by
  have hi : WeakEquivalence (stdSimplex.δ (n := 0) i : (Δ[0] : SSet.{0}) ⟶ Δ[1]) :=
    (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_stdSimplex _)
  obtain ⟨m, _, _, _, _, hI', R, s, hR, hC, detect, _⟩ := exists_localizedModelPresentation
    unitQuillen hI hI hG T hT proper surjective
  exact ⟨_, _, hC, (detect (stdSimplex.δ i)).2 hi, detect (select b)⟩

end

end HigherToposTheory.Examples.WeakExponentialBifibrantCoconeComparison
