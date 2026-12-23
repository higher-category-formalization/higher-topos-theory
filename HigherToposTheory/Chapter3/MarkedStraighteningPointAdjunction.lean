module

public import HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter3.MarkedCoherentUnstraightening
import all HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ConstantProbes
public import HigherToposTheory.Chapter2.CoherentDiagramKanReplacement

open CategoryTheory CategoryTheory.EnrichedCategory Limits SSet HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial MonoidalCategory

public section

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

universe u

noncomputable section

namespace MarkedSimplicialPresheafDiagram

variable {B : SmallSimplicialCategory.{u}}

/-- Evaluation at a label in the original category of marked enriched diagrams. -/
def evaluate (b : B) : MarkedSimplicialPresheafDiagram B ⥤ MarkedSSet.{u} where
  obj F := F.value b
  map f := component f b
  map_id F := MarkedSSet.hom_ext (SimplicialPresheafDiagram.component_id F.diagram b)
  map_comp f g := MarkedSSet.hom_ext (SimplicialPresheafDiagram.component_comp f.hom g.hom b)

private abbrev constantPresheaf (M : MarkedSSet.{u}) : SimplicialPresheaf B :=
  SimplicialPresheaf.ofAction (fun _ ↦ M.obj) (fun _ _ ↦ snd _ _) (fun _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

set_option backward.isDefEq.respectTransparency false in
/-- The constant diagram has the given marked value and acts by the second projection. -/
private def constant (M : MarkedSSet.{u}) : MarkedSimplicialPresheafDiagram B where
  diagram := ⟨constantPresheaf M⟩
  marked _ := M.marked
  const_mem _ := M.const_mem
  action_mem g e he := by
    change lift g e ≫ (constantPresheaf M).action _ _ ∈ M.marked
    rw [SimplicialPresheaf.ofAction_action]
    exact (CartesianMonoidalCategory.lift_snd g (show Δ[1] ⟶ M.obj from e)).symm ▸ he

end MarkedSimplicialPresheafDiagram

private abbrev Point := coherentRealization.{u}.obj straighteningBasePoint

private theorem pointAction_eq_snd (F : SimplicialPresheaf Point.{u}) :
    F.action straighteningPointObject straighteningPointObject = snd _ _ := by
  have h := F.action_id straighteningPointObject
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, b⟩
  have := pointHom_subsingleton straighteningPointObject straighteningPointObject d
  let i := ((eId SSet.{u} straighteningPointObject).app d) PUnit.unit
  have ha : a = i := Subsingleton.elim _ _
  rw [ha]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) b

private abbrev pointEval := MarkedSimplicialPresheafDiagram.evaluate straighteningPointObject.{u}

private instance pointEvalFaithful : pointEval.{u}.Faithful where
  map_injective {F G} := by
    intro f g h
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro b
    rw [pointObject_unique b]
    exact congrArg MarkedSSet.Hom.hom h

set_option backward.isDefEq.respectTransparency false in
private instance pointEvalFull : pointEval.{u}.Full where
  map_surjective {F G} f := by
    let h (x : Point.{u}) := pointObject_unique x
    let m (x : Point.{u}) : F.diagram.presheaf.value x ⟶ G.diagram.presheaf.value x :=
      eqToHom (congrArg F.diagram.presheaf.value (h x)) ≫ f.hom ≫
        eqToHom (congrArg G.diagram.presheaf.value (h x).symm)
    let a : F.diagram ⟶ G.diagram := SimplicialPresheaf.Transformation.ofAction m (fun x y ↦ by
      rw [h x, h y, pointAction_eq_snd F.diagram.presheaf, pointAction_eq_snd G.diagram.presheaf]
      rw [CartesianMonoidalCategory.whiskerLeft_snd])
    let b : F ⟶ G := ⟨a, fun x e he ↦ by
      change e ≫ SimplicialPresheaf.Transformation.mapValue a x ∈ G.marked x
      rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
      revert e he
      rw [h x]
      intro e he
      have he' := f.map_mem (e := e) he
      change e ≫ f.hom ∈ G.marked straighteningPointObject at he'
      simpa [m] using he'⟩
    refine ⟨b, MarkedSSet.hom_ext ?_⟩
    change SimplicialPresheaf.Transformation.mapValue a straighteningPointObject = f.hom
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    simp [m]

private instance pointEvalEssSurj : pointEval.{u}.EssSurj where
  mem_essImage M := by
    refine ⟨MarkedSimplicialPresheafDiagram.constant M, ⟨?_⟩⟩
    exact Iso.refl M

private instance pointEvalEquivalence : pointEval.{u}.IsEquivalence where

private def pointProbeEquivalence : MarkedSSet.{u} ≌ MarkedSSetOver straighteningBasePoint where
  functor := pointProbe
  inverse := Over.forget _
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents (fun P ↦ Over.isoMk (Iso.refl _) (by
    apply MarkedSSet.hom_ext
    exact stdSimplex.isTerminalObj₀.hom_ext _ _))
    (fun f ↦ Over.OverMorphism.ext (by
      change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
      simp))

private def pointStraighteningIso :
    (pointProbe ⋙ coherentMarkedStraighteningFunctor straighteningPointIdentity) ⋙ pointEval.{u} ≅
      markedPointStraighteningFunctor.{u} :=
  NatIso.ofComponents (fun M ↦ Iso.refl (markedPointStraightening M)) (fun f ↦ by
    have h := eq_of_heq (pointProbe_straightening_component f)
    change component ((coherentMarkedStraighteningFunctor straighteningPointIdentity).map (pointProbe.map f)) straighteningPointObject ≫ 𝟙 _ =
      𝟙 _ ≫ markedPointStraighteningFunctor.map f
    rw [Category.comp_id, Category.id_comp]
    exact h)

/-- The right adjoint to the literal point straightening is obtained by evaluating
the original marked unstraightening over the point. -/
def originalMarkedPointUnstraighteningFunctor : MarkedSSet.{u} ⥤ MarkedSSet.{u} :=
  (pointEval.{u}.asEquivalence.inverse ⋙
    coherentMarkedUnstraighteningFunctor straighteningPointIdentity) ⋙
      Over.forget _

/-- The original marked adjunction specialized to the point. -/
def originalMarkedPointStraighteningAdjunction :
    markedPointStraighteningFunctor.{u} ⊣ originalMarkedPointUnstraighteningFunctor.{u} :=
  ((pointProbeEquivalence.toAdjunction.comp
    (coherentMarkedStraighteningAdjunction straighteningPointIdentity)).comp
      pointEval.{u}.asEquivalence.toAdjunction).ofNatIsoLeft pointStraighteningIso
    |>.ofNatIsoRight (Functor.associator _ _ _).symm

/-- Point straightening preserves the original marked cofibrations, since its
underlying map is the Q-realization of the original map. -/
theorem markedPointStraightening_map_cofibrations {M N : MarkedSSet.{u}} (f : M ⟶ N)
    (hf : MarkedSSet.cofibrations f) :
    MarkedSSet.cofibrations (markedPointStraighteningFunctor.map f) := by
  let : Mono f.hom := (MarkedSSet.cofibrations_iff f).1 hf
  let : rightMappingRealization.{u}.PreservesMonomorphisms :=
    LeanFormalizations.Quasicategories.preservesMonomorphisms_rightMappingRealization
      coherentRealizationObjectsIso coherentRealizationStdSimplexIso coherentRightMapping_preserves
  have h : (markedPointStraighteningFunctor.map f).hom ≫ (pointQIso N.obj).hom =
      (pointQIso M.obj).hom ≫ rightMappingRealization.map f.hom :=
    pointQIso_naturality f.hom
  have : Mono ((markedPointStraighteningFunctor.map f).hom ≫ (pointQIso N.obj).hom) := by
    have hMono : Mono (rightMappingRealization.map f.hom) := Functor.map_mono _ _
    have : Mono ((pointQIso M.obj).hom ≫ rightMappingRealization.map f.hom) := mono_comp _ _
    exact h.symm ▸ this
  exact (MarkedSSet.cofibrations_iff _).2 (mono_of_mono _ (pointQIso N.obj).hom)

/-- The natural Q comparison detects Cartesian equivalences on every point
straightening map. -/
theorem markedPointStraightening_map_absoluteCartesianEquivalences_iff
    {M N : MarkedSSet.{u}} (f : M ⟶ N) :
    absoluteCartesianEquivalences (markedPointStraighteningFunctor.map f) ↔
      absoluteCartesianEquivalences f := by
  let τ := markedPointStraighteningComparisonNat.{u}
  let W := absoluteCartesianEquivalences.{u}
  have h (X : MarkedSSet.{u}) : W (τ.app X) :=
    markedPointStraighteningComparison_cartesianEquivalence X
  have hn : markedPointStraighteningFunctor.map f ≫ τ.app N = τ.app M ≫ f :=
    τ.naturality f
  constructor
  · intro hf
    apply W.of_precomp (τ.app M) _ (h M)
    rw [← hn]
    exact W.comp_mem _ _ hf (h N)
  · intro hf
    apply W.of_postcomp _ (τ.app N) (h N)
    rw [hn]
    exact W.comp_mem _ _ (h M) hf

section Model

variable [ModelCategory MarkedSSet.{u}]

/-- Whenever the absolute Cartesian model is installed with its prescribed
classes, the original point adjunction is Quillen. -/
theorem markedPointStraightening_isQuillenAdjunction
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences) :
    IsQuillenAdjunction originalMarkedPointStraighteningAdjunction.{u} where
  map_cofibration := by
    intro M N f hf
    rw [hC] at hf ⊢
    exact markedPointStraightening_map_cofibrations f hf
  map_trivialCofibration := by
    intro M N f hf
    unfold trivialCofibrations at hf ⊢
    rw [hC, hW] at hf ⊢
    exact ⟨markedPointStraightening_map_cofibrations f hf.1,
      (markedPointStraightening_map_absoluteCartesianEquivalences_iff f).2 hf.2⟩

private theorem point_isCofibrant
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (X : MarkedSSet.{u}) : IsCofibrant X := by
  rw [isCofibrant_iff, cofibration_iff, hC, MarkedSSet.cofibrations_iff]
  let I := initialIsInitial.isInitialObj MarkedSSet.forget
  exact I.mono_from ((initial.to X).hom)

/-- HTT Lemma 3.2.3.1 with the absolute Cartesian model supplied. The left
derived functor is naturally isomorphic to the identity via the original Q
comparison. -/
theorem markedPointStraightening_isQuillenEquivalence
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences) :
    (markedPointStraightening_isQuillenAdjunction hC hW).WeakEquivalenceCriterion := by
  let h := markedPointStraightening_isQuillenAdjunction hC hW
  let W := weakEquivalences MarkedSSet.{u}
  let Q := W.Q
  let α : Q ⋙ h.leftDerived ≅ markedPointStraighteningFunctor.{u} ⋙ Q :=
    NatIso.ofComponents (fun X ↦ by
      let := point_isCofibrant hC X
      exact asIso (h.leftComparison.app X)) (fun f ↦ h.leftComparison.naturality f)
  let τ := Functor.whiskerRight markedPointStraighteningComparisonNat.{u} Q
  have hi (X : MarkedSSet.{u}) : IsIso (τ.app X) := by
    apply Localization.inverts Q W
    rw [show W = absoluteCartesianEquivalences from hW]
    exact markedPointStraighteningComparison_cartesianEquivalence X
  let : Localization.Lifting Q W (markedPointStraighteningFunctor.{u} ⋙ Q) h.leftDerived := ⟨α⟩
  let : Localization.Lifting Q W (𝟭 MarkedSSet.{u} ⋙ Q) (𝟭 W.Localization) :=
    ⟨Q.rightUnitor ≪≫ Q.leftUnitor.symm⟩
  let e : h.leftDerived ≅ 𝟭 W.Localization :=
    Localization.liftNatIso Q W _ _ _ _ (NatIso.ofComponents (fun X ↦ by
      let := hi X
      exact asIso (τ.app X)) (fun f ↦ τ.naturality f))
  have : h.leftDerived.IsEquivalence := Functor.isEquivalence_of_iso e.symm
  exact h.left_isEquivalence_iff_criterion.1 inferInstance

/-- The ordinary counit at a fibrant object is a Cartesian equivalence over
the point. Every object in the marked Cartesian model is cofibrant. -/
theorem markedPointStraightening_counit_absoluteCartesianEquivalences
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    (Y : MarkedSSet.{u}) [IsFibrant Y] :
    absoluteCartesianEquivalences (originalMarkedPointStraighteningAdjunction.counit.app Y) := by
  let adj := originalMarkedPointStraighteningAdjunction.{u}
  let X := originalMarkedPointUnstraighteningFunctor.obj Y
  let := point_isCofibrant hC X
  have h := (markedPointStraightening_isQuillenEquivalence hC hW X Y (𝟙 X)).1 inferInstance
  rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact hW ▸ (weakEquivalence_iff (adj.counit.app Y)).1 h

/-- Point unstraightening preserves and detects Cartesian equivalences of
fibrant marked simplicial sets. -/
theorem markedPointUnstraightening_map_absoluteCartesianEquivalences_iff
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    {Y Z : MarkedSSet.{u}} [IsFibrant Y] [IsFibrant Z] (p : Y ⟶ Z) :
    absoluteCartesianEquivalences (originalMarkedPointUnstraighteningFunctor.map p) ↔
      absoluteCartesianEquivalences p := by
  let ε := originalMarkedPointStraighteningAdjunction.{u}.counit
  let W := absoluteCartesianEquivalences.{u}
  have hY : W (ε.app Y) := markedPointStraightening_counit_absoluteCartesianEquivalences hC hW Y
  have hZ : W (ε.app Z) := markedPointStraightening_counit_absoluteCartesianEquivalences hC hW Z
  have h : markedPointStraighteningFunctor.map (originalMarkedPointUnstraighteningFunctor.map p) ≫
      ε.app Z = ε.app Y ≫ p := ε.naturality p
  rw [← markedPointStraightening_map_absoluteCartesianEquivalences_iff]
  constructor
  · intro hp
    exact W.of_precomp (ε.app Y) p hY (h ▸ W.comp_mem _ _ hp hZ)
  · intro hp
    exact W.of_postcomp _ (ε.app Z) hZ (h.symm ▸ W.comp_mem _ _ hY hp)

end Model

end

end HigherToposTheory
