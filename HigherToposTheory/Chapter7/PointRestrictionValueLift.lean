module

public import HigherToposTheory.Chapter5.YonedaValueUniverse
public import HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.RepresentableCollage
import all HigherToposTheory.Chapter5.PrintedYonedaNaturality
import all HigherToposTheory.Chapter3.UniversalRightFibrationFinality
import all HigherToposTheory.Chapter7.HypercoverCompletedHomComparison
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedProductNerve

/-! Compare the strict Hom out of the classifier's chosen point with the
value lift, using the actual enriched lift on that Hom. -/

public noncomputable section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

universe u

set_option backward.isDefEq.respectTransparency false

private abbrev D := EnrichedCat.of SSet.{u + 1} (simplicialEnrichmentULift.{u, u + 1} KanCat.{u})
private abbrev J : EnrichedFunctor SSet.{u + 1} D.{u} KanCat.{u + 1} := kanValueUniverseLift.{u}
private abbrev p : D.{u} := onePointSpace.{u}

private theorem point_lift : J.obj p.{u} = onePointSpace.{u + 1} := by
  change liftKanObj _ = _
  simp only [liftKanObj, ite_true]

private abbrev dKan (x y : D.{u}) : (x ⟶[SSet.{u + 1}] y).KanComplex :=
  (kanComplex_ulift_iff _).2 (KanCat.kanComplex_sHom x y)

private abbrev pointLabel := covariantHomLabel p.{u} dKan

private def pointLiftIso : J.obj p.{u} ≅ onePointSpace.{u + 1} := eqToIso point_lift

private def pointValueIso (x : D.{u}) : (pointLabel.obj x).obj ≅ (J.obj x).obj :=
  let : IsIso (J.map p x) := kanValueUniverseLift_isIso_map p x
  asIso (J.map p x) ≪≫
    Iso.eHomCongr SSet.{u + 1} pointLiftIso (Iso.refl (J.obj x)) ≪≫
    (unitNatIso.app (J.obj x).obj).symm

private def pointValueMap (x : D.{u}) : pointLabel.obj x ⟶ J.obj x :=
  ObjectProperty.homMk (pointValueIso x).hom

private theorem kanMap_apply {X Y : KanCat.{u}} (f : X ⟶ Y) {d : SimplexCategoryᵒᵖ}
    (x : X.obj.obj d) :
    ((ihom.ev X.obj).app Y.obj).app d (x, (eHomEquiv SSet.{u} f).app d PUnit.unit) = f.hom.app d x :=
  eval_curry ((ρ_ X.obj).hom ≫ f.hom) x PUnit.unit

private theorem homPoint_action (x y : D.{u}) {d : SimplexCategoryᵒᵖ}
    (h : (p.{u} ⟶[SSet.{u + 1}] x).obj d) (g : (x ⟶[SSet.{u + 1}] y).obj d) :
    ((ihom.ev (pointLabel.obj x).obj).app (pointLabel.obj y).obj).app d
        (h, (pointLabel.map x y).app d g) =
      cmp h g := by
  change ((ihom.ev (pointLabel.obj x).obj).app (pointLabel.obj y).obj).app d
    (h, (MonoidalClosed.curry (homAction (op p.{u}, x) (op p.{u}, y))).app d
      (((constantLabel D (NativeCoherentOpposite.O D) (op p)).map x y).app d g, g)) = _
  let t := ((constantLabel D (NativeCoherentOpposite.O D) (op p)).map x y).app d g
  refine (eval_curry (homAction (op p.{u}, x) (op p.{u}, y)) h (t, g)).trans ?_
  change cmp (B := D) (x := p) (y := p) (z := y) t (cmp (B := D) h g) = _
  have ht : t = idAt p d := by
    change ((eHomEquiv SSet.{u + 1}) (𝟙 (ForgetEnrichment.of SSet.{u + 1} (op p.{u} : NativeCoherentOpposite.O D)))).app d PUnit.unit = _
    rw [eHomEquiv_id]
    rfl
  rw [ht]
  exact id_cmp _

private def liftPoint : 𝟙_ SSet.{u + 1} ⟶ (J.obj p.{u}).obj :=
  pointLiftIso.inv.hom

private theorem pointValueMap_apply (x : D.{u}) {d : SimplexCategoryᵒᵖ}
    (f : (p.{u} ⟶[SSet.{u + 1}] x).obj d) :
    (pointValueMap x).hom.app d f =
      ((ihom.ev (J.obj p).obj).app (J.obj x).obj).app d
        (liftPoint.app d PUnit.unit, (J.map p x).app d f) := by
  let z := (J.map p x).app d f
  have h := congrArg (fun m : (𝟙_ SSet.{u + 1}) ⊗ ((ihom (J.obj p).obj).obj (J.obj x).obj) ⟶
      (J.obj x).obj ↦ m.app d (PUnit.unit, z))
    (id_tensor_pre_app_comp_ev liftPoint (J.obj x).obj)
  change ((J.map p x ≫ (Iso.eHomCongr SSet.{u + 1} pointLiftIso (Iso.refl (J.obj x))).hom ≫
      (unitNatIso.app (J.obj x).obj).inv).app d) f = _
  rw [unitHom_inv, Iso.eHomCongr_hom, Iso.refl_hom, eHomWhiskerLeft_id, Category.comp_id]
  exact h

private theorem pointValueMap_natural : KanNatTransCond pointLabel.{u} J pointValueMap := by
  intro x y
  rw [RelativeNerve.kanComposition, RelativeNerve.kanComposition]
  apply uncurry_injective
  simp only [uncurry_natural_left]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨h, g, ⟨⟩⟩
  change ((ihom.ev (pointLabel.obj y).obj).app (J.obj y).obj).app d
    (((ihom.ev (pointLabel.obj x).obj).app (pointLabel.obj y).obj).app d
       (h, (pointLabel.map x y).app d g), (eHomEquiv SSet.{u + 1} (pointValueMap y)).app d PUnit.unit) =
    ((ihom.ev (J.obj x).obj).app (J.obj y).obj).app d
      (((ihom.ev (pointLabel.obj x).obj).app (J.obj x).obj).app d
        (h, (eHomEquiv SSet.{u + 1} (pointValueMap x)).app d PUnit.unit), (J.map x y).app d g)
  rw [homPoint_action, kanMap_apply, kanMap_apply, pointValueMap_apply, pointValueMap_apply]
  have hc := congrArg (fun m : (p.{u} ⟶[SSet.{u + 1}] x) ⊗ (x ⟶[SSet.{u + 1}] y) ⟶
      (J.obj p ⟶[SSet.{u + 1}] J.obj y) ↦ m.app d (h, g)) (J.map_comp p x y)
  change (J.map p y).app d (cmp (B := D) h g) =
    (MonoidalClosed.comp (J.obj p).obj (J.obj x).obj (J.obj y).obj).app d
      ((J.map p x).app d h, (J.map x y).app d g) at hc
  refine (congrArg (fun z ↦ ((ihom.ev (J.obj p).obj).app (J.obj y).obj).app d
    (liftPoint.app d PUnit.unit, z)) hc).trans ?_
  exact eval_curry (MonoidalClosed.compTranspose (J.obj p).obj (J.obj x).obj (J.obj y).obj)
    (liftPoint.app d PUnit.unit) ((J.map p x).app d h, (J.map x y).app d g)

private theorem pointLabel_areHomotopic_valueLift :
    AreHomotopic (liftedSimplicialNerveMap pointLabel.{u}) (liftedSimplicialNerveMap J) :=
  areHomotopic_of_enrichedKanNatTrans _ _ pointValueMap pointValueMap_natural
    (fun x ↦ simplicialGeometricWeakEquivalences.of_isIso (pointValueIso x).hom)

private abbrev N := simplicialNerveFunctor.{u + 1}
private abbrev U := SSet.uliftFunctor.{u + 2, u + 1}
private abbrev Z := N.obj D.{u}
private abbrev v := (coherentNerveVertexEquiv D.{u}).symm p.{u}
private abbrev E := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}

private theorem strictPointDiagram_eq :
    let a := (coherentNerveVertexEquiv (NativeCoherentOpposite.O D.{u})).symm (op p.{u})
    nerveHomDiagram dKan (SSet.const a) (𝟙 Z.{u}) = liftedSimplicialNerveMap pointLabel.{u} := by
  dsimp only
  let O := NativeCoherentOpposite.O D.{u}
  let a := (coherentNerveVertexEquiv O).symm (op p.{u})
  let F := coherentTwoVariableHom D.{u} dKan
  have hprod : nerveProductPair O D.{u} = (coherentNerveProductIso O D.{u}).hom := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨x, y⟩
    apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit O D.{u})
    · change SimplicialCategoryProduct.pair x y ≫ SimplicialCategoryProduct.π₁ O D.{u} = _
      rw [SimplicialCategoryProduct.pair_π₁]
      exact (congrArg (fun f : (N.obj O ⊗ Z.{u}) ⟶ N.obj O ↦ f.app n (x,y))
        (coherentNerveProductIso_π₁ O D.{u})).symm
    · change SimplicialCategoryProduct.pair x y ≫ SimplicialCategoryProduct.π₂ O D.{u} = _
      rw [SimplicialCategoryProduct.pair_π₂]
      exact (congrArg (fun f : (N.obj O ⊗ Z.{u}) ⟶ Z.{u} ↦ f.app n (x,y))
        (coherentNerveProductIso_π₂ O D.{u})).symm
  rw [nerveHomDiagram, hprod, Functor.map_comp, Category.assoc,
    ← Functor.Monoidal.lift_μ U]
  change lift (SSet.const (ULift.up a)) (U.map (𝟙 Z.{u})) ≫ liftedProductNerveLabel F = _
  rw [U.map_id, liftedProductNerveLabel_atSource]
  rfl

private theorem strictPointDiagram_comparison :
    AreHomotopic (mappingSpaceDiagram (SSet.const (SSet.opObjEquiv.symm v.{u})) (𝟙 Z.{u}))
      (liftedSimplicialNerveMap pointLabel.{u}) := by
  let a : Z.{u} ⟶ Z.{u}.op := SSet.const (SSet.opObjEquiv.symm v.{u})
  have h := (HoyoisTestSpaceNaturality.printedHom_areHomotopic_strictNerveHom D.{u} dKan).comp_left (U.map (lift a (𝟙 Z.{u})))
  rw [printedYonedaMap_eq_mappingSpaceDiagram, map_mappingSpaceDiagram, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.lift_snd, map_nerveHomDiagram, CartesianMonoidalCategory.lift_fst_assoc,
    CartesianMonoidalCategory.lift_snd] at h
  dsimp only [a] at h
  rw [SSet.const_comp] at h
  have hv :
      (reversedNerveIso D.{u}).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm v.{u}) =
        (coherentNerveVertexEquiv (NativeCoherentOpposite.O D.{u})).symm (op p.{u}) := by
    apply (Equiv.eq_symm_apply _).2
    refine (coherentNerveVertexEquiv_eval _).trans ?_
    change op (v.{u}.obj ⟨⟨0⟩⟩) = op p.{u}
    exact congrArg op ((coherentNerveVertexEquiv_eval _).symm.trans (Equiv.apply_symm_apply _ _))
  rwa [hv, strictPointDiagram_eq] at h

/-- The direct singular mapping-space diagram with the actual chosen point
of the original space classifier as its fixed source. -/
abbrev directSingularPointDiagram :=
  mappingSpaceDiagram (SSet.const (SSet.opObjEquiv.symm (spaces.ofKan onePointSpace.{u})))
    (𝟙 spaces.{u})

private theorem directPoint_changeClassifier :
    AreHomotopic
      (mappingSpaceDiagram (SSet.const (SSet.opObjEquiv.symm v.{u})) (𝟙 Z.{u}))
      (U.map E.{u}.hom ≫ directSingularPointDiagram.{u}) := by
  let f := E.{u}.hom
  let j := realizationSingularFunctor f
  let V := (cgRealizationEnrichmentFunctor.{u + 1} ⋙ cgSingularEnrichmentFunctor.{u + 1}).mapIso
    (coherentRealization.mapIso E.{u})
  have hj (x y : realizationSingularCategory Z.{u}) :
      simplicialGeometricWeakEquivalences (j.map x y) := by
    let : IsIso (j.map x y) := EndpointChain.homMap_isIso V x y
    exact simplicialGeometricWeakEquivalences.of_isIso _
  let a : Z.{u} ⟶ Z.{u}.op := SSet.const (SSet.opObjEquiv.symm v.{u})
  let s := realizationSingularNerveUnit Z.{u}
  have h := HoyoisTestSpaceNaturality.nerveHomDiagram_areHomotopic_of_geometric
    (realizationSingularCategory_kanComplex Z.{u})
    (realizationSingularCategory_kanComplex spaces.{u}) j hj (a ≫ opFunctor.map s) s
  change AreHomotopic (mappingSpaceDiagram a (𝟙 Z.{u}))
    (nerveHomDiagram _ ((a ≫ oppositeNerveUnit Z.{u}) ≫ N.map (NativeCoherentOpposite.opHom j))
      (s ≫ N.map j)) at h
  have h₁ : (a ≫ oppositeNerveUnit Z.{u}) ≫ N.map (NativeCoherentOpposite.opHom j) =
      (a ≫ opFunctor.map f) ≫ oppositeNerveUnit spaces.{u} :=
    (Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) (oppositeNerveUnit_naturality f).symm).trans (Category.assoc _ _ _).symm)
  have h₂ : s ≫ N.map j = f ≫ realizationSingularNerveUnit spaces.{u} :=
    (realizationSingularNerveUnit_naturality f).symm
  rw [h₁, h₂] at h
  change AreHomotopic _ (mappingSpaceDiagram (a ≫ opFunctor.map f) f) at h
  dsimp only [a] at h
  rw [SSet.const_comp] at h
  have hv : f.app (op ⦋0⦌) v.{u} = spaces.ofKan onePointSpace.{u} :=
    simplicialNerveEnrichmentULiftIso_ofObjects KanCat.{u} onePointSpace.{u}
  unfold directSingularPointDiagram
  rw [map_mappingSpaceDiagram, Category.comp_id, SSet.comp_const]
  change AreHomotopic _ (mappingSpaceDiagram
    (SSet.const (SSet.opObjEquiv.symm (f.app (op ⦋0⦌) v.{u}))) f) at h
  rwa [hv] at h

/-- At the chosen point, the direct singular Hom diagram has the same
coherent values as the actual universe lift of the classifier. -/
theorem directSingularPointDiagram_areHomotopic_valueLift :
    AreHomotopic directSingularPointDiagram.{u} spacesValueUniverseLift.{u} := by
  have h := directPoint_changeClassifier.{u}.symm.trans
    (strictPointDiagram_comparison.{u}.trans pointLabel_areHomotopic_valueLift.{u})
  have hLift : U.map E.{u}.hom ≫ spacesValueUniverseLift.{u} = liftedSimplicialNerveMap J := by
    change U.map E.{u}.hom ≫ U.map E.{u}.inv ≫ _ = _
    exact (U.mapIso E.{u}).hom_inv_id_assoc _
  rw [← hLift] at h
  have h' := h.comp_left (U.map E.{u}.inv)
  have he : U.map E.{u}.inv ≫ U.map E.{u}.hom = 𝟙 _ := (U.mapIso E.{u}).inv_hom_id
  rwa [← Category.assoc, ← Category.assoc, he, Category.id_comp, Category.id_comp] at h'

end HigherToposTheory
