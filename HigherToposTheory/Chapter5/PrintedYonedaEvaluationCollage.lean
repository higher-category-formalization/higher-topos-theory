module

public import HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CylinderSpan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollagePrismComparison
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageRetraction
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageRightKan
import all HigherToposTheory.Chapter2.EnrichedCartesianSquares
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.RepresentableCollage
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageKan
import all HigherToposTheory.Chapter5.PrintedYonedaChangeOfSite
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import all HigherToposTheory.Chapter4.PointedEvaluationTriangles
import LeanFormalizations.Quasicategories.CylinderMappingComponents

/-!
# Yoneda evaluation on the homotopy category

The original representable collage identifies the universal element for
evaluation. Its old-block and added-point restriction maps carry the
representable identity through the same bridge. The original change-of-site
prism preserves that element by the identity law for the enriched site map.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

local notation "ho" => SSet.mapHomotopyCategory
local notation "hobj" => SSet.HomotopyCategory.mk

private theorem ho_comp {A B C : SSet.{v}} (f : A ⟶ B) (g : B ⟶ C) :
    ho (f ≫ g) = ho f ⋙ ho g :=
  congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)

set_option backward.isDefEq.respectTransparency false in
private theorem bijective_ho_map_of_geometric_rightMap
    {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) (x y : A _⦋0⦌)
    (hf : simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap f x y)) :
    Function.Bijective (fun g : hobj x ⟶ hobj y ↦ (ho f).map g) := by
  let k := cylinderMappingFiberMap f x y
  have hg : simplicialGeometricWeakEquivalences k :=
    (geometric_cylinderMappingFiberMap_iff f x y).2 hf
  have hπ : Function.Bijective (mapπ₀ k) :=
    (isIso_iff_bijective (π₀Functor.map k)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components k hg)
  have h := (cylinderMappingFiberComponentsEquiv _ _).bijective.comp
    (hπ.comp (cylinderMappingFiberComponentsEquiv x y).symm.bijective)
  have he : (fun g : hobj x ⟶ hobj y ↦ (ho f).map g) =
      (cylinderMappingFiberComponentsEquiv _ _) ∘ mapπ₀ k ∘
        (cylinderMappingFiberComponentsEquiv x y).symm := by
    funext g
    simp only [Function.comp_apply, k, cylinderMappingFiberComponentsEquiv_naturality,
      Equiv.apply_symm_apply]
  rw [he]
  exact h

private abbrev interval {A : SSet.{v}} {x y : A _⦋0⦌} (e : Edge x y) :
    (Δ[1] : SSet.{v}) ⟶ A := SSet.yonedaEquiv.symm e.edge

set_option backward.isDefEq.respectTransparency false in
private def evalAlong {A Z : SSet.{v}} {x y : A _⦋0⦌} (e : Edge x y) :
    SSet.Homotopy (evalAtVertex x Z) (evalAtVertex y Z) where
  h := lift (snd _ _ ≫ interval e) (fst _ _) ≫ (ihom.ev A).app Z
  h₀ := by
    change _ = evalAtVertex x Z
    rw [← Category.id_comp (evalAtVertex x Z), comp_evalAtVertex, uncurry_id_eq_ev, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      rw [← Category.assoc, SSet.ι₀_snd]
      have h := congrArg (stdSimplex.isTerminalObj₀.from ((ihom A).obj Z) ≫ ·)
        (e.δ_one_yonedaEquiv_symm)
      simpa only [stdSimplex.δ_one_eq_const, yonedaEquiv_symm_zero, SSet.comp_const,
        ← Category.assoc] using h
    · rfl
  h₁ := by
    change _ = evalAtVertex y Z
    rw [← Category.id_comp (evalAtVertex y Z), comp_evalAtVertex, uncurry_id_eq_ev, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      rw [← Category.assoc, SSet.ι₁_snd]
      have h := congrArg (stdSimplex.isTerminalObj₀.from ((ihom A).obj Z) ≫ ·)
        (e.δ_zero_yonedaEquiv_symm)
      simpa only [stdSimplex.δ_zero_eq_const, yonedaEquiv_symm_zero, SSet.comp_const,
        ← Category.assoc] using h
    · rfl
  rel := ((SSet.Subcomplex.isInitialBot (X := (ihom A).obj Z)).isInitialObj
    (tensorRight Δ[1])).hom_ext _ _

private abbrev component {A B : SSet.{v}} {f g : A ⟶ B} (H : SSet.Homotopy f g)
    (x : A _⦋0⦌) :=
  Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x

set_option backward.isDefEq.respectTransparency false in
private theorem evalAlong_component {A Z : SSet.{v}} {x y : A _⦋0⦌} (e : Edge x y)
    (F : A ⟶ Z) :
    interval (component (evalAlong (Z := Z) e) (functionSpaceVertexEquiv A Z F)) =
      interval e ≫ F := by
  change SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy
    (evalAlong (Z := Z) e).toSimplicialObjectHomotopy (functionSpaceVertexEquiv A Z F)).edge = _
  rw [simplicialHomotopy_component_yoneda, evalAlong, ← Category.assoc]
  change (IntervalCorrespondence.intervalEdge _ ≫ lift (snd _ _ ≫ interval e) (fst _ _)) ≫
    (ihom.ev A).app Z = _
  have he : IntervalCorrespondence.intervalEdge (functionSpaceVertexEquiv A Z F) ≫
      lift (snd _ _ ≫ interval e) (fst _ _) =
      lift (interval e) (SSet.const (functionSpaceVertexEquiv A Z F)) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [IntervalCorrespondence.intervalEdge]
  rw [he]
  have h' : lift (interval e) (SSet.const (functionSpaceVertexEquiv A Z F)) =
      lift (interval e) (𝟙 (Δ[1] : SSet.{v})) ≫ A ◁
        SSet.const (functionSpaceVertexEquiv A Z F) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h', Category.assoc, ← uncurry_eq, const_functionSpaceVertexEquiv_uncurry, lift_fst_assoc]

set_option backward.isDefEq.respectTransparency false in
private def hoNatTrans {A B : SSet.{v}} [A.Quasicategory] {f g : A ⟶ B} (H : SSet.Homotopy f g) :
    ho f ⟶ ho g where
  app a := homMk (component H (HomotopyCategory.objEquiv a))
  naturality := by
    intro x y h
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom h
    simp only [mapHomotopyCategory_map_homMk]
    exact (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy e)).trans
      (HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.ofSimplicialObjectHomotopy' H.toSimplicialObjectHomotopy e)).symm


/-- The two maps out of the extended representable compare evaluation on
the old block with evaluation at the added point. -/
private theorem bijective_evaluation_from_collage
    {P M V : Type v} [Category P] [Category M] [Category V]
    (I : P ⥤ M) (R : M ⥤ P) (E : P ⥤ V) (T : M ⥤ V)
    (a : P) (q : M) (b : E.obj a ⟶ T.obj (I.obj a))
    (j : I.obj (R.obj q) ≅ q) (k : E.obj (R.obj q) ≅ T.obj q)
    (hI : Function.Bijective (fun f : a ⟶ R.obj q ↦ I.map f))
    (hE : Function.Bijective (fun f : a ⟶ R.obj q ↦ E.map f))
    (hComm : ∀ f : a ⟶ R.obj q, b ≫ T.map (I.map f ≫ j.hom) = E.map f ≫ k.hom) :
    Function.Bijective (fun f : I.obj a ⟶ q ↦ b ≫ T.map f) := by
  let left := (Iso.refl (I.obj a)).homCongr j
  let right := (Iso.refl (E.obj a)).homCongr k
  have hLeft : Function.Bijective (fun f : a ⟶ R.obj q ↦ I.map f ≫ j.hom) := by
    simpa [Function.comp_def, left, Iso.homCongr] using left.bijective.comp hI
  have hRight : Function.Bijective (fun f : a ⟶ R.obj q ↦ E.map f ≫ k.hom) := by
    simpa [Function.comp_def, right, Iso.homCongr] using right.bijective.comp hE
  rw [← hLeft.of_comp_iff]
  change Function.Bijective (fun f : a ⟶ R.obj q ↦ b ≫ T.map (I.map f ≫ j.hom))
  rw [funext hComm]
  exact hRight


section Collage

variable {D : SmallSimplicialCategory.{u}} (x : D)
    (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex)

private abbrev oldVertex :=
  (includeOld x).app (op ⦋0⦌) (modelVertex x)

private abbrev oldEvaluation : collagePresheaves x ⟶ spaces.{u} :=
  evalAtVertex (oldVertex x) spaces.{u}

set_option backward.isDefEq.respectTransparency false in
private def collageBridgeEdge : Edge (collageSourceVertex x) (oldVertex x) := by
  let F := pointLabel x
  let a := sourceObj.{u}
  let e := liftedBridge F a
  have hs : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const (collageSourceVertex x) := by
    rw [liftedBridge_source, originalPointObject]
  have ht : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const (oldVertex x) := by
    dsimp only [e]
    have hnat : (stdSimplex.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1]) ≫
        (stdSimplexULiftIso.{u,u+1}.app ⦋1⦌).inv =
          (stdSimplexULiftIso.{u,u+1}.app ⦋0⦌).inv ≫
            U.map (stdSimplex.δ (0 : Fin 2)) :=
      stdSimplexULiftIso.{u,u+1}.inv.naturality (SimplexCategory.δ (0 : Fin 2))
    rw [liftedBridge, ← Category.assoc, hnat,
      Category.assoc, ← Functor.map_comp,
      show (coherentCollageBridge F a).val =
        (coherentNerveEdgeOfPoint (C := simplicialCollage F) (SimplicialEnrichedCollage.mixedEdge F a)).val from rfl,
      coherentNerveEdgeOfPoint_target]
    change SSet.const (ULift.up ((coherentNerveVertexEquiv _).symm _)) = SSet.const (oldVertex x)
    congr 1
    apply ULift.ext
    exact (nerveMap_vertex_of_object (collageTarget F) x).symm
  refine ⟨SSet.yonedaEquiv e, ?_, ?_⟩
  · change (Q x).δ 1 (SSet.yonedaEquiv e) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, hs, SSet.yonedaEquiv_const]
  · change (Q x).δ 0 (SSet.yonedaEquiv e) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ht, SSet.yonedaEquiv_const]

private theorem interval_collageBridgeEdge :
    interval (collageBridgeEdge x) = liftedBridge (pointLabel x) sourceObj :=
  Equiv.symm_apply_apply _ _

private theorem homMk_eqToHom_of_const_interval {A : SSet.{v}} {a b : A _⦋0⦌}
    (e : Edge a b) (h : a = b) (he : interval e = SSet.const b) :
    homMk e = eqToHom (congrArg hobj h) := by
  subst b
  rw [eqToHom_refl, ← HomotopyCategory.homMk_id]
  congr 1
  apply Edge.ext
  have hs := congrArg SSet.yonedaEquiv he
  rw [Equiv.apply_symm_apply] at hs
  rw [hs, Edge.id_edge]
  have h := stdSimplex.yonedaEquiv_σ_comp (SSet.const a : Δ[0] ⟶ A) (0 : Fin 1)
  simpa only [SSet.comp_const, SSet.yonedaEquiv_const] using h

private abbrev modelEval : modelPresheaves (D := D) ⟶ spaces.{u} :=
  evalAtVertex (modelVertex x) spaces.{u}

private theorem oldEval_eq :
    oldEvaluation x = oldRestriction x ≫ modelEval x :=
  (ParametrizedFatOvercategory.pre_eval (includeOld x) (modelVertex x)).symm

private def oldEvalIso : ho (oldEvaluation x) ≅ ho (oldRestriction x) ⋙ ho (modelEval x) :=
  eqToIso ((congrArg ho (oldEval_eq x)).trans (ho_comp (oldRestriction x) (modelEval x)))

private def collageModelUniversalPoint :
    hobj ((newEvaluation x).app (op ⦋0⦌) (extendedRepresentable x hD)) ⟶
      hobj ((modelEval x).app (op ⦋0⦌)
        ((oldRestriction x).app (op ⦋0⦌) (extendedRepresentable x hD))) :=
  homMk (component (evalAlong (Z := spaces.{u}) (collageBridgeEdge x)) (extendedRepresentable x hD)) ≫
    (oldEvalIso x).hom.app (hobj (extendedRepresentable x hD))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem collageModelUniversalPoint_bijective
    (q : modelPresheaves (D := D) _⦋0⦌) :
    Function.Bijective (fun f : hobj ((oldRestriction x).app (op ⦋0⦌) (extendedRepresentable x hD))
      ⟶ hobj q ↦ collageModelUniversalPoint x hD ≫ (ho (modelEval x)).map f) := by
  let : (model (D := D)).Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan D hD)
  let : (collageModel x).Quasicategory := liftedCollageQuasicategory x hD
  obtain ⟨G, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective q
  let q := functionSpaceVertexEquiv _ _ G
  let a := extendedRepresentable x hD
  let I := ho (oldRestriction x)
  let R := ho (retractionRestriction x)
  let E := ho (newEvaluation x)
  let T := ho (modelEval x)
  let j : I.obj (R.obj (hobj q)) ≅ hobj q :=
    eqToIso (congrArg (fun f : modelPresheaves (D := D) ⟶ modelPresheaves (D := D) ↦ hobj (f.app (op ⦋0⦌) q))
      (retractionRestriction_comp_oldRestriction x))
  let k : E.obj (R.obj (hobj q)) ≅ T.obj (hobj q) :=
    eqToIso (congrArg (fun f : modelPresheaves (D := D) ⟶ spaces.{u} ↦ hobj (f.app (op ⦋0⦌) q))
      (retractionRestriction_comp_newEvaluation x))
  refine bijective_evaluation_from_collage I R E T (hobj a) (hobj q)
    (collageModelUniversalPoint x hD) j k ?_ ?_ ?_
  · apply bijective_ho_map_of_geometric_rightMap (oldRestriction x) a
      ((retractionRestriction x).app (op ⦋0⦌) q)
    change simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap
      (oldRestriction x) a (((pre (retractOld x)).app spaces.{u}).app (op ⦋0⦌)
        (functionSpaceVertexEquiv _ _ G)))
    rw [functionSpaceVertexEquiv_pre]
    exact geometric_collageRightMapping_old x hD G
  · apply bijective_ho_map_of_geometric_rightMap (newEvaluation x) a
      ((retractionRestriction x).app (op ⦋0⦌) q)
    change simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap
      (newEvaluation x) a (((pre (retractOld x)).app spaces.{u}).app (op ⦋0⦌)
        (functionSpaceVertexEquiv _ _ G)))
    rw [functionSpaceVertexEquiv_pre]
    exact geometric_collageRightMapping_point x hD G
  · let θ := hoNatTrans (evalAlong (Z := spaces.{u}) (collageBridgeEdge x))
    let n := θ ≫ (oldEvalIso x).hom
    have hDeg :
        interval (component (evalAlong (Z := spaces.{u}) (collageBridgeEdge x))
          ((retractionRestriction x).app (op ⦋0⦌) q)) =
            SSet.const ((oldEvaluation x).app (op ⦋0⦌)
              ((retractionRestriction x).app (op ⦋0⦌) q)) := by
      rw [functionSpaceVertexEquiv_pre, evalAlong_component, interval_collageBridgeEdge,
        ← Category.assoc, liftedBridge_comp_retraction, SSet.const_comp, eval_functionSpaceVertex]
      congr 1
    have hn : n.app (R.obj (hobj q)) ≫ T.map j.hom = k.hom := by
      simp only [n, NatTrans.comp_app, oldEvalIso, eqToIso.hom, eqToHom_app, j, k, eqToHom_map]
      rw [Category.assoc, eqToHom_trans]
      have hb : (newEvaluation x).app (op ⦋0⦌) ((retractionRestriction x).app (op ⦋0⦌) q) =
          (oldEvaluation x).app (op ⦋0⦌) ((retractionRestriction x).app (op ⦋0⦌) q) := by
        have hh := congrArg (fun t ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ t)) hDeg
        simpa only [stdSimplex.yonedaEquiv_δ_comp, interval, Equiv.apply_symm_apply,
          Edge.src_eq, SSet.comp_const, SSet.yonedaEquiv_const] using hh
      have hd := homMk_eqToHom_of_const_interval _ hb hDeg
      rw [show θ.app (R.obj (hobj q)) = homMk (component
        (evalAlong (Z := spaces.{u}) (collageBridgeEdge x))
        ((retractionRestriction x).app (op ⦋0⦌) q)) from rfl, hd, eqToHom_trans]
    intro f
    have hnat := n.naturality f
    have he : n.app (hobj a) = collageModelUniversalPoint x hD := rfl
    rw [he] at hnat
    change E.map f ≫ n.app (R.obj (hobj q)) =
      collageModelUniversalPoint x hD ≫ T.map (I.map f) at hnat
    rw [T.map_comp, ← Category.assoc, ← hnat, Category.assoc, hn]

end Collage


section EnrichedInterval

open EnrichedCategory LeanFormalizations.Quasicategories.RightMappingComparison

private abbrev ordinarySpaceInterval {X Y : KanCat.{u}} (f : X ⟶ Y) :
    (Δ[1] : SSet.{u+1}) ⟶ spaces.{u} :=
  SSet.yonedaEquiv.symm (ordinaryChainSimplex (ComposableArrows.mk₁ f))

set_option backward.isDefEq.respectTransparency false in
private theorem spacesSimplex_eq_ordinary {X Y : KanCat.{u}} (f : X ⟶ Y)
    (s : spaces.{u} _⦋1⦌)
    (h₀ : s.obj coherentIntervalSource = X) (h₁ : s.obj coherentIntervalTarget = Y)
    (h : coherentIntervalPathIso.hom ≫ markedHomMap s h₀ h₁ = eHomEquiv SSet.{u} f) :
    s = ordinaryChainSimplex (ComposableArrows.mk₁ f) := by
  apply intervalLabel_ext h₀ h₁
  apply (cancel_epi coherentIntervalPathIso.hom).1
  rw [show coherentIntervalPathIso.hom ≫ markedHomMap s h₀ h₁ = eHomEquiv SSet.{u} f from h,
    ordinaryChainSimplex_map _ _ _ (by decide), ← Category.assoc]
  rw [show coherentIntervalPathIso.hom ≫ toUnit _ = 𝟙 _ from isTerminalTensorUnit.hom_ext _ _,
    Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftedNerve_interval {D : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} D KanCat.{u}) {a b : D}
    (p : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b)) (f : F.obj a ⟶ F.obj b)
    (h : p ≫ F.map a b = eHomEquiv SSet.{u} f) :
    (stdSimplexULiftIso.{u,u+1}.app ⦋1⦌).inv ≫
        U.map (coherentNerveEdgeOfPoint p).val ≫ liftedSimplicialNerveMap F =
      ordinarySpaceInterval f := by
  apply SSet.yonedaEquiv.injective
  let c := coherentNerveEdgeOfPoint p
  have hLift : SSet.yonedaEquiv ((stdSimplexULiftIso.{u,u+1}.app ⦋1⦌).inv ≫ U.map c.val) =
      ULift.up (SSet.yonedaEquiv c.val) := rfl
  rw [← Category.assoc, SSet.yonedaEquiv_comp, hLift, Equiv.apply_symm_apply]
  let s := SSet.yonedaEquiv c.val
  change s.comp SSet.{u} F = _
  have ha : s.obj coherentIntervalSource = a := (coherentNerveEdge_source c.val).symm.trans c.property.1
  have hb : s.obj coherentIntervalTarget = b := (coherentNerveEdge_target c.val).symm.trans c.property.2
  apply spacesSimplex_eq_ordinary f _ (congrArg F.obj ha) (congrArg F.obj hb)
  have hp : coherentIntervalPathIso.hom ≫ homMap s ha hb = p := by
    apply (SSet.unitHomEquiv _).injective
    rw [← coherentNerveEdgeEquiv_apply]
    exact Equiv.apply_symm_apply _ _
  rw [markedHomMap_comp s F ha hb, ← Category.assoc]
  change (coherentIntervalPathIso.hom ≫ homMap s ha hb) ≫ F.map a b = _
  rw [hp, h]


private def modelIdentityMap {D : SmallSimplicialCategory.{u}} (x : D)
    (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex) :
    onePointSpace.{u} ⟶ (covariantHomLabel x hD).obj x :=
  ObjectProperty.homMk (eId SSet.{u} x)

set_option backward.isDefEq.respectTransparency false in
private theorem eHomEquiv_modelIdentityMap {D : SmallSimplicialCategory.{u}} (x : D)
    (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex) :
    eHomEquiv SSet.{u} (modelIdentityMap x hD) = covariantHomIdentity x hD := by
  change curry' (eId SSet.{u} x) = eId SSet.{u} x ≫
    (unitNatIso.app (x ⟶[SSet.{u}] x)).hom
  apply uncurry_injective
  rw [curry', uncurry_curry, uncurry_natural_left, uncurry_unitNatIso, leftUnitor_naturality]
  rw [unitors_equal]

set_option backward.isDefEq.respectTransparency false in
private theorem liftedCover_bridge {D : SmallSimplicialCategory.{u}} (x : D)
    (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex) :
    liftedBridge (pointLabel x) sourceObj ≫ liftedCollageCover x hD =
      ordinarySpaceInterval (modelIdentityMap x hD) := by
  rw [liftedBridge, Category.assoc]
  let F := pointLabel x
  let L := covariantHomCollageLabel (C := S₀) x hD
  have h := liftedNerve_interval (D := simplicialCollage F) L
    (a := SimplicialEnrichedCollage.source F sourceObj)
    (b := SimplicialEnrichedCollage.target F x)
    (SimplicialEnrichedCollage.mixedEdge F sourceObj) (modelIdentityMap x hD)
    ((covariantHomCollageLabel_edge x hD sourceObj).trans (eHomEquiv_modelIdentityMap x hD).symm)
  exact h

private abbrev siteLabelCategory (A : SSet.{u}) :=
  SimplicialCategoryProduct.obj (NativeCoherentOpposite.O (realizationSingularCategory A))
    (realizationSingularCategory A)

private abbrev siteHomLabel (A : SSet.{u}) :=
  coherentTwoVariableHom (realizationSingularCategory A) (rsKan A)

private def changeValueMap {A B' : SSet.{u}} (g : A ⟶ B') (p : siteLabelCategory A) :
    (siteHomLabel A).obj p ⟶ (Hmap g).obj p :=
  ObjectProperty.homMk ((rsMap g).map p.1.unop p.2)

set_option backward.isDefEq.respectTransparency false in
private theorem labelPrism_atVertex {A B' : SSet.{u}} (g : A ⟶ B') (p : siteLabelCategory A) :
    lift (SSet.const (ULift.up ((coherentNerveVertexEquiv (siteLabelCategory A)).symm p))) (𝟙 Δ[1]) ≫
        labelPrism (homTransformation g) =
      ordinarySpaceInterval (changeValueMap g p) := by
  let L := SSet.uliftFunctor.{u+1,u}
  let v := (coherentNerveVertexEquiv (siteLabelCategory A)).symm p
  have he : lift (SSet.const (ULift.up v)) (𝟙 (Δ[1] : SSet.{u+1})) ≫
      (liftCylinderIso.{u,u+1} _).inv =
        (stdSimplexULiftIso.{u,u+1}.app ⦋1⦌).inv ≫ L.map
          (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u}))) := by
    ext d a
    rfl
  rw [labelPrism, ← Category.assoc, ← Category.assoc, he, Category.assoc, Category.assoc,
    ← Functor.map_comp_assoc, coherentCollageCylinder_vertical]
  let Id := 𝟙 (siteLabelCategory A)
  apply liftedNerve_interval (D := simplicialCollage Id) _
    (a := SimplicialEnrichedCollage.source Id p) (b := SimplicialEnrichedCollage.target Id p)
    (SimplicialEnrichedCollage.mixedEdge Id p)
  exact (SimplicialEnrichedCollage.mixedEdge_desc Id (siteHomLabel A) (Hmap g)
    (homTransformation g) p).trans (by rfl)


private abbrev diagonalObject {A : SSet.{u}} (x : A _⦋0⦌) : siteLabelCategory A :=
  (op (printedYonedaObject x), printedYonedaObject x)

set_option backward.isDefEq.respectTransparency false in
private theorem modelPair_diagonal {A : SSet.{u}} (x : A _⦋0⦌) :
    (modelPair A).app (op ⦋0⦌) (printedYonedaEvaluationVertex x, ULift.up x) =
      ULift.up ((coherentNerveVertexEquiv (siteLabelCategory A)).symm (diagonalObject x)) := by
  let B₀ := realizationSingularCategory A
  let D₀ := NativeCoherentOpposite.O B₀
  let a := printedYonedaObject x
  let b := (coherentNerveVertexEquiv B₀).symm a
  let d := (coherentNerveVertexEquiv D₀).symm (op a)
  have hd := oldPresentation_at_vertex x
  have hb : (printedSiteLift.map ((topologicalCoherentRealizationAdjunction.unit.app A))).app (op ⦋0⦌)
      (ULift.up x) = ULift.up b := by
    apply ULift.ext
    apply (coherentNerveVertexEquiv B₀).injective
    rw [Equiv.apply_symm_apply]
    exact printedYonedaObject_unit x
  let L := SSet.uliftFunctor.{u+1,u}
  let k := opFunctor.map (topologicalCoherentRealizationAdjunction.unit.app A) ≫
    (reversedNerveIso B₀).hom
  let l := topologicalCoherentRealizationAdjunction.unit.app A
  let z : (L.obj A) _⦋0⦌ := ULift.up x
  have hd' : (L.map k).app (op ⦋0⦌) (printedYonedaEvaluationVertex x) = ULift.up d := hd
  have ht : ((L.map k ⊗ₘ L.map l).app (op ⦋0⦌)) (printedYonedaEvaluationVertex x, z) =
      (ULift.up d, ULift.up b) := Prod.ext hd' hb
  change (L.map (coherentNerveProductIso D₀ B₀).hom).app (op ⦋0⦌)
    ((Functor.LaxMonoidal.μ L _ _).app (op ⦋0⦌)
      (((L.map k ⊗ₘ L.map l).app (op ⦋0⦌)) (printedYonedaEvaluationVertex x, z))) = _
  rw [ht, liftedProduct_apply]
  apply ULift.ext
  change (coherentNerveProductIso D₀ B₀).hom.app (op ⦋0⦌) (d, b) = _
  apply (coherentNerveVertexEquiv (siteLabelCategory A)).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · change (SimplicialCategoryProduct.π₁ D₀ B₀).obj
      (coherentNerveVertexEquiv (siteLabelCategory A)
        ((coherentNerveProductIso D₀ B₀).hom.app (op ⦋0⦌) (d, b))) = op a
    rw [← coherentNerveVertexEquiv_naturality, ← NatTrans.comp_app_apply, coherentNerveProductIso_π₁]
    exact Equiv.apply_symm_apply _ _
  · change (SimplicialCategoryProduct.π₂ D₀ B₀).obj
      (coherentNerveVertexEquiv (siteLabelCategory A)
        ((coherentNerveProductIso D₀ B₀).hom.app (op ⦋0⦌) (d, b))) = a
    rw [← coherentNerveVertexEquiv_naturality, ← NatTrans.comp_app_apply, coherentNerveProductIso_π₂]
    exact Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
private theorem changeOfSite_diagonalInterval {A B' : SSet.{u}} (g : A ⟶ B') (x : A _⦋0⦌) :
    interval (component (printedYonedaChangeOfSite g) (ULift.up x)) ≫
        evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u} =
      ordinarySpaceInterval (changeValueMap g (diagonalObject x)) := by
  change SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy
    (printedYonedaChangeOfSite g).toSimplicialObjectHomotopy (ULift.up x)).edge ≫ _ = _
  rw [simplicialHomotopy_component_yoneda, comp_evalAtVertex, uncurry_natural_left]
  change _ ≫ (_ ≫ uncurry (curry _)) = _
  rw [uncurry_curry]
  let t : (printedSiteLift.obj A.op ⊗ printedSiteLift.obj A) _⦋0⦌ :=
    (printedYonedaEvaluationVertex x, ULift.up x)
  let v : printedSiteLift.obj A _⦋0⦌ := t.2
  have h : lift (SSet.const t.1) (IntervalCorrespondence.intervalEdge v) ≫
      (α_ _ _ _).inv ≫ (modelPair A ▷ Δ[1]) =
      lift (SSet.const ((modelPair A).app (op ⦋0⦌) t)) (𝟙 (Δ[1] : SSet.{u+1})) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    change ((modelPair A).app d (SSet.const t.1 |>.app d s,
      SSet.const t.2 |>.app d s), s) = _
    have hm := ConcreteCategory.congr_hom ((modelPair A).naturality (d.unop.const ⦋0⦌ 0).op) t
    exact Prod.ext hm rfl
  have hp : lift (SSet.const t.1) (𝟙 (Δ[1] : SSet.{u+1})) ≫
      printedSiteLift.obj A.op ◁ IntervalCorrespondence.intervalEdge v =
      lift (SSet.const t.1) (IntervalCorrespondence.intervalEdge v) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  change (lift (SSet.const t.1) (𝟙 _) ≫ _ ≫ _) = _
  rw [← Category.assoc, hp, ← Category.assoc (lift (SSet.const t.1) (IntervalCorrespondence.intervalEdge v))]
  exact (congrArg (· ≫ labelPrism (homTransformation g))
    ((Category.assoc _ _ _).trans h)).trans (by
      dsimp only [t]
      rw [modelPair_diagonal, labelPrism_atVertex])

private theorem originalObject_map {A B' : SSet.{u}} (g : A ⟶ B') (x : A _⦋0⦌) :
    (rsMap g).obj (printedYonedaObject x) = printedYonedaObject (g.app (op ⦋0⦌) x) := by
  have h := ConcreteCategory.congr_hom (congr_app
    (topologicalCoherentRealizationAdjunction.unit.naturality g) (op ⦋0⦌)) x
  change _ = (simplicialNerveFunctor.map (rsMap g)).app _ (((topologicalCoherentRealizationAdjunction.unit.app A)).app _ x) at h
  have hh := congrArg (coherentNerveVertexEquiv (realizationSingularCategory B')) h
  change coherentNerveVertexEquiv (realizationSingularCategory B')
    ((topologicalCoherentRealizationAdjunction.unit.app B').app (op ⦋0⦌) (g.app (op ⦋0⦌) x)) =
      coherentNerveVertexEquiv (realizationSingularCategory B')
        ((simplicialNerveFunctor.map (rsMap g)).app (op ⦋0⦌)
          ((topologicalCoherentRealizationAdjunction.unit.app A).app (op ⦋0⦌) x)) at hh
  calc
    _ = (rsMap g).obj (coherentNerveVertexEquiv (realizationSingularCategory A)
        ((topologicalCoherentRealizationAdjunction.unit.app A).app (op ⦋0⦌) x)) :=
      congrArg (rsMap g).obj (printedYonedaObject_unit x).symm
    _ = _ := (coherentNerveVertexEquiv_naturality (rsMap g) _).symm.trans
      (hh.symm.trans (printedYonedaObject_unit (g.app (op ⦋0⦌) x)))


end EnrichedInterval


section EvaluationTransport

variable {M P V : Type v} [Category M] [Category P] [Category V]

private theorem bijective_evaluation_of_equivalence
    (J : M ⥤ P) [J.IsEquivalence] (E : M ⥤ V) (T : P ⥤ V) (ι : J ⋙ T ≅ E)
    (a : M) (v₀ : V) (b : v₀ ⟶ E.obj a)
    (hb : ∀ q : M, Function.Bijective (fun f : a ⟶ q ↦ b ≫ E.map f))
    (Q : P) :
    Function.Bijective (fun f : J.obj a ⟶ Q ↦ b ≫ ι.inv.app a ≫ T.map f) := by
  obtain ⟨q, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage (F := J) Q
  let left : (a ⟶ q) ≃ (J.obj a ⟶ Q) :=
    (Functor.FullyFaithful.ofFullyFaithful J).homEquiv.trans ((Iso.refl (J.obj a)).homCongr j)
  let right := (Iso.refl v₀).homCongr (ι.symm.app q ≪≫ T.mapIso j)
  have hLeft : Function.Bijective (fun f : a ⟶ q ↦ J.map f ≫ j.hom) := by
    have h := left.bijective
    change Function.Bijective (fun f : a ⟶ q ↦ (𝟙 _) ≫ J.map f ≫ j.hom) at h
    simpa only [Category.id_comp] using h
  have hRight : Function.Bijective (fun f : a ⟶ q ↦
      (b ≫ E.map f) ≫ ι.inv.app q ≫ T.map j.hom) := by
    simpa [Function.comp_def, right, Iso.homCongr] using right.bijective.comp (hb q)
  rw [← hLeft.of_comp_iff]
  change Function.Bijective (fun f : a ⟶ q ↦ b ≫ ι.inv.app a ≫ T.map (J.map f ≫ j.hom))
  convert hRight using 1
  funext f
  have hn : E.map f ≫ ι.inv.app q = ι.inv.app a ≫ T.map (J.map f) :=
    ι.inv.naturality f
  rw [T.map_comp, ← Category.assoc (ι.inv.app a), ← hn, Category.assoc, Category.assoc]

private theorem bijective_precompose_restrict
    (R : P ⥤ M) (E : M ⥤ V) (T : P ⥤ V) (ι : R ⋙ E ≅ T)
    {a : M} {b Q : P} {v₀ : V} (p : v₀ ⟶ E.obj a) (q : v₀ ⟶ T.obj b)
    (θ : a ⟶ R.obj b) (hθ : p ≫ E.map θ ≫ ι.hom.app b = q)
    (hC : Function.Bijective (fun f : a ⟶ R.obj Q ↦ p ≫ E.map f))
    (hD : Function.Bijective (fun f : b ⟶ Q ↦ q ≫ T.map f)) :
    Function.Bijective (fun f : b ⟶ Q ↦ θ ≫ R.map f) := by
  let e := (Iso.refl v₀).homCongr (ι.app Q)
  have he : Function.Bijective (fun f : a ⟶ R.obj Q ↦ p ≫ E.map f ≫ ι.hom.app Q) := by
    simpa [Function.comp_def, e, Iso.homCongr, Category.assoc] using e.bijective.comp hC
  rw [← he.of_comp_iff']
  change Function.Bijective (fun f : b ⟶ Q ↦ p ≫ E.map (θ ≫ R.map f) ≫ ι.hom.app Q)
  convert hD using 1
  funext f
  have hn : E.map (R.map f) ≫ ι.hom.app Q = ι.hom.app b ≫ T.map f :=
    ι.hom.naturality f
  rw [E.map_comp, Category.assoc, hn, ← Category.assoc (E.map θ),
    ← Category.assoc p, hθ]

end EvaluationTransport


end
end HigherToposTheory
