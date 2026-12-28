module

public import HigherToposTheory.Chapter4.FiberwiseColimitExtensions
public import HigherToposTheory.Chapter4.RelativeFatJoinLeftExtensionCylinder
public import HigherToposTheory.Chapter5.UniversalPointwiseExtensionAdjunction
public import HigherToposTheory.Chapter5.BicartesianClassificationDuality
public import HigherToposTheory.Chapter4.LeftKanExtensionBaseChange

import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import HigherToposTheory.Chapter4.RelativeColimitConeKan
import HigherToposTheory.Chapter4.FatJoinProduct
import all HigherToposTheory.Chapter5.CompactLeftFibrationLimits
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

import all HigherToposTheory.Chapter4.FiberwiseColimitExtensions
import all HigherToposTheory.Chapter4.FiberwiseKanExtensionMaps
import all HigherToposTheory.Chapter4.LeftKanExtensionBaseChange
import all HigherToposTheory.Chapter5.AccessibleJoyalHomotopyPullbacks

/-!
# The adjunction of the actual relative compact comma colimit

The literal time-one cylinder commutes with site pullback. Its restrictions
are left Kan when the original relative fat cone is fiberwise colimiting.
Applied to universal evaluation this gives the adjunction for the same
relative presheaf colimit apex.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ParametrizedFatUndercategory
open HigherToposTheory.FiberwiseKanMap
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeFatJoin

noncomputable section

variable {J S B : SSet.{u}} (q : J ⟶ S) (v : B ⟶ S)

private def identityBaseChangeMap : Over.mk (𝟙 B) ⟶ (Over.pullback v).obj (Over.mk (𝟙 S)) :=
  Over.homMk (pullback.lift v (𝟙 B) (by simp)) (pullback.lift_snd _ _ _)

private def rightIdentityBaseChangeToOriginal :
    carrier (Over.mk (pullback.snd q v)) (Over.mk (𝟙 B)) ⟶ carrier (Over.mk q) (Over.mk (𝟙 S)) :=
  (mapRight ((Over.pullback v).obj (Over.mk q)) (Over.mk (𝟙 B)) (identityBaseChangeMap v) ≫
    (baseChangeIso (Over.mk q) (Over.mk (𝟙 S)) v).hom).left ≫
      pullback.fst (projection (Over.mk q) (Over.mk (𝟙 S))) v

set_option backward.isDefEq.respectTransparency false in
private theorem inr_rightIdentityBaseChangeToOriginal :
    inr (Over.mk (pullback.snd q v)) (Over.mk (𝟙 B)) ≫ rightIdentityBaseChangeToOriginal q v =
      v ≫ inr (Over.mk q) (Over.mk (𝟙 S)) := by
  let K := Over.mk q
  let Z := Over.mk (𝟙 S)
  let U := Over.pullback v
  let Z' := Over.mk (𝟙 B)
  let j := identityBaseChangeMap v
  have h : inrOver (U.obj K) Z' ≫
      (mapRight (U.obj K) Z' j ≫ (baseChangeIso K Z v).hom) = j ≫ U.map (inrOver K Z) := by
    rw [inrOver_mapRight_assoc, inr_baseChangeIso]
  change ((inrOver (U.obj K) Z').left ≫
      (mapRight (U.obj K) Z' j ≫ (baseChangeIso K Z v).hom).left) ≫ pullback.fst _ v = _
  rw [← Over.comp_left, h, Over.comp_left, Category.assoc,
    show (U.map (inrOver K Z)).left ≫ pullback.fst _ v =
      pullback.fst (𝟙 S) v ≫ (inrOver K Z).left from pullback.lift_fst _ _ _,
    ← Category.assoc,
    show j.left ≫ pullback.fst (𝟙 S) v = v from pullback.lift_fst _ _ _]
  rfl

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem middle_rightIdentityBaseChangeToOriginal :
    middle (Over.mk (pullback.snd q v)) (Over.mk (𝟙 B)) ≫ rightIdentityBaseChangeToOriginal q v =
      (((pairsRightIdentityIso (pullback.snd q v)).hom ≫ pullback.fst q v ≫
        (pairsRightIdentityIso q).inv) ▷ (Δ[1] : SSet.{u})) ≫ middle (Over.mk q) (Over.mk (𝟙 S)) := by
  let K := Over.mk q
  let Z := Over.mk (𝟙 S)
  let U := Over.pullback v
  let Z' := Over.mk (𝟙 B)
  let j := identityBaseChangeMap v
  let m := pairsMapRight (U.obj K) Z' j
  let f := (pairsBaseChangeIso K Z v).hom ≫ pullback.fst (pairsOver K Z).hom v
  have hPair : m ≫ f = (pairsRightIdentityIso (pullback.snd q v)).hom ≫ pullback.fst q v ≫
      (pairsRightIdentityIso q).inv := by
    apply (cancel_mono (pairsRightIdentityIso q).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [pairsRightIdentityIso_hom q]
    dsimp only [f]
    simp only [Category.assoc]
    rw [pairsBaseChangeIso_fst_first, ← Category.assoc, pairsMapRight_first,
      pairsRightIdentityIso_hom]
    rfl
  have h : middleOver (U.obj K) Z' ≫ mapRight (U.obj K) Z' j =
      cylinderMapRight (U.obj K) Z' j ≫ middleOver (U.obj K) (U.obj Z) := middleOver_mapRight _ _ _
  change (middleOver (U.obj K) Z').left ≫
      (mapRight (U.obj K) Z' j ≫ (baseChangeIso K Z v).hom).left ≫ pullback.fst _ v = _
  rw [← Category.assoc, ← Over.comp_left, ← Category.assoc, h]
  simp only [Over.comp_left, middleOver_left, Category.assoc, cylinderMapRight_left]
  rw [middle_baseChangeIso_assoc,
    show ((Over.pullback v).map (middleOver K Z)).left ≫ pullback.fst (obj K Z).hom v =
      pullback.fst (cylinderOver K Z).hom v ≫ middle K Z from pullback.lift_fst _ _ _,
    ← Category.assoc (cylinderBaseChangeIso K Z v).hom, cylinderBaseChangeIso_fst,
    ← comp_whiskerRight_assoc]
  exact congrArg (fun g ↦ (g ▷ Δ[1]) ≫ middle K Z) hPair

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem leftExtensionCylinderIso_baseChange :
    LeftExtensionCylinder.map (pullback.condition (f := q) (g := v)) ≫
        (leftExtensionCylinderIso q).hom =
      (leftExtensionCylinderIso (pullback.snd q v)).hom ≫ rightIdentityBaseChangeToOriginal q v := by
  apply (LeftExtensionCylinder.isPushout (pullback.snd q v)).hom_ext
  · rw [LeftExtensionCylinder.prismIn_map_assoc, prismIn_leftExtensionCylinderIso,
      prismIn_leftExtensionCylinderIso_assoc, middle_rightIdentityBaseChangeToOriginal,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id_assoc]
  · rw [LeftExtensionCylinder.targetIn_map_assoc, targetIn_leftExtensionCylinderIso,
      targetIn_leftExtensionCylinderIso_assoc, inr_rightIdentityBaseChangeToOriginal]

end
end HigherToposTheory.RelativeFatJoin

namespace HigherToposTheory

open LeftKanExtension PointwiseKanExtension

noncomputable section

private def fatConeFamily {K C : SSet.{u}} (p : K ⟶ C) :
    fatUndercategory p ⟶ (ihom (fatJoin K (Δ[0] : SSet.{u}))).obj C :=
  let T := fatUndercategory p
  curry (fatJoinTensorComparison K (Δ[0] : SSet.{u}) T ≫
    fatJoin.map (fst K T) (snd (Δ[0] : SSet.{u}) T) ≫
    (fatUndercategoryHomEquiv p T (𝟙 T)).val)

set_option backward.isDefEq.respectTransparency false in
private theorem fatConeFamily_vertex {K C : SSet.{u}} (p : K ⟶ C) (z : (fatUndercategory p) _⦋0⦌) :
    (functionSpaceVertexEquiv (fatJoin K (Δ[0] : SSet.{u})) C).symm
      ((fatConeFamily p).app (op ⦋0⦌) z) = (fatUndercategorySimplexEquiv p ⦋0⦌ z).val := by
  rw [fatConeFamily, functionSpaceVertexEquiv_symm_curry_app, ← Category.assoc,
    ← Category.assoc, fatJoinTensorComparison_atPoint]
  change (fatJoin.map (lift (𝟙 K) (SSet.const z)) (lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const z)) ≫
      fatJoin.map (fst K _) (snd (Δ[0] : SSet.{u}) _)) ≫ _ = _
  rw [← fatJoin.map_comp, lift_fst, lift_snd,
    ← fatUndercategoryHomEquiv_naturality, Category.comp_id,
    fatUndercategoryHomEquiv_stdSimplex, SSet.yonedaEquiv_const]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- An actual initial fat cone is equivalent as a whole cone to the image
of an ordinary colimit cone on its original diagram. -/
private theorem exists_colimitDiagram_areHomotopic_fatCone_of_isHInitial
    {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) (r : fatJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hr : fatJoinInl K (Δ[0] : SSet.{u}) ≫ r = p)
    (h : SimplicialMap.IsHInitial ((fatUndercategorySimplexEquiv p ⦋0⦌).symm ⟨r, hr⟩)) :
    ∃ c : simplicialRightCone K ⟶ C, simplicialRightConeDiagram.app K ≫ c = p ∧
      IsColimitDiagram c ∧ AreHomotopic r (fatJoinComparison K (Δ[0] : SSet.{u}) ≫ c) := by
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let y := (fatUndercategorySimplexEquiv p ⦋0⦌).symm ⟨r, hr⟩
  obtain ⟨x, hx⟩ := (exists_isHInitial_simplicialUndercategory_iff p).2 ⟨y, h⟩
  let c := (simplicialUndercategoryVertexEquiv p x).val
  let t := (fatUndercategoryComparison p).app (op ⦋0⦌) x
  have hxi : IsInfinityColimit p x := (SimplicialMap.isHInitial_iff_isInitial x).1 hx
  refine ⟨c, (simplicialUndercategoryVertexEquiv p x).property,
    (isInfinityColimit_iff_isColimitDiagram p x).1 hxi, ?_⟩
  obtain ⟨iy⟩ := h.isInitial_homotopyCategory
  obtain ⟨it⟩ := ((isHInitial_fatUndercategoryComparison_iff p x).2 hx).isInitial_homotopyCategory
  let E := fatConeFamily p
  have hy : (functionSpaceVertexEquiv _ _).symm (E.app (op ⦋0⦌) y) = r := by
    rw [fatConeFamily_vertex]
    change ((fatUndercategorySimplexEquiv p ⦋0⦌) ((fatUndercategorySimplexEquiv p ⦋0⦌).symm ⟨r, hr⟩)).val = _
    rw [Equiv.apply_symm_apply]
  have ht : (functionSpaceVertexEquiv _ _).symm (E.app (op ⦋0⦌) t) =
      fatJoinComparison K (Δ[0] : SSet.{u}) ≫ c := by
    rw [fatConeFamily_vertex]
    have h := fatUndercategoryHomEquiv_comparison p (SSet.const (X := Δ[0]) x)
    rw [fatUndercategoryHomEquiv_stdSimplex, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    change _ = fatJoinComparison K Δ[0] ≫ (simplicialUndercategoryVertexEquiv p x).val
    rw [simplicialUndercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero]
    exact h
  have iso := (mapHomotopyCategory E).mapIso (iy.uniqueUpToIso it)
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    ← hy, ← ht, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨iso⟩

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Equivalence of the entire cylinder diagrams preserves the property of
being left Kan along their common shape map. -/
private theorem IsLeftKanExtensionAlong.of_areHomotopic {A B C : SSet.{u}} [C.Quasicategory]
    {q : A ⟶ B} {F H : LeftExtensionCylinder q ⟶ C}
    (hF : IsLeftKanExtensionAlong F) (h : AreHomotopic F H) : IsLeftKanExtensionAlong H := by
  let L := LeftExtensionCylinder q
  let Q := quasicategoryReplacement.obj L
  let k := quasicategoryReplacementUnit.app L
  have hi : innerAnodyneExtensions k := innerAnodyneExtensions_quasicategoryReplacementUnit L
  let : Q.Quasicategory := inferInstance
  let : Mono k := (monomorphisms.iff _).1
    ((SSet.innerAnodyneExtensions_le.trans anodyneExtensions_le_monomorphisms) _ hi)
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  let st : CommSq (LeftExtensionCylinder.projection q) k
      (terminal.from (Δ[1] : SSet.{u})) (terminal.from Q) := ⟨terminal.hom_ext _ _⟩
  let : HasLiftingProperty k (terminal.from (Δ[1] : SSet.{u})) := hi _ (mem_innerFibrations _)
  let p := st.lift
  have hp : k ≫ p = LeftExtensionCylinder.projection q := st.fac_left
  obtain ⟨G, hG, hKan⟩ := hF.exists_factorization_diagram p k hi.categoricalEquivalence hp
  let sh : CommSq H k (terminal.from C) (terminal.from Q) := ⟨terminal.hom_ext _ _⟩
  let : HasLiftingProperty k (terminal.from C) := hi _ (mem_innerFibrations _)
  let G' := sh.lift
  have hG' : k ≫ G' = H := sh.fac_left
  have hiClass : functionSpaceIsoClass G = functionSpaceIsoClass G' := by
    apply (hi.categoricalEquivalence C).injective
    rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass, hG, hG']
    exact (areHomotopic_iff_functionSpaceIsoClass_eq F H).1 h
  obtain ⟨e⟩ : Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv Q C G) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv Q C G')) := Quotient.exact hiClass
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration (terminal.from C) := (quasicategory_iff_innerFibration C).1 inferInstance
  refine ⟨⟨Q, inferInstance, p, k, hi.categoricalEquivalence, hp, G', hG', ?_⟩⟩
  apply (isLeftKanFromZeroFiber_iff_pointwise p G').2
  have hG₀ := (isLeftKanFromZeroFiber_iff_pointwise p G).1 hKan
  have hTransfer := isPointwiseRelativeLeftKanExtension_iff_of_homotopyIso (zeroVertices p) (terminal.from C) e
  simp only [terminal.comp_from] at hTransfer
  exact hTransfer.1 hG₀

private abbrev toPoint (K : SSet.{u}) : K ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from K

private def pointCylinderFatIso (K : SSet.{u}) :
    LeftExtensionCylinder (toPoint K) ≅ fatJoin K (Δ[0] : SSet.{u}) :=
  RelativeFatJoin.leftExtensionCylinderIso (toPoint K) ≪≫
    RelativeFatJoin.terminalIso (Over.mk (toPoint K)) (Over.mk (𝟙 (Δ[0] : SSet.{u})))
      SSet.stdSimplex.isTerminalObj₀

set_option backward.isDefEq.respectTransparency false in
private theorem pointCylinderFatIso_projection (K : SSet.{u}) :
    (pointCylinderFatIso K).hom ≫ fatJoinProjection K (Δ[0] : SSet.{u}) =
      LeftExtensionCylinder.projection (toPoint K) := by
  apply (LeftExtensionCylinder.isPushout (toPoint K)).hom_ext
  · rw [LeftExtensionCylinder.prismIn_projection, pointCylinderFatIso, Iso.trans_hom, Category.assoc,
      RelativeFatJoin.prismIn_leftExtensionCylinderIso_assoc, RelativeFatJoin.middle_terminalIso_assoc]
    change (RelativeFatJoin.pairsRightIdentityIso (toPoint K)).inv ▷ Δ[1] ≫
      (RelativeFatJoin.pairsTerminalIso (Over.mk (toPoint K)) (Over.mk (𝟙 (Δ[0] : SSet.{u})))
        SSet.stdSimplex.isTerminalObj₀).hom ▷ Δ[1] ≫ fatJoinCylinder K (Δ[0] : SSet.{u}) ≫
      fatJoinProjection K (Δ[0] : SSet.{u}) = _
    rw [fatJoinCylinder_projection, ← comp_whiskerRight_assoc]
    exact whiskerRight_snd _ _
  · rw [LeftExtensionCylinder.targetIn_projection, pointCylinderFatIso, Iso.trans_hom, Category.assoc,
      RelativeFatJoin.targetIn_leftExtensionCylinderIso_assoc, RelativeFatJoin.inr_terminalIso_assoc]
    exact fatJoinInr_projection K (Δ[0] : SSet.{u})

set_option backward.isDefEq.respectTransparency false in
private theorem zeroVertices_color_rightCone (K : SSet.{u}) :
    zeroVertices (LeanFormalizations.Quasicategories.color K (Δ[0] : SSet.{u})) =
      rightConeBaseObjects K := by
  funext x
  apply propext
  let z := HomotopyCategory.objEquiv x
  change (LeanFormalizations.Quasicategories.color K Δ[0]).app (op ⦋0⦌) z =
    SSet.stdSimplex.obj₀Equiv.symm 0 ↔ z ∈ Set.range ((simplicialJoinInl K Δ[0]).app (op ⦋0⦌))
  have hLeft (a : K _⦋0⦌) : (LeanFormalizations.Quasicategories.color K Δ[0]).app (op ⦋0⦌)
      ((simplicialJoinInl K Δ[0]).app (op ⦋0⦌) a) = SSet.stdSimplex.obj₀Equiv.symm 0 :=
    congrArg (fun g : K ⟶ Δ[1] ↦ g.app (op ⦋0⦌) a) (inl_color K Δ[0])
  have hRight (a : (Δ[0] : SSet.{u}) _⦋0⦌) :
      (LeanFormalizations.Quasicategories.color K Δ[0]).app (op ⦋0⦌)
        ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) a) = SSet.stdSimplex.obj₀Equiv.symm 1 :=
    congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ g.app (op ⦋0⦌) a) (inr_color K Δ[0])
  constructor
  · intro h
    rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u}) z with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ⟨a, ha⟩
    · rw [← ha, hRight] at h
      exact (by decide : (1 : Fin 2) ≠ 0) (SSet.stdSimplex.obj₀Equiv.symm.injective h) |>.elim
  · rintro ⟨a, ha⟩
    rw [← ha]
    exact hLeft a

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- An ordinary colimit cone gives a left Kan extension on the literal
cylinder of its original indexing shape over the point. -/
private theorem isLeftKanExtensionAlong_pointCylinder_of_colimitDiagram
    {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (c : simplicialRightCone K ⟶ C) (hCol : IsColimitDiagram c) :
    IsLeftKanExtensionAlong ((RelativeFatJoin.leftExtensionCylinderIso
      (SSet.stdSimplex.isTerminalObj₀.from K)).hom ≫
      (RelativeFatJoin.terminalIso (Over.mk (SSet.stdSimplex.isTerminalObj₀.from K))
        (Over.mk (𝟙 (Δ[0] : SSet.{u}))) SSet.stdSimplex.isTerminalObj₀).hom ≫
      fatJoinComparison K (Δ[0] : SSet.{u}) ≫ c) := by
  let p := simplicialRightConeDiagram.app K ≫ c
  have hc : simplicialRightConeDiagram.app K ≫ c = p := rfl
  let a := pointCylinderFatIso K
  let j := a.hom ≫ fatJoinComparison K (Δ[0] : SSet.{u})
  let t := LeanFormalizations.Quasicategories.color K (Δ[0] : SSet.{u})
  let : ((𝟭 SSet.{u}).obj K).Quasicategory := inferInstanceAs K.Quasicategory
  let : (LeanFormalizations.Quasicategories.simplicialJoin K (Δ[0] : SSet.{u})).Quasicategory :=
    quasicategory_simplicialJoin K (Δ[0] : SSet.{u})
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration (terminal.from C) := (quasicategory_iff_innerFibration C).1 inferInstance
  have hCol' : HigherToposTheory.IsRelativeColimitDiagram (terminal.from C) c :=
    (HigherToposTheory.isRelativeColimitDiagram_terminal_iff c).2 hCol
  have hcKan : IsLeftKanFromZeroFiber t c := by
    rw [isLeftKanFromZeroFiber_iff_pointwise, zeroVertices_color_rightCone]
    have hBase : (rightConeBaseIso K).inv ≫ p =
      (fullSubcategory _ (rightConeBaseObjects K)).ι ≫ c := by
      rw [← hc, ← Category.assoc]
      exact congrArg (· ≫ c) (rightConeBaseIso_inv_diagram K)
    exact hBase ▸ (isPointwiseRelativeLeftKanExtension_rightCone_iff (terminal.from C) p
      (terminal.from (simplicialRightCone K)) c hc (terminal.hom_ext _ _)).2 hCol'
  have hj : categoricalEquivalences j := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _) (categoricalEquivalences_fatJoinComparison _ _)
  have hover : j ≫ t = LeftExtensionCylinder.projection (toPoint K) := by
    change a.hom ≫ fatJoinComparison K (Δ[0] : SSet.{u}) ≫ t = _
    have ht : t = simplicialJoinBifunctor.map
        (SSet.stdSimplex.isTerminalObj₀.from K ×ₘ SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u})) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom := by
      dsimp only [t, LeanFormalizations.Quasicategories.color]
      refine congrArg (· ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom) ?_
      refine congrArg simplicialJoinBifunctor.map ?_
      apply Prod.ext <;> exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [ht, fatJoinComparison_comp_projection, pointCylinderFatIso_projection]
  have h' : IsLeftKanExtensionAlong (j ≫ c) := ⟨⟨_, inferInstance, t, j, hj, hover, c, rfl, hcKan⟩⟩
  change IsLeftKanExtensionAlong (a.hom ≫ fatJoinComparison K (Δ[0] : SSet.{u}) ≫ c)
  rwa [show j = a.hom ≫ fatJoinComparison K (Δ[0] : SSet.{u}) from rfl, Category.assoc] at h'

end
end HigherToposTheory

namespace HigherToposTheory
open RelativeFatJoin

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem restrictExtension_project_eq_cylinderMap
    {J S : SSet.{u}} {Y : Over S} (q : J ⟶ S) (s : S _⦋0⦌) :
    let K := Over.mk q
    let Z := Over.mk (𝟙 S)
    let v : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
    let U := Over.pullback v
    ∀ c : RelativeFatJoin.obj K Z ⟶ Y,
      LeftExtensionCylinder.map (pullback.condition (f := q) (g := v)) ≫
        (leftExtensionCylinderIso q).hom ≫ c.left =
      (leftExtensionCylinderIso (pullback.snd q v)).hom ≫
        (terminalIso (U.obj K) (Over.mk (𝟙 (Δ[0] : SSet.{u}))) SSet.stdSimplex.isTerminalObj₀).hom ≫
        ParametrizedFatUndercategory.restrictExtension c s ≫ pullback.fst Y.hom v := by
  intro K Z v U c
  let Z' := Over.mk (𝟙 (Δ[0] : SSet.{u}))
  let j := identityBaseChangeMap v
  let E := terminalIso (U.obj K) Z' SSet.stdSimplex.isTerminalObj₀
  let j' (a : (Δ[0] : SSet.{u}) ⟶ Δ[0]) : Over.mk a ⟶ U.obj Z :=
    Over.homMk (pullback.lift v a (by
      rw [show a = 𝟙 _ from SSet.stdSimplex.isTerminalObj₀.hom_ext _ _]
      change v ≫ 𝟙 S = 𝟙 _ ≫ v
      simp)) (pullback.lift_snd _ _ _)
  have hParam (a : (Δ[0] : SSet.{u}) ⟶ Δ[0]) :
      E.hom ≫ (terminalIso (U.obj K) (Over.mk a) SSet.stdSimplex.isTerminalObj₀).inv ≫
        (mapRight (U.obj K) (Over.mk a) (j' a)).left ≫
          (baseChangeIso K Z v).hom.left ≫ (U.map c).left =
      (mapRight (U.obj K) Z' j ≫ (baseChangeIso K Z v).hom ≫ U.map c).left := by
    have ha : a = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    subst a
    have hj : j' (𝟙 (Δ[0] : SSet.{u})) = j := Over.OverMorphism.ext rfl
    rw [hj]
    change E.hom ≫ E.inv ≫ (mapRight (U.obj K) Z' j).left ≫
      (baseChangeIso K Z v).hom.left ≫ (U.map c).left = _
    rw [Iso.hom_inv_id_assoc, Over.comp_left, Over.comp_left]
  have hRestr : E.hom ≫ ParametrizedFatUndercategory.restrictExtension c s =
      (mapRight (U.obj K) Z' j ≫ (baseChangeIso K Z v).hom ≫ U.map c).left := by
    have hLift : vertexLift (Z := Z) s = j' (SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u})) :=
      Over.OverMorphism.ext rfl
    unfold ParametrizedFatUndercategory.restrictExtension
    rw [hLift]
    exact hParam _
  have hMap : (U.map c).left ≫ pullback.fst Y.hom v =
      pullback.fst (projection K Z) v ≫ c.left := pullback.lift_fst _ _ _
  rw [← Category.assoc, leftExtensionCylinderIso_baseChange q v, Category.assoc,
    ← Category.assoc (E.hom), hRestr]
  change (leftExtensionCylinderIso (pullback.snd q v)).hom ≫
    (((mapRight (U.obj K) Z' j ≫ (baseChangeIso K Z v).hom).left ≫ pullback.fst (projection K Z) v) ≫
      c.left) = _
  simp only [Category.assoc, Over.comp_left, hMap]

set_option backward.isDefEq.respectTransparency false in
private theorem cylinderMap_comp_fiberMap_toPoint {J S : SSet.{u}} (q : J ⟶ S) (s : S _⦋0⦌) :
    let v := (SSet.const (X := Δ[0]) s : (Δ[0] : SSet.{u}) ⟶ S)
    let w := Category.comp_id q
    let a := pullback.snd (𝟙 S) v
    let e : 𝟙 (pullback q v) ≫ pullback.snd q v = fiberMap w s ≫ a := by
      rw [Category.id_comp]
      exact (pullback.lift_snd _ _ _).symm
    LeftExtensionCylinder.map e ≫ LeftExtensionCylinder.map (pullback.condition (f := q) (g := v)) =
      cylinderIn w s := by
  intro v w a e
  apply (LeftExtensionCylinder.isPushout (fiberMap w s)).hom_ext
  · rw [LeftExtensionCylinder.prismIn_map_assoc, LeftExtensionCylinder.prismIn_map,
      cylinderIn_prism, id_whiskerRight, Category.id_comp]
  · rw [LeftExtensionCylinder.targetIn_map_assoc, LeftExtensionCylinder.targetIn_map,
      cylinderIn_target, ← Category.assoc]
    exact congrArg (· ≫ LeftExtensionCylinder.targetIn q)
      ((pullback.condition (f := 𝟙 S) (g := v)).symm.trans (Category.comp_id _))

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the supplied relative colimit cone at a diagram parameter
gives an actual left Kan extension on the original index projection. -/
theorem isLeftKanExtensionAlong_evaluate_of_fiberwiseColimitExtension
    {J S D : SSet.{u + 1}} (q : J ⟶ S) (hq : IsCocartesianFibration q)
    (hSmall : ∀ s : S _⦋0⦌, IsEssentiallySmallQuasicategory.{u}
      (pullback q (SSet.const (X := Δ[0]) s)))
    (b : J ⟶ functorSimplicialSet D spaces.{u}) (x : D _⦋0⦌) :
    let W := functorSimplicialSet D spaces.{u}
    let K := Over.mk q
    let Z := Over.mk (𝟙 S)
    let d : K ⟶ Over.mk (snd W S) := Over.homMk (lift b q) (lift_snd _ _)
    ∀ c : FiberwiseColimitExtensions d Z,
      IsLeftKanExtensionAlong ((leftExtensionCylinderIso q).hom ≫ c.val.val.left ≫
        fst W S ≫ evalAtVertex x spaces.{u}) := by
  intro W K Z d c
  let H := (leftExtensionCylinderIso q).hom ≫ c.val.val.left ≫ fst W S ≫ evalAtVertex x spaces.{u}
  let w := Category.comp_id q
  have hId : IsCocartesianFibration (𝟙 S) :=
    (isCocartesianFibration_iff_shared (𝟙 S)).2
      (cocartesianFibrations_of_leftFibrations (𝟙 S) (leftFibrations.id_mem S))
  have hPres (e : (Δ[1] : SSet.{u + 1}) ⟶ J) (_ : IsCocartesianEdge q e) :
      IsCocartesianEdge (𝟙 S) (e ≫ q) := (isCocartesianEdge_iff_shared (𝟙 S) (e ≫ q)).2
    (isCocartesianEdge_of_leftFibrations (𝟙 S) (leftFibrations.id_mem S) (e ≫ q))
  change IsLeftKanExtensionAlong H
  rw [← isLeftKan_iff_cylinder]
  apply (LeftExtension.isLeftKan_iff_strictFibers w hq hId hPres _).2
  intro s
  change IsLeftKanExtensionAlong _
  rw [restrictExtension_toCylinder_cylinderEquiv]
  let v : (Δ[0] : SSet.{u + 1}) ⟶ S := SSet.const s
  let M := pullback q v
  let q' := pullback.snd q v
  let U := Over.pullback v
  let t := snd W S
  let T := pullback t v
  let : W.Quasicategory := functorSimplicialSet_quasicategory D spaces.{u}
  let : InnerFibration q := (isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq |>.1
  let : M.Quasicategory := quasicategory_of_innerFibration (pullback.snd q v)
  have hProduct := product_isPullback_terminal W S
  have ht : IsCartesianFibration t :=
    isCartesianFibration_of_isPullback hProduct (MarkedSSet.isCartesianFibration_toPoint W)
  let : InnerFibration t := ht.innerFibration
  let : T.Quasicategory := quasicategory_of_innerFibration (pullback.snd t v)
  let : (((Over.pullback (SSet.const (X := Δ[0]) s)).obj (Over.mk (snd W S))).left).Quasicategory :=
    inferInstanceAs T.Quasicategory
  let : (((Over.pullback (SSet.const (X := Δ[0]) s)).obj K).left).Quasicategory :=
    inferInstanceAs M.Quasicategory
  have hFiber := (IsPullback.of_hasPullback t v).paste_horiz hProduct
  rw [show v ≫ stdSimplex.isTerminalObj₀.from S = 𝟙 _ from
    stdSimplex.isTerminalObj₀.hom_ext _ _] at hFiber
  let : IsIso (pullback.fst t v ≫ fst W S) := hFiber.isIso_fst_of_isIso
  let e : T ≅ W := asIso (pullback.fst t v ≫ fst W S)
  let r := ParametrizedFatUndercategory.restrictExtension c.val.val s
  let m := vertexDiagram d s
  have hr : fatJoinInl M (Δ[0] : SSet.{u + 1}) ≫ r = m :=
    fatJoinInl_restrictExtension d _ c.val.property s
  have hFat : SimplicialMap.IsHInitial ((fatUndercategorySimplexEquiv m ⦋0⦌).symm ⟨r, hr⟩) := c.property s
  obtain ⟨c', _, hCol', hComp'⟩ := exists_colimitDiagram_areHomotopic_fatCone_of_isHInitial m r hr hFat
  let c₀ : simplicialRightCone M ⟶ T := c'
  have hCol : IsColimitDiagram c₀ := hCol'
  have hComp : AreHomotopic r (fatJoinComparison M (Δ[0] : SSet.{u + 1}) ≫ c₀) := hComp'
  let c₁ : simplicialRightCone M ⟶ W := c₀ ≫ e.hom
  let c₂ := c₁ ≫ evalAtVertex x spaces.{u}
  have hCol₁ : IsColimitDiagram c₁ :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences.of_isIso e.hom) c₀).2 hCol
  obtain ⟨A, hA, hAq, k, hk⟩ := hSmall s
  let : FunctorToTypes.Small.{u} A := hA
  let : A.Quasicategory := hAq
  have hCof := isCofinal_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hk)
  let thinMap := simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))
  have hCol₂ : IsColimitDiagram c₂ := by
    apply (isColimitDiagram_restrict_iff hCof c₂).2
    have hcA : IsColimitDiagram (thinMap ≫ c₁) := (isColimitDiagram_restrict_iff hCof c₁).1 hCol₁
    have hEv := (isColimitDiagram_functorSpaces_iff (thinMap ≫ c₁)).1 hcA x
    simpa only [c₂, Category.assoc] using hEv
  have hOver (qₛ : M ⟶ (Δ[0] : SSet.{u + 1})) :
      IsLeftKanExtensionAlong ((leftExtensionCylinderIso qₛ).hom ≫
        (terminalIso (Over.mk qₛ) (Over.mk (𝟙 (Δ[0] : SSet.{u + 1}))) SSet.stdSimplex.isTerminalObj₀).hom ≫
          r ≫ e.hom ≫ evalAtVertex x spaces.{u}) := by
    rw [show qₛ = SSet.stdSimplex.isTerminalObj₀.from M from SSet.stdSimplex.isTerminalObj₀.hom_ext _ _]
    have hOrd := isLeftKanExtensionAlong_pointCylinder_of_colimitDiagram c₂ hCol₂
    apply IsLeftKanExtensionAlong.of_areHomotopic hOrd
    let j := (leftExtensionCylinderIso (SSet.stdSimplex.isTerminalObj₀.from M)).hom ≫
      (terminalIso (Over.mk (SSet.stdSimplex.isTerminalObj₀.from M))
        (Over.mk (𝟙 (Δ[0] : SSet.{u + 1}))) SSet.stdSimplex.isTerminalObj₀).hom
    simpa only [Category.assoc, j, c₂, c₁] using
      (hComp.symm.comp_right (e.hom ≫ evalAtVertex x spaces.{u})).comp_left j
  let φ := LeftExtensionCylinder.map (pullback.condition (f := q) (g := v))
  have hPhi : IsLeftKanExtensionAlong (φ ≫ H) := by
    have hCyl : φ ≫ (leftExtensionCylinderIso q).hom ≫ c.val.val.left =
        (leftExtensionCylinderIso q').hom ≫
          (terminalIso (Over.mk q') (Over.mk (𝟙 (Δ[0] : SSet.{u + 1}))) SSet.stdSimplex.isTerminalObj₀).hom ≫
            r ≫ pullback.fst t v := restrictExtension_project_eq_cylinderMap q s c.val.val
    have hEq := congrArg (fun g : LeftExtensionCylinder q' ⟶ W ⊗ S ↦
      g ≫ fst W S ≫ evalAtVertex x spaces.{u}) hCyl
    have h : φ ≫ H = (leftExtensionCylinderIso q').hom ≫
        (terminalIso (Over.mk q') (Over.mk (𝟙 (Δ[0] : SSet.{u + 1}))) SSet.stdSimplex.isTerminalObj₀).hom ≫
          r ≫ e.hom ≫ evalAtVertex x spaces.{u} := by
      simpa only [Category.assoc, H, e, asIso_hom] using hEq
    exact h.symm ▸ hOver q'
  let a := pullback.snd (𝟙 S) v
  let e' : 𝟙 M ≫ q' = fiberMap w s ≫ a := by
    rw [Category.id_comp]
    exact (pullback.lift_snd _ _ _).symm
  let ψ := LeftExtensionCylinder.map e'
  let : IsIso a := inferInstance
  let : IsIso ψ := LeftExtensionCylinder.isIso_map e'
  have hψ := hPhi.precomp ψ (categoricalEquivalences.of_isIso _) (LeftExtensionCylinder.map_projection e')
  rw [← Category.assoc, cylinderMap_comp_fiberMap_toPoint] at hψ
  exact hψ

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
/-- For the original classified site index, the apex of the given relative
colimit of the universal evaluation is left adjoint to restriction along
the same projection. -/
theorem isQuasicategoryLeftAdjoint_relativeColimitApex
    {J S : SSet.{u + 1}} {χ : S ⟶ catInfinity.{u}} {q : J ⟶ S}
    (hq : ClassifiesLargeCocartesianFibration q χ) :
    let D := functorSimplicialSet J spaces.{u}
    let W := functorSimplicialSet D spaces.{u}
    let b : J ⟶ W := curry ((β_ D J).hom ≫ uncurry (𝟙 D))
    let K := Over.mk q
    let Z := Over.mk (𝟙 S)
    let d : K ⟶ Over.mk (snd W S) := Over.homMk (lift b q) (lift_snd _ _)
    ∀ c : FiberwiseColimitExtensions d Z,
      let f : D ⟶ functorSimplicialSet S spaces.{u} := curry
        ((β_ S D).hom ≫ uncurry ((RelativeFatJoin.inrOver K Z ≫ c.val.val).left ≫ fst W S))
      IsQuasicategoryLeftAdjoint f ((pre q).app spaces.{u}) := by
  intro D W b K Z d c f
  let H := (leftExtensionCylinderIso q).hom ≫ c.val.val.left ≫ fst W S
  have hSource : LeftExtensionCylinder.sourceIn q ≫ H = b := by
    have hd := congrArg Over.Hom.left c.val.property
    change LeftExtensionCylinder.sourceIn q ≫ (leftExtensionCylinderIso q).hom ≫
      c.val.val.left ≫ fst W S = _
    rw [← Category.assoc (LeftExtensionCylinder.sourceIn q), sourceIn_leftExtensionCylinderIso]
    change (RelativeFatJoin.inlOver K Z).left ≫ c.val.val.left ≫ fst W S = _
    rw [← Category.assoc, ← Over.comp_left, hd]
    exact lift_fst _ _
  let : InnerFibration q := (isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq.1 |>.1
  have hSmall (s : S _⦋0⦌) : IsEssentiallySmallQuasicategory.{u}
      (pullback q (SSet.const (X := Δ[0]) s)) := by
    let : (pullback q (SSet.const (X := Δ[0]) s)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd _ _)
    exact (isEssentiallySmallQuasicategory_iff_exists_ulift _).2
      (hq.exists_fiber_equivalence (SSet.const s))
  have h := isQuasicategoryLeftAdjoint_of_universalEvaluation_pointwiseLeftKan q H hSource
    (fun x ↦ by simpa only [H, Category.assoc] using
      isLeftKanExtensionAlong_evaluate_of_fiberwiseColimitExtension q hq.1 hSmall b x c)
  change IsQuasicategoryLeftAdjoint
    (curry ((β_ S D).hom ≫ uncurry (LeftExtensionCylinder.targetIn q ≫ H)))
    ((pre q).app spaces.{u}) at h
  rw [show LeftExtensionCylinder.targetIn q ≫ H =
      (RelativeFatJoin.inrOver K Z ≫ c.val.val).left ≫ fst W S from by
      change LeftExtensionCylinder.targetIn q ≫ (leftExtensionCylinderIso q).hom ≫
        c.val.val.left ≫ fst W S = _
      rw [targetIn_leftExtensionCylinderIso_assoc]
      rfl] at h
  exact h

end HigherToposTheory
