module

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PresheafYonedaChange
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PrintedCommaComparison
import all HigherToposTheory.Chapter5.CocartesianCylinderComposition
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter4.FatOvercategory
import all HigherToposTheory.Chapter1.SimplicialCones
import all LeanFormalizations.Quasicategories.SectionSpacePostcomposition

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.presheaves

noncomputable section

variable {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) (d : B _⦋0⦌)

private abbrev K := originalComma f d
private abbrev I := (Δ[1] : SSet.{u + 1})
private abbrev P := (Δ[0] : SSet.{u + 1})

private abbrev commaBase := commaProjection f d ≫ printedYonedaPresheaf x
private abbrev commaApex : P ⟶ spaces.{u} :=
  SSet.const ((printedYonedaPresheaf (imageVertex f x)).app (op ⦋0⦌) (printedYonedaEvaluationVertex d))

/-- On the original comma, the first edge is literally the transformation
from the source representable to restriction of the target representable. -/
def printedCommaShortSource : K f d ⊗ I ⟶ spaces.{u} :=
  (lift (commaProjection f d) (SSet.const (ULift.up x)) ▷ I) ≫ printedYonedaHomPrism f

/-- The second edge is evaluation of the original target representable on
the universal cone of the original target overcategory. -/
def printedCommaShortTarget : K f d ⊗ I ⟶ spaces.{u} :=
  (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ▷ I) ≫ fatJoinCylinderComparison (K f d) P ≫
    (simplicialOvercategoryHomEquiv (SSet.const (X := P) (printedYonedaEvaluationVertex d)) (K f d)
      (pullback.snd (oppositeLift f) (targetOver d))).val ≫ printedYonedaPresheaf (imageVertex f x)

set_option backward.isDefEq.respectTransparency false in
private theorem printedCommaShortSource_zero :
    SSet.ι₀ ≫ printedCommaShortSource f x d = commaBase f x d := by
  rw [printedCommaShortSource, SSet.ι₀_comp_assoc, printedYonedaHomPrism_zero, printedYonedaEmbedding,
    uncurry_curry]
  change _ = commaProjection f d ≫ printedYonedaPresheaf x
  rw [printedYonedaPresheaf_eq_restriction]
  have h : lift (commaProjection f d) (SSet.const (Y := U.obj A) (ULift.up x)) =
      commaProjection f d ≫ lift (𝟙 _) (SSet.const (Y := U.obj A) (ULift.up x)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [h, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem printedCommaShortSource_one :
    SSet.ι₁ ≫ printedCommaShortSource f x d =
      (commaProjection f d ≫ oppositeLift f) ≫ printedYonedaPresheaf (imageVertex f x) := by
  rw [printedCommaShortSource, SSet.ι₁_comp_assoc, printedYonedaHomPrism_one, ← Category.assoc (U.map f),
    restrict_uncurry, uncurry_natural_left, printedYonedaEmbedding, uncurry_curry,
    printedYonedaPresheaf_eq_restriction]
  have h : lift (commaProjection f d) (SSet.const (ULift.up x)) ≫
      (oppositeLift f ▷ U.obj A) ≫ (U.obj B.op ◁ U.map f) =
        (commaProjection f d ≫ oppositeLift f) ≫ lift (𝟙 _) (SSet.const (ULift.up (imageVertex f x))) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rfl
  simpa only [Category.assoc] using congrArg (fun k ↦
    k ≫ Functor.LaxMonoidal.μ U B.op B ≫ printedYonedaMap B) h

set_option backward.isDefEq.respectTransparency false in
private theorem printedCommaShortTarget_zero :
    SSet.ι₀ ≫ printedCommaShortTarget f x d =
      (commaProjection f d ≫ oppositeLift f) ≫ printedYonedaPresheaf (imageVertex f x) := by
  rw [printedCommaShortTarget, SSet.ι₀_comp_assoc, ι₀_fatJoinCylinderComparison_assoc,
    CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
    ← Category.assoc (simplicialJoinInl _ _), ← simplicialOvercategoryProjection_homEquiv]
  exact congrArg (fun k ↦ k ≫ printedYonedaPresheaf (imageVertex f x)) pullback.condition.symm

private theorem printedCommaShortTarget_one :
    SSet.ι₁ ≫ printedCommaShortTarget f x d = stdSimplex.isTerminalObj₀.from _ ≫ commaApex f x d := by
  rw [printedCommaShortTarget, SSet.ι₁_comp_assoc, ι₁_fatJoinCylinderComparison_assoc,
    CartesianMonoidalCategory.lift_snd_assoc, ← Category.assoc (simplicialJoinInr _ _),
    (simplicialOvercategoryHomEquiv _ _ _).property, SSet.const_comp]

/-- A triangle over the original comma with the prescribed two short faces. -/
structure PrintedCommaTriangle where
  triangle : K f d ⊗ (Δ[2] : SSet.{u + 1}) ⟶ spaces.{u}
  source : (K f d ◁ stdSimplex.δ (2 : Fin 3)) ≫ triangle = printedCommaShortSource f x d
  target : (K f d ◁ stdSimplex.δ (0 : Fin 3)) ≫ triangle = printedCommaShortTarget f x d

private theorem exists_printedCommaTriangle : Nonempty (PrintedCommaTriangle f x d) := by
  let p := terminal.from spaces.{u}
  let : InnerFibration p := (quasicategory_iff_innerFibration _).1 inferInstance
  have h : IntervalCorrespondence.intervalFace (K f d) 1 ≫ printedCommaShortSource f x d =
      IntervalCorrespondence.intervalFace (K f d) 0 ≫ printedCommaShortTarget f x d :=
    (printedCommaShortSource_one f x d).trans (printedCommaShortTarget_zero f x d).symm
  obtain ⟨T, _, h₀, h₁⟩ := IntervalCorrespondence.exists_triangleCylinder p
    (terminal.from _) (printedCommaShortSource f x d) (printedCommaShortTarget f x d) h
    (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _)
  exact ⟨⟨T, h₀, h₁⟩⟩

/-- The long edge is formed with the specified short faces on the actual comma. -/
def printedCommaTriangle : PrintedCommaTriangle f x d :=
  Classical.choice (exists_printedCommaTriangle f x d)

private abbrev commaLong (T : PrintedCommaTriangle f x d) : K f d ⊗ I ⟶ spaces.{u} :=
  (K f d ◁ stdSimplex.δ (1 : Fin 3)) ≫ T.triangle

private theorem commaLong_zero (T : PrintedCommaTriangle f x d) :
    SSet.ι₀ ≫ commaLong f x d T = commaBase f x d := by
  have h : SSet.ι₀ ≫ (K f d ◁ stdSimplex.δ (1 : Fin 3)) =
      SSet.ι₀ ≫ (K f d ◁ stdSimplex.δ (2 : Fin 3)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
      rfl
  rw [commaLong, ← Category.assoc, h, Category.assoc, T.source, printedCommaShortSource_zero]

private theorem commaLong_one (T : PrintedCommaTriangle f x d) :
    SSet.ι₁ ≫ commaLong f x d T = stdSimplex.isTerminalObj₀.from _ ≫ commaApex f x d := by
  have h : SSet.ι₁ ≫ (K f d ◁ stdSimplex.δ (1 : Fin 3)) =
      SSet.ι₁ ≫ (K f d ◁ stdSimplex.δ (0 : Fin 3)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
      rfl
  rw [commaLong, ← Category.assoc, h, Category.assoc, T.target, printedCommaShortTarget_one]

/-- The fat cone on the actual comma, using the literal transformation and
target slice cone as the short faces of its defining triangle. -/
def printedCommaFatCone (T : PrintedCommaTriangle f x d) : fatJoin (K f d) P ⟶ spaces.{u} :=
  fatJoin.desc (commaBase f x d) ((fst (K f d) P ▷ I) ≫ commaLong f x d T) (commaApex f x d)
    (by rw [SSet.ι₀_comp_assoc, commaLong_zero])
    (by
      rw [SSet.ι₁_comp_assoc, commaLong_one, ← Category.assoc]
      exact congrArg (fun k ↦ k ≫ commaApex f x d) (stdSimplex.isTerminalObj₀.hom_ext _ _))

@[simp, reassoc]
theorem printedCommaFatCone_base (T : PrintedCommaTriangle f x d) :
    fatJoinInl (K f d) P ≫ printedCommaFatCone f x d T = commaBase f x d :=
  fatJoin.inl_desc ..

@[simp, reassoc]
theorem printedCommaFatCone_apex (T : PrintedCommaTriangle f x d) :
    fatJoinInr (K f d) P ≫ printedCommaFatCone f x d T = commaApex f x d :=
  fatJoin.inr_desc ..

private abbrev fatOverApex := Over.mk (fatOvercategoryProjection (commaApex f x d))
private abbrev thinOverApex := Over.mk (simplicialOvercategoryProjection (commaApex f x d))
private abbrev compareOverApex : thinOverApex f x d ⟶ fatOverApex f x d :=
  Over.homMk (fatOvercategoryComparison (commaApex f x d)) (fatOvercategoryComparison_projection _)

set_option backward.isDefEq.respectTransparency false in
private def fatConeProbe (T : PrintedCommaTriangle f x d) : Over.mk (commaBase f x d) ⟶ fatOverApex f x d := by
  let e := fatOvercategoryHomEquiv (commaApex f x d) (K f d)
  let q : {a : fatJoin (K f d) P ⟶ spaces.{u} // fatJoinInr (K f d) P ≫ a = commaApex f x d} :=
    ⟨printedCommaFatCone f x d T, printedCommaFatCone_apex f x d T⟩
  refine Over.homMk (e.symm q) ?_
  change e.symm q ≫ fatOvercategoryProjection (commaApex f x d) = _
  rw [fatOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  exact printedCommaFatCone_base f x d T

set_option backward.isDefEq.respectTransparency false in
private theorem compareOverApex_inverse :
    HasSimplicialHomotopyInverseOver (compareOverApex f x d) := by
  let p := commaApex f x d
  have h₀ := (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection p)
  have h₁ := (isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection p)
  apply ((rightFibrationPointwiseEquivalence_tfae (compareOverApex f x d) h₀ h₁).out 1 2).1
  intro v
  exact hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison p v

/-- On the original comma there is a strict right cone with the prescribed
base and apex. After fat-join comparison its probe is homotopic to the chosen
triangle cone over the original base diagram. -/
theorem exists_printedCommaStrictCone (T : PrintedCommaTriangle f x d) :
    ∃ b : Over.mk (commaBase f x d) ⟶ thinOverApex f x d,
      SimplicialHomotopicOver (b ≫ compareOverApex f x d) (fatConeProbe f x d T) ∧
        simplicialRightConeDiagram.app (K f d) ≫
            (simplicialOvercategoryHomEquiv (commaApex f x d) (K f d) b.left).val =
          commaBase f x d ∧
        simplicialRightConePoint.app (K f d) ≫
            (simplicialOvercategoryHomEquiv (commaApex f x d) (K f d) b.left).val =
          commaApex f x d := by
  obtain ⟨r, _, hr⟩ := compareOverApex_inverse f x d
  let b := fatConeProbe f x d T ≫ r
  refine ⟨b, ?_, ?_, ?_⟩
  · simpa only [b, Category.assoc, Category.comp_id] using hr.precomp (fatConeProbe f x d T)
  · exact (simplicialOvercategoryProjection_homEquiv (commaApex f x d) b.left).symm.trans (Over.w b)
  · exact (simplicialOvercategoryHomEquiv (commaApex f x d) (K f d) b.left).property

private abbrev strictCommaTotal :=
  representableCommaTotal (oppositeLift f) (printedYonedaEvaluationVertex x) (printedYonedaEvaluationVertex d)

private abbrev strictCommaFiber :=
  representableCommaFiber (oppositeLift f) (printedYonedaEvaluationVertex x) (printedYonedaEvaluationVertex d)

private abbrev commaIdentityInclusion :=
  representableCommaIdentityInclusion (oppositeLift f) (printedYonedaEvaluationVertex x)
    (printedYonedaEvaluationVertex d)

private def coneBaseIso (q : simplicialRightCone (K f d) ⟶ spaces.{u})
    (h : simplicialRightConeDiagram.app (K f d) ≫ q = commaBase f x d) :
    pullback (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app (K f d)) ≅
      classifiedComma f x d :=
  pullbackLeftPullbackSndIso pointedSpacesProjection q (simplicialRightConeDiagram.app (K f d)) ≪≫
    eqToIso (congrArg (fun m : K f d ⟶ spaces.{u} ↦ pullback pointedSpacesProjection m) h)

private def conePointIso (q : simplicialRightCone (K f d) ⟶ spaces.{u})
    (h : simplicialRightConePoint.app (K f d) ≫ q = commaApex f x d) :
    pullback (pullback.snd pointedSpacesProjection q) (simplicialRightConePoint.app (K f d)) ≅
      targetPointedFiber (imageVertex f x) d :=
  pullbackLeftPullbackSndIso pointedSpacesProjection q (simplicialRightConePoint.app (K f d)) ≪≫
    pullbackSymmetry _ _ ≪≫ eqToIso (congrArg (fun m : P ⟶ spaces.{u} ↦ pullback m pointedSpacesProjection) h)

private abbrev coneBaseMap (q : simplicialRightCone (K f d) ⟶ spaces.{u})
    (h : simplicialRightConeDiagram.app (K f d) ≫ q = commaBase f x d) :
    strictCommaTotal f x d ⟶
      pullback (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app (K f d)) :=
  printedYonedaCommaBase f x d ≫ (coneBaseIso f x d q h).inv

private abbrev conePointMap (q : simplicialRightCone (K f d) ⟶ spaces.{u})
    (h : simplicialRightConePoint.app (K f d) ≫ q = commaApex f x d)
    (a : strictCommaFiber f x d ⟶ targetPointedFiber (imageVertex f x) d) :
    strictCommaFiber f x d ⟶
      pullback (pullback.snd pointedSpacesProjection q) (simplicialRightConePoint.app (K f d)) :=
  a ≫ (conePointIso f x d q h).inv

/-- For a strict cone with the prescribed original base and apex, the geometric
colimit test is reduced to a comparison of the two inclusions at the identity. -/
theorem isColimit_printedComma_of_identity
    [A.Quasicategory] [B.Quasicategory] (q : simplicialRightCone (K f d) ⟶ spaces.{u})
    (hb : simplicialRightConeDiagram.app (K f d) ≫ q = commaBase f x d)
    (hv : simplicialRightConePoint.app (K f d) ≫ q = commaApex f x d)
    (a : strictCommaFiber f x d ⟶ targetPointedFiber (imageVertex f x) d)
    (ha : simplicialGeometricWeakEquivalences a)
    (he : toKanHomotopyCategory.map (commaIdentityInclusion f x d ≫ coneBaseMap f x d q hb ≫
        pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app (K f d))) =
      toKanHomotopyCategory.map (conePointMap f x d q hv a ≫
        pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConePoint.app (K f d)))) :
    IsColimitDiagram q :=
  isColimitDiagram_of_representableCommaComparison f x d q
    (coneBaseMap f x d q hb) (conePointMap f x d q hv a)
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (geometricWeakEquivalence_printedYonedaCommaBase f x d) (MorphismProperty.of_isIso _ _))
    (simplicialGeometricWeakEquivalences.comp_mem _ _ ha (MorphismProperty.of_isIso _ _)) he

private theorem classifiedBaseCast_fst {X Y Z : SSet.{u + 1}} (p : X ⟶ Z)
    {r s : Y ⟶ Z} (h : r = s) :
    (eqToIso (congrArg (fun m : Y ⟶ Z ↦ pullback p m) h)).inv ≫ pullback.fst p r =
      pullback.fst p s := by
  cases h
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The start of the identity transport is the precise literal classifier
point from the strict slice, inserted on the actual comma of the cone. -/
theorem printedCommaCone_identity_pointed
    (q : simplicialRightCone (K f d) ⟶ spaces.{u})
    (hb : simplicialRightConeDiagram.app (K f d) ≫ q = commaBase f x d) :
    commaIdentityInclusion f x d ≫ coneBaseMap f x d q hb ≫
        pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app (K f d)) ≫
        pullback.fst pointedSpacesProjection q =
      pullback.fst ((SSet.const (printedYonedaEvaluationVertex x) : P ⟶ _) ≫ oppositeLift f) (targetOver d) ≫
        printedYonedaStrictIdentity x ≫ printedYonedaStrictToPullback x ≫
          pullback.fst pointedSpacesProjection (printedYonedaPresheaf x) := by
  let j := simplicialRightConeDiagram.app (K f d)
  have h : (coneBaseIso f x d q hb).inv ≫
      pullback.fst (pullback.snd pointedSpacesProjection q) j ≫ pullback.fst pointedSpacesProjection q =
        pullback.fst pointedSpacesProjection (commaBase f x d) := by
    rw [coneBaseIso, Iso.trans_inv, Category.assoc, pullbackLeftPullbackSndIso_inv_fst]
    exact classifiedBaseCast_fst pointedSpacesProjection hb
  change _ ≫ (printedYonedaCommaBase f x d ≫ _) ≫ _ = _
  rw [Category.assoc (printedYonedaCommaBase f x d), h]
  exact printedYonedaCommaBase_identity_pointed f x d

set_option backward.isDefEq.respectTransparency false in
/-- On the actual cone the identity leg and its transport to the apex give
the same map in the Kan homotopy category. The endpoint map here is the one
obtained by following the prescribed cone, with source fixed by the strict
representable comma identity. -/
theorem exists_printedCommaIdentityTransport
    (q : simplicialRightCone (K f d) ⟶ spaces.{u})
    (hb : simplicialRightConeDiagram.app (K f d) ≫ q = commaBase f x d) :
    ∃ a : strictCommaFiber f x d ⟶
        pullback (pullback.snd pointedSpacesProjection q) (simplicialRightConePoint.app (K f d)),
      toKanHomotopyCategory.map (commaIdentityInclusion f x d ≫ coneBaseMap f x d q hb ≫
        pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app (K f d))) =
      toKanHomotopyCategory.map (a ≫
        pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConePoint.app (K f d))) := by
  let S := strictCommaFiber f x d
  let K' := K f d
  let p : pullback pointedSpacesProjection q ⟶ simplicialJoin K' P :=
    pullback.snd pointedSpacesProjection q
  let j : K' ⟶ simplicialJoin K' P := simplicialJoinInl _ _
  let v : P ⟶ simplicialJoin K' P := simplicialJoinInr _ _
  let b := commaIdentityInclusion f x d ≫ coneBaseMap f x d q hb
  let m := b ≫ pullback.fst p j
  let k := b ≫ pullback.snd p j
  let t := stdSimplex.isTerminalObj₀.from S
  let R : S ⊗ I ⟶ simplicialJoin K' P := (lift k t ▷ I) ≫ fatJoinCylinderComparison K' P
  have h₀ : SSet.ι₀ ≫ R = m ≫ p := by
    dsimp only [R]
    rw [SSet.ι₀_comp_assoc]
    change lift k t ≫ ((SSet.ι₀ : K' ⊗ P ⟶ _) ≫ fatJoinCylinderComparison K' P) = _
    rw [ι₀_fatJoinCylinderComparison, CartesianMonoidalCategory.lift_fst_assoc]
    change (b ≫ pullback.snd p j) ≫ j = (b ≫ pullback.fst p j) ≫ p
    calc
      _ = b ≫ (pullback.snd p j ≫ j) := Category.assoc _ _ _
      _ = b ≫ (pullback.fst p j ≫ p) := congrArg (fun g ↦ b ≫ g) pullback.condition.symm
      _ = _ := (Category.assoc _ _ _).symm
  have h₁ : SSet.ι₁ ≫ R = t ≫ v := by
    dsimp only [R]
    rw [SSet.ι₁_comp_assoc]
    change lift k t ≫ ((SSet.ι₁ : K' ⊗ P ⟶ _) ≫ fatJoinCylinderComparison K' P) = _
    rw [ι₁_fatJoinCylinderComparison, CartesianMonoidalCategory.lift_snd_assoc]
  have hp : leftFibrations p :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection q)
      leftFibrations_pointedSpacesProjection
  let sq : CommSq m SSet.ι₀ p R := ⟨h₀.symm⟩
  obtain ⟨l⟩ := ((leftAnodyneExtensions_initialCylinderEndpoint S p hp).sq_hasLift sq).exists_lift
  let a := pullback.lift (SSet.ι₁ ≫ l.l) t (by rw [Category.assoc, l.fac_right, h₁])
  refine ⟨a, ?_⟩
  have ht : a ≫ pullback.fst p v = SSet.ι₁ ≫ l.l := pullback.lift_fst _ _ _
  have H := simplicialHomotopyOfCylinder l.l l.fac_left ht.symm
  change toKanHomotopyCategory.map m = toKanHomotopyCategory.map (a ≫ pullback.fst p v)
  exact map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
    (fun _ _ _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi) H

end
end HigherToposTheory.presheaves
