module

import all HigherToposTheory.Chapter6.OriginalHemisphere.HemisphereClassifierComparison
import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonSphereRepresented
import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonBoundaryStrictRepresented
import all HigherToposTheory.Chapter4.CoherentNerveCompositionTriangles

/-!
The composition prism in the common chart, with the actual fixed arrow on
its final face. Varying the probe family uses the same prism.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I := (Δ[1] : SSet.{u})
private abbrev pt := (Δ[0] : SSet.{u})

section Composition

variable {V : SmallSimplicialCategory.{u}} {A B C : V}
variable {D : SSet.{u}} (J : simplicialNerveFunctor.obj V ⟶ D)

private abbrev secondParam (H : SSet.{u}) : H ⟶ H ⊗ pt :=
  lift (𝟙 H) (SSet.stdSimplex.isTerminalObj₀.from H)

private def compositionPrism (v : pt ⟶ (B ⟶[SSet.{u}] C)) :
    (A ⟶[SSet.{u}] B) ⊗ (Δ[2] : SSet.{u}) ⟶ D :=
  (secondParam _ ▷ (Δ[2] : SSet.{u})) ≫ coherentCompositionPrism (𝟙 (A ⟶[SSet.{u}] B)) v ≫ J

private theorem compositionPrism_face (v : pt ⟶ (B ⟶[SSet.{u}] C)) (i : Fin 3) :
    ((A ⟶[SSet.{u}] B) ◁ SSet.stdSimplex.δ i) ≫ compositionPrism J v =
      (secondParam _ ▷ I) ≫
        (((A ⟶[SSet.{u}] B) ⊗ pt) ◁ SSet.stdSimplex.δ i) ≫
          coherentCompositionPrism (𝟙 (A ⟶[SSet.{u}] B)) v ≫ J := by
  simp only [compositionPrism, ← Category.assoc]
  rfl

private theorem compositionPrism_first (v : pt ⟶ (B ⟶[SSet.{u}] C)) :
    ((A ⟶[SSet.{u}] B) ◁ SSet.stdSimplex.δ (2 : Fin 3)) ≫ compositionPrism J v =
      coherentHomCylinder A B ≫ J := by
  have h := coherentCompositionPrism_first (𝟙 (A ⟶[SSet.{u}] B)) v
  rw [compositionPrism_face, reassoc_of% h, ← comp_whiskerRight_assoc]
  simp only [secondParam, CartesianMonoidalCategory.lift_fst,
    id_whiskerRight, Category.id_comp]

private def cylinderPoint {H : SSet.{u}} (v : pt ⟶ H) : I ⟶ H ⊗ I :=
  lift (SSet.stdSimplex.isTerminalObj₀.from I ≫ v) (𝟙 I)

private theorem compositionPrism_second (v : pt ⟶ (B ⟶[SSet.{u}] C)) :
    ((A ⟶[SSet.{u}] B) ◁ SSet.stdSimplex.δ (0 : Fin 3)) ≫ compositionPrism J v =
      snd _ I ≫ cylinderPoint v ≫ coherentHomCylinder B C ≫ J := by
  have h := coherentCompositionPrism_second (𝟙 (A ⟶[SSet.{u}] B)) v
  rw [compositionPrism_face, reassoc_of% h, ← comp_whiskerRight_assoc]
  rw [← Category.assoc (snd _ I)]
  apply congrArg (fun k : (A ⟶[SSet.{u}] B) ⊗ I ⟶ (B ⟶[SSet.{u}] C) ⊗ I ↦
    k ≫ coherentHomCylinder B C ≫ J)
  apply CartesianMonoidalCategory.hom_ext
  · simp only [CartesianMonoidalCategory.whiskerRight_fst, cylinderPoint,
      Category.assoc, CartesianMonoidalCategory.lift_fst, secondParam,
      CartesianMonoidalCategory.lift_snd_assoc]
    simp only [← Category.assoc _ _ v]
    exact congrArg (· ≫ v) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · simp [cylinderPoint]

/-- Enriched postcomposition by the fixed final edge of the prism. -/
def probePostcompose (v : pt ⟶ (B ⟶[SSet.{u}] C)) :
    (A ⟶[SSet.{u}] B) ⟶ (A ⟶[SSet.{u}] C) :=
  secondParam _ ≫ (𝟙 (A ⟶[SSet.{u}] B) ⊗ₘ v) ≫ eComp SSet.{u} A B C

private theorem compositionPrism_long (v : pt ⟶ (B ⟶[SSet.{u}] C)) :
    ((A ⟶[SSet.{u}] B) ◁ SSet.stdSimplex.δ (1 : Fin 3)) ≫ compositionPrism J v =
      (probePostcompose (A := A) v ▷ I) ≫ coherentHomCylinder A C ≫ J := by
  have h := coherentCompositionPrism_long (𝟙 (A ⟶[SSet.{u}] B)) v
  rw [compositionPrism_face, reassoc_of% h, ← comp_whiskerRight_assoc]
  rfl

private theorem compositionPrism_vertex (v : pt ⟶ (B ⟶[SSet.{u}] C)) :
    lift (𝟙 (A ⟶[SSet.{u}] B)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 3))) ≫
      compositionPrism J v = SSet.const (J.app _ ((coherentNerveVertexEquiv V).symm A)) := by
  change SSet.ι₀ ≫ (((A ⟶[SSet.{u}] B) ◁ SSet.stdSimplex.δ (2 : Fin 3)) ≫
    compositionPrism J v) = _
  rw [compositionPrism_first, ← Category.assoc, coherentHomCylinder_zero, SSet.const_comp]

/-- The prism's fixed last face is the actual nerve edge of the point
rather than a choice of a homotopic edge. -/
private theorem cylinderPoint_edge (e : CoherentNerveEdge B C) :
    cylinderPoint (SSet.const (coherentNerveEdgeEquiv B C e)) ≫ coherentHomCylinder B C = e.val := by
  have h : cylinderPoint (SSet.const (coherentNerveEdgeEquiv B C e)) =
      cylinderAtPoint (𝟙 pt) ≫
        (SSet.const (coherentNerveEdgeEquiv B C e) ▷ (Δ[1] : SSet.{u})) := by
    rw [cylinderAtPoint_precomp, Category.id_comp]
    rfl
  rw [h, Category.assoc, coherentHomCylinder, ← cylinderFamilyPrism_precomp]
  rw [← Category.assoc (SSet.const _), rightCylinder_at]
  exact canonicalRightEdge e

/-- Choose the universal prism once, with the literal supplied coherent
edge on the last face. -/
def coherentArrowExtensionPrism (e : CoherentNerveEdge B C) :
    ArrowExtensionPrism (H := (A ⟶[SSet.{u}] B))
      (J.app _ ((coherentNerveVertexEquiv V).symm A)) (e.val ≫ J) where
  prism := compositionPrism J (SSet.const (coherentNerveEdgeEquiv B C e))
  first := compositionPrism_vertex J _
  last := by
    rw [compositionPrism_second, ← Category.assoc (cylinderPoint _), cylinderPoint_edge]

/-- The first face of the extended family is the original enriched lift. -/
theorem coherentArrowExtension_first {T K : SSet.{u}} (e : CoherentNerveEdge B C)
    (l : T ⊗ K ⟶ (A ⟶[SSet.{u}] B)) :
    fatJoinCylinder T K ≫ fatJoin.map (𝟙 T) (SSet.ι₀ : K ⟶ K ⊗ I) ≫
      (coherentArrowExtensionPrism (A := A) J e).extension l =
      (l ▷ I) ≫ coherentHomCylinder A B ≫ J := by
  rw [show (SSet.ι₀ : K ⟶ K ⊗ I) = shapeEndpoint K 0 from rfl,
    ArrowExtensionPrism.extension_face]
  change (l ▷ I) ≫ ((A ⟶[SSet.{u}] B) ◁ SSet.stdSimplex.δ (2 : Fin 3)) ≫
    compositionPrism J _ = _
  rw [compositionPrism_first]

/-- On the final face the extension uses the actual enriched composite,
with the whole lower lift as a parameter. -/
theorem coherentArrowExtension_last {T K : SSet.{u}} (e : CoherentNerveEdge B C)
    (l : T ⊗ K ⟶ (A ⟶[SSet.{u}] B)) :
    fatJoinCylinder T K ≫ fatJoin.map (𝟙 T) (SSet.ι₁ : K ⟶ K ⊗ I) ≫
      (coherentArrowExtensionPrism (A := A) J e).extension l =
      ((l ≫ probePostcompose (SSet.const (coherentNerveEdgeEquiv B C e))) ▷ I) ≫
        coherentHomCylinder A C ≫ J := by
  rw [show (SSet.ι₁ : K ⟶ K ⊗ I) = shapeEndpoint K 1 from rfl,
    ArrowExtensionPrism.extension_face]
  change (l ▷ I) ≫ ((A ⟶[SSet.{u}] B) ◁ SSet.stdSimplex.δ (1 : Fin 3)) ≫
    compositionPrism J _ = _
  rw [compositionPrism_long, ← comp_whiskerRight_assoc]

private def chartArrow (e : CoherentNerveEdge B C) :
    Edge (J.app _ ((coherentNerveVertexEquiv V).symm B))
      (J.app _ ((coherentNerveVertexEquiv V).symm C)) := by
  refine ⟨SSet.yonedaEquiv (e.val ≫ J), ?_, ?_⟩
  · refine (SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2)) (e.val ≫ J)).trans ?_
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg (J.app _) ((Equiv.eq_symm_apply _).2 e.property.1)
  · refine (SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2)) (e.val ≫ J)).trans ?_
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg (J.app _) ((Equiv.eq_symm_apply _).2 e.property.2)

private abbrev chartObject (A : V) := J.app _ ((coherentNerveVertexEquiv V).symm A)

private def coherentFamilyCone {T K : SSet.{u}} (g : T ⊗ K ⟶ (A ⟶[SSet.{u}] C)) :
    fatJoin T K ⟶ D :=
  fatJoin.desc (SSet.const (chartObject J A)) ((g ▷ I) ≫ coherentHomCylinder A C ≫ J)
    (SSet.const (chartObject J C))
    (by rw [SSet.ι₀_comp_assoc, ← Category.assoc SSet.ι₀, coherentHomCylinder_zero,
      SSet.const_comp, SSet.comp_const, SSet.comp_const])
    (by rw [SSet.ι₁_comp_assoc, ← Category.assoc SSet.ι₁, coherentHomCylinder_one,
      SSet.const_comp, SSet.comp_const, SSet.comp_const])

theorem coherentFamilyCone_restrict {T K M : SSet.{u}} (g : T ⊗ K ⟶ (A ⟶[SSet.{u}] C))
    (j : M ⟶ K) :
    fatJoin.map (𝟙 T) j ≫ coherentFamilyCone J g = coherentFamilyCone J ((T ◁ j) ≫ g) := by
  apply fatJoin.hom_ext
  · simp [coherentFamilyCone]
  · simp only [fatJoin.cylinder_map_assoc, coherentFamilyCone, fatJoin.cylinder_desc,
      ← comp_whiskerRight_assoc]
    rfl
  · simp [coherentFamilyCone]

private theorem coherentArrowExtension_lastCone {T K : SSet.{u}}
    (e : CoherentNerveEdge B C) (l : T ⊗ K ⟶ (A ⟶[SSet.{u}] B)) :
    fatJoin.map (𝟙 T) (SSet.ι₁ : K ⟶ K ⊗ I) ≫
        (coherentArrowExtensionPrism (A := A) J e).extension l =
      coherentFamilyCone J (l ≫ probePostcompose (SSet.const (coherentNerveEdgeEquiv B C e))) := by
  apply fatJoin.hom_ext
  · simp [ArrowExtensionPrism.extension, coherentFamilyCone]
  · rw [coherentArrowExtension_last]
    exact (fatJoin.cylinder_desc _ _ _ _ _).symm
  · rw [← Category.assoc, fatJoin.inr_map, Category.assoc, ArrowExtensionPrism.extension_base]
    simp only [coherentFamilyCone, fatJoin.inr_desc, ← Category.assoc, SSet.ι₁_snd]
    have h : (SSet.stdSimplex.δ (0 : Fin 2) : pt ⟶ I) ≫ e.val =
        SSet.const ((coherentNerveVertexEquiv V).symm C) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      exact (Equiv.eq_symm_apply _).2 e.property.2
    have h₀ : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : K ⟶ I) =
        SSet.stdSimplex.isTerminalObj₀.from K ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
      rw [SSet.stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [h₀, Category.assoc, Category.assoc, reassoc_of% h, SSet.const_comp, SSet.comp_const]

private def coherentFamilyClassifier {T K : SSet.{u}} (g : T ⊗ K ⟶ (A ⟶[SSet.{u}] C)) :
    T ⟶ fatOvercategory (SSet.const (chartObject J C) : K ⟶ D) :=
  (fatOvercategoryHomEquiv _ T).symm ⟨coherentFamilyCone J g, fatJoin.inr_desc _ _ _ _ _⟩

private def coherentLiftClassifier {T K : SSet.{u}} (e : CoherentNerveEdge B C)
    (l : T ⊗ K ⟶ (A ⟶[SSet.{u}] B)) :
    T ⟶ fatOvercategory (cylinderDiagram (chartArrow J e) K) :=
  (fatOvercategoryHomEquiv _ T).symm ⟨(coherentArrowExtensionPrism (A := A) J e).extension l, by
    rw [ArrowExtensionPrism.extension_base, cylinderDiagram]
    change snd K I ≫ e.val ≫ J = snd K I ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e.val ≫ J))
    rw [Equiv.symm_apply_apply]⟩

private theorem coherentFamilyClassifier_restrict {T K M : SSet.{u}}
    (g : T ⊗ K ⟶ (A ⟶[SSet.{u}] C)) (j : M ⟶ K) :
    coherentFamilyClassifier J g ≫ fatRestrict j (SSet.comp_const j (chartObject J C)) =
      coherentFamilyClassifier J ((T ◁ j) ≫ g) := by
  apply (fatOvercategoryHomEquiv _ T).injective
  apply Subtype.ext
  rw [fatRestrict_probe, coherentFamilyClassifier, Equiv.apply_symm_apply,
    coherentFamilyClassifier, Equiv.apply_symm_apply]
  exact coherentFamilyCone_restrict J g j

private theorem coherentLiftClassifier_restrict {T K M : SSet.{u}}
    (e : CoherentNerveEdge B C) (l : T ⊗ K ⟶ (A ⟶[SSet.{u}] B)) (j : M ⟶ K) :
    coherentLiftClassifier J e l ≫ fatCylinderRestrict (chartArrow J e) j =
      coherentLiftClassifier J e ((T ◁ j) ≫ l) := by
  apply (fatOvercategoryHomEquiv _ T).injective
  apply Subtype.ext
  rw [fatCylinderRestrict, fatRestrict_probe, coherentLiftClassifier, Equiv.apply_symm_apply,
    coherentLiftClassifier, Equiv.apply_symm_apply]
  exact ArrowExtensionPrism.extension_restrict _ _ _

private theorem coherentLiftClassifier_top {T K : SSet.{u}} (e : CoherentNerveEdge B C)
    (l : T ⊗ K ⟶ (A ⟶[SSet.{u}] B)) :
    coherentLiftClassifier J e l ≫ fatCylinderTop (chartArrow J e) K =
      coherentFamilyClassifier J (l ≫ probePostcompose (SSet.const (coherentNerveEdgeEquiv B C e))) := by
  apply (fatOvercategoryHomEquiv _ T).injective
  apply Subtype.ext
  rw [fatCylinderTop, fatRestrict_probe, coherentLiftClassifier, Equiv.apply_symm_apply,
    coherentFamilyClassifier, Equiv.apply_symm_apply]
  exact coherentArrowExtension_lastCone J e l

/-- The two strict families for the sphere and lower lift give an actual
family in the fat source classifier. -/
def coherentHemisphereSource {T : SSet.{u}} (e : CoherentNerveEdge B C) (i : ℕ)
    (l : T ⊗ Lower i ⟶ (A ⟶[SSet.{u}] B)) (g : T ⊗ Sphere i ⟶ (A ⟶[SSet.{u}] C))
    (w : (T ◁ lowerSphere i) ≫ g =
      l ≫ probePostcompose (SSet.const (coherentNerveEdgeEquiv B C e))) :
    T ⟶ fatHemisphereSource (chartArrow J e) i :=
  pullback.lift (coherentFamilyClassifier J g) (coherentLiftClassifier J e l) (by
    rw [sphereLow, coherentFamilyClassifier_restrict, coherentLiftClassifier_top, w])

/-- The upper family and the equator lift form the strict target in the
same chart. The family on the upper hemisphere is retained. -/
def coherentHemisphereTarget {T : SSet.{u}} (e : CoherentNerveEdge B C) (i : ℕ)
    (l : T ⊗ Equator i ⟶ (A ⟶[SSet.{u}] B)) (g : T ⊗ Upper i ⟶ (A ⟶[SSet.{u}] C))
    (w : (T ◁ equatorUpper i) ≫ g =
      l ≫ probePostcompose (SSet.const (coherentNerveEdgeEquiv B C e))) :
    T ⟶ fatHemisphereTarget (chartArrow J e) i :=
  pullback.lift (coherentFamilyClassifier J g) (coherentLiftClassifier J e l) (by
    rw [equatorUp, coherentFamilyClassifier_restrict, coherentLiftClassifier_top, w])

private theorem coherentHemisphere_compatible {T : SSet.{u}} (e : CoherentNerveEdge B C) (i : ℕ)
    (l : T ⊗ Lower i ⟶ (A ⟶[SSet.{u}] B)) (g : T ⊗ Sphere i ⟶ (A ⟶[SSet.{u}] C))
    (w : (T ◁ lowerSphere i) ≫ g =
      l ≫ probePostcompose (SSet.const (coherentNerveEdgeEquiv B C e))) :
    (T ◁ equatorUpper i) ≫ (T ◁ upperSphere i) ≫ g =
      ((T ◁ equatorLower i) ≫ l) ≫ probePostcompose (SSet.const (coherentNerveEdgeEquiv B C e)) := by
  rw [← whiskerLeft_comp_assoc, ← (isPushout_hemispheres i).w, whiskerLeft_comp_assoc,
    Category.assoc, w]

/-- Restricting the strict lower lift and its sphere gives exactly the map
of fat classifiers for the prescribed edge, on every simplex of the probe. -/
theorem coherentHemisphere_restriction {T : SSet.{u}} (e : CoherentNerveEdge B C) (i : ℕ)
    (l : T ⊗ Lower i ⟶ (A ⟶[SSet.{u}] B)) (g : T ⊗ Sphere i ⟶ (A ⟶[SSet.{u}] C))
    (w : (T ◁ lowerSphere i) ≫ g =
      l ≫ probePostcompose (SSet.const (coherentNerveEdgeEquiv B C e))) :
    coherentHemisphereSource J e i l g w ≫ fatHemisphereRestriction (chartArrow J e) i =
      coherentHemisphereTarget J e i ((T ◁ equatorLower i) ≫ l) ((T ◁ upperSphere i) ≫ g)
        (coherentHemisphere_compatible e i l g w) := by
  apply pullback.hom_ext
  · simp only [coherentHemisphereSource, coherentHemisphereTarget, fatHemisphereRestriction,
      Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, sphereUp,
      coherentFamilyClassifier_restrict]
  · simp only [coherentHemisphereSource, coherentHemisphereTarget, fatHemisphereRestriction,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, coherentLiftClassifier_restrict]

/-- Last-vertex evaluation of the coherent source is restriction of the
actual lower lift, followed by the cylinder of the very same arrow. -/
theorem coherentHemisphereSource_evaluation {T : SSet.{u}} (e : CoherentNerveEdge B C) (i : ℕ)
    (l : T ⊗ Lower i ⟶ (A ⟶[SSet.{u}] B)) (g : T ⊗ Sphere i ⟶ (A ⟶[SSet.{u}] C))
    (w : (T ◁ lowerSphere i) ≫ g =
      l ≫ probePostcompose (SSet.const (coherentNerveEdgeEquiv B C e))) :
    coherentHemisphereSource J e i l g w ≫ fatHemisphereSourceEvaluation (chartArrow J e) i =
      coherentLiftClassifier J e ((T ◁ lowerPoint i) ≫ l) ≫ fatRestrict edgeParameter
        (by rw [cylinderDiagram, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]) := by
  rw [fatHemisphereSourceEvaluation, ← Category.assoc, coherentHemisphereSource,
    pullback.lift_snd, fatCylinderEvaluation, ← Category.assoc, coherentLiftClassifier_restrict]

end Composition

end

end HigherToposTheory.RelativeHomotopyBoundary
