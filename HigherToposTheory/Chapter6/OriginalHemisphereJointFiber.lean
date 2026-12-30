module

import all HigherToposTheory.Chapter6.OriginalHemisphereJointComparison

/-!
# Fixed-apex comparison on both factors

HTT Remark 6.5.1.5, printed p. 660. Compute the two legs of the
coherent comparison in the actual fibers of the fat overcategories.
For the sphere this includes the universe relabeling. For the triangle
we retain the whole lift and compute its first edge via a trivial Kan
fibration. The two mapping-space comparisons on the right hand sides
of `jointFixedComparison_projections` are equivalences.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section


set_option backward.isDefEq.respectTransparency false

open BifibrantSliceMappingComparison BifibrantSliceNerve KanSliceBaseChange SplitUniverseQuillen MonoidalClosed

section Cylinder
variable {Y : SSet.{u}} {D T K : SSet.{u+1}} (J : nerve Y ⟶ D) (A B : KanSlice Y)

private theorem fixedCylinder_uncurry
    (f : T ⟶ fatOvercategoryFiber (SSet.const (chartVertex J B) : K ⟶ D)
      (SSet.const (chartVertex J A))) (g : T ⊗ K ⟶ largeHom A B)
    (h : fatJoinCylinder T K ≫ (fatOvercategoryHomEquiv _ _
      (f ≫ pullback.fst _ _)).val = (g ▷ Δ[1]) ≫ coherentHomCylinder (C := C Y) A B ≫ J) :
    uncurry (f ≫ (constantFatOverFiberIso _ _).hom) =
      (β_ K T).hom ≫ g ≫ strictChartMappingCylinder J A B := by
  apply (cylinderMappingFiberHomEquiv _ _).injective
  apply Subtype.ext
  apply (cancel_epi (β_ (K ⊗ T) (Δ[1] : SSet.{u+1})).hom).mp
  rw [constantFatOverFiberIso_cylinder, h]
  change _ = cylinderFamilyPrism (_ ≫ _ ≫ strictChartMappingCylinder J A B)
  rw [cylinderFamilyPrism_precomp, cylinderFamilyPrism_precomp, strictChartMappingCylinder_prism]
  dsimp only [fatOverFiberReorder, Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
  rw [Category.assoc, SymmetricCategory.symmetry_assoc, tensorHom_id]

end Cylinder

section Sphere
variable {Y Z T K : SSet.{u}} (q : Y ⟶ Z) [Fibration q] {D K' : SSet.{u+1}}
  (J : nerve Z ⟶ D) (A : KanSlice Z) (d : L.obj K ≅ K')

private theorem fixedSphere_lift (g : T ⟶ sliceEnrichedMapping A.val (strictCotensor q K).val) :
    (β_ (L.obj K) (L.obj T)).hom ≫ (L.obj T ◁ d.hom) ≫ liftEnrichedFamily d
      ((β_ T K).hom ≫ uncurry (g ≫ (relativeCotensorMappingIso q K A.val).hom)) =
    uncurry (L.map g ≫ (liftedRelativeCotensorMappingIso q K A).hom) := by
  dsimp only [liftEnrichedFamily, liftedRelativeCotensorMappingIso, Iso.trans_hom,
    Functor.mapIso_hom, asIso_hom]
  rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
    ← Category.assoc (L.map g), ← Functor.map_comp, uncurry_map_simplicialULiftExpComparison,
    Functor.map_comp]
  have hb : Functor.LaxMonoidal.μ L T K ≫ L.map (β_ T K).hom =
      (β_ (L.obj T) (L.obj K)).hom ≫ Functor.LaxMonoidal.μ L K T := by
    apply (cancel_mono (inv (Functor.LaxMonoidal.μ L K T))).mp
    apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, ← Functor.Monoidal.μ_fst L, ← Functor.Monoidal.μ_snd L,
      IsIso.inv_hom_id_assoc] <;> simp [← Functor.map_comp]
  rw [reassoc_of% hb, SymmetricCategory.symmetry_assoc]

private theorem fixedSphere_probe
    (f : L.obj T ⟶ fatOvercategoryFiber (SSet.const (chartVertex J (fibrationObject q)) : K' ⟶ D)
      (SSet.const (chartVertex J A))) (g : T ⟶ sliceEnrichedMapping A.val (strictCotensor q K).val)
    (hf : f ≫ pullback.fst _ _ = coherentFamilyClassifier (V := C Z) (A := A) (C := fibrationObject q) J
      (liftEnrichedFamily d ((β_ T K).hom ≫ uncurry (g ≫ (relativeCotensorMappingIso q K A.val).hom)))) :
    f ≫ constantFatOverFiberRestrict d.hom _ _ = L.map g ≫ strictCotensorProbeFatFamily q K A J := by
  apply (cancel_mono (constantFatOverFiberIso _ _).hom).mp
  apply uncurry_injective
  rw [fixedCylinder_uncurry J A (fibrationObject q) _
      ((L.obj T ◁ d.hom) ≫ liftEnrichedFamily d
        ((β_ T K).hom ≫ uncurry (g ≫ (relativeCotensorMappingIso q K A.val).hom)))]
  · rw [strictCotensorProbeFatFamily, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, ← Category.assoc (L.map g), uncurry_natural_right,
      ← fixedSphere_lift q A d]
    simp only [Category.assoc]
  · rw [Category.assoc, constantFatOverFiberRestrict, kanPullbackMapOver, pullback.lift_fst,
      ← Category.assoc, hf]
    unfold constantFatOverChange
    rw [fatRestrict_probe _ (SSet.comp_const _ _), coherentFamilyClassifier,
      Equiv.apply_symm_apply, fatJoin.cylinder_map_assoc]
    dsimp only [coherentFamilyCone]
    rw [fatJoin.cylinder_desc, comp_whiskerRight_assoc]
    rfl

end Sphere

section First

private theorem jointEdge_first {D : SSet.{u}} {x y : D _⦋0⦌} (e : Edge x y) :
    stdSimplex.δ (1 : Fin 2) ≫ edgeSimplex e = SSet.const x := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  exact e.src_eq

private abbrev fixedTriangleFirst {D : SSet.{u}} {x y : D _⦋0⦌} (e : Edge x y) (a : D _⦋0⦌) :=
  fatOvercategoryFiberRestrictTo (edgeSimplex e) (stdSimplex.δ (1 : Fin 2))
    (SSet.const x) (jointEdge_first e) (SSet.const a)

/-- Forgetting the rest of the triangle has contractible fibers. -/
theorem fixedTriangleFirst_trivial {D : SSet.{u}} [D.Quasicategory] {x y : D _⦋0⦌}
    (e : Edge x y) (a : D _⦋0⦌) : trivialKanFibrations (fixedTriangleFirst e a) := by
  suffices h : (MorphismProperty.monomorphisms SSet.{u}).rlp (fixedTriangleFirst e a) by
    rw [SSet.rlp_monomorphisms] at h
    exact h
  apply rlp_fatOvercategoryFiberRestrict_of_leftAnodyne
  have h : stdSimplex.δ (1 : Fin 2) = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
    change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = _
    congr 1
    ext j
    fin_cases j
    rfl
  rw [h]
  exact Chapter5.ArrowLimits.leftAnodyneExtensions_firstVertex 1

variable {Z : SSet.{u}} {D T : SSet.{u+1}} (J : nerve Z ⟶ D) (A B : KanSlice Z)

private def fixedPointFamily : largeHom A B ⟶
    fatOvercategoryFiber (SSet.const (chartVertex J B) : (Δ[0] : SSet.{u+1}) ⟶ D)
      (SSet.const (chartVertex J A)) :=
  curry (snd _ _ ≫ strictChartMappingCylinder J A B) ≫ (constantFatOverFiberIso _ _).inv

private theorem fixedTriangle_probe {B' : KanSlice Z}
    (e : CoherentNerveEdge (C := C Z) B B')
    (f : T ⟶ fatOvercategoryFiber (edgeSimplex (chartArrow J e)) (SSet.const (chartVertex J A)))
    (g : T ⟶ largeHom A B)
    (hf : f ≫ pullback.fst _ _ = coherentLiftClassifier (A := A) J e
      (fst _ (Δ[0] : SSet.{u+1}) ≫ g) ≫
        fatRestrict edgeParameter (show edgeParameter ≫ cylinderDiagram (chartArrow J e) _ =
          edgeSimplex (chartArrow J e) by
            rw [cylinderDiagram, edgeParameter, lift_snd_assoc, Category.id_comp])) :
    f ≫ fixedTriangleFirst _ _ = g ≫ fixedPointFamily J A B := by
  apply (cancel_mono (constantFatOverFiberIso _ _).hom).mp
  apply uncurry_injective
  rw [fixedCylinder_uncurry J A B _ (fst _ _ ≫ g)]
  · rw [fixedPointFamily, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      uncurry_natural_left, uncurry_curry, whiskerLeft_snd_assoc]
    simp
  · have h : stdSimplex.δ (1 : Fin 2) ≫ edgeParameter = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, edgeParameter, lift_snd, Category.comp_id, SSet.ι₀_snd]
        exact stdSimplex.δ_one_eq_const
    rw [Category.assoc, fixedTriangleFirst, fatOvercategoryFiberRestrictTo, kanPullbackMapOver,
      pullback.lift_fst, ← Category.assoc, hf, Category.assoc,
      fatRestrict_comp _ _ (jointEdge_first _) _, fatRestrict_probe, coherentLiftClassifier,
      Equiv.apply_symm_apply, h, coherentArrowExtension_first]

end First
section Units
variable {D : SSet.{u+1}} {Z : SSet.{u}} (J : nerve Z ⟶ D) (A B : KanSlice Z)
private theorem curryPoint_iso (M : SSet.{u}) : IsIso (curry (snd (Δ[0] : SSet.{u}) M)) := by
  let e (T : SSet.{u}) : T ⟶ (Δ[0] : SSet.{u}) ⊗ T := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  let a := curry (snd (Δ[0] : SSet.{u}) M)
  let b := e _ ≫ uncurry (𝟙 ((ihom (Δ[0] : SSet.{u})).obj M))
  have h (T : SSet.{u}) : snd _ T ≫ e T = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [e]
  refine ⟨b, ?_, ?_⟩
  · have he : a ≫ e _ = e _ ≫ ((Δ[0] : SSet.{u}) ◁ a) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [e]
    change a ≫ e _ ≫ _ = _
    rw [← Category.assoc, he, Category.assoc, ← uncurry_natural_left, Category.comp_id]
    simp [a, e]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd]
    dsimp only [b]
    rw [← Category.assoc, h, Category.id_comp]

theorem fixedPointFamily_isIso [D.Quasicategory] (hJ : categoricalEquivalences J) :
    IsIso (toKanHomotopyCategory.map (fixedPointFamily J A B)) := by
  have := strictChartMappingCylinder_isIso J hJ A B
  have := curryPoint_iso (cylinderMappingFiber (chartVertex J A) (chartVertex J B))
  have h : curry (snd _ _ ≫ strictChartMappingCylinder J A B) = strictChartMappingCylinder J A B ≫
      curry (snd (Δ[0] : SSet.{u+1}) _) := by
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_left, uncurry_curry, whiskerLeft_snd]
  rw [fixedPointFamily, h, Functor.map_comp, Functor.map_comp]
  infer_instance
end Units

section Pair
variable {X Y Z T : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
  (A : KanSlice Z) (i : ℕ) {D : SSet.{u+1}} (J : nerve Z ⟶ D)

private abbrev jointChartEdge := chartArrow J (strictSliceNerveEdge (boundaryChartMap p q))

private def jointFiberSphere {D : SSet.{u}} {x y : D _⦋0⦌} (e : Edge x y) (i : ℕ) (a : D _⦋0⦌) :
    pullback (jointApex e i) (pointClass a) ⟶
      fatOvercategoryFiber (SSet.const y : Sphere i ⟶ D) (pointClass a) :=
  kanPullbackMapOver (p := jointApex e i) (pullback.fst _ _) rfl _

private def jointFiberTriangle {D : SSet.{u}} {x y : D _⦋0⦌} (e : Edge x y) (i : ℕ) (a : D _⦋0⦌) :
    pullback (jointApex e i) (pointClass a) ⟶ fatOvercategoryFiber (edgeSimplex e) (pointClass a) :=
  kanPullbackMapOver (pullback.snd _ _) (jointApex_eq_triangle e i).symm _

private def jointStrictSphere (f : T ⟶ sliceEnrichedMapping A.val (jointProduct p q i).val) :
    T ⟶ sliceEnrichedMapping A.val (strictCotensor q (Sphere i)).val :=
  (sliceSimplicialMappingHomEquiv _ _ _).symm (Over.homMk
    ((sliceSimplicialMappingHomEquiv _ _ _ f).left ≫ pullback.fst (normalizedSphereEvaluation q i) p)
    (by
      obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations (jointMapping_trivialKanFibrations p q A i)
      let g := f ≫ s
      have hg : f = g ≫ jointMapping p q A i := by simp [g, hs]
      rw [hg, jointMapping_apply]
      let v := sliceSimplicialMappingHomEquiv _ _ _ g
      refine Eq.trans ?_ (Over.w (sliceSimplicialMappingHomEquiv _ _ _ (strictSphereApexProbe p q A i v.left
        (Over.w v))))
      rw [strictSphereApexProbe, Equiv.apply_symm_apply]
      change ((v.left ≫ (strictSourcePullbackComparison p q i).left) ≫ _) ≫ _ =
        (v.left ≫ (strictSourcePullbackComparison p q i).left ≫ _) ≫ _
      rw [Category.assoc v.left]))

private def jointStrictFirst (f : T ⟶ sliceEnrichedMapping A.val (jointProduct p q i).val) :
    T ⟶ sliceEnrichedMapping A.val (preBoundaryObj p q).val :=
  (sliceSimplicialMappingHomEquiv _ _ _).symm (Over.homMk
    ((sliceSimplicialMappingHomEquiv _ _ _ f).left ≫ pullback.snd (normalizedSphereEvaluation q i) p)
      (by rw [Category.assoc]; exact Over.w (sliceSimplicialMappingHomEquiv _ _ _ f)))

private theorem jointStrictFirst_lift (f : T ⟶ sliceEnrichedMapping A.val (universalSource p q i).val) :
    let v := sliceSimplicialMappingHomEquiv _ _ _ f
    liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋0⦌) (strictLastEnriched p q A i v.left (Over.w v)) =
      fst _ _ ≫ L.map (jointStrictFirst p q A i (f ≫ jointMapping p q A i)) := by
  intro v
  have h : strictLastEnriched p q A i v.left (Over.w v) =
      fst _ _ ≫ jointStrictFirst p q A i (f ≫ jointMapping p q A i) := by
    apply (sliceSimplicialMappingHomEquiv _ _ _).injective
    rw [sliceSimplicialMappingHomEquiv_comp_parameter]
    dsimp only [strictLastEnriched, strictEnrichedFamily, jointStrictFirst]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    change familyReorder _ _ _ ≫ snd _ _ ≫ v.left ≫ (universalLast p q i).left =
      (A.val.left ◁ fst _ _) ≫ (sliceSimplicialMappingHomEquiv _ _ _ (f ≫ jointMapping p q A i)).left ≫
        pullback.snd (normalizedSphereEvaluation q i) p
    rw [jointMapping_apply, Over.comp_left]
    change _ = (A.val.left ◁ fst _ _) ≫ (v.left ≫ (strictSourcePullbackComparison p q i).left) ≫
        pullback.snd (normalizedSphereEvaluation q i) p
    rw [Category.assoc v.left, show (strictSourcePullbackComparison p q i).left ≫
        pullback.snd (normalizedSphereEvaluation q i) p = (universalLast p q i).left from
      Over.w (strictSourcePullbackComparison p q i)]
    rfl
  rw [h, liftEnrichedFamily, Functor.map_comp, Functor.Monoidal.μ_fst_assoc, whiskerLeft_fst_assoc]

private theorem jointStrictSphere_lift (f : T ⟶ sliceEnrichedMapping A.val (universalSource p q i).val) :
    let v := sliceSimplicialMappingHomEquiv _ _ _ f
    jointStrictSphere p q A i (f ≫ jointMapping p q A i) =
      strictSphereApexProbe p q A i v.left (Over.w v) := by
  intro v
  apply (sliceSimplicialMappingHomEquiv _ _ _).injective
  rw [jointStrictSphere, strictSphereApexProbe, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  change (sliceSimplicialMappingHomEquiv _ _ _ (f ≫ jointMapping p q A i)).left ≫
      pullback.fst (normalizedSphereEvaluation q i) p = v.left ≫
        (strictSourcePullbackComparison p q i).left ≫ pullback.fst (normalizedSphereEvaluation q i) p
  rw [jointMapping_apply, Over.comp_left, Category.assoc]
  rfl

set_option maxHeartbeats 1600000 in
/-- Both projections on arbitrary strict product probes. The first leg is
read off by restriction of the entire triangle along its initial vertex. -/
theorem jointFixedComparison_projections (f : T ⟶ sliceEnrichedMapping A.val (jointProduct p q i).val) :
    let e := jointChartEdge p q J
    let a := chartVertex J A
    let v := L.map f ≫ jointFixedComparison p q A i J
    (v ≫ jointFiberSphere e i a) ≫ constantFatOverFiberRestrict (equatorUniverseIso (i+1)).hom _ _ =
      L.map (jointStrictSphere p q A i f) ≫ strictCotensorProbeFatFamily q (Sphere i) A J ∧
    (v ≫ jointFiberTriangle e i a) ≫ fixedTriangleFirst e a =
      L.map (jointStrictFirst p q A i f) ≫ fixedPointFamily J A (preBoundaryObj p q) := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations (jointMapping_trivialKanFibrations p q A i)
  let g := f ≫ s
  have hg : f = g ≫ jointMapping p q A i := by simp [g, hs]
  rw [hg]
  intro e a v
  constructor
  · apply fixedSphere_probe (K := Sphere i)
    dsimp only [v, jointFiberSphere, jointFixedComparison, kanPullbackMapOver]
    rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst_assoc,
      ← Category.assoc, jointProductFamily_apply, jointProbe_sphere, jointStrictSphere_lift]
  · apply fixedTriangle_probe
    dsimp only [v, jointFiberTriangle, jointFixedComparison, kanPullbackMapOver]
    rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst_assoc,
      ← Category.assoc, jointProductFamily_apply, jointProbe_triangle, jointStrictFirst_lift]

end Pair
section Equivalences
variable {Y Z : SSet.{u}} (q : Y ⟶ Z) [Fibration q] (A : KanSlice Z) (i : ℕ)
  {D : SSet.{u+1}} [D.Quasicategory] (J : nerve Z ⟶ D) (hJ : categoricalEquivalences J)

include hJ in
theorem fixedSphereFamily_isIso :
    IsIso (toKanHomotopyCategory.map (strictCotensorProbeFatFamily q (Sphere i) A J)) := by
  rw [← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse
    (strictCotensorProbeFatFamily_homotopyInverse q (Sphere i) A J hJ)

end Equivalences

end
end HigherToposTheory.RelativeHomotopyBoundary
