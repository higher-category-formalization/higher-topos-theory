module

public import HigherToposTheory.Chapter6.FiniteLimitCompletionPrism
public import HigherToposTheory.Chapter6.FiniteLimitCoconeFibers
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import all HigherToposTheory.Chapter4.FatJoin
import all HigherToposTheory.Chapter2.UndercategoryFiberLimits
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CylinderSpan

/-!
# Endpoint restriction on the completion edge

Compare the actual strict fibers of the completion edge with the cylinder
mapping spaces of its endpoints, using the same fat cone on both faces.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open EnrichedCategory
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.FiniteLimitColimit

noncomputable section

variable {A K X T : SSet.{u}}

private abbrev fatChange (p : K ⟶ X) (k : A ⟶ K) {r : A ⟶ X} (h : k ≫ p = r) :=
  fatUndercategoryChange p k (𝟙 X) (by simpa only [Category.comp_id] using h)

private theorem fatChange_projection (p : K ⟶ X) (k : A ⟶ K) {r : A ⟶ X}
    (h : k ≫ p = r) :
    fatChange p k h ≫ fatUndercategoryProjection r = fatUndercategoryProjection p := by
  unfold fatChange
  rw [fatUndercategoryChange_projection, Category.comp_id]

/-- Restriction on the strict fiber of the fat undercategory. -/
def fatFiberRestrict (p : K ⟶ X) (k : A ⟶ K) {r : A ⟶ X} (h : k ≫ p = r)
    (y : X _⦋0⦌) :
    fatUndercategoryFiber p (SSet.const y) ⟶ fatUndercategoryFiber r (SSet.const y) :=
  kanPullbackMapOver (fatChange p k h) (fatChange_projection p k h) (SSet.const y)

/-- The actual fat family classified by a probe of the fat strict fiber. -/
def fatFiberCone (p : K ⟶ X) (y : X _⦋0⦌)
    (g : T ⟶ fatUndercategoryFiber p (SSet.const y)) : fatJoin K T ⟶ X :=
  (fatConeFiberHomEquiv p y T g).val

private theorem fatConeFiberHomEquiv_restrict (p : K ⟶ X) (k : A ⟶ K) {r : A ⟶ X}
    (h : k ≫ p = r) (y : X _⦋0⦌) (g : T ⟶ fatUndercategoryFiber p (SSet.const y)) :
    (fatConeFiberHomEquiv r y T (g ≫ fatFiberRestrict p k h y)).val =
      fatJoin.map k (𝟙 T) ≫ (fatConeFiberHomEquiv p y T g).val := by
  change (fatUndercategoryHomEquiv r T ((g ≫ fatFiberRestrict p k h y) ≫ pullback.fst _ _)).val = _
  rw [Category.assoc, fatFiberRestrict, kanPullbackMapOver, pullback.lift_fst,
    ← Category.assoc, fatChange, fatUndercategoryHomEquiv_change, Category.comp_id]
  rfl

private theorem fatConeFiberHomEquiv_comparison (p : K ⟶ X) (y : X _⦋0⦌)
    (g : T ⟶ simplicialUndercategoryFiber p (SSet.const y)) :
    (fatConeFiberHomEquiv p y T (g ≫ fatUndercategoryFiberComparison p (SSet.const y))).val =
      fatJoinComparison K T ≫ fiberCone p (SSet.const y) g := by
  change (fatUndercategoryHomEquiv p T ((g ≫ fatUndercategoryFiberComparison p _) ≫
    pullback.fst _ _)).val = _
  rw [Category.assoc, fatUndercategoryFiberComparison_fst, ← Category.assoc,
    fatUndercategoryHomEquiv_comparison]
  rfl

/-- The comparison preserves restriction on the actual thin and fat fibers. -/
theorem restrictFiber_fatComparison (p : K ⟶ X) (k : A ⟶ K) {r : A ⟶ X}
    (h : k ≫ p = r) (y : X _⦋0⦌) :
    restrictFiber p k h (SSet.const y) ≫ fatUndercategoryFiberComparison r (SSet.const y) =
      fatUndercategoryFiberComparison p (SSet.const y) ≫ fatFiberRestrict p k h y := by
  apply (fatConeFiberHomEquiv r y _).injective
  apply Subtype.ext
  rw [fatConeFiberHomEquiv_comparison, fatConeFiberHomEquiv_restrict]
  have hc := fatConeFiberHomEquiv_comparison p y (𝟙 (simplicialUndercategoryFiber p (SSet.const y)))
  rw [Category.id_comp] at hc
  rw [hc]
  have hf := fiberCone_restrict p k h (SSet.const y)
    (𝟙 (simplicialUndercategoryFiber p (SSet.const y)))
  rw [Category.id_comp] at hf
  rw [hf, ← Category.assoc, ← fatJoinComparison_naturality, Category.assoc]

private def pointFatCylinder (T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ T ⟶ fatJoin (Δ[0] : SSet.{u}) T :=
  pointFatJoinCylinder T ≫ (fatJoinPointIso T).inv

@[reassoc]
private theorem leftCylinderEndpoint_pointFatCylinder (T : SSet.{u}) (i : Fin 2) :
    leftCylinderEndpoint i T ≫ pointFatCylinder T =
      if i = 0 then SSet.stdSimplex.isTerminalObj₀.from T ≫ fatJoinInl Δ[0] T
      else fatJoinInr Δ[0] T := by
  fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte, pointFatCylinder, ← Category.assoc]
    apply (cancel_mono (fatJoinPointIso T).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, fatJoinInl_fatJoinPointIso_hom]
    exact pushout.condition
  · simp only [Fin.mk_one, pointFatCylinder]
    rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
    rw [← Category.assoc, ← fatJoinInr_fatJoinPointIso_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private def pointCylinderProbeEquiv (x y : X _⦋0⦌) (T : SSet.{u}) :
    { f : fatJoin (Δ[0] : SSet.{u}) T ⟶ X //
      fatJoinInl Δ[0] T ≫ f = SSet.const x ∧ fatJoinInr Δ[0] T ≫ f = SSet.const y } ≃
    { f : (Δ[1] : SSet.{u}) ⊗ T ⟶ X //
      leftCylinderEndpoint 0 T ≫ f = SSet.const x ∧ leftCylinderEndpoint 1 T ≫ f = SSet.const y } where
  toFun f := ⟨pointFatCylinder T ≫ f.val, by
    rw [leftCylinderEndpoint_pointFatCylinder_assoc, ite_eq_left rfl, Category.assoc, f.property.1,
      SSet.comp_const], by
    rw [leftCylinderEndpoint_pointFatCylinder_assoc, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), f.property.2]⟩
  invFun f := ⟨(fatJoinPointIso T).hom ≫
    pushout.desc f.val (SSet.const x) (f.property.1.trans (SSet.comp_const _ _).symm), by
      rw [fatJoinInl_fatJoinPointIso_hom_assoc]
      exact pushout.inr_desc _ _ _, by
      rw [fatJoinInr_fatJoinPointIso_hom_assoc]
      exact (congrArg (leftCylinderEndpoint 1 T ≫ ·) (pushout.inl_desc _ _ _)).trans f.property.2⟩
  left_inv f := by
    apply Subtype.ext
    change (fatJoinPointIso T).hom ≫ pushout.desc (pointFatCylinder T ≫ f.val) (SSet.const x) _ = f.val
    apply (cancel_epi (fatJoinPointIso T).inv).1
    rw [Iso.inv_hom_id_assoc]
    apply pushout.hom_ext
    · exact pushout.inl_desc _ _ _
    · rw [pushout.inr_desc]
      change _ = pointFatJoinPoint T ≫ (fatJoinPointIso T).inv ≫ f.val
      rw [← fatJoinInl_fatJoinPointIso_hom, Category.assoc, Iso.hom_inv_id_assoc, f.property.1]
  right_inv f := by
    apply Subtype.ext
    change pointFatCylinder T ≫ (fatJoinPointIso T).hom ≫ pushout.desc f.val (SSet.const x) _ = f.val
    unfold pointFatCylinder
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact pushout.inl_desc _ _ _

private def fatPointCylinderEquiv (x y : X _⦋0⦌) (T : SSet.{u}) :
    (T ⟶ fatUndercategoryFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) (SSet.const y)) ≃
      (T ⟶ cylinderMappingFiber x y) :=
  (fatConeFiberHomEquiv (SSet.const x) y T).trans
    ((pointCylinderProbeEquiv x y T).trans (cylinderMappingFiberHomEquiv x y).symm)

private theorem fatPointCylinderEquiv_cylinder (x y : X _⦋0⦌)
    (g : T ⟶ fatUndercategoryFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) (SSet.const y)) :
    (cylinderMappingFiberHomEquiv x y (fatPointCylinderEquiv x y T g)).val =
      pointFatCylinder T ≫ (fatConeFiberHomEquiv (SSet.const x) y T g).val := by
  unfold fatPointCylinderEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

@[reassoc]
private theorem pointFatCylinder_naturality {T U : SSet.{u}} (k : T ⟶ U) :
    pointFatCylinder T ≫ fatJoin.map (𝟙 Δ[0]) k =
      (Δ[1] : SSet.{u}) ◁ k ≫ pointFatCylinder U := by
  apply (cancel_mono (fatJoinPointIso U).hom).1
  simp only [pointFatCylinder, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [fatJoinPointIso_naturality, Iso.inv_hom_id_assoc, pointFatJoinMap_onCylinder]

private theorem fatPointCylinderEquiv_naturality (x y : X _⦋0⦌) {T U : SSet.{u}} (k : T ⟶ U)
    (g : U ⟶ fatUndercategoryFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) (SSet.const y)) :
    fatPointCylinderEquiv x y T (k ≫ g) = k ≫ fatPointCylinderEquiv x y U g := by
  apply (cylinderMappingFiberHomEquiv x y).injective
  apply Subtype.ext
  rw [fatPointCylinderEquiv_cylinder, fatConeFiberHomEquiv_naturality,
    pointFatCylinder_naturality_assoc, cylinderMappingFiberHomEquiv_naturality,
    fatPointCylinderEquiv_cylinder]

/-- At a vertex the fat strict fiber is exactly the cylinder mapping space. -/
def fatPointFiberIsoCylinder (x y : X _⦋0⦌) :
    fatUndercategoryFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) (SSet.const y) ≅
      cylinderMappingFiber x y where
  hom := fatPointCylinderEquiv x y _ (𝟙 _)
  inv := (fatPointCylinderEquiv x y _).symm (𝟙 _)
  hom_inv_id := by
    apply (fatPointCylinderEquiv x y _).injective
    rw [fatPointCylinderEquiv_naturality, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← fatPointCylinderEquiv_naturality, Category.comp_id, Equiv.apply_symm_apply]

private theorem fatPointFiberIsoCylinder_probe (x y : X _⦋0⦌)
    (g : T ⟶ fatUndercategoryFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) (SSet.const y)) :
    (cylinderMappingFiberHomEquiv x y (g ≫ (fatPointFiberIsoCylinder x y).hom)).val =
      pointFatCylinder T ≫ (fatConeFiberHomEquiv (SSet.const x) y T g).val := by
  change (cylinderMappingFiberHomEquiv x y (g ≫ fatPointCylinderEquiv x y _ (𝟙 _))).val = _
  rw [← fatPointCylinderEquiv_naturality, Category.comp_id, fatPointCylinderEquiv_cylinder]


abbrev edgeEndpoint (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

@[reassoc]
private theorem pointFatCylinder_edgeEndpoint (i : Fin 2) (T : SSet.{u}) :
    pointFatCylinder T ≫ fatJoin.map (edgeEndpoint i) (𝟙 T) = fatEdgeCylinder i T := by
  have hp : (fatJoinPointIso T).inv = fatJoinPointInv T := rfl
  rw [pointFatCylinder, hp, pointFatJoinCylinder_pointInv, Category.assoc,
    fatJoin.cylinder_map, ← Category.assoc, fatEdgeCylinder]
  congr 1

/-- The cylinder of the restricted fat cone is the same cone on the
corresponding original endpoint of the edge. -/
theorem fatEdgeEndpointCylinder (a : (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2) (y : X _⦋0⦌)
    (g : T ⟶ fatUndercategoryFiber a (SSet.const y)) :
    let x := a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)
    let h : edgeEndpoint i ≫ a = SSet.const x := SSet.const_comp _ _
    (cylinderMappingFiberHomEquiv x y (g ≫ fatFiberRestrict a (edgeEndpoint i) h y ≫
      (fatPointFiberIsoCylinder x y).hom)).val =
      fatEdgeCylinder i T ≫ fatFiberCone a y g := by
  dsimp only
  rw [← Category.assoc, fatPointFiberIsoCylinder_probe, fatConeFiberHomEquiv_restrict,
    pointFatCylinder_edgeEndpoint_assoc, fatFiberCone]


private theorem fatEdgeEndpointCylinder_of_eq (a : (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2)
    {x y : X _⦋0⦌} (h : edgeEndpoint i ≫ a = SSet.const x)
    (g : T ⟶ fatUndercategoryFiber a (SSet.const y)) :
    (cylinderMappingFiberHomEquiv x y (g ≫ fatFiberRestrict a (edgeEndpoint i) h y ≫
      (fatPointFiberIsoCylinder x y).hom)).val =
      fatEdgeCylinder i T ≫ fatFiberCone a y g := by
  have h' := (SSet.const_comp _ _).symm.trans h
  have hx := congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ X ↦ SSet.yonedaEquiv z) h'
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hx
  subst x
  exact fatEdgeEndpointCylinder a i y g

/-- The canonical cylinder comparison out of the actual Cat∞ enriched Hom. -/
abbrev catInfinityHomCylinderMap (C E : SmallQuasicategory.{u}) :
    (C ⟶[SSet.{u+1}] E) ⟶ cylinderMappingFiber
      (catInfinity.vertexEquiv.symm C) (catInfinity.vertexEquiv.symm E) :=
  coherentHomToRightMapping (C := catInfinitySimplicial.{u}) C E ≫ rightMappingSpaceCylinderInclusion _ _

set_option maxHeartbeats 800000 in
theorem geometricWeakEquivalence_catInfinityHomCylinderMap (C E : SmallQuasicategory.{u}) :
    simplicialGeometricWeakEquivalences (catInfinityHomCylinderMap C E) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _
    (coherentHomToRightMapping_geometric (C := catInfinitySimplicial.{u}) C E (catInfinity.kanComplex_hom C E))
    (geometric_rightCylinder (catInfinity.vertexEquiv.symm C) (catInfinity.vertexEquiv.symm E))

set_option backward.isDefEq.respectTransparency false in
private theorem catInfinityHomCylinderMap_cylinder (C E : SmallQuasicategory.{u})
    {U : SSet.{u+1}} (g : U ⟶ (C ⟶[SSet.{u+1}] E)) :
    (cylinderMappingFiberHomEquiv _ _ (g ≫ catInfinityHomCylinderMap C E)).val =
      (β_ (Δ[1] : SSet.{u+1}) U).hom ≫ (g ▷ Δ[1]) ≫
        coherentHomCylinder (C := catInfinitySimplicial.{u}) C E := by
  rw [coherentHomCylinder, ← cylinderFamilyPrism_precomp, cylinderFamilyPrism,
    SymmetricCategory.symmetry_assoc]
  rfl

private theorem edgeEndpoint_eq_δ (i : Fin 2) : edgeEndpoint.{u} i = stdSimplex.δ i.rev := by
  fin_cases i
  · exact (stdSimplex.δ_one_eq_const).symm
  · exact (stdSimplex.δ_zero_eq_const).symm

theorem edgeEndpoint_zero_catInfinityEdge {C D : SmallQuasicategory.{u}} (F : C.val ⟶ D.val) :
    edgeEndpoint 0 ≫ ((catInfinity.edgeEquiv C D).symm F).val =
      SSet.const (catInfinity.vertexEquiv.symm C) := by
  rw [edgeEndpoint_eq_δ]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply catInfinity.vertexEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact CatEdge.edgeSource_edgeEquiv_symm F

theorem edgeEndpoint_one_catInfinityEdge {C D : SmallQuasicategory.{u}} (F : C.val ⟶ D.val) :
    edgeEndpoint 1 ≫ ((catInfinity.edgeEquiv C D).symm F).val =
      SSet.const (catInfinity.vertexEquiv.symm D) := by
  rw [edgeEndpoint_eq_δ]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply catInfinity.vertexEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact CatEdge.edgeTarget_edgeEquiv_symm F

/-- On the actual completion edge, one family in the fat strict fiber has
the two original endpoint restriction maps: the family itself and its
precomposition by the chosen completion functor. -/
theorem exists_fatCompletionFiberFamily {C D E : SmallQuasicategory.{u}}
    (F : C.val ⟶ D.val) {T : SSet.{u+1}} (g : T ⟶ (D ⟶[SSet.{u+1}] E)) :
    let a := ((catInfinity.edgeEquiv C D).symm F).val
    let y := catInfinity.vertexEquiv.symm E
    let h₀ : edgeEndpoint 0 ≫ a = SSet.const (catInfinity.vertexEquiv.symm C) := edgeEndpoint_zero_catInfinityEdge F
    let h₁ : edgeEndpoint 1 ≫ a = SSet.const (catInfinity.vertexEquiv.symm D) := edgeEndpoint_one_catInfinityEdge F
    ∃ w : T ⟶ fatUndercategoryFiber a (SSet.const y),
      w ≫ fatFiberRestrict a (edgeEndpoint 0) h₀ y ≫
          (fatPointFiberIsoCylinder (catInfinity.vertexEquiv.symm C) y).hom =
        g ≫ precompCatInfinityHom F ≫ catInfinityHomCylinderMap C E ∧
      w ≫ fatFiberRestrict a (edgeEndpoint 1) h₁ y ≫
          (fatPointFiberIsoCylinder (catInfinity.vertexEquiv.symm D) y).hom =
        g ≫ catInfinityHomCylinderMap D E := by
  dsimp only
  obtain ⟨v, hv₀, hv₁, hvC, hvD⟩ := exists_fatCompletionEdgeFamily (E := E) F g
  let a := ((catInfinity.edgeEquiv C D).symm F).val
  let y := catInfinity.vertexEquiv.symm E
  let w := (fatConeFiberHomEquiv a y T).symm ⟨v, hv₀, hv₁⟩
  have hw : fatFiberCone a y w = v := by
    unfold fatFiberCone w
    rw [Equiv.apply_symm_apply]
  refine ⟨w, ?_, ?_⟩
  · apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    rw [fatEdgeEndpointCylinder_of_eq, hw, hvC, ← Category.assoc g,
      catInfinityHomCylinderMap_cylinder]
  · apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    rw [fatEdgeEndpointCylinder_of_eq, hw, hvD, catInfinityHomCylinderMap_cylinder]

end

end HigherToposTheory.FiniteLimitColimit
