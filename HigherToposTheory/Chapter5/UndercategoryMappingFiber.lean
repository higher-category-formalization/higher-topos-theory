module

public import HigherToposTheory.Chapter2.LeftMappingSpaces
public import HigherToposTheory.Chapter2.UndercategoryFibers
public import HigherToposTheory.Chapter4.RelativeColimitBaseChange
public import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Mapping spaces in an undercategory as homotopy fibers

[HTT Lemma 5.5.5.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=507)
(April 2017, printed pp. 489–490). The Kan fibration modeling
precomposition keeps the actual source, target, and chosen composite.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.UndercategoryMappingFiber

open LeanFormalizations.Quasicategories
  (leftMappingSpace leftMappingKan KanHomotopyCategory hasSimplicialHomotopyInverse_of_rlp_monomorphisms)
open LeanFormalizations.Quasicategories.KanHomotopyCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The actual joined pair of points used to present a supplied arrow. -/
abbrev ArrowShape : SSet.{u} := simplicialJoin (Δ[0] : SSet.{u}) Δ[0]

/-- The join of the two points is the standard edge. -/
def arrowShapeIso : ArrowShape.{u} ≅ (Δ[1] : SSet.{u}) :=
  simplicialJoinStdIso 0 0

/-- The source in the joined pair of points. -/
abbrev sourcePoint : (Δ[0] : SSet.{u}) ⟶ ArrowShape.{u} :=
  simplicialJoinInl Δ[0] Δ[0]

/-- The target in the joined pair of points. -/
abbrev targetPoint : (Δ[0] : SSet.{u}) ⟶ ArrowShape.{u} :=
  simplicialJoinInr Δ[0] Δ[0]

@[reassoc]
theorem sourcePoint_arrowShapeIso :
    sourcePoint.{u} ≫ arrowShapeIso.hom = stdSimplex.δ (1 : Fin 2) := by
  rw [arrowShapeIso, simplicialJoinStdIso_inl, CosimplicialObject.δ]
  exact congrArg stdSimplex.{u}.map (by decide)

@[reassoc]
theorem targetPoint_arrowShapeIso :
    targetPoint.{u} ≫ arrowShapeIso.hom = stdSimplex.δ (0 : Fin 2) := by
  rw [arrowShapeIso, simplicialJoinStdIso_inr, CosimplicialObject.δ]
  exact congrArg stdSimplex.{u}.map (by decide)

/-- The supplied edge in joined-point coordinates. -/
def arrowCone {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) : ArrowShape.{u} ⟶ C :=
  arrowShapeIso.hom ≫ f

private theorem isRightAnodyne_targetPoint : IsRightAnodyne targetPoint.{u} := by
  have hδ : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    apply stdSimplex.obj₀Equiv.injective
    rfl
  have h := isRightAnodyne_const_stdSimplex_last.{u} 1
  rw [← hδ] at h
  have he : targetPoint.{u} = stdSimplex.δ (0 : Fin 2) ≫ arrowShapeIso.inv := by
    rw [← targetPoint_arrowShapeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [he]
  intro X Y p hp
  let : HasLiftingProperty (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) p := h p hp
  infer_instance

/-- The strict fiber of the original undercategory of the arrow over the
specified target vertex. -/
abbrev CompositionSpace {C : SSet.{u}} (f : ArrowShape.{u} ⟶ C)
    (y : (Δ[0] : SSet.{u}) ⟶ C) : SSet.{u} :=
  simplicialUndercategoryFiber f y

/-- Identify a strict point fiber with the left mapping space between
the corresponding original vertices. -/
def pointFiberIso {C : SSet.{u}} (a y : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialUndercategoryFiber a y ≅ leftMappingSpace (SSet.yonedaEquiv a) (SSet.yonedaEquiv y) := by
  have ha : SSet.const (SSet.yonedaEquiv a) = a := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  have hy : SSet.const (SSet.yonedaEquiv y) = y := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  exact eqToIso (by rw [ha, hy]) ≪≫ simplicialUndercategoryPointFiberIsoLeftMappingSpace _ _

/-- Restrict a composition simplex to the first endpoint of the edge. -/
def precompositionMap {C : SSet.{u}} (f : ArrowShape.{u} ⟶ C)
    (y : (Δ[0] : SSet.{u}) ⟶ C) :
    CompositionSpace f y ⟶ leftMappingSpace (SSet.yonedaEquiv (sourcePoint ≫ f)) (SSet.yonedaEquiv y) :=
  simplicialUndercategoryFiberRestrict f sourcePoint y ≫ (pointFiberIso _ y).hom

/-- Restrict a composition simplex to the last endpoint of the edge. -/
def terminalComparison {C : SSet.{u}} (f : ArrowShape.{u} ⟶ C)
    (y : (Δ[0] : SSet.{u}) ⟶ C) :
    CompositionSpace f y ⟶ leftMappingSpace (SSet.yonedaEquiv (targetPoint ≫ f)) (SSet.yonedaEquiv y) :=
  simplicialUndercategoryFiberRestrict f targetPoint y ≫ (pointFiberIso _ y).hom

/-- Restriction to the first endpoint is the Kan fibration in the
precomposition model. -/
theorem fibration_precompositionMap {C : SSet.{u}} [C.Quasicategory] (f : ArrowShape.{u} ⟶ C)
    (y : (Δ[0] : SSet.{u}) ⟶ C) : Fibration (precompositionMap f y) := by
  let : Mono sourcePoint.{u} := by
    let : Mono (sourcePoint.{u} ≫ arrowShapeIso.hom) := by
      rw [sourcePoint_arrowShapeIso]
      infer_instance
    exact mono_of_mono _ arrowShapeIso.hom
  let : Fibration (simplicialUndercategoryFiberRestrict f sourcePoint y) :=
    fibration_simplicialUndercategoryFiberRestrict f sourcePoint y
  unfold precompositionMap
  infer_instance

/-- Restriction to the last endpoint is a trivial Kan fibration onto
the original target-to-target left mapping space. -/
theorem trivialKanFibrations_terminalComparison {C : SSet.{u}} [C.Quasicategory]
    (f : ArrowShape.{u} ⟶ C) (y : (Δ[0] : SSet.{u}) ⟶ C) :
    trivialKanFibrations (terminalComparison f y) :=
  trivialKanFibrations.comp_mem _ _
    (trivialKanFibrations_simplicialUndercategoryFiberRestrict f targetPoint isRightAnodyne_targetPoint y)
    (trivialKanFibrations.of_isIso _)

/-- On a test simplicial set, the two endpoint restrictions of a
composition simplex restrict its original join map along the endpoint. -/
theorem compositionSpace_restrict_homEquiv {C U : SSet.{u}} (f : ArrowShape.{u} ⟶ C)
    (y : (Δ[0] : SSet.{u}) ⟶ C) (i : (Δ[0] : SSet.{u}) ⟶ ArrowShape.{u})
    (x : U ⟶ CompositionSpace f y) :
    (simplicialUndercategoryHomEquiv (i ≫ f) U
      (x ≫ simplicialUndercategoryFiberRestrict f i y ≫ pullback.fst _ _)).val =
    simplicialJoinBifunctor.map (i ×ₘ 𝟙 U) ≫
      (simplicialUndercategoryHomEquiv f U (x ≫ pullback.fst _ _)).val := by
  rw [simplicialUndercategoryFiberRestrict, simplicialUndercategoryFiberChange_fst,
    ← Category.assoc x, simplicialUndercategoryHomEquiv_change, Category.comp_id]

/-- The fixed-target composition space is Kan in the original quasicategory. -/
abbrev compositionSpaceKan {C : SSet.{u}} [C.Quasicategory] (f : ArrowShape.{u} ⟶ C)
    (y : (Δ[0] : SSet.{u}) ⟶ C) : KanHomotopyCategory.{u} :=
  ⟨CompositionSpace f y, kanComplex_simplicialUndercategoryFiber f y⟩

private theorem isIso_terminalComparisonClass {C : SSet.{u}} [C.Quasicategory]
    (f : ArrowShape.{u} ⟶ C) (y : (Δ[0] : SSet.{u}) ⟶ C) :
    IsIso (classOf (X := compositionSpaceKan f y)
      (Y := leftMappingKan (SSet.yonedaEquiv (targetPoint ≫ f)) (SSet.yonedaEquiv y))
      (terminalComparison f y)) :=
  (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (by
      simpa only [SSet.rlp_monomorphisms] using trivialKanFibrations_terminalComparison f y))

/-- Precomposition with the supplied arrow in the Kan homotopy category.
The inverse of last-endpoint restriction presents the source of the map,
and first-endpoint restriction gives its value. -/
@[no_expose]
def precompositionClass {C : SSet.{u}} [C.Quasicategory]
    (f : ArrowShape.{u} ⟶ C) (y : (Δ[0] : SSet.{u}) ⟶ C) :
    leftMappingKan (SSet.yonedaEquiv (targetPoint ≫ f)) (SSet.yonedaEquiv y) ⟶
      leftMappingKan (SSet.yonedaEquiv (sourcePoint ≫ f)) (SSet.yonedaEquiv y) :=
  letI := isIso_terminalComparisonClass f y
  inv (classOf (X := compositionSpaceKan f y) (terminalComparison f y)) ≫
    classOf (precompositionMap f y)

/-- The actual last-endpoint comparison identifies the Kan fibration with
precomposition in the Kan homotopy category. -/
@[reassoc]
theorem terminalComparisonClass_precompositionClass {C : SSet.{u}} [C.Quasicategory]
    (f : ArrowShape.{u} ⟶ C) (y : (Δ[0] : SSet.{u}) ⟶ C) :
    classOf (X := compositionSpaceKan f y) (terminalComparison f y) ≫ precompositionClass f y =
      classOf (precompositionMap f y) := by
  let := isIso_terminalComparisonClass f y
  rw [precompositionClass, IsIso.hom_inv_id_assoc]

/-- The vertex in the original source undercategory specified by the supplied
arrow. The source equation identifies literal endpoints. -/
def sliceArrow {C : SSet.{u}} (f g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) : (simplicialUndercategory (sourcePoint ≫ f)) _⦋0⦌ :=
  (simplicialUndercategoryVertexEquiv (sourcePoint ≫ f)).symm ⟨g, h⟩

private theorem sliceArrow_projection {C : SSet.{u}} (f g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) :
    (SSet.const (sliceArrow f g h) : (Δ[0] : SSet.{u}) ⟶ _) ≫
        simplicialUndercategoryProjection (sourcePoint ≫ f) = targetPoint ≫ g := by
  rw [simplicialUndercategoryProjection_homEquiv]
  have he : (simplicialUndercategoryHomEquiv (sourcePoint ≫ f) Δ[0]
      (SSet.const (sliceArrow f g h))).val = g := by
    rw [← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val, sliceArrow,
      Equiv.apply_symm_apply]
  rw [he]

/-- The actual vertex of the strict source mapping space determined by the
supplied comparison arrow and its original target. -/
@[no_expose]
def originalPointStrict {C : SSet.{u}} (f g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) :
    (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber (sourcePoint ≫ f) (targetPoint ≫ g) :=
  pullback.lift (SSet.const (sliceArrow f g h)) (𝟙 _)
    ((sliceArrow_projection f g h).trans (Category.id_comp _).symm)

/-- The point of the source-to-target left mapping space representing the
original arrow \(g\). -/
def originalPoint {C : SSet.{u}} (f g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) :
    (Δ[0] : SSet.{u}) ⟶
      leftMappingSpace (SSet.yonedaEquiv (sourcePoint ≫ f)) (SSet.yonedaEquiv (targetPoint ≫ g)) :=
  originalPointStrict f g h ≫ (pointFiberIso _ _).hom

@[reassoc]
theorem originalPointStrict_fst {C : SSet.{u}} (f g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) :
    originalPointStrict f g h ≫ pullback.fst _ _ = SSet.const (sliceArrow f g h) :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem originalPointStrict_snd {C : SSet.{u}} (f g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) :
    originalPointStrict f g h ≫ pullback.snd _ _ = 𝟙 _ :=
  pullback.lift_snd _ _ _

private def pullbackPostIso {A B P Q : SSet.{u}} (a : A ⟶ P) (b : B ⟶ P) (e : P ≅ Q) :
    pullback a b ≅ pullback (a ≫ e.hom) (b ≫ e.hom) :=
  asIso (pullback.map a b (a ≫ e.hom) (b ≫ e.hom) (𝟙 _) (𝟙 _) e.hom (by simp) (by simp))

private theorem pullbackPostIso_hom_fst {A B P Q : SSet.{u}} (a : A ⟶ P) (b : B ⟶ P) (e : P ≅ Q) :
    (pullbackPostIso a b e).hom ≫ pullback.fst _ _ = pullback.fst a b := by
  rw [pullbackPostIso, asIso_hom, pullback.map, pullback.lift_fst, Category.comp_id]

private abbrev originalRestriction {C : SSet.{u}} (f : ArrowShape.{u} ⟶ C) :
    simplicialUndercategory f ⟶ simplicialUndercategory (sourcePoint ≫ f) :=
  simplicialUndercategoryChange (r := sourcePoint ≫ f) f sourcePoint (𝟙 C) (by simp)

private def strictComparisonIso {C : SSet.{u}} (f g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) :
    pullback (simplicialUndercategoryFiberRestrict f sourcePoint (targetPoint ≫ g))
      (originalPointStrict f g h) ≅ pullback (originalRestriction f)
        (SSet.const (sliceArrow f g h) : (Δ[0] : SSet.{u}) ⟶ _) := by
  let a := simplicialUndercategoryFiberRestrict f sourcePoint (targetPoint ≫ g)
  let b := originalPointStrict f g h
  have h₂ := (isPullback_simplicialUndercategoryFiberRestrict f sourcePoint (targetPoint ≫ g)).flip
  have h₀ := (IsPullback.of_hasPullback a b).paste_horiz h₂
  rw [originalPointStrict_fst] at h₀
  exact h₀.isoPullback

private theorem strictComparisonIso_hom_fst {C : SSet.{u}} (f g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) :
    (strictComparisonIso f g h).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.fst _ _ :=
  IsPullback.isoPullback_hom_fst _

private def sliceComparisonIso {C : SSet.{u}} (f g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) :
    pullback (originalRestriction f) (SSet.const (sliceArrow f g h) : (Δ[0] : SSet.{u}) ⟶ _) ≅
      simplicialUndercategoryFiber (SSet.const (X := Δ[0]) (sliceArrow f f rfl)) (SSet.const (sliceArrow f g h)) := by
  let e := simplicialUndercategoryConeVertexIso f
  have he : e.hom ≫ simplicialUndercategoryProjection (SSet.const (sliceArrow f f rfl)) =
      originalRestriction f := simplicialUndercategoryConeVertexIso_hom_projection f
  let g₀ := (SSet.const (sliceArrow f g h) : (Δ[0] : SSet.{u}) ⟶ _)
  let u := pullback.map (originalRestriction f) g₀
    (simplicialUndercategoryProjection (SSet.const (sliceArrow f f rfl))) g₀
    e.hom (𝟙 _) (𝟙 _) (by simpa only [Category.comp_id] using he.symm) (by simp)
  let : IsIso u := by dsimp [u]; infer_instance
  exact asIso u

private theorem sliceComparisonIso_hom_fst {C : SSet.{u}} (f g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) :
    (sliceComparisonIso f g h).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (simplicialUndercategoryConeVertexIso f).hom := by
  unfold sliceComparisonIso
  rw [asIso_hom, pullback.map, pullback.lift_fst]

/-- The homotopy fiber at the original arrow is computed by the actual
pullback of the Kan fibration modeling precomposition. -/
abbrev PrecompositionFiber {C : SSet.{u}} (f g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) : SSet.{u} :=
  pullback (precompositionMap f (targetPoint ≫ g)) (originalPoint f g h)

/-- **HTT Lemma 5.5.5.12.** The homotopy fiber of precomposition by the
supplied arrow over the supplied comparison arrow is the left mapping
space between the corresponding arrows under their common source. -/
@[no_expose]
def precompositionFiberIso {C : SSet.{u}} (f g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) :
    PrecompositionFiber f g h ≅ leftMappingSpace (sliceArrow f f rfl) (sliceArrow f g h) :=
  (pullbackPostIso (simplicialUndercategoryFiberRestrict f sourcePoint (targetPoint ≫ g))
    (originalPointStrict f g h) (pointFiberIso _ _)).symm ≪≫
      strictComparisonIso f g h ≪≫ sliceComparisonIso f g h ≪≫
        simplicialUndercategoryPointFiberIsoLeftMappingSpace _ _

/-- The comparison takes the original triangle, with the actual fixed
target and specified composite, to the corresponding undercategory probe. -/
theorem precompositionFiberIso_hom_fst {C : SSet.{u}} (f g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) :
    (precompositionFiberIso f g h).hom ≫
      (simplicialUndercategoryPointFiberIsoLeftMappingSpace _ _).inv ≫
      pullback.fst _ _ =
    pullback.fst _ _ ≫ pullback.fst _ _ ≫ (simplicialUndercategoryConeVertexIso f).hom := by
  let e := pullbackPostIso (simplicialUndercategoryFiberRestrict f sourcePoint (targetPoint ≫ g))
    (originalPointStrict f g h) (pointFiberIso _ _)
  have he : e.inv ≫ pullback.fst _ _ = pullback.fst _ _ := by
    rw [Iso.inv_comp_eq]
    exact (pullbackPostIso_hom_fst _ _ _).symm
  dsimp only [precompositionFiberIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [sliceComparisonIso_hom_fst, ← Category.assoc (strictComparisonIso f g h).hom,
    strictComparisonIso_hom_fst]
  simp only [Category.assoc]
  rw [← Category.assoc e.inv, he]
  rfl

/-- The fiber comparison for the original standard-simplex presentations
of a pair of arrows with the same original source. -/
def precompositionFiberIsoOfEdges {C : SSet.{u}} (f g : (Δ[1] : SSet.{u}) ⟶ C)
    (h : stdSimplex.δ (1 : Fin 2) ≫ g = stdSimplex.δ (1 : Fin 2) ≫ f) :
    let h' : sourcePoint ≫ arrowCone g = sourcePoint ≫ arrowCone f := by
      simp only [arrowCone, sourcePoint_arrowShapeIso_assoc, h]
    PrecompositionFiber (arrowCone f) (arrowCone g) h' ≅
      leftMappingSpace (sliceArrow (arrowCone f) (arrowCone f) rfl)
        (sliceArrow (arrowCone f) (arrowCone g) h') :=
  precompositionFiberIso (arrowCone f) (arrowCone g) _


private theorem pointFiberIso_eqToHom {C : SSet.{u}} {a y y' : (Δ[0] : SSet.{u}) ⟶ C}
    (e : y' = y) :
    (pointFiberIso a y').hom ≫ eqToHom (by rw [e]) =
      eqToHom (by rw [e]) ≫ (pointFiberIso a y).hom := by
  subst e
  simp

private theorem eqToHom_fst {C : SSet.{u}} {p : (Δ[0] : SSet.{u}) ⟶ C}
    {y y' : (Δ[0] : SSet.{u}) ⟶ C} (e : y' = y) :
    eqToHom (by rw [e]) ≫ pullback.fst (simplicialUndercategoryProjection p) y =
      pullback.fst (simplicialUndercategoryProjection p) y' := by
  subst e
  simp

/-- Every point of the source mapping space `Map(x, y)` is the point `originalPoint f g h`
of an actual arrow `g : x ⟶ y`. -/
theorem exists_eq_originalPoint {C : SSet.{u}} (f : ArrowShape.{u} ⟶ C)
    (y : (Δ[0] : SSet.{u}) ⟶ C)
    (v : (Δ[0] : SSet.{u}) ⟶
      leftMappingSpace (SSet.yonedaEquiv (sourcePoint ≫ f)) (SSet.yonedaEquiv y)) :
    ∃ (g : ArrowShape.{u} ⟶ C) (h : sourcePoint ≫ g = sourcePoint ≫ f)
      (hy : targetPoint ≫ g = y), v = originalPoint f g h ≫ eqToHom (by rw [hy]) := by
  let w := v ≫ (pointFiberIso (sourcePoint ≫ f) y).inv
  let c := SSet.yonedaEquiv (w ≫ pullback.fst _ _)
  let gh := simplicialUndercategoryVertexEquiv (sourcePoint ≫ f) c
  have hc : SSet.const c = w ≫ pullback.fst _ _ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  have hslice : sliceArrow f gh.1 gh.2 = c := by
    rw [sliceArrow]
    exact (simplicialUndercategoryVertexEquiv (sourcePoint ≫ f)).symm_apply_apply c
  have hy : targetPoint ≫ gh.1 = y := by
    have h₁ : (SSet.const c : (Δ[0] : SSet.{u}) ⟶ _) ≫
        simplicialUndercategoryProjection (sourcePoint ≫ f) = targetPoint ≫ gh.1 := by
      rw [simplicialUndercategoryProjection_homEquiv]
      have he : (simplicialUndercategoryHomEquiv (sourcePoint ≫ f) Δ[0]
          (SSet.const c)).val = gh.1 := by
        rw [← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val]
      rw [he]
    rw [← h₁, hc, Category.assoc, pullback.condition, ← Category.assoc w]
    rw [show (w ≫ pullback.snd _ _ : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
  refine ⟨gh.1, gh.2, hy, ?_⟩
  have hw : w = originalPointStrict f gh.1 gh.2 ≫ eqToHom (by rw [hy]) := by
    apply pullback.hom_ext
    · rw [Category.assoc (originalPointStrict _ _ _), eqToHom_fst hy, originalPointStrict_fst,
        hslice, hc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [originalPoint, Category.assoc, pointFiberIso_eqToHom hy, ← Category.assoc, ← hw]
  simp [w]

end

end HigherToposTheory.UndercategoryMappingFiber
