module

public import HigherToposTheory.Chapter6.SpacesSliceHomotopyGroups
public import HigherToposTheory.Chapter3.LeftFibrationCotensor
import all HigherToposTheory.Chapter3.LeftFibrationCotensor
import all HigherToposTheory.Chapter6.SpacesSliceChart
import HigherToposTheory.Chapter5.AdjointColimitPreservation

/-!
# Sphere evaluation in the Kan model of a slice of spaces

For [HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676),
we take the boundary of the `(n+1)`-simplex with its **last** vertex. The relative
cotensor uses the pullback along the constant-family map, not the absolute power.
-/

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.SpacesSliceMapping

noncomputable section

variable {X Y B K : SSet.{u}}

attribute [local instance] kanQuillenModelCategory

/-- The relative power stays in the strict Kan slice. -/
public theorem cotensor_fibration (p : X ⟶ Y) [Fibration p] (K : SSet.{u}) :
    Fibration (leftFibrationCotensorProjection p K) := by
  exact (fibration_iff _).2 <| (fibrations SSet.{u}).of_isPullback
    (IsPullback.of_hasPullback ((ihom K).map p) (curry (snd K Y)))
    (mem_fibrations ((ihom K).map p))

/-- The strict cotensor adjunction on maps over `Y`. -/
public def relativePowerEquiv (p : X ⟶ Y) (K : SSet.{u}) (b : B ⟶ Y) :
    { f : B ⟶ leftFibrationCotensor p K // f ≫ leftFibrationCotensorProjection p K = b } ≃
      { g : K ⊗ B ⟶ X // g ≫ p = snd K B ≫ b } :=
  cotensorProbeEquiv p K b

/-- Restriction of the universal family at a specified vertex. -/
public def relativeEval (p : X ⟶ Y) (v : K _⦋0⦌) : leftFibrationCotensor p K ⟶ X :=
  lift (SSet.const v) (𝟙 _) ≫
    (relativePowerEquiv p K (leftFibrationCotensorProjection p K) ⟨𝟙 _, Category.id_comp _⟩).val

public theorem relativeEval_over (p : X ⟶ Y) (v : K _⦋0⦌) :
    relativeEval p v ≫ p = leftFibrationCotensorProjection p K := by
  rw [relativeEval, Category.assoc, (relativePowerEquiv p K (leftFibrationCotensorProjection p K)
    ⟨𝟙 _, Category.id_comp _⟩).property, ← Category.assoc,
    CartesianMonoidalCategory.lift_snd, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a family, including families with moving base map. -/
public theorem relativePowerEquiv_eval (p : X ⟶ Y) (v : K _⦋0⦌) (b : B ⟶ Y)
    (g : { g : K ⊗ B ⟶ X // g ≫ p = snd K B ≫ b }) :
    ((relativePowerEquiv p K b).symm g).val ≫ relativeEval p v =
      lift (SSet.const v) (𝟙 B) ≫ g.val := by
  let f := ((relativePowerEquiv p K b).symm g).val
  have he : uncurry (f ≫ cotensorFst p K) = g.val :=
    congrArg Subtype.val ((relativePowerEquiv p K b).apply_symm_apply g)
  change f ≫ lift (SSet.const v) (𝟙 _) ≫ uncurry (𝟙 _ ≫ cotensorFst p K) = _
  rw [Category.id_comp, ← he, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Evaluation in the model of the slice at the vertex used by `sphereEvaluationEdge`. -/
public abbrev sphereEval (p : X ⟶ Y) (n : ℕ) : leftFibrationCotensor p ∂Δ[n + 1] ⟶ X :=
  relativeEval p (boundaryLastVertex n)

section Mapping

open scoped SimplicialUnstraightening
open CategoryTheory.EnrichedCategory
open CartesianMonoidalCategory (toUnit)

set_option backward.isDefEq.respectTransparency false

/-- On the entire simplicial section space, evaluation of a cotensor family
at `v` is postcomposition by the actual map `relativeEval p v`. -/
public theorem relativeEval_sections (p : X ⟶ Y) (v : K _⦋0⦌) (b : B ⟶ Y) :
    lift (SSet.const v) (𝟙 _) ≫ uncurry (leftFibrationCotensorSectionsIso p b K).hom =
      sectionSpacePostcompose _ p (relativeEval p v) (relativeEval_over p v) b := by
  let T := sectionSpace (leftFibrationCotensorProjection p K) b
  apply (sectionSpaceHomEquiv p b T).injective
  apply Subtype.ext
  change (sectionSpaceHomEquiv p b T (lift _ _ ≫
    uncurry (curry (cotensorSectionFamilyEquiv p b K T (𝟙 _))))).val = _
  rw [uncurry_curry, sectionSpaceHomEquiv_comp_parameter, cotensorSectionFamilyEquiv_val,
    ← Category.id_comp (sectionSpacePostcompose _ _ _ _ _), sectionSpaceHomEquiv_comp_postcompose]
  let f := (sectionSpaceHomEquiv (leftFibrationCotensorProjection p K) b T (𝟙 _)).val
  change _ ≫ _ ≫ uncurry (f ≫ cotensorFst p K) =
    f ≫ lift _ _ ≫ uncurry (𝟙 _ ≫ cotensorFst p K)
  rw [Category.id_comp, uncurry_natural_left, ← Category.assoc, ← Category.assoc,
    ← Category.assoc]
  congr 1

/-- The enriched cotensor comparison for arbitrary strict slice mapping objects. -/
public def relativePowerMappingIso (p : X ⟶ Y) (K : SSet.{u}) (b : B ⟶ Y) :
    sliceEnrichedMapping (Over.mk b) (Over.mk (leftFibrationCotensorProjection p K)) ≅
      (ihom K).obj (sliceEnrichedMapping (Over.mk b) (Over.mk p)) :=
  (sliceSimplicialSectionIso (Over.mk b) (Over.mk (leftFibrationCotensorProjection p K))).symm ≪≫
    leftFibrationCotensorSectionsIso p b K ≪≫
    (ihom K).mapIso (sliceSimplicialSectionIso (Over.mk b) (Over.mk p))

private theorem sections_postcompose {A D E : Over Y} (i : D ⟶ E) :
    sectionSpacePostcompose D.hom E.hom i.left i.w A.hom ≫
        (sliceSimplicialSectionIso A E).hom =
      (sliceSimplicialSectionIso A D).hom ≫
        lift (𝟙 _) (toUnit _ ≫ slicePoint i) ≫ eComp SSet.{u} A D E := by
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  change (sectionSpaceHomEquiv E.hom A.hom _ (SSet.yonedaEquiv.symm
    ((sectionSpacePostcompose D.hom E.hom i.left i.w A.hom).app (op n) x))).val =
      lift (sectionSpaceHomEquiv D.hom A.hom _ (SSet.yonedaEquiv.symm x)).val (snd _ _) ≫
        fst _ _ ≫ i.left
  rw [← SSet.yonedaEquiv_symm_comp, sectionSpaceHomEquiv_comp_postcompose,
    CartesianMonoidalCategory.lift_fst_assoc]

/-- The restriction of the enriched comparison is composition in the slice
with the point of last-vertex evaluation (or any other chosen vertex). -/
public theorem relativePowerMappingIso_eval (p : X ⟶ Y) (v : K _⦋0⦌) (b : B ⟶ Y) :
    lift (SSet.const v) (𝟙 _) ≫ uncurry (relativePowerMappingIso p K b).hom =
      lift (𝟙 _) (toUnit _ ≫ slicePoint (Over.homMk (relativeEval p v) (relativeEval_over p v) :
        Over.mk (leftFibrationCotensorProjection p K) ⟶ Over.mk p)) ≫
          eComp SSet.{u} (Over.mk b) (Over.mk (leftFibrationCotensorProjection p K)) (Over.mk p) := by
  apply (cancel_epi (sliceSimplicialSectionIso _ _).hom).1
  refine Eq.trans ?_ (sections_postcompose (A := Over.mk b)
    (Over.homMk (relativeEval p v) (relativeEval_over p v) :
      Over.mk (leftFibrationCotensorProjection p K) ⟶ Over.mk p))
  refine Eq.trans ?_ (congrArg (· ≫ (sliceSimplicialSectionIso (Over.mk b) (Over.mk p)).hom)
    (relativeEval_sections p v b))
  simp only [relativePowerMappingIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [uncurry_natural_left, uncurry_natural_right, Category.assoc (lift _ _) (uncurry _),
    ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

end Mapping

section Chart

open BifibrantSliceNerve KanAmbientComparison

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

attribute [local instance] liftedModelCategory

set_option backward.isDefEq.respectTransparency false

variable [X.KanComplex] [Y.KanComplex] [B.KanComplex]

/-- Coherent nerve of the strict fibrating slice in the universe of `spaces`. -/
public def strictSliceNerve (Y : SSet.{u}) [Y.KanComplex] : SSet.{u+1} :=
  simplicialNerveFunctor.obj (comparisonSource SSet.{u} Y (kanBifibrant Y))

public theorem strictSliceNerve_quasicategory (Y : SSet.{u}) [Y.KanComplex] :
    (strictSliceNerve Y).Quasicategory :=
  @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u+1}
    (comparisonSource SSet.{u} Y (kanBifibrant Y))) _ _
      (fibratingSliceKan kanModelHomAxiom (liftedApex SSet.{u} Y (kanBifibrant Y)))

/-- The actual comparison, without replacing it by a homotopic functor. -/
public def strictSliceComparison (Y : SSet.{u}) [Y.KanComplex] : strictSliceNerve Y ⟶
    simplicialOvercategory (SSet.const (spaces.ofKan (KanCat.of Y)) :
      (Δ[0] : SSet.{u+1}) ⟶ spaces.{u}) :=
  kanOriginalSliceComparison (kanBifibrant Y) (p1_point (kanBifibrant Y))

public theorem strictSliceComparison_equivalence (Y : SSet.{u}) [Y.KanComplex] :
    categoricalEquivalences (strictSliceComparison Y) :=
  kanOriginalSliceComparison_equivalence (kanBifibrant Y) (p1_point (kanBifibrant Y))

theorem apexHom_fibration (p : X ⟶ Y) [Fibration p] :
    Fibration ((DerivedQuillenAdjunction.bifibrantInclusion
      (liftedModelEnrichment.{u,u+1,u} SSet.{u})).forget.map
        (apexHom (kanBifibrant X) (kanBifibrant Y) p)) := by
  rw [apexHom_ι]
  apply (fibration_iff _).2
  change fibrations SSet.{u} ((down SSet.{u}).functor.map ((down SSet.{u}).inverse.map p))
  rw [down_up_arrow]
  exact mem_fibrations p

/-- The strict vertex of a Kan fibration. -/
public def strictVertex (p : X ⟶ Y) [Fibration p] : (strictSliceNerve Y) _⦋0⦌ :=
  (coherentNerveVertexEquiv (comparisonSource SSet.{u} Y (kanBifibrant Y))).symm
    (ofFibration _ (apexHom_fibration p))

public theorem strictSliceComparison_vertex (p : X ⟶ Y) [Fibration p] :
    (strictSliceComparison Y).app (op ⦋0⦌) (strictVertex p) =
      overcategoryVertex (spacesEdge p) := by
  let a := ofFibration _ (apexHom_fibration p)
  have ha : originalArrow a = Over.mk p := by
    change Over.mk ((down SSet.{u}).functor.map
      ((DerivedQuillenAdjunction.bifibrantInclusion
        (liftedModelEnrichment.{u,u+1,u} SSet.{u})).forget.map
          (apexHom (kanBifibrant X) (kanBifibrant Y) p))) = _
    rw [apexHom_ι, down_up_arrow]
  let : (originalArrow a).left.KanComplex := by rw [ha]; exact ‹X.KanComplex›
  exact (comparison_vertex (kanBifibrant Y) a).trans (overcategoryVertex_spacesEdge_congr p ha)

variable (b : B ⟶ Y) (p : X ⟶ Y) [Fibration b] [Fibration p] (e : B ⟶ X) (h : e ≫ p = b)

omit [Fibration b] [Fibration p] in
include h in
theorem apexHom_triangle :
    apexHom (kanBifibrant B) (kanBifibrant X) e ≫ apexHom (kanBifibrant X) (kanBifibrant Y) p =
      apexHom (kanBifibrant B) (kanBifibrant Y) b := by
  rw [← apexHom_comp, h]

/-- Edge of a strict triangle, formed from the enriched Hom point over `Y`. -/
public def strictTriangle : Edge (strictVertex b) (strictVertex p) := by
  let C := comparisonSource SSet.{u} Y (kanBifibrant Y)
  let t := coherentNerveEdgeOfPoint (C := C) (pointOfTriangle (apexHom_fibration b)
    (apexHom_fibration p) _ (apexHom_triangle b p e h))
  refine Edge.mk (SSet.yonedaEquiv t.val) ?_ ?_
  · rw [strictVertex, ← (coherentNerveVertexEquiv C).apply_eq_iff_eq, Equiv.apply_symm_apply,
      ← SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact t.property.1
  · rw [strictVertex, ← (coherentNerveVertexEquiv C).apply_eq_iff_eq, Equiv.apply_symm_apply,
      ← SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact t.property.2

/-- Projecting the comparison forgets the structure arrow and then changes ambient nerve. -/
theorem comparison_forget {v : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u}}
    (hv : apexPoint (kanBifibrant Y) ≫ ambientNerveIso.hom = v) :
    kanOriginalSliceComparison (kanBifibrant Y) hv ≫ simplicialOvercategoryProjection v =
      comparisonInObjectUniverse SSet.{u} Y (kanBifibrant Y) ≫
        leftJoinExtensionsProjection (apexPoint (kanBifibrant Y)) ≫ ambientNerveIso.hom := by
  subst v
  simp only [kanOriginalSliceComparison, eqToHom_refl, Category.comp_id, Category.assoc,
    simplicialOvercategoryPostcomp_projection]
  rw [← simplicialOvercategoryIsoShared_projection, Category.assoc, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 800000 in
/-- The projected triangle is the specified edge of `spaces`, as a simplex and not
just after passage to its homotopy category. -/
public theorem strictTriangle_projection :
    (((strictTriangle b p e h).map (strictSliceComparison Y)).map
      (simplicialOvercategoryProjection _)).edge = (spacesEdge e).edge := by
  let t := coherentNerveEdgeOfPoint (C := comparisonSource SSet.{u} Y (kanBifibrant Y))
    (pointOfTriangle (apexHom_fibration b) (apexHom_fibration p) _ (apexHom_triangle b p e h))
  change (strictSliceComparison Y ≫ simplicialOvercategoryProjection _).app _
    (SSet.yonedaEquiv t.val) = _
  rw [strictSliceComparison, comparison_forget, ← SSet.yonedaEquiv_comp,
    ← Category.assoc _ _ ambientNerveIso.hom, ← Category.assoc _ _ ambientNerveIso.hom]
  have ht := comparison_ofTriangle (apexHom_fibration b) (apexHom_fibration p) _
    (apexHom_triangle b p e h)
  erw [ht, SSet.yonedaEquiv_comp]
  exact ordinaryPointEdge_apexHom_edge (kanBifibrant B) (kanBifibrant X) e

end Chart

attribute [local instance] cotensor_fibration

public theorem cotensor_kan [Y.KanComplex] (p : X ⟶ Y) [Fibration p] (K : SSet.{u}) :
    (leftFibrationCotensor p K).KanComplex :=
  isFibrant_of_fibration (leftFibrationCotensorProjection p K)

attribute [local instance] cotensor_kan

variable [X.KanComplex] [Y.KanComplex] (p : X ⟶ Y) [Fibration p] (n : ℕ)

/-- The edge in the coherent nerve of the strict slice selected by the last vertex. -/
public def strictSphereEdge :
    Edge (strictVertex (leftFibrationCotensorProjection p ∂Δ[n + 1])) (strictVertex p) :=
  strictTriangle _ p (sphereEval p n) (relativeEval_over p (boundaryLastVertex n))

/-- The chosen leg projects to last-vertex evaluation, on the nose. -/
public theorem strictSphereEdge_projection :
    (((strictSphereEdge p n).map (strictSliceComparison Y)).map
      (simplicialOvercategoryProjection _)).edge = (spacesEdge (sphereEval p n)).edge :=
  strictTriangle_projection _ p (sphereEval p n) (relativeEval_over p (boundaryLastVertex n))

/-- Transport a recognized strict cone and its chosen leg to the original simplicial
slice. Both endpoints and the underlying projected simplex are identified exactly. -/
public theorem transportSphereCone
    (q : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u+1}) (∂Δ[n + 1] : SSet.{u+1}) ⟶
      strictSliceNerve Y)
    (hc : simplicialJoinInr _ _ ≫ q = SSet.const (strictVertex p)) (hl : IsLimitDiagram q)
    (he : SSet.yonedaEquiv.symm (strictSphereEdge p n).edge = sphereEvaluationEdge n ≫ q) :
    simplicialJoinInr _ _ ≫ q ≫ strictSliceComparison Y =
        SSet.const (overcategoryVertex (spacesEdge p)) ∧
      IsLimitDiagram (q ≫ strictSliceComparison Y) ∧
      ∃ ev : Edge (overcategoryVertex (spacesEdge (leftFibrationCotensorProjection p ∂Δ[n + 1])))
          (overcategoryVertex (spacesEdge p)),
        SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q ≫ strictSliceComparison Y ∧
        (ev.map (simplicialOvercategoryProjection _)).edge = (spacesEdge (sphereEval p n)).edge := by
  let := strictSliceNerve_quasicategory Y
  let := quasicategory_simplicialOvercategory (SSet.const (spaces.ofKan (KanCat.of Y)) :
    (Δ[0] : SSet.{u+1}) ⟶ spaces.{u})
  refine ⟨by rw [← Category.assoc, hc, SSet.const_comp, strictSliceComparison_vertex],
    (isLimitDiagram_comp_iff_of_categoricalEquivalences (strictSliceComparison_equivalence Y) q).2 hl,
    ?_⟩
  let e := (strictSphereEdge p n).map (strictSliceComparison Y)
  refine ⟨Edge.mk e.edge (e.src_eq.trans (strictSliceComparison_vertex _))
    (e.tgt_eq.trans (strictSliceComparison_vertex _)), ?_, ?_⟩
  · rw [← Category.assoc, ← he, SSet.yonedaEquiv_symm_comp]
    rfl
  · exact strictSphereEdge_projection p n

end

end HigherToposTheory.SpacesSliceMapping
