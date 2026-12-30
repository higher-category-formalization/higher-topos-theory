module

import HigherToposTheory.Chapter6.TruncatedArrowSubcategories
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import HigherToposTheory.Chapter7.ConnectiveSliceTruncatedDescent
import HigherToposTheory.Chapter7.GerbeCohomologyClassification
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects

import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter2.NerveTriangleLifts
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SliceProjectionAdjoint
import HigherToposTheory.Chapter6.SphereEvaluationFunctors
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.ArrowsOverEdge
import HigherToposTheory.Chapter7.BandedGerbeCompatibility
import HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import HigherToposTheory.Foundations.NaturalMonoidStructures
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import all HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import all HigherToposTheory.Chapter7.GerbeCohomologyClassification
import all LeanFormalizations.Quasicategories.CylinderMappingComponents

import all HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence

/-! # Group structure of relative sphere maps

Cotensor comparisons and actual maps of sphere evaluations in an iterated slice.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.ConnectiveSliceTruncatedDescent
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint arrowVertexOfEdge
    boundaryLastVertex componentSubcomplex componentSubcomplexMap componentSubcomplexMap_ι
    componentSubcomplex_kanComplex cylinderMappingFiberComponentsEquiv_mk
    cylinderMappingFiberHomEquiv cylinderMappingFiberVertexEquiv
    cylinderToPrefixPointJoin_zero_comp_std exists_edge_of_homotopyCategory_hom
    factors_componentSubcomplex_iff hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    leftMappingSpace leftMappingSpaceHomEquiv leftMappingSpaceHomEquiv_naturality
    leftMappingSpaceMap leftMappingSpaceMap_comp leftMappingSpaceMap_homEquiv
    leftMappingSpaceMap_id leftMappingSpaceToCylinderFiber
    leftMappingSpaceToCylinderFiber_computation leftMappingSpace_kanComplex
    mem_componentSubcomplex_iff mem_componentSubcomplex_obj_zero rightFibrations)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen MonObj

universe u v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

/-- For any morphism `F : C ⟶ D` between quasicategories preserving finite products on slices
(so `mapHomotopyCategory (pointSliceMap F x)` is monoidal) and preserving a sphere-cotensor limit
cone `q`, the canonical equality `pointSliceMap_cotensorEvaluation` is a monoid isomorphism. -/
private theorem isMonHom_pointSliceMap_cotensorEvaluation {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) {x : C _⦋0⦌} {n : ℕ}
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D)).HomotopyCategory]
    [(SSet.mapHomotopyCategory (pointSliceMap F x)).Monoidal]
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    (hq' : simplicialJoinInr _ _ ≫ q ≫ F = SSet.const (F.app (op ⦋0⦌) x))
    (hlim' : IsLimitDiagram (q ≫ F)) :
    letI := sphereEvaluationGrpObj hq hlim
    letI := sphereEvaluationGrpObj hq' hlim'
    letI := (SSet.mapHomotopyCategory (pointSliceMap F x)).monObjObj
      (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1))))
    IsMonHom (eqToIso (show (SSet.mapHomotopyCategory (pointSliceMap F x)).obj
        (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))) =
        HomotopyCategory.mk (cotensorEvaluation (q ≫ F) hq' (boundaryLastVertex (n + 1))) from
      congrArg HomotopyCategory.mk
        (pointSliceMap_cotensorEvaluation F hq hq' (boundaryLastVertex (n + 1))))).hom := by
  let _ := sphereEvaluationGrpObj hq hlim
  let _ := sphereEvaluationGrpObj hq' hlim'
  exact isMonHom_of_map_fst_mul_snd (SSet.mapHomotopyCategory (pointSliceMap F x))
    (eqToIso (show (SSet.mapHomotopyCategory (pointSliceMap F x)).obj
        (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))) =
        HomotopyCategory.mk (cotensorEvaluation (q ≫ F) hq' (boundaryLastVertex (n + 1))) from
      congrArg HomotopyCategory.mk
        (pointSliceMap_cotensorEvaluation F hq hq' (boundaryLastVertex (n + 1)))))
    (map_mul_cotensorEvaluation F hq hlim hq' hlim' (fst _ _) (snd _ _))

/-- If `F : C ⟶ D` preserves finite limit cones in `C` (and `C` has finite limits), then
`mapHomotopyCategory (pointSliceMap F x)` preserves finite products. -/
private theorem preservesFiniteProducts_pointSliceMap {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory] (hC : IsInfinityTopos.{u, u + 1} C)
    (F : C ⟶ D) (x : C _⦋0⦌)
    (hF : ∀ {K : SSet.{u + 1}} [K.Finite] (r : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ C),
      IsLimitDiagram r → IsLimitDiagram (r ≫ F)) :
    PreservesFiniteProducts (SSet.mapHomotopyCategory (pointSliceMap F x)) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) :
      (Δ[0] : SSet.{u + 1}) ⟶ D)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  refine preservesFiniteProducts_mapHomotopyCategory (pointSliceMap F x) fun A _ d ↦ ?_
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  have : (simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 1})).Finite :=
    finite_rightCone_local (nerve (Discrete A))
  obtain ⟨r, hr, hlim⟩ := hC.connectivityAmbient.exists_isLimitDiagram
    (simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 1}))
    (overcategoryJoinDiagram (SSet.const x) d)
  obtain ⟨q, hq, hqr, hqlim⟩ := exists_limitDiagram_overcategory (SSet.const x) d hr hlim
  exact ⟨q, hq, hqlim, isLimitDiagram_comp_pointSliceMap F x hqlim (fun r' hr' ↦ hF r' hr')⟩

/-- `arrowEndpoint X i` preserves all finite limit cones in `Fun(Δ¹, X)`. -/
private theorem isLimitDiagram_comp_arrowEndpoint {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (i : Fin 2)
    {K : SSet.{u + 1}} [K.Finite]
    (r : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hr : IsLimitDiagram r) :
    IsLimitDiagram (r ≫ arrowEndpoint X i) := by
  have hEx : ∀ v : (Δ[1] : SSet.{u + 1}) _⦋0⦌,
      ∃ c : simplicialLeftCone K ⟶ X,
        simplicialLeftConeDiagram.app K ≫ c =
          (simplicialLeftConeDiagram.app K ≫ r) ≫ evalAtVertex v X ∧
        IsLimitDiagram c := fun v ↦
    hX.connectivityAmbient.exists_isLimitDiagram K ((simplicialLeftConeDiagram.app K ≫ r) ≫ evalAtVertex v X)
  exact (isLimitDiagram_functor_iff r hEx).1 hr (stdSimplex.obj₀Equiv.symm i)

/-! ### Part 4B: `IsMonHom` for the sphere-cotensor pullback map along any edge -/

/-- Helper for `isMonHom_sphereCotensorFactorOverEdge`: transporting `pointSliceMap_cotensorEvaluation`
across an `eqToIso` of slice targets yields a monoid isomorphism. -/
private theorem isMonHom_arrowSlice_cotensorEvaluation {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) {n : ℕ} {y z : Y _⦋0⦌} {e : Edge y z}
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj Y}
    (hQ : simplicialJoinInr _ _ ≫ Q =
      SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e))
    (hQlim : IsLimitDiagram Q)
    {a b : Y _⦋0⦌} (hab : a = b)
    (F : (ihom (Δ[1] : SSet.{u + 1})).obj Y ⟶ Y)
    (hFa : F.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) = a)
    (hqB : simplicialJoinInr _ _ ≫ Q ≫ F = SSet.const b)
    (hlimF : IsLimitDiagram (Q ≫ F))
    (Gmap : BandedGerbeEMAdapter.arrowSlice e ⟶ sliceAt Y b)
    (hGmap : Gmap =
      pointSliceMap F (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) ≫
        (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ Y))
          (hFa.trans hab))).hom) :
    letI : ((ihom (Δ[1] : SSet.{u + 1})).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
    letI hArr : IsInfinityTopos.{u, u + 1} ((ihom (Δ[1] : SSet.{u + 1})).obj Y) :=
      isInfinityTopos_functorSimplicialSet_of_small hY
    letI : (BandedGerbeEMAdapter.arrowSlice e).Quasicategory := quasicategory_simplicialOvercategory _
    letI : (sliceAt Y b).Quasicategory := quasicategory_simplicialOvercategory _
    letI := sliceHomotopyCart hArr (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)
    letI := sliceHomotopyCart hY b
    ∀ [(SSet.mapHomotopyCategory Gmap).Monoidal]
      (heq_cot : (SSet.mapHomotopyCategory Gmap).obj
          (HomotopyCategory.mk (cotensorEvaluation Q hQ (boundaryLastVertex (n + 1)))) =
        HomotopyCategory.mk (cotensorEvaluation (Q ≫ F) hqB (boundaryLastVertex (n + 1)))),
    letI := @sphereEvaluationGrpObj ((ihom (Δ[1] : SSet.{u + 1})).obj Y) _
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) n _ _ hQ hQlim
    letI := @sphereEvaluationGrpObj Y _ b n _ (sliceHomotopyCart hY b) hqB hlimF
    letI := (SSet.mapHomotopyCategory Gmap).monObjObj
      (HomotopyCategory.mk (cotensorEvaluation Q hQ (boundaryLastVertex (n + 1))))
    IsMonHom (eqToIso heq_cot).hom := by
  subst hab; subst hFa
  intro _ heq_cot
  let Arr := (ihom (Δ[1] : SSet.{u + 1})).obj Y
  let : Arr.Quasicategory := functorSimplicialSet_quasicategory _ _
  let hArr : IsInfinityTopos.{u, u + 1} Arr := isInfinityTopos_functorSimplicialSet_of_small hY
  let AS := BandedGerbeEMAdapter.arrowSlice e
  let : AS.Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt Y (F.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.arrowVertexOfEdge e))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hArr (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)
  let := sliceHomotopyCart hY (F.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.arrowVertexOfEdge e))
  let k := boundaryLastVertex (n + 1)
  let M : AS.HomotopyCategory := HomotopyCategory.mk (cotensorEvaluation Q hQ k)
  let := @sphereEvaluationGrpObj Arr _
    (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) n _ _ hQ hQlim
  let := @sphereEvaluationGrpObj Y _
    (F.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)) n _
    (sliceHomotopyCart hY _) hqB hlimF
  let := (SSet.mapHomotopyCategory Gmap).monObjObj M
  refine isMonHom_of_map_fst_mul_snd (SSet.mapHomotopyCategory Gmap) (eqToIso heq_cot) ?_
  have hG_eq : Gmap = pointSliceMap F (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) := by
    rw [hGmap]
    simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
  have hMul := map_mul_cotensorEvaluation F hQ hQlim hqB hlimF (fst M M) (snd M M)
  have hEq' : ∀ (G₁ G₂ : AS ⟶ sliceAt Y
        (F.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)))
      (hG : G₁ = G₂)
      (h₁ : (SSet.mapHomotopyCategory G₁).obj M = HomotopyCategory.mk (cotensorEvaluation (Q ≫ F) hqB k))
      (h₂ : (SSet.mapHomotopyCategory G₂).obj M = HomotopyCategory.mk (cotensorEvaluation (Q ≫ F) hqB k)),
      ((SSet.mapHomotopyCategory G₂).map (fst M M * snd M M) ≫ eqToHom h₂ =
        ((SSet.mapHomotopyCategory G₂).map (fst M M) ≫ eqToHom h₂) *
          ((SSet.mapHomotopyCategory G₂).map (snd M M) ≫ eqToHom h₂)) →
      ((SSet.mapHomotopyCategory G₁).map (fst M M * snd M M) ≫ eqToHom h₁ =
        ((SSet.mapHomotopyCategory G₁).map (fst M M) ≫ eqToHom h₁) *
          ((SSet.mapHomotopyCategory G₁).map (snd M M) ≫ eqToHom h₁)) := by
    intro G₁ G₂ hG h₁ h₂ h
    subst hG
    exact h
  exact hEq' Gmap (pointSliceMap F (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)) hG_eq
    heq_cot (congrArg HomotopyCategory.mk (pointSliceMap_cotensorEvaluation F hQ hqB k)) hMul

/-- Helper: the identity morphism on `G (F X)` is a monoid homomorphism between the composite
monoidal functor structure `(F ⋙ G).monObjObj X` and the iterated structure
`G.monObjObj (F.monObjObj X)` for any two lax monoidal functors `F` and `G`. -/
private theorem isMonHom_id_compMonoidal {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    (F : C ⥤ D) (G : D ⥤ E) [F.LaxMonoidal] [G.LaxMonoidal]
    (X : C) [MonObj X] :
    letI : MonObj (F.obj X) := F.monObjObj X
    @IsMonHom E _ _ ((F ⋙ G).obj X) (G.obj (F.obj X))
      ((F ⋙ G).monObjObj X) (G.monObjObj (F.obj X)) (𝟙 _) := by
  let : MonObj (F.obj X) := F.monObjObj X
  let mFG : MonObj ((F ⋙ G).obj X) := (F ⋙ G).monObjObj X
  let mGF : MonObj (G.obj (F.obj X)) := G.monObjObj (F.obj X)
  refine @IsMonHom.mk E _ _ _ _ mFG mGF (𝟙 _) ?_ ?_
  · change (Functor.LaxMonoidal.ε (F ⋙ G) ≫ G.map (F.map η[X])) ≫ 𝟙 _ =
      Functor.LaxMonoidal.ε G ≫ G.map (Functor.LaxMonoidal.ε F ≫ F.map η[X])
    rw [Category.comp_id, Functor.LaxMonoidal.comp_ε, G.map_comp, Category.assoc]
  · change (Functor.LaxMonoidal.μ (F ⋙ G) X X ≫ G.map (F.map μ[X])) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ Functor.LaxMonoidal.μ G (F.obj X) (F.obj X) ≫
        G.map (Functor.LaxMonoidal.μ F X X ≫ F.map μ[X])
    rw [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp,
      Functor.LaxMonoidal.comp_μ, G.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem sphereCotensorFactorOverEdge_eq_natTrans {Y : SSet.{u + 1}} [Y.Quasicategory]
    {n : ℕ} {y z : Y _⦋0⦌} {e : Edge y z}
    (P : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj Y}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)) :
    letI : (sliceAt Y y).Quasicategory := quasicategory_simplicialOvercategory _
    letI : (sliceAt Y z).Quasicategory := quasicategory_simplicialOvercategory _
    let k := boundaryLastVertex (n + 1)
    (eqToIso (congrArg HomotopyCategory.mk
        (BandedGerbeEMAdapter.arrowSliceZero_cotensorEvaluation hQ k))).inv ≫
      P.factorOverEdge (homMk (BandedGerbeEMAdapter.arrowSliceEdge e (cotensorEvaluation Q hQ k))) ≫
      (SSet.mapHomotopyCategory P.functor).map
        (eqToIso (congrArg HomotopyCategory.mk
          (BandedGerbeEMAdapter.arrowSliceOne_cotensorEvaluation hQ k))).hom =
    P.factorOverEdge (homMk (sphereCotensorOverEdge (n := n + 1) (e := e) hQ k)) := by
  let : (sliceAt Y y).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt Y z).Quasicategory := quasicategory_simplicialOvercategory _
  let k := boundaryLastVertex (n + 1)
  let v1 := cotensorEvaluation (Q ≫ arrowEndpoint Y 1)
    (sphereCotensorArrowCone_base_one (n := n + 1) (e := e) hQ) k
  apply ((ArrowsOver.bijective_comp (P.overEdge v1) (P.isCartesianEdge_overEdge v1)
    (ArrowsOver.ofSource_app_toInterval e _ _)).comp
    (ArrowsOver.bijective_map_ofSource _ _)).1
  dsimp only [Function.comp_apply]
  rw [homotopyCategoryMap_comp, homotopyCategoryMap_comp, Category.assoc, Category.assoc,
    P.factorOverEdge_spec]
  have hNatEq {v₁ v₂ : (sliceAt Y z) _⦋0⦌} (hv : v₁ = v₂) :
      homotopyCategoryMap (ArrowsOver.ofSource e)
          ((SSet.mapHomotopyCategory P.functor).map (eqToHom (congrArg HomotopyCategory.mk hv))) ≫
        homMk (P.overEdge v₂) =
      homMk (P.overEdge v₁) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget e) (eqToHom (congrArg HomotopyCategory.mk hv)) := by
    subst hv
    rw [eqToHom_refl, (SSet.mapHomotopyCategory P.functor).map_id, homotopyCategoryMap_id_law,
      Category.comp_id]
    change (SSet.mapHomotopyCategory (ArrowsOver.ofSource e)).map (𝟙 _) ≫ _ = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  dsimp only [eqToIso.hom]
  rw [hNatEq (BandedGerbeEMAdapter.arrowSliceOne_cotensorEvaluation hQ k),
    ← Category.assoc (homotopyCategoryMap (ArrowsOver.ofSource e) (P.factorOverEdge _)),
    P.factorOverEdge_spec]
  have hEdgeEq : ∀ {a₁ a₂ : (sliceAt Y y) _⦋0⦌} {b₁ b₂ : (sliceAt Y z) _⦋0⦌}
      (ha : a₁ = a₂) (hb : b₁ = b₂)
      (f₁ : Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) a₁) ((ArrowsOver.ofTarget e).app (op ⦋0⦌) b₁))
      (f₂ : Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) a₂) ((ArrowsOver.ofTarget e).app (op ⦋0⦌) b₂)),
      f₁.edge = f₂.edge →
      homotopyCategoryMap (ArrowsOver.ofSource e) (eqToHom (congrArg HomotopyCategory.mk ha.symm)) ≫
        homMk f₁ ≫
        homotopyCategoryMap (ArrowsOver.ofTarget e) (eqToHom (congrArg HomotopyCategory.mk hb)) =
      homMk f₂ := by
    intro a₁ a₂ b₁ b₂ ha hb f₁ f₂ hf
    subst ha hb
    simp only [eqToHom_refl, homotopyCategoryMap_id_law, Category.id_comp, Category.comp_id,
      Edge.ext hf]
  exact hEdgeEq (BandedGerbeEMAdapter.arrowSliceZero_cotensorEvaluation hQ k)
    (BandedGerbeEMAdapter.arrowSliceOne_cotensorEvaluation hQ k)
    (BandedGerbeEMAdapter.arrowSliceEdge e (cotensorEvaluation Q hQ k))
    (sphereCotensorOverEdge hQ k)
    (BandedGerbeEMAdapter.arrowSliceEdge_cotensorEvaluation hQ k)

private theorem preservesFiniteProducts_arrowSliceZero {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) {y z : Y _⦋0⦌} (e : Edge y z) :
    PreservesFiniteProducts (SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceZero e)) := by
  let Arr := (ihom (Δ[1] : SSet.{u + 1})).obj Y
  let : Arr.Quasicategory := functorSimplicialSet_quasicategory _ _
  let hArr : IsInfinityTopos.{u, u + 1} Arr :=
    isInfinityTopos_functorSimplicialSet_of_small hY
  have : PreservesFiniteProducts
      (SSet.mapHomotopyCategory (pointSliceMap (arrowEndpoint Y 0)
        (LeanFormalizations.Quasicategories.arrowVertexOfEdge e))) :=
    preservesFiniteProducts_pointSliceMap hArr (arrowEndpoint Y 0)
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)
      (fun r hr ↦ isLimitDiagram_comp_arrowEndpoint hY 0 r hr)
  have hIso : IsIso (eqToIso (congrArg (fun v ↦
      simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ Y))
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e))).hom := inferInstance
  have : (SSet.mapHomotopyCategory (eqToIso (congrArg (fun v ↦
      simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ Y))
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e))).hom).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _).isEquivalence_mapHomotopyCategory
  change PreservesFiniteProducts (SSet.mapHomotopyCategory
    (pointSliceMap (arrowEndpoint Y 0)
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) ≫ _))
  rw [show SSet.mapHomotopyCategory
      (pointSliceMap (arrowEndpoint Y 0)
        (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) ≫ _) =
      SSet.mapHomotopyCategory (pointSliceMap (arrowEndpoint Y 0)
        (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)) ⋙
        SSet.mapHomotopyCategory _ from
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)]
  exact Limits.comp_preservesFiniteProducts _ _

private theorem preservesFiniteProducts_arrowSliceOne {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) {y z : Y _⦋0⦌} (e : Edge y z) :
    PreservesFiniteProducts (SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceOne e)) := by
  let Arr := (ihom (Δ[1] : SSet.{u + 1})).obj Y
  let : Arr.Quasicategory := functorSimplicialSet_quasicategory _ _
  let hArr : IsInfinityTopos.{u, u + 1} Arr :=
    isInfinityTopos_functorSimplicialSet_of_small hY
  have : PreservesFiniteProducts
      (SSet.mapHomotopyCategory (pointSliceMap (arrowEndpoint Y 1)
        (LeanFormalizations.Quasicategories.arrowVertexOfEdge e))) :=
    preservesFiniteProducts_pointSliceMap hArr (arrowEndpoint Y 1)
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)
      (fun r hr ↦ isLimitDiagram_comp_arrowEndpoint hY 1 r hr)
  have hIso : IsIso (eqToIso (congrArg (fun v ↦
      simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ Y))
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e))).hom := inferInstance
  have : (SSet.mapHomotopyCategory (eqToIso (congrArg (fun v ↦
      simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ Y))
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e))).hom).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _).isEquivalence_mapHomotopyCategory
  change PreservesFiniteProducts (SSet.mapHomotopyCategory
    (pointSliceMap (arrowEndpoint Y 1)
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) ≫ _))
  rw [show SSet.mapHomotopyCategory
      (pointSliceMap (arrowEndpoint Y 1)
        (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) ≫ _) =
      SSet.mapHomotopyCategory (pointSliceMap (arrowEndpoint Y 1)
        (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)) ⋙
        SSet.mapHomotopyCategory _ from
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)]
  exact Limits.comp_preservesFiniteProducts _ _

set_option backward.isDefEq.respectTransparency false in
private def arrowSlicePullbackNatTrans {Y : SSet.{u + 1}} [Y.Quasicategory]
    {y z : Y _⦋0⦌} {e : Edge y z}
    (P : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm e.edge)) :
    letI : (BandedGerbeEMAdapter.arrowSlice e).Quasicategory := quasicategory_simplicialOvercategory _
    letI : (sliceAt Y y).Quasicategory := quasicategory_simplicialOvercategory _
    letI : (sliceAt Y z).Quasicategory := quasicategory_simplicialOvercategory _
    SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceZero e) ⟶
      SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceOne e) ⋙
        SSet.mapHomotopyCategory P.functor :=
  letI : (BandedGerbeEMAdapter.arrowSlice e).Quasicategory := quasicategory_simplicialOvercategory _
  letI : (sliceAt Y y).Quasicategory := quasicategory_simplicialOvercategory _
  letI : (sliceAt Y z).Quasicategory := quasicategory_simplicialOvercategory _
  { app := fun X ↦
      P.factorOverEdge (homMk (BandedGerbeEMAdapter.arrowSliceEdge e
        (HomotopyCategory.objEquiv X)))
    naturality := fun X₁ X₂ f ↦ by
      induction X₁ using HomotopyCategory.rec with | mk a => ?_
      induction X₂ using HomotopyCategory.rec with | mk b => ?_
      obtain ⟨σ, rfl⟩ : ∃ σ : Edge a b, homMk σ = f := exists_edge_of_homotopyCategory_hom f
      apply ((ArrowsOver.bijective_comp (P.overEdge ((BandedGerbeEMAdapter.arrowSliceOne e).app (op ⦋0⦌) b))
        (P.isCartesianEdge_overEdge _) (ArrowsOver.ofSource_app_toInterval e _ _)).comp
        (ArrowsOver.bijective_map_ofSource _ _)).1
      change homotopyCategoryMap (ArrowsOver.ofSource e)
          ((SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceZero e)).map (homMk σ) ≫
            P.factorOverEdge (homMk (BandedGerbeEMAdapter.arrowSliceEdge e b))) ≫
          homMk (P.overEdge ((BandedGerbeEMAdapter.arrowSliceOne e).app (op ⦋0⦌) b)) =
        homotopyCategoryMap (ArrowsOver.ofSource e)
          (P.factorOverEdge (homMk (BandedGerbeEMAdapter.arrowSliceEdge e a)) ≫
            (SSet.mapHomotopyCategory P.functor).map
              ((SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceOne e)).map (homMk σ))) ≫
          homMk (P.overEdge ((BandedGerbeEMAdapter.arrowSliceOne e).app (op ⦋0⦌) b))
      rw [homotopyCategoryMap_comp, homotopyCategoryMap_comp, Category.assoc, Category.assoc,
        P.factorOverEdge_spec]
      change homotopyCategoryMap (ArrowsOver.ofSource e)
          (homMk (σ.map (BandedGerbeEMAdapter.arrowSliceZero e))) ≫
          homMk (BandedGerbeEMAdapter.arrowSliceEdge e b) =
        homotopyCategoryMap (ArrowsOver.ofSource e)
          (P.factorOverEdge (homMk (BandedGerbeEMAdapter.arrowSliceEdge e a))) ≫
          homotopyCategoryMap (ArrowsOver.ofSource e)
            (homMk ((σ.map (BandedGerbeEMAdapter.arrowSliceOne e)).map P.functor)) ≫
          homMk (P.overEdge _)
      rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk,
        ← P.homMk_overEdge_naturality (σ.map (BandedGerbeEMAdapter.arrowSliceOne e)),
        ← Category.assoc, P.factorOverEdge_spec]
      exact (BandedGerbeEMAdapter.arrowSliceEdge_naturality e σ).symm }

private theorem isMonHom_of_eq {C : Type*} [Category C] [MonoidalCategory C]
    {X Y : C} [MonObj X] [MonObj Y] {f g : X ⟶ Y} (h : f = g) (hf : IsMonHom f) :
    IsMonHom g := by
  subst h; exact hf

set_option maxHeartbeats 400000 in
/-- For any edge `e : Edge y z` in an `∞`-topos `Y`, any slice pullback `P` along `e`, and any
pointwise sphere-cotensor arrow cone `Q` over `e` in degree `n + 1`, the induced morphism
`P.factorOverEdge (homMk (sphereCotensorOverEdge hQ (boundaryLastVertex (n + 1))))` is a monoid
homomorphism in `h(Y_{/y})`. -/
private theorem isMonHom_sphereCotensorFactorOverEdge {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) {n : ℕ} {y z : Y _⦋0⦌} {e : Edge y z}
    (P : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj Y}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e))
    (hQlim : IsLimitDiagram Q)
    (hlim₀ : IsLimitDiagram (Q ≫ arrowEndpoint Y 0))
    (hlim₁ : IsLimitDiagram (Q ≫ arrowEndpoint Y 1)) :
    letI := sliceHomotopyCart hY y
    letI := sliceHomotopyCart hY z
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hY P
    letI : (SSet.mapHomotopyCategory P.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI := @sphereEvaluationGrpObj Y _ y n _ (sliceHomotopyCart hY y)
      (sphereCotensorArrowCone_base_zero (n := n + 1) (e := e) hQ) hlim₀
    letI := @sphereEvaluationGrpObj Y _ z n _ (sliceHomotopyCart hY z)
      (sphereCotensorArrowCone_base_one (n := n + 1) (e := e) hQ) hlim₁
    letI : MonObj (HomotopyCategory.mk (P.functor.app (op ⦋0⦌)
        (cotensorEvaluation (Q ≫ arrowEndpoint Y 1)
          (sphereCotensorArrowCone_base_one (n := n + 1) (e := e) hQ)
          (boundaryLastVertex (n + 1))))) :=
      (SSet.mapHomotopyCategory P.functor).monObjObj
        (HomotopyCategory.mk (cotensorEvaluation (Q ≫ arrowEndpoint Y 1)
          (sphereCotensorArrowCone_base_one (n := n + 1) (e := e) hQ)
          (boundaryLastVertex (n + 1))))
    IsMonHom (P.factorOverEdge
      (homMk (sphereCotensorOverEdge (n := n + 1) (e := e) hQ (boundaryLastVertex (n + 1))))) := by
  let Arr := (ihom (Δ[1] : SSet.{u + 1})).obj Y
  let : Arr.Quasicategory := functorSimplicialSet_quasicategory _ _
  let hArr : IsInfinityTopos.{u, u + 1} Arr :=
    isInfinityTopos_functorSimplicialSet_of_small hY
  let AS := BandedGerbeEMAdapter.arrowSlice e
  let : AS.Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt Y y).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt Y z).Quasicategory := quasicategory_simplicialOvercategory _
  let : CartesianMonoidalCategory AS.HomotopyCategory :=
    sliceHomotopyCart hArr (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)
  let := sliceHomotopyCart hY y
  let := sliceHomotopyCart hY z
  have : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hY P
  let : (SSet.mapHomotopyCategory P.functor).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  have : PreservesFiniteProducts (SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceZero e)) :=
    preservesFiniteProducts_arrowSliceZero hY e
  have : PreservesFiniteProducts (SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceOne e)) :=
    preservesFiniteProducts_arrowSliceOne hY e
  let : (SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceZero e)).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceOne e)).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let ηP := arrowSlicePullbackNatTrans P
  let k := boundaryLastVertex (n + 1)
  let M : AS.HomotopyCategory := HomotopyCategory.mk (cotensorEvaluation Q hQ k)
  let := @sphereEvaluationGrpObj Arr _
    (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) n _ _ hQ hQlim
  let := @sphereEvaluationGrpObj Y _ y n _ (sliceHomotopyCart hY y)
    (sphereCotensorArrowCone_base_zero (n := n + 1) (e := e) hQ) hlim₀
  let := @sphereEvaluationGrpObj Y _ z n _ (sliceHomotopyCart hY z)
    (sphereCotensorArrowCone_base_one (n := n + 1) (e := e) hQ) hlim₁
  have hηM : @IsMonHom _ _ _
      ((SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceZero e)).obj M)
      ((SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceOne e) ⋙
        SSet.mapHomotopyCategory P.functor).obj M)
      ((SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceZero e)).monObjObj M)
      ((SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceOne e) ⋙
        SSet.mapHomotopyCategory P.functor).monObjObj M)
      (ηP.app M) :=
    isMonHom_natTrans_app ηP M
  -- Identify `arrowSliceZero e` and `arrowSliceOne e` on `M` with `cotensorEvaluation Q₀, Q₁` as `MonObj`s.
  have hε₀ :
      letI := (SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceZero e)).monObjObj M
      IsMonHom (eqToIso (show (SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceZero e)).obj M =
          HomotopyCategory.mk (cotensorEvaluation (Q ≫ arrowEndpoint Y 0)
            (sphereCotensorArrowCone_base_zero (n := n + 1) (e := e) hQ) k) from
        congrArg HomotopyCategory.mk
          (BandedGerbeEMAdapter.arrowSliceZero_cotensorEvaluation hQ k))).hom :=
    isMonHom_arrowSlice_cotensorEvaluation hY hQ hQlim
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e)
      (arrowEndpoint Y 0) rfl
      (sphereCotensorArrowCone_base_zero (n := n + 1) (e := e) hQ) hlim₀
      (BandedGerbeEMAdapter.arrowSliceZero e) rfl
      (congrArg HomotopyCategory.mk (BandedGerbeEMAdapter.arrowSliceZero_cotensorEvaluation hQ k))
  have hε₁ :
      letI := (SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceOne e)).monObjObj M
      IsMonHom (eqToIso (show (SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceOne e)).obj M =
          HomotopyCategory.mk (cotensorEvaluation (Q ≫ arrowEndpoint Y 1)
            (sphereCotensorArrowCone_base_one (n := n + 1) (e := e) hQ) k) from
        congrArg HomotopyCategory.mk
          (BandedGerbeEMAdapter.arrowSliceOne_cotensorEvaluation hQ k))).hom :=
    isMonHom_arrowSlice_cotensorEvaluation hY hQ hQlim
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e)
      (arrowEndpoint Y 1) rfl
      (sphereCotensorArrowCone_base_one (n := n + 1) (e := e) hQ) hlim₁
      (BandedGerbeEMAdapter.arrowSliceOne e) rfl
      (congrArg HomotopyCategory.mk (BandedGerbeEMAdapter.arrowSliceOne_cotensorEvaluation hQ k))
  -- Transport `ηP.app M` along `ε₀.inv` and `P.functor.map ε₁.hom`.
  have hComp :
      (eqToIso (congrArg HomotopyCategory.mk
          (BandedGerbeEMAdapter.arrowSliceZero_cotensorEvaluation hQ k))).inv ≫
        ηP.app M ≫
        (SSet.mapHomotopyCategory P.functor).map
          (eqToIso (congrArg HomotopyCategory.mk
            (BandedGerbeEMAdapter.arrowSliceOne_cotensorEvaluation hQ k))).hom =
      P.factorOverEdge (homMk (sphereCotensorOverEdge (n := n + 1) (e := e) hQ k)) :=
    sphereCotensorFactorOverEdge_eq_natTrans P hQ
  let m0 := (SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceZero e)).monObjObj M
  let m1 := (SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceOne e)).monObjObj M
  let mQ0 : MonObj (HomotopyCategory.mk (cotensorEvaluation (Q ≫ arrowEndpoint Y 0)
      (sphereCotensorArrowCone_base_zero (n := n + 1) (e := e) hQ) k)) :=
    (@sphereEvaluationGrpObj Y _ y n _ (sliceHomotopyCart hY y)
      (sphereCotensorArrowCone_base_zero (n := n + 1) (e := e) hQ) hlim₀).toMonObj
  let mQ1 : MonObj (HomotopyCategory.mk (cotensorEvaluation (Q ≫ arrowEndpoint Y 1)
      (sphereCotensorArrowCone_base_one (n := n + 1) (e := e) hQ) k)) :=
    (@sphereEvaluationGrpObj Y _ z n _ (sliceHomotopyCart hY z)
      (sphereCotensorArrowCone_base_one (n := n + 1) (e := e) hQ) hlim₁).toMonObj
  let mPQ1 : MonObj ((SSet.mapHomotopyCategory P.functor).obj (HomotopyCategory.mk
      (cotensorEvaluation (Q ≫ arrowEndpoint Y 1)
        (sphereCotensorArrowCone_base_one (n := n + 1) (e := e) hQ) k))) :=
    @Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory P.functor) _ _ mQ1
  let mP1 : MonObj ((SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceOne e) ⋙
      SSet.mapHomotopyCategory P.functor).obj M) :=
    (SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceOne e) ⋙
      SSet.mapHomotopyCategory P.functor).monObjObj M
  let mP1' : MonObj ((SSet.mapHomotopyCategory P.functor).obj
      ((SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceOne e)).obj M)) :=
    (SSet.mapHomotopyCategory P.functor).monObjObj
      ((SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceOne e)).obj M)
  have hInv₀ : @IsMonHom _ _ _
      (HomotopyCategory.mk (cotensorEvaluation (Q ≫ arrowEndpoint Y 0)
        (sphereCotensorArrowCone_base_zero (n := n + 1) (e := e) hQ) k))
      ((SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceZero e)).obj M) mQ0 m0
      (eqToIso (congrArg HomotopyCategory.mk
        (BandedGerbeEMAdapter.arrowSliceZero_cotensorEvaluation hQ k))).inv :=
    @isMonHom_inv_of_iso _ _ _ _ _ m0 mQ0 _ hε₀
  have hMap₁ : @IsMonHom _ _ _
      ((SSet.mapHomotopyCategory P.functor).obj
        ((SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceOne e)).obj M))
      ((SSet.mapHomotopyCategory P.functor).obj (HomotopyCategory.mk
        (cotensorEvaluation (Q ≫ arrowEndpoint Y 1)
          (sphereCotensorArrowCone_base_one (n := n + 1) (e := e) hQ) k)))
      mP1' mPQ1
      ((SSet.mapHomotopyCategory P.functor).map
        (eqToIso (congrArg HomotopyCategory.mk
          (BandedGerbeEMAdapter.arrowSliceOne_cotensorEvaluation hQ k))).hom) :=
    @Functor.map.instIsMonHom _ _ _ _ _ _ (SSet.mapHomotopyCategory P.functor) _ _ _ m1 mQ1 _ hε₁
  have hIdP : @IsMonHom _ _ _
      ((SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceOne e) ⋙
        SSet.mapHomotopyCategory P.functor).obj M)
      ((SSet.mapHomotopyCategory P.functor).obj
        ((SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceOne e)).obj M))
      mP1 mP1' (𝟙 _) :=
    isMonHom_id_compMonoidal
      (SSet.mapHomotopyCategory (BandedGerbeEMAdapter.arrowSliceOne e))
      (SSet.mapHomotopyCategory P.functor) M
  have h12 : @IsMonHom _ _ _ _ _ m0 mP1' (ηP.app M) := by
    have := @isMonHom_comp' _ _ _ _ _ _ m0 mP1 mP1' (ηP.app M) (𝟙 _) hηM hIdP
    rwa [Category.comp_id] at this
  have hFinal : @IsMonHom _ _ _ _ _ mQ0 mPQ1 _ :=
    @isMonHom_comp' _ _ _ _ _ _ mQ0 m0 mPQ1 _ _ hInv₀
      (@isMonHom_comp' _ _ _ _ _ _ m0 mP1' mPQ1 _ _ h12 hMap₁)
  exact @isMonHom_of_eq _ _ _ _ _ mQ0 mPQ1 _ _ hComp hFinal


end

end HigherToposTheory.RelativeBandFunctor
