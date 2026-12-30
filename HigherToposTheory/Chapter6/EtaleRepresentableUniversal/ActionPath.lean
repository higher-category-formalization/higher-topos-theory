module

import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionSquareHelpers
import all HigherToposTheory.Chapter5.EnrichedNerveAdjunction
import HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.EtaleSliceData
import all HigherToposTheory.Chapter5.UndercategoryTriangles
import all HigherToposTheory.Chapter5.UndercategoryHomFibers
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.CoherentNerveTriangles
import all HigherToposTheory.Chapter5.UndercategoryMappingFiber
import LeanFormalizations.Quasicategories.MappingSpaceTransport

section
/-!
# The fixed-edge path in the representable étale action square

Private check for HTT Remark 6.3.5.26 (p. 630), following the contributor’s
representable pullback argument. The unit is applied on the opposite of LTop,
so the transported point lies under the source of the reversed edge.
-/
open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.UndercategoryMappingFiber
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SiteSheaves (uliftEdge)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal
noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem changeVertex26 {C D : SSet.{u}} {x y : C _⦋0⦌} (m : C.Edge x y)
    (F : C ⟶ D) {r : Δ[0] ⟶ D} (h : 𝟙 _ ≫ SSet.const x ≫ F = r)
    (hr : sourcePoint ≫ arrowCone (SSet.yonedaEquiv.symm m.edge ≫ F) = r) :
    (simplicialUndercategoryChange _ (𝟙 _) F h).app (op ⦋0⦌) (undercategoryVertex m) =
      (simplicialUndercategoryVertexEquiv r).symm
        ⟨arrowCone (SSet.yonedaEquiv.symm m.edge ≫ F), hr⟩ := by
  apply (simplicialUndercategoryVertexEquiv r).injective
  apply Subtype.ext
  rw [Equiv.apply_symm_apply, simplicialUndercategoryVertexEquiv_apply_val,
    ← SSet.yonedaEquiv_symm_comp,
    simplicialUndercategoryHomEquiv_change, ← simplicialUndercategoryVertexEquiv_apply_val,
    undercategoryVertex, Equiv.apply_symm_apply]
  rw [show simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ from
    simplicialJoinBifunctor.map_id _]
  simp [arrowCone]

private theorem changePoint26 {C D : SSet.{u}} {p : Δ[0] ⟶ C} {r : Δ[0] ⟶ D}
    (F : C ⟶ D) (h : 𝟙 _ ≫ p ≫ F = r)
    {x y : (simplicialUndercategory p) _⦋0⦌}
    (s : Δ[0] ⟶ leftMappingSpace x y) :
    let s' := s ≫ leftMappingSpaceMap (simplicialUndercategoryChange _ (𝟙 _) F h) x y
    leftMappingSpaceTriangle s' = leftMappingSpaceTriangle s ≫ F ∧
      leftMappingSpaceEdge s' ≫ simplicialUndercategoryProjection r =
        (leftMappingSpaceEdge s ≫ simplicialUndercategoryProjection p) ≫ F := by
  intro s'
  have he : leftMappingSpaceEdge s' =
      leftMappingSpaceEdge s ≫ simplicialUndercategoryChange _ (𝟙 _) F h := by
    unfold s' leftMappingSpaceEdge
    rw [leftMappingSpaceMap_homEquiv, Category.assoc]
  constructor
  · unfold leftMappingSpaceTriangle
    rw [he, simplicialUndercategoryHomEquiv_change, Category.assoc]
    rw [show simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ 𝟙 (Δ[1] : SSet.{u})) = 𝟙 _ from
      simplicialJoinBifunctor.map_id _, Category.id_comp]
  · rw [he, Category.assoc, simplicialUndercategoryChange_projection, Category.assoc]

private theorem trianglePath26 {A B : SmallSimplicialCategory.{u}}
    (G : cosimplicialThickening.obj ⦋2⦌ ⟶ A) (F : A ⟶ B)
    {a c : A} {a' c' : B} (ha : G.obj ⟨⟨0⟩⟩ = a) (hc : G.obj ⟨⟨2⟩⟩ = c)
    (ha' : F.obj a = a') (hc' : F.obj c = c') :
    triangleHomotopy (G ≫ F) ((congrArg F.obj ha).trans ha')
      ((congrArg F.obj hc).trans hc') =
        triangleHomotopy G ha hc ≫ RightMappingComparison.homMap F ha' hc' := by
  subst a c a' c'
  simp only [triangleHomotopy, RightMappingComparison.homMap, eqToHom_refl,
    Category.comp_id, Category.assoc]
  rfl

private theorem liftEdge26 {Z : SSet.{u + 1}} {x y : Z _⦋0⦌} (m : Z.Edge x y) :
    liftSimplex (SSet.yonedaEquiv.symm m.edge) = SSet.yonedaEquiv.symm (uliftEdge m).edge := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change ULift.up (SSet.yonedaEquiv (SSet.yonedaEquiv.symm m.edge)) = ULift.up m.edge
  rw [Equiv.apply_symm_apply]

local notation "N" => simplicialNerveFunctor
local notation "RS" => realizationSingularCategory
local notation "η" => realizationSingularNerveUnit
local notation "ι₂" => SSet.opFunctorCompOpFunctorIso

private def unitOp26 (C : SSet.{u}) : C ⟶ ((N).obj (RS C.op)).op :=
  ((ι₂).app C).inv ≫ SSet.opFunctor.map (η C.op)

/-- Reversing the transported simplex cancels the first reversal in every dimension. -/
private theorem reverse26 {A C : SSet.{u}} (ψ : A ⟶ C.op) (φ : A.op ⟶ C)
    (h : SSet.opFunctor.map ψ = φ ≫ ((ι₂).app C).inv)
    {n : ℕ} (d : Δ[n] ⟶ A) :
    (stdSimplex.opIso ⦋n⦌).inv ≫ SSet.opFunctor.map
      (((stdSimplex.opIso ⦋n⦌).inv ≫ SSet.opFunctor.map d ≫ φ) ≫ unitOp26 C) ≫
        ((ι₂).app ((N).obj (RS C.op))).hom = d ≫ ψ ≫ η C.op := by
  have hi : (stdSimplex.opIso.{u} ⦋n⦌).inv ≫ SSet.opFunctor.map (stdSimplex.opIso ⦋n⦌).inv =
      (ι₂).inv.app Δ[n] := by
    apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.opObjEquiv.injective
    apply SSet.opObjEquiv.injective
    apply stdSimplex.ext
    intro i
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, stdSimplex.opIso_inv_app_hom_apply,
      SSet.opFunctor_map, Equiv.apply_symm_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply,
      Fin.rev_rev]
    rfl
  have hk : φ ≫ unitOp26 C = SSet.opFunctor.map (ψ ≫ η C.op) := by
    rw [unitOp26, ← Category.assoc, ← h, Functor.map_comp]
  rw [Category.assoc, Category.assoc, hk, ← Functor.map_comp, Functor.map_comp,
    ← Category.assoc, ← Category.assoc, hi]
  have hn := (ι₂).inv.naturality (d ≫ ψ ≫ η C.op)
  change _ = (ι₂).inv.app Δ[n] ≫ SSet.opFunctor.map (SSet.opFunctor.map _) at hn
  rw [← hn, Category.assoc]
  simp

private theorem face26 {A : SSet.{u}} (d : Δ[2] ⟶ A)
    {x y : A _⦋0⦌} (m : A.Edge x y) (i : Fin 3)
    (h : stdSimplex.δ i ≫ d = SSet.yonedaEquiv.symm m.edge) :
    let G := SSet.yonedaEquiv (d ≫ η A)
    G.obj ((cosimplicialThickening.map (SimplexCategory.δ i)).obj coherentIntervalSource) =
      printedYonedaObject x ∧
    G.obj ((cosimplicialThickening.map (SimplexCategory.δ i)).obj coherentIntervalTarget) =
      printedYonedaObject y := by
  intro G
  have hf : cosimplicialThickening.map (SimplexCategory.δ i) ≫ G =
      SSet.yonedaEquiv (realizationSingularNerveEdge m).val := by
    unfold G
    rw [← nerveYoneda_pre, ← Category.assoc]
    change SSet.yonedaEquiv ((stdSimplex.δ i ≫ d) ≫ _) = _
    rw [h]
    rfl
  constructor
  · exact (congrArg (fun K : cosimplicialThickening.obj ⦋1⦌ ⟶ RS A =>
      K.obj coherentIntervalSource) hf).trans ((coherentNerveEdge_source _).symm.trans
        (realizationSingularNerveEdge m).property.1)
  · exact (congrArg (fun K : cosimplicialThickening.obj ⦋1⦌ ⟶ RS A =>
      K.obj coherentIntervalTarget) hf).trans ((coherentNerveEdge_target _).symm.trans
        (realizationSingularNerveEdge m).property.2)

private theorem changePointEq26 {C D : SSet.{u + 2}} {p : Δ[0] ⟶ C} {r : Δ[0] ⟶ D}
    (F : C ⟶ D) (h : 𝟙 _ ≫ p ≫ F = r)
    {x y : (simplicialUndercategory p) _⦋0⦌} {x' y' : (simplicialUndercategory r) _⦋0⦌}
    (hx : (simplicialUndercategoryChange p (𝟙 _) F h).app (op ⦋0⦌) x = x')
    (hy : (simplicialUndercategoryChange p (𝟙 _) F h).app (op ⦋0⦌) y = y')
    (s : Δ[0] ⟶ leftMappingSpace x y) :
    let s' := s ≫ leftMappingSpaceMap_ofEq_map (simplicialUndercategoryChange _ (𝟙 _) F h) hx hy
    leftMappingSpaceTriangle s' = leftMappingSpaceTriangle s ≫ F ∧
      leftMappingSpaceEdge s' ≫ simplicialUndercategoryProjection r =
        (leftMappingSpaceEdge s ≫ simplicialUndercategoryProjection p) ≫ F := by
  subst x' y'
  simpa only [leftMappingSpaceMap_ofEq_map, eqToHom_refl, Category.comp_id] using
    changePoint26 F h s

variable {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {W X t : Z _⦋0⦌}

private abbrev transportedEdge26 {x y : Z _⦋0⦌} (m : Z.Edge x y) :=
  SSet.yonedaEquiv.symm (lTopEdge (isInverseImageFunctor_etaleSliceMap hZ m)).edge ≫
    unitOp26 (LTop.{u} : SSet.{u + 2})

private theorem edge26 {x y : Z _⦋0⦌} (m : Z.Edge x y) :
    opEdgeMap (transportedEdge26 hZ m) ≫ ((ι₂).app ((N).obj (RS (LTop.{u} : SSet.{u + 2}).op))).hom =
      (realizationSingularNerveEdge ((uliftEdge m).map (etaleSliceOpFunctor hZ))).val := by
  unfold transportedEdge26
  rw [lTopEdge_etaleSliceMap, yonedaEquiv_symm_etaleSliceEdge]
  have hr := reverse26 _ _ (opFunctor_map_etaleSliceOpFunctor_eq hZ)
    (liftSimplex (SSet.yonedaEquiv.symm m.edge))
  dsimp only [opLiftedEdgeMap, opEdgeMap, realizationSingularNerveEdge]
  simp only [liftEdge26, SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc] at hr ⊢
  exact hr

private theorem triangle26 {g : Z.Edge W X} {f : Z.Edge X t} {w : Z.Edge W t}
    (hΔ : g.CompStruct f w) :
    let A := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z
    let G := SSet.yonedaEquiv (liftSimplex (SSet.yonedaEquiv.symm hΔ.simplex) ≫ η A)
    SSet.yonedaEquiv ((stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map
      (leftMappingSpaceTriangle (etaleSliceUnderPoint hZ hΔ) ≫ unitOp26 (LTop.{u} : SSet.{u + 2})) ≫
        ((ι₂).app ((N).obj (RS (LTop.{u} : SSet.{u + 2}).op))).hom) =
          G ≫ realizationSingularFunctor (etaleSliceOpFunctor hZ) := by
  intro A G
  unfold etaleSliceUnderPoint
  rw [leftMappingSpaceTriangle_lTopUnderPointOfTwoSimplex, etaleSliceTwoSimplex,
    reverse26 _ _ (opFunctor_map_etaleSliceOpFunctor_eq hZ),
    realizationSingularNerveUnit_naturality, ← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

private theorem source26 {x y : Z _⦋0⦌} (m : Z.Edge x y) :
    sourcePoint ≫ arrowCone (transportedEdge26 hZ m) =
      SSet.const (lTopVertex (etaleSliceObj hZ y)) ≫ unitOp26 (LTop.{u} : SSet.{u + 2}) := by
  unfold transportedEdge26 arrowCone
  rw [← Category.assoc arrowShapeIso.hom, ← Category.assoc sourcePoint]
  exact congrArg (· ≫ _) (sourcePoint_arrowCone_edge _)

private abbrev transport26 (f : Z.Edge X t) (w : Z.Edge W t) :=
  let F := unitOp26 (LTop.{u} : SSet.{u + 2})
  let r := sourcePoint ≫ arrowCone (transportedEdge26 hZ f)
  let h : 𝟙 _ ≫ SSet.const (lTopVertex (etaleSliceObj hZ t)) ≫ F = r :=
    (Category.id_comp _).trans (source26 hZ f).symm
  leftMappingSpaceMap_ofEq_map (simplicialUndercategoryChange _ (𝟙 _) F h)
    (changeVertex26 (lTopEdge (isInverseImageFunctor_etaleSliceMap hZ f)) F h rfl)
    (changeVertex26 (lTopEdge (isInverseImageFunctor_etaleSliceMap hZ w)) F h
      ((source26 hZ w).trans (source26 hZ f).symm))

/-- The two input equalities of the undercategory comparison, for the actual witness. -/
private theorem image26 {g : Z.Edge W X} {f : Z.Edge X t} {w : Z.Edge W t}
    (hΔ : g.CompStruct f w) :
    let A := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z
    let G := SSet.yonedaEquiv (liftSimplex (SSet.yonedaEquiv.symm hΔ.simplex) ≫ η A)
    let s := etaleSliceUnderPoint hZ hΔ ≫ transport26 hZ f w
    let e := (ι₂).app ((N).obj (RS (LTop.{u} : SSet.{u + 2}).op))
    opEdgeMap (leftMappingSpaceEdge s ≫ simplicialUndercategoryProjection _) ≫ e.hom =
      (realizationSingularNerveEdge ((uliftEdge g).map (etaleSliceOpFunctor hZ))).val ∧
    SSet.yonedaEquiv ((stdSimplex.opIso ⦋2⦌).inv ≫
      SSet.opFunctor.map (leftMappingSpaceTriangle s) ≫ e.hom) =
        G ≫ realizationSingularFunctor (etaleSliceOpFunctor hZ) := by
  intro A G s e
  let F := unitOp26 (LTop.{u} : SSet.{u + 2})
  have h : 𝟙 _ ≫ SSet.const (lTopVertex (etaleSliceObj hZ t)) ≫ F =
      sourcePoint ≫ arrowCone (transportedEdge26 hZ f) :=
    (Category.id_comp _).trans (source26 hZ f).symm
  have H := changePointEq26 F h
    (changeVertex26 (lTopEdge (isInverseImageFunctor_etaleSliceMap hZ f)) F h rfl)
    (changeVertex26 (lTopEdge (isInverseImageFunctor_etaleSliceMap hZ w)) F h
      ((source26 hZ w).trans (source26 hZ f).symm)) (etaleSliceUnderPoint hZ hΔ)
  unfold s transport26
  constructor
  · rw [H.2, (LTopUnderPoint.hasFunctor_iff _ _).mp (etaleSliceUnderPoint_hasFunctor hZ hΔ)]
    exact edge26 hZ g
  · rw [H.1]
    exact triangle26 hZ hΔ

private theorem boundaries26 {g : Z.Edge W X} {f : Z.Edge X t} {w : Z.Edge W t}
    (hΔ : g.CompStruct f w) :
    let A := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z
    let G := SSet.yonedaEquiv (liftSimplex (SSet.yonedaEquiv.symm hΔ.simplex) ≫ η A)
    ∃ (h0 : G.obj ⟨⟨0⟩⟩ = printedYonedaObject (A := A) (ULift.up W))
      (h2 : G.obj ⟨⟨2⟩⟩ = printedYonedaObject (A := A) (ULift.up t)),
      stdSimplex.δ (1 : Fin 2) ≫ triangleHomotopy G h0 h2 =
        SSet.const (SSet.unitHomEquiv _ (singularEdgePoint (uliftEdge w))) ∧
      stdSimplex.δ (0 : Fin 2) ≫ triangleHomotopy G h0 h2 =
        SSet.const (SSet.unitHomEquiv _ (singularEdgePoint (uliftEdge g))) ≫
          enrichedHomPostcompose (printedYonedaObject (A := A) (ULift.up W))
            (singularEdgePoint (uliftEdge f)) := by
  intro A G
  let d := liftSimplex (SSet.yonedaEquiv.symm hΔ.simplex)
  have hw : stdSimplex.δ (1 : Fin 3) ≫ d = SSet.yonedaEquiv.symm (uliftEdge w).edge := by
    unfold d
    rw [stdSimplex_δ_comp_liftSimplex, stdSimplex.δ_comp_yonedaEquiv_symm,
      hΔ.d₁, liftEdge26]
  have hg : stdSimplex.δ (2 : Fin 3) ≫ d = SSet.yonedaEquiv.symm (uliftEdge g).edge := by
    unfold d
    rw [stdSimplex_δ_comp_liftSimplex, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₂, liftEdge26]
  have hf : stdSimplex.δ (0 : Fin 3) ≫ d = SSet.yonedaEquiv.symm (uliftEdge f).edge := by
    unfold d
    rw [stdSimplex_δ_comp_liftSimplex, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₀, liftEdge26]
  obtain ⟨h0, h2⟩ := face26 d (uliftEdge w) 1 hw
  have h1 := (face26 d (uliftEdge g) 2 hg).2
  refine ⟨h0, h2, triangleHomotopy_δ1_eq G h0 h2 (uliftEdge w) ?_, ?_⟩
  · unfold G
    rw [Equiv.symm_apply_apply, ← Category.assoc, hw]
  · rw [enrichedHomPostcompose_formula]
    apply triangleHomotopy_δ0_eq G h0 h1 h2 (uliftEdge g) (uliftEdge f)
    · unfold G
      rw [Equiv.symm_apply_apply, ← Category.assoc, hg]
    · unfold G
      rw [Equiv.symm_apply_apply, ← Category.assoc, hf]

private abbrev obj26 (x : Z _⦋0⦌) :=
  printedYonedaObject ((etaleSliceOpFunctor hZ).app (op ⦋0⦌) (ULift.up x))

private abbrev nerveEdge26 {x y : Z _⦋0⦌} (m : Z.Edge x y) :=
  realizationSingularNerveEdge ((uliftEdge m).map (etaleSliceOpFunctor hZ))

/-- The same comparison works for every witness over the fixed edge w.
The calculation applies in particular when t is final. -/
private theorem actionPath26 (f : Z.Edge X t) (w : Z.Edge W t)
    {E : SSet.{u + 2}} {k : (obj26 hZ W ⟶[SSet.{u + 2}] obj26 hZ X) ⟶ E}
    {q : E ⟶ (obj26 hZ W ⟶[SSet.{u + 2}] obj26 hZ t)} [Fibration q]
    (hk : SSet.categoricalEquivalences k)
    (hkq : k ≫ q = enrichedHomPostcompose (obj26 hZ W)
      (singularEdgePoint ((uliftEdge f).map (etaleSliceOpFunctor hZ)))) :
    let ψ := etaleSliceOpFunctor hZ
    let F := realizationSingularFunctor ψ
    let a := arrowCone (transportedEdge26 hZ f)
    let b := arrowCone (transportedEdge26 hZ w)
    let h : sourcePoint ≫ b = sourcePoint ≫ a := (source26 hZ w).trans (source26 hZ f).symm
    ∃ Θ : pullback q (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv _ _ (nerveEdge26 hZ w))) ⟶
        leftMappingSpace (sliceArrow a a rfl) (sliceArrow a b h),
      SSet.categoricalEquivalences Θ ∧
      ∀ (g : Z.Edge W X) (hΔ : g.CompStruct f w),
        let A := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z
        let G := SSet.yonedaEquiv (liftSimplex (SSet.yonedaEquiv.symm hΔ.simplex) ≫ η A)
        ∃ (h0 : G.obj ⟨⟨0⟩⟩ = printedYonedaObject (A := A) (ULift.up W))
          (h2 : G.obj ⟨⟨2⟩⟩ = printedYonedaObject (A := A) (ULift.up t)),
          stdSimplex.δ (1 : Fin 2) ≫ triangleHomotopy G h0 h2 =
            SSet.const (SSet.unitHomEquiv _ (singularEdgePoint (uliftEdge w))) ∧
          stdSimplex.δ (0 : Fin 2) ≫ triangleHomotopy G h0 h2 =
            SSet.const (SSet.unitHomEquiv _ (singularEdgePoint (uliftEdge g))) ≫
              enrichedHomPostcompose (printedYonedaObject (A := A) (ULift.up W))
                (singularEdgePoint (uliftEdge f)) ∧
          ∀ P : Δ[0] ⟶ pullback q
              (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv _ _ (nerveEdge26 hZ w))),
            (toKanHomotopyCategory.map (P ≫ Θ) = toKanHomotopyCategory.map
                (etaleSliceUnderPoint hZ hΔ ≫ transport26 hZ f w) ↔
              PathOver q (triangleHomotopy G h0 h2 ≫ RightMappingComparison.homMap F
                (realizationSingularFunctor_obj ψ (ULift.up W))
                (realizationSingularFunctor_obj ψ (ULift.up t)))
                (P ≫ pullback.fst _ _)
                (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv _ _ (nerveEdge26 hZ g)) ≫ k)) := by
  intro ψ F a b h
  let B := (LTop.{u} : SSet.{u + 2}).op
  let e := (ι₂).app ((N).obj (RS B))
  let : ((N).obj (RS B)).Quasicategory :=
    nerve_quasicategory_of_locallyKan _ (realizationSingularCategory_kanComplex B)
  let : ((N).obj (RS B)).op.Quasicategory := quasicategory_op
  let : (obj26 hZ W ⟶[SSet.{u + 2}] obj26 hZ X).KanComplex :=
    realizationSingularCategory_kanComplex B _ _
  let : (obj26 hZ W ⟶[SSet.{u + 2}] obj26 hZ t).KanComplex :=
    realizationSingularCategory_kanComplex B _ _
  have hf : opEdgeMap (transportedEdge26 hZ f) ≫ e.hom =
      (coherentNerveEdgeOfPoint (singularEdgePoint ((uliftEdge f).map ψ))).val := by
    rw [coherentNerveEdgeOfPoint_eq, ← coherentNerveEdgeEquiv_realizationSingularNerveEdge,
      Equiv.symm_apply_apply]
    exact edge26 hZ f
  obtain ⟨Θ, hΘ, -, H, -⟩ := exists_equivalence_leftMappingSpace_undercategory
    (C := ((N).obj (RS B)).op) (A := RS B) e hf (nerveEdge26 hZ w) (edge26 hZ w) h hk hkq
  refine ⟨Θ, hΘ, ?_⟩
  intro g hΔ A G
  obtain ⟨h0, h2, hw, hgf⟩ := boundaries26 hΔ
  refine ⟨h0, h2, hw, hgf, ?_⟩
  intro P
  obtain ⟨hv, hG⟩ := image26 hZ hΔ
  rw [← trianglePath26]
  exact H P (etaleSliceUnderPoint hZ hΔ ≫ transport26 hZ f w)
    (nerveEdge26 hZ g) (G ≫ F) _ _ hv hG

end
end HigherToposTheory.EtaleRepresentableUniversal

end
