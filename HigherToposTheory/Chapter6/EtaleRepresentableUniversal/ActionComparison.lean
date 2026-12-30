module

import HigherToposTheory.Chapter6.ArrowSquares
import all HigherToposTheory.Chapter4.SpacesCompositionPrisms
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import all HigherToposTheory.Chapter5.AdjointFunctorPairingEquivalences
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.SquareComparisonInvariance
import all HigherToposTheory.Chapter7.SpacesArrowsOverEdge
import HigherToposTheory.Chapter5.ArrowMappingSquareShapes
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionFibers
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionPath
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionCylinder
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionSquareHelpers
import all HigherToposTheory.Chapter5.UndercategoryMappingFiber
import all HigherToposTheory.Chapter5.UndercategoryTriangles
import all HigherToposTheory.Chapter5.UndercategoryHomFibers
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.CoherentNerveTriangles
import HigherToposTheory.Chapter5.PathsOver
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
import HigherToposTheory.Chapter1.KanModelStructure
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TwoCylinderCoherence
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison

section
/-! HTT Remark 6.3.5.26, p. 630. Components of the slice action in the
representable test of the converse. -/

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.UndercategoryMappingFiber
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SiteSheaves (uliftEdge)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal
noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance : ModelCategory SSet.{u + 2} := kanQuillenModelCategory

private theorem liftPoint26 {E B D A : SSet.{u + 2}} (q : E ⟶ D) [Fibration q]
    (a : B ⟶ D) (v : Δ[0] ⟶ B) {b : Δ[0] ⟶ D} (h : v ≫ a = b)
    (c : A ⟶ pullback q a) (z : Δ[0] ⟶ A) (γ : Δ[1] ⟶ B)
    (h₁ : stdSimplex.δ (1 : Fin 2) ≫ γ = v)
    (h₀ : stdSimplex.δ (0 : Fin 2) ≫ γ = z ≫ c ≫ pullback.snd _ _) :
    ∃ P : Δ[0] ⟶ pullback q b,
      PathOver q (γ ≫ a) (P ≫ pullback.fst _ _) (z ≫ c ≫ pullback.fst _ _) ∧
      SSet.mapπ₀ (fiberInclusion26 q a v h) (π₀.mk (SSet.yonedaEquiv P)) =
        SSet.mapπ₀ c (π₀.mk (SSet.yonedaEquiv z)) := by
  obtain ⟨x, e, he₁, he₀, he⟩ := exists_pathOver_of_target q
    (γ := γ ≫ a) (y := z ≫ c ≫ pullback.fst _ _)
    (by rw [← Category.assoc, h₀]; simp only [Category.assoc, pullback.condition])
  have hx : x ≫ q = 𝟙 _ ≫ b := by
    rw [← he₁, Category.assoc, he, ← Category.assoc, h₁, h, Category.id_comp]
  let P := pullback.lift x (𝟙 _) hx
  refine ⟨P, ⟨e, by rw [he₁, show P ≫ pullback.fst _ _ = x from pullback.lift_fst ..],
    he₀, he⟩, ?_⟩
  have H := component_eq_of_path (pullback.lift e γ he)
    (x := P ≫ fiberInclusion26 q a v h) (y := z ≫ c)
    (by apply pullback.hom_ext <;> simp [fiberInclusion26, P, he₁, h₁])
    (by apply pullback.hom_ext <;> simp [he₀, h₀])
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at H
  exact H

private theorem changeEquiv26 {C D : SSet.{u + 2}} [C.Quasicategory] [D.Quasicategory]
    {p : Δ[0] ⟶ C} {r : Δ[0] ⟶ D} (F : C ⟶ D) (hF : SSet.categoricalEquivalences F)
    (h : 𝟙 _ ≫ p ≫ F = r) :
    SSet.categoricalEquivalences (simplicialUndercategoryChange _ (𝟙 _) F h) := by
  rw [Category.id_comp] at h
  subst r
  exact categoricalEquivalences_simplicialUndercategoryChange p F hF

variable {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) {W X t : Z _⦋0⦌}

private theorem transportBij26 (f : Z.Edge X t) (w : Z.Edge W t) :
    Function.Bijective (SSet.mapπ₀ (transport26 hZ f w)) := by
  let C := (LTop.{u} : SSet.{u + 2})
  let : C.Quasicategory := quasicategory_LTop
  let : C.op.Quasicategory := quasicategory_op
  let : (simplicialNerveFunctor.obj (realizationSingularCategory C.op)).Quasicategory :=
    nerve_quasicategory_of_locallyKan _ (realizationSingularCategory_kanComplex C.op)
  let : (simplicialNerveFunctor.obj (realizationSingularCategory C.op)).op.Quasicategory :=
    quasicategory_op
  have hu : SSet.categoricalEquivalences (unitOp26 C) :=
    SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso (SSet.opFunctorCompOpFunctorIso.app C).inv)
      ((categoricalEquivalences_op_iff _).2
        (topologicalCoherentRealizationUnit_isCategoricalEquivalence C.op).categoricalEquivalences)
  have : (simplicialUndercategory (SSet.const (lTopVertex (etaleSliceObj hZ t)) :
      (Δ[0] : SSet.{u + 2}) ⟶ C)).Quasicategory := quasicategory_simplicialUndercategory _
  have : (simplicialUndercategory (UndercategoryMappingFiber.sourcePoint ≫
      arrowCone (transportedEdge26 hZ f))).Quasicategory := quasicategory_simplicialUndercategory _
  unfold transport26
  apply bijective_mapπ₀_leftMappingSpace_of_categoricalEquivalences
  exact changeEquiv26 _ hu _

private theorem components26 {A B P U T G : Type*} (c : A → B) (i : P → B)
    (θ : P → T) (j : U → T) (a : G → A) (R : G → U → Prop)
    (hi : Function.Bijective i) (hθ : Function.Bijective θ) (hj : Function.Bijective j)
    (ha : Function.Surjective a) (hr : ∀ g, ∃ u, R g u)
    (hinj : ∀ g g' u, R g u → R g' u → a g = a g')
    (hsur : ∀ u, ∃ g, R g u)
    (compat : ∀ g u, R g u → ∃ p, i p = c (a g) ∧ θ p = j u) :
    Function.Bijective c := by
  constructor
  · intro x y h
    obtain ⟨g, rfl⟩ := ha x
    obtain ⟨g', rfl⟩ := ha y
    obtain ⟨u, hu⟩ := hr g
    obtain ⟨v, hv⟩ := hr g'
    obtain ⟨p, hp, ep⟩ := compat g u hu
    obtain ⟨r, hr', er⟩ := compat g' v hv
    have e := hi.1 (hp.trans (h.trans hr'.symm))
    have eu := hj.1 (ep.symm.trans ((congrArg θ e).trans er))
    subst v
    exact hinj g g' u hu hv
  · intro b
    obtain ⟨p, rfl⟩ := hi.2 b
    obtain ⟨u, hu⟩ := hj.2 (θ p)
    obtain ⟨g, hg⟩ := hsur u
    obtain ⟨r, hr', er⟩ := compat g u hg
    exact ⟨a g, hr'.symm.trans (congrArg i (hθ.1 (er.trans hu)))⟩

private theorem mappedComponent26 {P T U : SSet.{u + 2}} (θ : P ⟶ T) (j : U ⟶ T)
    (p : Δ[0] ⟶ P) (s : Δ[0] ⟶ U)
    (h : toKanHomotopyCategory.map (p ≫ θ) = toKanHomotopyCategory.map (s ≫ j)) :
    SSet.mapπ₀ θ (π₀.mk (SSet.yonedaEquiv p)) =
      SSet.mapπ₀ j (π₀.mk (SSet.yonedaEquiv s)) := by
  have e : π₀.mk (SSet.yonedaEquiv (p ≫ θ)) = π₀.mk (SSet.yonedaEquiv (s ≫ j)) := by
    apply (localizedSimplexEquiv toKanHomotopyCategory ⦋0⦌ T).injective
    rw [localizedSimplexEquiv_vertex, localizedSimplexEquiv_vertex,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, h]
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at e
  exact e

private abbrev top26 (W : Z _⦋0⦌) (f : Z.Edge X t) :=
  enrichedHomPostcompose (printedYonedaObject
    (A := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z) (ULift.up W))
    (singularEdgePoint (uliftEdge f))

private theorem actionComm26 [Z.Quasicategory] (ht : IsFinal Z t)
    (W : Z _⦋0⦌) (f : Z.Edge X t)
    {E : SSet.{u + 2}} {k : (obj26 hZ W ⟶[SSet.{u + 2}] obj26 hZ X) ⟶ E}
    {q : E ⟶ (obj26 hZ W ⟶[SSet.{u + 2}] obj26 hZ t)}
    (hkq : k ≫ q = enrichedHomPostcompose (obj26 hZ W)
      (singularEdgePoint ((uliftEdge f).map (etaleSliceOpFunctor hZ)))) :
    (actionBase26 hZ W X ≫ k) ≫ q = top26 W f ≫ actionBase26 hZ W t := by
  rw [Category.assoc, hkq]
  obtain ⟨-, -, -, -, comm, -⟩ := sliceAction26 hZ ht W f
  exact comm.symm

private theorem actionBij26 [Z.Quasicategory] (ht : IsFinal Z t)
    (f : Z.Edge X t) (w : Z.Edge W t)
    {E : SSet.{u + 2}} {k : (obj26 hZ W ⟶[SSet.{u + 2}] obj26 hZ X) ⟶ E}
    {q : E ⟶ (obj26 hZ W ⟶[SSet.{u + 2}] obj26 hZ t)} [Fibration q]
    (hk : SSet.categoricalEquivalences k)
    (hkq : k ≫ q = enrichedHomPostcompose (obj26 hZ W)
      (singularEdgePoint ((uliftEdge f).map (etaleSliceOpFunctor hZ)))) :
    Function.Bijective (SSet.mapπ₀ (pullback.lift (actionBase26 hZ W X ≫ k)
      (top26 W f) (actionComm26 hZ ht W f hkq))) := by
  let A := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z
  let : A.Quasicategory := (quasicategory_ulift_iff Z).2 inferInstance
  let B := (LTop.{u} : SSet.{u + 2}).op
  let : (simplicialNerveFunctor.obj (realizationSingularCategory B)).Quasicategory :=
    nerve_quasicategory_of_locallyKan _ (realizationSingularCategory_kanComplex B)
  let : (simplicialNerveFunctor.obj (realizationSingularCategory B)).op.Quasicategory :=
    quasicategory_op
  have : (simplicialUndercategory (UndercategoryMappingFiber.sourcePoint ≫
      arrowCone (transportedEdge26 hZ f))).Quasicategory := quasicategory_simplicialUndercategory _
  let point := SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv _ _ (nerveEdge26 hZ w))
  have : Fibration (pullback.snd q point) :=
    (fibration_iff _).2 ((fibrations _).of_isPullback (IsPullback.of_hasPullback q point)
      (mem_fibrations _))
  have : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_stdSimplex_zero
  have : (pullback q point).KanComplex := isFibrant_of_fibration (pullback.snd q point)
  obtain ⟨-, -, -, -, hi⟩ := fixedFiberAction26 hZ f w ht hk hkq
  obtain ⟨θ, hθ, H⟩ := actionPath26 hZ f w hk hkq
  have hθ' : Function.Bijective (SSet.mapπ₀ θ) := by
    exact @bijective_mapπ₀_of_categoricalEquivalences_kan _ _ inferInstance
      (leftMappingSpace_kanComplex _ _) θ hθ
  obtain ⟨hinj, hsur⟩ := bijective_etaleSliceUnderPoint hZ ht f w
  let c := pullback.lift (actionBase26 hZ W X ≫ k) (top26 W f) (actionComm26 hZ ht W f hkq)
  refine components26 (SSet.mapπ₀ c) _ _ _ (fun g : Z.Edge W X ↦ π₀.mk (fixedVertex26 g))
    (fun g u ↦ ∃ d : g.CompStruct f w, π₀.mk (SSet.yonedaEquiv (etaleSliceUnderPoint hZ d)) = u)
    hi hθ' (transportBij26 hZ f w) ?_ ?_ ?_ hsur ?_
  · intro x
    obtain ⟨a, rfl⟩ := (hoEquivRS A (ULift.up W) (ULift.up X)).surjective x
    obtain ⟨b, rfl⟩ := (hoULiftHomEquiv Z W X).surjective a
    obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom b
    exact ⟨g, (fixedVertex26_class g).symm⟩
  · intro g
    obtain ⟨d⟩ := compStruct_to_final ht g f w
    exact ⟨_, d, rfl⟩
  · rintro g g' _ ⟨d, rfl⟩ ⟨d', e⟩
    rw [← fixedVertex26_class, ← fixedVertex26_class, hinj g g' d d' e.symm]
  · rintro g _ ⟨d, rfl⟩
    obtain ⟨h0, h2, hw, hgf, hpath⟩ := H g d
    obtain ⟨p, hp, ep⟩ := liftPoint26 q _ _ (fixedVertex26_image hZ w) c
      (SSet.const (fixedVertex26 g)) _ hw (by
        rw [show c ≫ pullback.snd _ _ = top26 W f from pullback.lift_snd ..]
        exact hgf)
    rw [SSet.yonedaEquiv_const] at ep
    refine ⟨_, ep, mappedComponent26 θ _ p _ ((hpath p).2 ?_)⟩
    rw [show c ≫ pullback.fst _ _ = actionBase26 hZ W X ≫ k from pullback.lift_fst ..,
      ← Category.assoc, fixedVertex26_image] at hp
    exact hp

/-- Specialize the gap to the four actual edges of the moving action cylinder.
The same replacement works for every choice of the edge to the final object. -/
private theorem sliceGap26 [Z.Quasicategory] (ht : IsFinal Z t)
    (W : Z _⦋0⦌) (f : Z.Edge X t) :
    letI : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory :=
      (quasicategory_ulift_iff Z).2 inferInstance
    letI : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
    let ψ := etaleSliceOpFunctor hZ
    let s := actionSquare26 ψ (ULift.up W) (uliftEdge f)
    let l := map26 ψ (ULift.up W) (ULift.up X)
    let r := map26 ψ (ULift.up W) (ULift.up t)
    let a := post26 (ULift.up W) (uliftEdge f)
    let b := post26 (ψ.app (op ⦋0⦌) (ULift.up W)) ((uliftEdge f).map ψ)
    SSet.yonedaEquiv (SSet.ι₀ ≫ s) = (spacesEdgeOfHom a).edge ∧
    SSet.yonedaEquiv (SSet.ι₁ ≫ s) = (spacesEdgeOfHom b).edge ∧
    SSet.yonedaEquiv (leftCylinderEndpoint 0 J26 ≫ s) = (spacesEdgeOfHom l).edge ∧
    SSet.yonedaEquiv (leftCylinderEndpoint 1 J26 ≫ s) = (spacesEdgeOfHom r).edge ∧
    ∃ sq : CommSq l.hom a.hom b.hom r.hom, Nonempty (KanFibrationReplacement b.hom) ∧
      ∀ R : KanFibrationReplacement b.hom, Function.Bijective (SSet.mapπ₀ (R.gap sq)) := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory :=
    (quasicategory_ulift_iff Z).2 inferInstance
  let : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  intro ψ s l r a b
  obtain ⟨⟨w, -⟩, -, -, -, comm, -⟩ := sliceAction26 hZ ht W f
  obtain ⟨ha, hb, hl, hr⟩ := boundary26 ψ (ULift.up W) (uliftEdge f)
  let : (obj26 hZ W ⟶[SSet.{u + 2}] obj26 hZ X).KanComplex :=
    realizationSingularCategory_kanComplex (LTop.{u} : SSet.{u + 2}).op _ _
  let : (obj26 hZ W ⟶[SSet.{u + 2}] obj26 hZ t).KanComplex :=
    realizationSingularCategory_kanComplex (LTop.{u} : SSet.{u + 2}).op _ _
  refine ⟨ha, hb, hl, hr, ⟨comm.symm⟩, KanFibrationReplacement.nonempty b.hom, fun R ↦ ?_⟩
  have : R.obj.KanComplex := R.kanComplex_obj
  have hi := (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan R.i).2
    R.hasSimplicialHomotopyInverse
  exact actionBij26 hZ ht f w hi R.fac

local notation "N" => simplicialNerveFunctor
local notation "O" => NativeCoherentOpposite.O
open CartesianMonoidalCategory (lift)
open MonoidalClosed

private def strict26 (d : (Δ[2] : SSet.{u + 3}) ⟶ spaces.{u + 2}) : Prop :=
  ∃ c, SSet.yonedaEquiv d = (ordinaryToSimplicialNerve KanCat.{u + 2}).app (op ⦋2⦌) c

private theorem strictHom26 {C : SmallSimplicialCategory.{u + 2}}
    (K : ∀ x y : C, (x ⟶[SSet.{u + 2}] y).KanComplex)
    (v : ((N).obj (O C)) _⦋0⦌) (d : Δ[2] ⟶ (N).obj C)
    (hd : ConstHom (simplexFunctor d)) :
    strict26 ((uliftStdIso.{u + 2, u + 3} ⦋2⦌).inv ≫
      nerveHomDiagram K (SSet.const v) d) := by
  have hv : ConstHom (simplexFunctor (SSet.const v : Δ[2] ⟶ (N).obj (O C))) := by
    have h := constHom_of_edge (SimplexCategory.σ (0 : Fin 2))
      (SSet.const v : Δ[1] ⟶ (N).obj (O C))
    rw [SSet.comp_const] at h
    exact h
  let r := lift (SSet.const v) d ≫ nerveProductPair (O C) C
  have hr : ConstHom (simplexFunctor r) := fun i j m p q ↦
    Prod.ext (hv i j m p q) (hd i j m p q)
  obtain ⟨c, hc⟩ := exists_ordinaryChainSimplex_eq _ (hr.comp (coherentTwoVariableHom C K))
  refine ⟨c, ?_⟩
  rw [ordinaryToSimplicialNerve_app, hc]
  rfl

private theorem strictPost26 {A B : SSet.{u + 2}} [A.Quasicategory] [B.Quasicategory]
    (g : A ⟶ B) (W : A _⦋0⦌) {x y : A _⦋0⦌} (f : A.Edge x y) (i j : Fin 2) :
    strict26 (postTriangle26 g W f i j) := by
  apply strictHom26
  rw [← Category.assoc, simplexFunctor_comp]
  apply ConstHom.comp
  have h := constHom_of_edge (SimplexCategory.σ i) (realizationSingularNerveEdge f).val
  have k := constHom_of_edge (SimplexCategory.σ j) (ordNerveMap.{u + 2} 1)
  exact fun a b m p q ↦ Prod.ext (h a b m p q) (k a b m p q)

private theorem strictFace26 {s : J26 ⊗ J26 ⟶ spaces.{u + 2}}
    {P A B D : KanCat.{u + 2}} {a : P ⟶ A} {l : P ⟶ B} {r : A ⟶ D} {b : B ⟶ D}
    (hs : IsSquareWithSides s (spacesEdgeOfHom a) (spacesEdgeOfHom l)
      (spacesEdgeOfHom r) (spacesEdgeOfHom b))
    (lo : strict26 (lowerSquareTriangle ≫ s)) (hi : strict26 (upperSquareTriangle ≫ s)) :
    SSet.yonedaEquiv (lowerSquareTriangle ≫ s) = (spacesTriangleOfHom a r).simplex ∧
    SSet.yonedaEquiv (upperSquareTriangle ≫ s) = (spacesTriangleOfHom l b).simplex := by
  constructor
  · apply eq_spacesTriangleOfHom a r lo
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ2_lowerSquareTriangle]
      exact (congrArg SSet.yonedaEquiv hs.left.symm).trans (Equiv.apply_symm_apply _ _)
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ0_lowerSquareTriangle]
      exact (congrArg SSet.yonedaEquiv hs.bottom.symm).trans (Equiv.apply_symm_apply _ _)
  · apply eq_spacesTriangleOfHom l b hi
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ2_upperSquareTriangle]
      exact (congrArg SSet.yonedaEquiv hs.top.symm).trans (Equiv.apply_symm_apply _ _)
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ0_upperSquareTriangle]
      exact (congrArg SSet.yonedaEquiv hs.right.symm).trans (Equiv.apply_symm_apply _ _)

private theorem strictNerveFace26 {P A B D : KanCat.{u + 2}}
    (a : P ⟶ A) (l : P ⟶ B) (r : A ⟶ D) (b : B ⟶ D)
    (w : a.hom ≫ r.hom = l.hom ≫ b.hom)
    (d : Δ[2] ⟶ J26 ⊗ J26) :
    letI := P.property; letI := A.property; letI := B.property; letI := D.property
    strict26 (d ≫ strictKanSquareNerve a.hom l.hom r.hom b.hom w) := by
  let := P.property; let := A.property; let := B.property; let := D.property
  rw [strictKanSquareNerve_eq_squareNerve a l r b w, ← Category.assoc]
  exact ⟨_, SSet.yonedaEquiv_comp _ _⟩

private theorem identify26 {s : J26 ⊗ J26 ⟶ spaces.{u + 2}}
    {P A B D : KanCat.{u + 2}} {a : P ⟶ A} {l : P ⟶ B} {r : A ⟶ D} {b : B ⟶ D}
    (w : a.hom ≫ r.hom = l.hom ≫ b.hom)
    (hs : IsSquareWithSides s (spacesEdgeOfHom a) (spacesEdgeOfHom l)
      (spacesEdgeOfHom r) (spacesEdgeOfHom b))
    (lo : strict26 (lowerSquareTriangle ≫ s)) (hi : strict26 (upperSquareTriangle ≫ s)) :
    letI := P.property; letI := A.property; letI := B.property; letI := D.property
    s = strictKanSquareNerve a.hom l.hom r.hom b.hom w := by
  let := P.property; let := A.property; let := B.property; let := D.property
  have h := strictFace26 hs lo hi
  have k := strictFace26 (isSquareWithSides_strictKanSquareNerve a l r b w)
    (strictNerveFace26 a l r b w _) (strictNerveFace26 a l r b w _)
  apply isPushout_mappingSquareTriangles.hom_ext
  · have e : prismSimplex.{u + 3} (m := 1) 0 = upperSquareTriangle := by
      apply SSet.yonedaEquiv.injective
      apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext
      intro j
      fin_cases j <;> rfl
    rw [e]
    exact SSet.yonedaEquiv.injective (h.2.trans k.2.symm)
  · have e : prismSimplex.{u + 3} (m := 1) 1 = lowerSquareTriangle := by
      apply SSet.yonedaEquiv.injective
      apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext
      intro j
      fin_cases j <;> rfl
    rw [e]
    exact SSet.yonedaEquiv.injective (h.1.trans k.1.symm)

open HigherToposTheory.SliceClassification

private abbrev nerveSq26 {P A B D : KanCat.{u + 2}}
    (a : P ⟶ A) (l : P ⟶ B) (r : A ⟶ D) (b : B ⟶ D) (w : a ≫ r = l ≫ b) :=
  letI := P.property; letI := A.property; letI := B.property; letI := D.property
  strictKanSquareNerve a.hom l.hom r.hom b.hom (congrArg (fun f ↦ f.hom) w)

private theorem swap26 {P A B D : KanCat.{u + 2}}
    (a : P ⟶ A) (l : P ⟶ B) (r : A ⟶ D) (b : B ⟶ D) (w : a ≫ r = l ≫ b) :
    (β_ _ _).hom ≫ nerveSq26 a l r b w = nerveSq26 l a b r w.symm := by
  have h := isSquareWithSides_strictKanSquareNerve a l r b (congrArg (fun f ↦ f.hom) w)
  apply identify26 (a := l) (l := a) (r := b) (b := r) (congrArg (fun f ↦ f.hom) w.symm)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
      exact h.top
    · rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
      exact h.left
    · rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
      exact h.right
    · rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
      exact h.bottom
  · rw [← Category.assoc]
    exact strictNerveFace26 a l r b _ _
  · rw [← Category.assoc]
    exact strictNerveFace26 a l r b _ _

private theorem vert26 {P A B D : KanCat.{u + 2}}
    (a : P ⟶ A) (l : P ⟶ B) (r : A ⟶ D) (b : B ⟶ D) (w : a ≫ r = l ≫ b) :
    (squareVertEdge (nerveSq26 a l r b w)).edge =
      arrowChain (ComposableArrows.mk₁ (ComposableArrows.homMk₁ l r w :
        ComposableArrows.mk₁ a ⟶ ComposableArrows.mk₁ b)) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_arrowChain]
  change curry (nerveSq26 a l r b w) = _
  unfold nerveSq26
  rw [strictKanSquareNerve_eq_squareNerve a l r b]

private theorem horiz26 {P A B D : KanCat.{u + 2}}
    (a : P ⟶ A) (l : P ⟶ B) (r : A ⟶ D) (b : B ⟶ D) (w : a ≫ r = l ≫ b) :
    (squareHorizEdge (nerveSq26 a l r b w)).edge =
      arrowChain (ComposableArrows.mk₁ (ComposableArrows.homMk₁ a b w.symm :
        ComposableArrows.mk₁ l ⟶ ComposableArrows.mk₁ r)) := by
  rw [← vert26]
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  rw [uncurry_squareHorizEdge, swap26]
  exact (uncurry_curry _).symm

open SSet.HomotopyCategory (homMk)

private theorem split26 {x y : arrows26.{u} _⦋0⦌} (e : arrows26.Edge x y)
    (σ : arrows26 _⦋2⦌) (h : arrows26.δ 1 σ = e.edge) :
    ∃ (v : arrows26 _⦋0⦌) (a : arrows26.Edge x v) (b : arrows26.Edge v y),
      arrows26.δ 2 σ = a.edge ∧ arrows26.δ 0 σ = b.edge ∧ homMk a ≫ homMk b = homMk e := by
  have h₂ : arrows26.δ 1 (arrows26.δ 2 σ) = x :=
    (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl σ).trans ((congrArg _ h).trans e.src_eq)
  have h₀ : arrows26.δ 0 (arrows26.δ 0 σ) = y :=
    (SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl σ).symm.trans ((congrArg _ h).trans e.tgt_eq)
  have hm : arrows26.δ 0 (arrows26.δ 2 σ) = arrows26.δ 1 (arrows26.δ 0 σ) :=
    SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ
  refine ⟨_, SSet.Edge.mk _ h₂ hm, SSet.Edge.mk _ rfl h₀, rfl, rfl, ?_⟩
  exact SSet.HomotopyCategory.homMk_comp_homMk ⟨σ, rfl, rfl, h⟩

private theorem endpoint26 {P A B D : KanCat.{u + 2}}
    (a : P ⟶ A) (l : P ⟶ B) (r : A ⟶ D) (b : B ⟶ D) (w : a ≫ r = l ≫ b)
    {x y : arrows26 _⦋0⦌} (e : arrows26.Edge x y)
    (he : e.edge = arrowChain (ComposableArrows.mk₁ (ComposableArrows.homMk₁ l r w :
        ComposableArrows.mk₁ a ⟶ ComposableArrows.mk₁ b))) :
    (e.map (arrowEndpoint spaces.{u + 2} 0)).edge = (spacesEdgeOfHom l).edge ∧
    (e.map (arrowEndpoint spaces.{u + 2} 1)).edge = (spacesEdgeOfHom r).edge := by
  have H (i : Fin 2) (c : ComposableArrows (ComposableArrows KanCat.{u + 2} 1) 1) :
      (arrowEndpoint spaces.{u + 2} i).app (op ⦋1⦌) (arrowChain c) =
        strictChain (c ⋙ (evaluation _ _).obj i) := by
    unfold arrowChain strictChain
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (arrowNerve_arrowEndpoint i) (op ⦋1⦌)) c
  constructor
  · rw [SSet.Edge.map_edge, he, H, spacesEdgeOfHom_edge]
    exact congrArg strictChain (ComposableArrows.ext₁ rfl rfl (eq_eqToHom_comp rfl))
  · rw [SSet.Edge.map_edge, he, H, spacesEdgeOfHom_edge]
    exact congrArg strictChain (ComposableArrows.ext₁ rfl rfl (eq_eqToHom_comp rfl))

private theorem iso26 {B E D : KanCat.{u + 2}} (b : B ⟶ D) (q : E ⟶ D) (k : B ⟶ E)
    (w : b ≫ 𝟙 D = k ≫ q) (hk : HasSimplicialHomotopyInverse k.hom)
    {x y : arrows26 _⦋0⦌} (e : arrows26.Edge x y)
    (h : e.edge = arrowChain (ComposableArrows.mk₁ (ComposableArrows.homMk₁ k (𝟙 D) w :
      ComposableArrows.mk₁ b ⟶ ComposableArrows.mk₁ q))) : IsIso (homMk e) := by
  obtain ⟨h₀, h₁⟩ := endpoint26 b k (𝟙 D) q w e h
  apply isIso_arrowHom
  · rw [sourceMap, SSet.mapHomotopyCategory_map_homMk]
    exact isIso_homMk_of_edge_eq _ _ h₀.symm (isIso_homMk_spacesEdgeOfHom k hk)
  · rw [targetMap, SSet.mapHomotopyCategory_map_homMk]
    rw [spacesEdgeOfHom_id] at h₁
    exact isIso_homMk_of_edge_eq _ _ h₁.symm (by simp; infer_instance)

private theorem conjugate26 {x y z t : arrows26.{u} _⦋0⦌} (e : arrows26.Edge x y)
    (f : arrows26.Edge z t) (σ : arrows26 _⦋2⦌)
    (h₂ : arrows26.δ 2 σ = e.edge) (h₁ : arrows26.δ 1 σ = f.edge)
    (hi : ∀ (g : arrows26.Edge y t), g.edge = arrows26.δ 0 σ → IsIso (homMk g)) :
    ∃ (α : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk z)
      (β : SSet.HomotopyCategory.mk y ≅ SSet.HomotopyCategory.mk t),
      homMk e = α.hom ≫ homMk f ≫ β.inv := by
  obtain ⟨v, a, b, ha, hb, hc⟩ := split26 f σ h₁
  have he := ha.symm.trans h₂
  obtain rfl : z = x := a.src_eq.symm.trans ((congrArg _ he).trans e.src_eq)
  obtain rfl : v = y := a.tgt_eq.symm.trans ((congrArg _ he).trans e.tgt_eq)
  obtain rfl : a = e := SSet.Edge.ext he
  have := hi b hb.symm
  refine ⟨Iso.refl _, asIso (homMk b), ?_⟩
  rw [← hc, Iso.refl_hom, Category.id_comp, Category.assoc, asIso_inv,
    IsIso.hom_inv_id, Category.comp_id]

private theorem replace26 {P A B D E : KanCat.{u + 2}}
    (a : P ⟶ A) (l : P ⟶ B) (r : A ⟶ D) (b : B ⟶ D) (w : a ≫ r = l ≫ b)
    (q : E ⟶ D) (k : B ⟶ E) (h : k ≫ q = b) (hk : HasSimplicialHomotopyInverse k.hom)
    (c : Comparison26 (nerveSq26 a l r b w))
    (d : Comparison26 (nerveSq26 a (l ≫ k) r q (by rw [Category.assoc, h, w]))) :
    c.bijective ↔ d.bijective := by
  let φ : ComposableArrows.mk₁ a ⟶ ComposableArrows.mk₁ b := ComposableArrows.homMk₁ l r w
  have wk : b ≫ 𝟙 D = k ≫ q := by rw [Category.comp_id, h]
  let ψ : ComposableArrows.mk₁ b ⟶ ComposableArrows.mk₁ q :=
    ComposableArrows.homMk₁ k (𝟙 D) wk
  obtain ⟨α, β, hc⟩ := conjugate26 (squareVertEdge (nerveSq26 a l r b w))
    (squareVertEdge (nerveSq26 a (l ≫ k) r q (by rw [Category.assoc, h, w])))
    (arrowChain (ComposableArrows.mk₂ φ ψ))
    (by rw [δ_two_arrowChain, vert26])
    (by
      rw [δ_one_arrowChain, vert26]
      exact congrArg arrowChain (congrArg ComposableArrows.mk₁
        (ComposableArrows.hom_ext₁ rfl (Category.comp_id r))))
    (fun g hg ↦ iso26 b q k wk hk g (hg.trans (δ_zero_arrowChain φ ψ)))
  exact bijective_spacesπ₀_pullbackComparison_of_equiv_squares _ _ α β hc
    c.pb d.pb c.pull d.pull c.φ d.φ c.T d.T c.d₂ c.d₀ c.d₁ c.base d.d₂ d.d₀ d.d₁ d.base

private theorem componentEdge26 {P B : KanCat.{u + 2}} (f : P ⟶ B)
    {x y : spaces.{u + 2} _⦋0⦌} (e : spaces.{u + 2}.Edge x y)
    (h : e.edge = (spacesEdgeOfHom f).edge) (hf : Function.Bijective (SSet.mapπ₀ f.hom)) :
    Function.Bijective (spacesπ₀.map (homMk e)) := by
  obtain rfl : x = spaces.ofKan P := e.src_eq.symm.trans ((congrArg _ h).trans (spacesEdgeOfHom f).src_eq)
  obtain rfl : y = spaces.ofKan B := e.tgt_eq.symm.trans ((congrArg _ h).trans (spacesEdgeOfHom f).tgt_eq)
  obtain rfl : e = spacesEdgeOfHom f := SSet.Edge.ext h
  exact (bijective_spacesπ₀_spacesEdgeOfHom_iff f).2 hf

private theorem triangleComparison26 (s : J26 ⊗ J26 ⟶ spaces.{u + 2})
    (σ : arrows26 _⦋2⦌) (h : arrows26.δ 1 σ = (squareHorizEdge s).edge)
    (hp : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm (arrows26.δ 0 σ))))
    (hb : (arrowEndpoint spaces.{u + 2} 1).app (op ⦋2⦌) σ =
      spaces.{u + 2}.σ 0 ((arrowEndpoint spaces.{u + 2} 1).app (op ⦋1⦌) (squareHorizEdge s).edge))
    {P B : KanCat.{u + 2}} (f : P ⟶ B)
    (he : (arrowEndpoint spaces.{u + 2} 0).app (op ⦋1⦌) (arrows26.δ 2 σ) =
      (spacesEdgeOfHom f).edge) (hf : Function.Bijective (SSet.mapπ₀ f.hom))
    (c : Comparison26 s) : c.bijective := by
  obtain ⟨v, φ, pb, hφ, hpb, -⟩ := split26 _ σ h
  rw [hpb] at hp
  let d : Comparison26 s :=
    { v := v
      pb := pb
      pull := hp
      φ := φ
      T := SSet.yonedaEquiv.symm σ
      d₂ := by rw [stdSimplex.δ_comp_yonedaEquiv_symm, hφ]
      d₀ := by rw [stdSimplex.δ_comp_yonedaEquiv_symm, hpb]
      d₁ := by rw [stdSimplex.δ_comp_yonedaEquiv_symm, h]
      base := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_σ_comp,
          SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hb] }
  apply (compare26 rfl c d).2
  unfold Comparison26.bijective
  rw [SSet.mapHomotopyCategory_map_homMk]
  rw [hφ] at he
  exact componentEdge26 f _ he hf

private theorem strictComparison26 {P A B D M : KanCat.{u + 2}}
    (a : P ⟶ A) (l : P ⟶ B) (r : A ⟶ D) (b : B ⟶ D) (w : a ≫ r = l ≫ b)
    (p : M ⟶ A) (t : M ⟶ B) (h : p ≫ r = t ≫ b)
    (hp : IsPullbackSquare (nerveSq26 p t r b h))
    (f : P ⟶ M) (hf : Function.Bijective (SSet.mapπ₀ f.hom))
    (hfp : f ≫ p = a) (hft : f ≫ t = l)
    (c : Comparison26 (nerveSq26 a l r b w)) : c.bijective := by
  let φ : ComposableArrows.mk₁ l ⟶ ComposableArrows.mk₁ t :=
    ComposableArrows.homMk₁ f (𝟙 B) ((Category.comp_id l).trans hft.symm)
  let ψ : ComposableArrows.mk₁ t ⟶ ComposableArrows.mk₁ r :=
    ComposableArrows.homMk₁ p b h.symm
  refine triangleComparison26 _ (arrowChain (ComposableArrows.mk₂ φ ψ)) ?_ ?_ ?_ f ?_ hf c
  · rw [δ_one_arrowChain, horiz26]
    exact congrArg arrowChain (congrArg ComposableArrows.mk₁
      (ComposableArrows.hom_ext₁ hfp (Category.id_comp b)))
  · rw [δ_zero_arrowChain]
    change IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm
      (arrowChain (ComposableArrows.mk₁ (ComposableArrows.homMk₁ p b h.symm :
        ComposableArrows.mk₁ t ⟶ ComposableArrows.mk₁ r)))))
    rw [← vert26]
    change IsPullbackSquare (uncurry (curry (nerveSq26 t p b r h.symm)))
    rw [uncurry_curry, ← swap26 p t r b h, isPullbackSquare_braiding_iff]
    exact hp
  · rw [arrowEndpoint_one_arrowChain, horiz26, arrowEndpoint_one_arrowChain]
    have e : ComposableArrows.mk₁ (ComposableArrows.homMk₁ a b w.symm :
        ComposableArrows.mk₁ l ⟶ ComposableArrows.mk₁ r) ⋙
        (evaluation _ _).obj 1 = ComposableArrows.mk₁ b :=
      ComposableArrows.ext₁ rfl rfl (eq_eqToHom_comp rfl)
    rw [e, σ_strictChain]
    exact congrArg strictChain
      (ComposableArrows.ext₂ rfl rfl rfl (eq_eqToHom_comp rfl) (eq_eqToHom_comp rfl))
  · rw [δ_two_arrowChain]
    exact (endpoint26 l f (𝟙 B) t (by rw [Category.comp_id, hft])
      (SSet.Edge.mk' (arrowChain (ComposableArrows.mk₁ φ))) rfl).1

/-- Use the strict pullback along the replacement fibration. Its comparison
triangle lies over the specified degeneracy of the original bottom edge
after replacement. -/
private theorem gapComparison26 {P A B D : KanCat.{u + 2}}
    (a : P ⟶ A) (l : P ⟶ B) (r : A ⟶ D) (b : B ⟶ D)
    (sq : CommSq l.hom a.hom b.hom r.hom) (R : KanFibrationReplacement b.hom)
    (hg : Function.Bijective (SSet.mapπ₀ (R.gap sq)))
    (c : Comparison26 (nerveSq26 a l r b (ObjectProperty.hom_ext _ sq.w.symm))) :
    c.bijective := by
  let := A.property
  let := D.property
  let : R.obj.KanComplex := R.kanComplex_obj
  let E : KanCat.{u + 2} := ⟨R.obj, R.kanComplex_obj⟩
  let k : B ⟶ E := ObjectProperty.homMk R.i
  let q : E ⟶ D := ObjectProperty.homMk R.p
  have h : k ≫ q = b := ObjectProperty.hom_ext _ R.fac
  have w : a ≫ r = l ≫ b := ObjectProperty.hom_ext _ sq.w.symm
  have w' : a ≫ r = (l ≫ k) ≫ q := by rw [Category.assoc, h, w]
  obtain ⟨d⟩ := comparisonExists26 (nerveSq26 a (l ≫ k) r q w')
  apply (replace26 a l r b w q k h R.hasSimplicialHomotopyInverse c d).2
  have H := IsPullback.of_hasPullback R.p r.hom
  let M : KanCat.{u + 2} := ⟨pullback R.p r.hom, kanComplex_of_isPullback H⟩
  let p : M ⟶ A := ObjectProperty.homMk (pullback.snd R.p r.hom)
  let t : M ⟶ E := ObjectProperty.homMk (pullback.fst R.p r.hom)
  let f : P ⟶ M := ObjectProperty.homMk (R.gap sq)
  exact strictComparison26 a (l ≫ k) r q w' p t (ObjectProperty.hom_ext _ H.w.symm)
    (isPullbackSquare_strictKanSquareNerve_of_fibration_bottom _ _ _ _ H.flip) f hg
    (ObjectProperty.hom_ext _ (R.gap_snd sq)) (ObjectProperty.hom_ext _ (R.gap_fst sq)) d

private theorem transfer26 {P A B D : KanCat.{u + 2}}
    {a : P ⟶ A} {l : P ⟶ B} {r : A ⟶ D} {b : B ⟶ D}
    {s : J26 ⊗ J26 ⟶ spaces.{u + 2}}
    (ha : SSet.yonedaEquiv (SSet.ι₀ ≫ s) = (spacesEdgeOfHom a).edge)
    (hb : SSet.yonedaEquiv (SSet.ι₁ ≫ s) = (spacesEdgeOfHom b).edge)
    (hl : SSet.yonedaEquiv (leftCylinderEndpoint 0 J26 ≫ s) = (spacesEdgeOfHom l).edge)
    (hr : SSet.yonedaEquiv (leftCylinderEndpoint 1 J26 ≫ s) = (spacesEdgeOfHom r).edge)
    (lo : strict26 (lowerSquareTriangle ≫ s)) (hi : strict26 (upperSquareTriangle ≫ s))
    (sq : CommSq l.hom a.hom b.hom r.hom) (R : KanFibrationReplacement b.hom)
    (hg : Function.Bijective (SSet.mapπ₀ (R.gap sq))) :
    ∀ c : Comparison26 s, c.bijective := by
  have hs : IsSquareWithSides s (spacesEdgeOfHom a) (spacesEdgeOfHom l)
      (spacesEdgeOfHom r) (spacesEdgeOfHom b) :=
    ⟨(Equiv.symm_apply_eq _).2 ha.symm, (Equiv.symm_apply_eq _).2 hl.symm,
      (Equiv.symm_apply_eq _).2 hr.symm, (Equiv.symm_apply_eq _).2 hb.symm⟩
  rw [identify26 sq.w.symm hs lo hi]
  exact gapComparison26 a l r b sq R hg

/-- At every test object W, every pullback comparison of the actual action
of the slice functor induces a bijection on components. -/
private theorem sliceActionBij26 [Z.Quasicategory] (ht : IsFinal Z t)
    (W : Z _⦋0⦌) (f : Z.Edge X t) :
    letI : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory :=
      (quasicategory_ulift_iff Z).2 inferInstance
    letI : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
    let s := actionSquare26 (etaleSliceOpFunctor hZ) (ULift.up W) (uliftEdge f)
    ∀ c : Comparison26 s, c.bijective := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory :=
    (quasicategory_ulift_iff Z).2 inferInstance
  let : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  intro s
  obtain ⟨ha, hb, hl, hr, sq, ⟨R⟩, hg⟩ := sliceGap26 hZ ht W f
  obtain ⟨-, -, lo, hi, -⟩ := sliceAction26 hZ ht W f
  exact transfer26 ha hb hl hr (lo.symm ▸ strictPost26 _ _ _ 1 0)
    (hi.symm ▸ strictPost26 _ _ _ 0 1) sq R (hg R)

/-- Apply the action result in the orientation of the two-variable formula
for the tautological transformation. The test square can have its own
pullback and its own factorization triangle. -/
private theorem sliceActionComparison26 [Z.Quasicategory] (ht : IsFinal Z t)
    (W : Z _⦋0⦌) (f : Z.Edge X t) (s : J26 ⊗ J26 ⟶ spaces.{u + 2}) :
    letI : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory :=
      (quasicategory_ulift_iff Z).2 inferInstance
    letI : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
    let a := actionSquare26 (etaleSliceOpFunctor hZ) (ULift.up W) (uliftEdge f)
    ∀ (α : SSet.HomotopyCategory.mk (X := arrows26)
          (SSet.functionSpaceVertexEquiv _ _ (SSet.ι₀ ≫ s)) ≅
        SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ _ (SSet.ι₀ ≫ a)))
      (β : SSet.HomotopyCategory.mk (X := arrows26)
          (SSet.functionSpaceVertexEquiv _ _ (SSet.ι₁ ≫ s)) ≅
        SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ _ (SSet.ι₁ ≫ a))),
      homMk (squareVertEdge s) = α.hom ≫ homMk (squareVertEdge a) ≫ β.inv →
      ∀ c : Comparison26 s,
        Function.Bijective (spacesπ₀.map
          ((SSet.mapHomotopyCategory (arrowEndpoint spaces.{u + 2} 0)).map (homMk c.φ))) := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory :=
    (quasicategory_ulift_iff Z).2 inferInstance
  let : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  intro a α β h c
  obtain ⟨d⟩ := comparisonExists26 a
  exact (bijective_spacesπ₀_pullbackComparison_of_equiv_squares s a α β h
    c.pb d.pb c.pull d.pull c.φ d.φ c.T d.T c.d₂ c.d₀ c.d₁ c.base d.d₂ d.d₀ d.d₁ d.base).2
      (sliceActionBij26 hZ ht W f d)

end
end HigherToposTheory.EtaleRepresentableUniversal

end

section
/-! HTT Remark 6.3.5.26, p. 630. Evaluate the tautological cylinder in
the representable test, preserving both changes of coordinates. -/

open CategoryTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SiteSheaves (uliftEdge)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal
noncomputable section

set_option backward.isDefEq.respectTransparency false

section
variable {K : SSet.{u + 3}} (k : J26 ⟶ K)
  {F G F' G' : K ⟶ spaces.{u + 2}}

private theorem evalZero26 (H : SSet.Homotopy F G) :
    k ≫ F = SSet.ι₀ ≫ k ▷ J26 ≫ H.h := by
  change k ≫ F = k ≫ SSet.ι₀ ≫ H.h
  rw [H.h₀]

private theorem evalOne26 (H : SSet.Homotopy F G) :
    k ≫ G = SSet.ι₁ ≫ k ▷ J26 ≫ H.h := by
  change k ≫ G = k ≫ SSet.ι₁ ≫ H.h
  rw [H.h₁]

private theorem evalHom26 (H : SSet.Homotopy F G) :
    natTransWhiskerLeft k (evalZero26 k H) (evalOne26 k H) (natTransHom H) =
      homMk (squareVertEdge (k ▷ J26 ≫ H.h)) := by
  let H' : SSet.Homotopy (SSet.ι₀ ≫ k ▷ J26 ≫ H.h) (SSet.ι₁ ≫ k ▷ J26 ≫ H.h) :=
    { h := k ▷ J26 ≫ H.h
      h₀ := rfl
      h₁ := rfl
      rel := ((SSet.Subcomplex.isInitialBot (X := J26)).isInitialObj
        (tensorRight J26)).hom_ext _ _ }
  exact natTransWhiskerLeft_natTransHom k _ _ H H' rfl

private theorem evalConjugacy26 (H : SSet.Homotopy F G) (A : SSet.Homotopy F' G')
    (p : functorHomotopyObj F ⟶ functorHomotopyObj F')
    (q : functorHomotopyObj G' ⟶ functorHomotopyObj G) [IsIso p] [IsIso q]
    (h : natTransHom H = p ≫ natTransHom A ≫ q) :
    let s := k ▷ J26 ≫ H.h
    let a := k ▷ J26 ≫ A.h
    ∃ (α : functorHomotopyObj (SSet.ι₀ ≫ s) ≅ functorHomotopyObj (SSet.ι₀ ≫ a))
      (β : functorHomotopyObj (SSet.ι₁ ≫ s) ≅ functorHomotopyObj (SSet.ι₁ ≫ a)),
      homMk (squareVertEdge s) = α.hom ≫ homMk (squareVertEdge a) ≫ β.inv := by
  let l := natTransWhiskerLeft k (evalZero26 k H) (evalZero26 k A) p
  let r := natTransWhiskerLeft k (evalOne26 k A) (evalOne26 k H) q
  have : IsIso l := by unfold l natTransWhiskerLeft; infer_instance
  have : IsIso r := by unfold r natTransWhiskerLeft; infer_instance
  refine ⟨asIso l, (asIso r).symm, ?_⟩
  have e := congrArg (natTransWhiskerLeft k (evalZero26 k H) (evalOne26 k H)) h
  rw [natTransWhiskerLeft_comp k _ (evalZero26 k A) _ p,
    natTransWhiskerLeft_comp k _ (evalOne26 k A) _ (natTransHom A),
    evalHom26, evalHom26] at e
  exact e

end

variable {Z : SSet.{u + 1}} [Z.Quasicategory] (hZ : IsInfinityTopos.{u, u + 1} Z)
  {X t : Z _⦋0⦌}

/-- Restrict the value-raised cylinder to W in the contravariant variable
and to the given edge in the covariant variable. -/
private def tautEvalSquare26 (W : Z _⦋0⦌) (f : Z.Edge X t)
    (H : SSet.Homotopy (smallToLargeSheaves.{u} Z) (sliceRepresentableSheafFunctor hZ)) :
    J26 ⊗ J26 ⟶ spaces.{u + 2} :=
  (interval26 ≫ U26.map (lift (SSet.const (SSet.opObjEquiv.symm (ULift.up W)))
    (SSet.yonedaEquiv.symm (uliftEdge f).edge))) ▷ J26 ≫ (twoVarNatTransHomotopy H).h

private theorem tautEvalConjugacy26 (W : Z _⦋0⦌) (f : Z.Edge X t)
    (H : SSet.Homotopy (smallToLargeSheaves.{u} Z) (sliceRepresentableSheafFunctor hZ))
    (hH : natTransHom H = tautSliceNatTrans hZ) :
    letI : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory :=
      (quasicategory_ulift_iff Z).2 inferInstance
    letI : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
    let s := tautEvalSquare26 hZ W f H
    let a := actionSquare26 (etaleSliceOpFunctor hZ) (ULift.up W) (uliftEdge f)
    ∃ (α : functorHomotopyObj (SSet.ι₀ ≫ s) ≅ functorHomotopyObj (SSet.ι₀ ≫ a))
      (β : functorHomotopyObj (SSet.ι₁ ≫ s) ≅ functorHomotopyObj (SSet.ι₁ ≫ a)),
      homMk (squareVertEdge s) = α.hom ≫ homMk (squareVertEdge a) ≫ β.inv := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory :=
    (quasicategory_ulift_iff Z).2 inferInstance
  let : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have h := (twoVarHoFunctor_map_natTransHom_eq H).symm
  rw [hH] at h
  have e := h.trans (twoVarHoFunctor_map_tautSliceNatTrans_eq hZ)
  let B := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z
  let k : J26 ⟶ U26.obj (B.op ⊗ B) := interval26 ≫ U26.map
    (lift (SSet.const (SSet.opObjEquiv.symm (ULift.up W)))
      (SSet.yonedaEquiv.symm (uliftEdge f).edge))
  refine @evalConjugacy26 _ k _ _ _ _ (twoVarNatTransHomotopy H)
    (twoVarActionHomotopy (etaleSliceOpFunctor hZ)) _ _ _ ?_ e
  unfold natTransWhiskerLeft
  infer_instance

/-- Every representative of the tautological transformation has bijective
comparison on components at every W and every edge to a final object. -/
private theorem tautEvalBij26 (ht : IsFinal Z t) (W : Z _⦋0⦌) (f : Z.Edge X t)
    (H : SSet.Homotopy (smallToLargeSheaves.{u} Z) (sliceRepresentableSheafFunctor hZ))
    (hH : natTransHom H = tautSliceNatTrans hZ) :
    ∀ c : Comparison26 (tautEvalSquare26 hZ W f H), c.bijective := by
  obtain ⟨α, β, e⟩ := tautEvalConjugacy26 hZ W f H hH
  exact sliceActionComparison26 hZ ht W f (tautEvalSquare26 hZ W f H) α β e

/-- One representative works simultaneously for all tests. -/
private theorem existsTautEvalBij26 :
    ∃ H : SSet.Homotopy (smallToLargeSheaves.{u} Z) (sliceRepresentableSheafFunctor hZ),
      natTransHom H = tautSliceNatTrans hZ ∧
      ∀ {X t : Z _⦋0⦌}, IsFinal Z t → ∀ (W : Z _⦋0⦌) (f : Z.Edge X t)
        (c : Comparison26 (tautEvalSquare26 hZ W f H)), c.bijective := by
  obtain ⟨H, hH⟩ := exists_natTransHom_eq (tautSliceNatTrans hZ)
  exact ⟨H, hH, fun ht W f ↦ tautEvalBij26 hZ ht W f H hH⟩

end
end HigherToposTheory.EtaleRepresentableUniversal

end
