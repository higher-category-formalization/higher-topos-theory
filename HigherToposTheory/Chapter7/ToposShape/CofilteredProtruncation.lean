module

public import HigherToposTheory.Chapter7.ToposShape.PostnikovProtruncation
public import HigherToposTheory.Chapter7.ToposShape.CofilteredProSpacePresentation
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter7.PostnikovTowerExtension
import HigherToposTheory.Chapter5.PresheafRecognition
import all HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.SiftedColimitPreservation
import all HigherToposTheory.Chapter5.AccessibleSmallSetLocalization
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import all HigherToposTheory.Chapter5.GeneratedLocalSmallness
import all HigherToposTheory.Chapter7.ToposShape.PostnikovProtruncation
import HigherToposTheory.Chapter7.InfinityToposPoints
import LeanFormalizations.Quasicategories.KappaFilteredProducts

/-!
# Postnikov presentations of pro-spaces

Coherent Postnikov towers on a small cofiltered diagram of representing spaces
give a small cofiltered presentation on finitely truncated tests.
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.PostnikovTowers (pretowerNerve)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

private abbrev RC (K : SSet.{u + 1}) := simplicialJoin K (Δ[0] : SSet.{u + 1})
private abbrev base (K : SSet.{u + 1}) := simplicialJoinInl K (Δ[0] : SSet.{u + 1})
private abbrev tip (K : SSet.{u + 1}) := simplicialJoinInr K (Δ[0] : SSet.{u + 1})
private abbrev N := pretowerNerve.{u + 1}
private abbrev X := spaces.{u}
private abbrev T := postnikovIndex.{u + 1}
private abbrev charter : RC N ⟶ T.op :=
  (EndpointChain.topFlagRightConeChart (ULift.{u + 1} ℕ)).hom ≫
    (opFunctorCompOpFunctorIso.app postnikovNerve.{u + 1}).inv

private theorem constant_vertex {A B : SSet.{u + 1}} (a : A _⦋0⦌) (b : B _⦋0⦌) :
    (SSet.const a : B ⟶ A).app (op ⦋0⦌) b = a := by
  calc
    _ = SSet.yonedaEquiv (SSet.const b ≫ (SSet.const a : B ⟶ A)) := by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    _ = a := by rw [SSet.comp_const, SSet.yonedaEquiv_const]

set_option backward.isDefEq.respectTransparency false in
private theorem towerSlice {I : SSet.{u + 1}}
    (s : I ⟶ (postnikovTowers X).toSSet) (i : I _⦋0⦌) :
    let v := (s ≫ (postnikovTowers X).ι).app (op ⦋0⦌) i
    let f := towerVertexDiagram v
    IsPostnikovTower f ∧
      lift (𝟙 T) (SSet.const i) ≫ uncurry (s ≫ (postnikovTowers X).ι) = f := by
  dsimp only
  constructor
  · exact (mem_fullSubcategory_obj_zero _ _).1 (s.app (op ⦋0⦌) i).property
  · unfold towerVertexDiagram
    rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
      uncurry_natural_left (SSet.const i) (s ≫ (postnikovTowers X).ι),
      lift_whiskerLeft_assoc, SSet.const_comp, constant_vertex]

/-- The opposite of a coherent family of chosen towers, with the cone variable first. -/
private def towerFamily {I : SSet.{u + 1}} (s : I.op ⟶ (postnikovTowers X).toSSet) :
    RC N ⊗ I ⟶ X.op :=
  (charter ⊗ₘ (opFunctorCompOpFunctorIso.app I).inv) ≫ (opProdIso T I.op).inv ≫
    opFunctor.map (uncurry (s ≫ (postnikovTowers X).ι))

set_option backward.isDefEq.respectTransparency false in
private theorem towerFamily_slice {I : SSet.{u + 1}}
    (s : I.op ⟶ (postnikovTowers X).toSSet) (i : I _⦋0⦌) :
    lift (𝟙 (RC N)) (SSet.const i) ≫ towerFamily s =
      charter ≫ opFunctor.map (towerVertexDiagram
        ((s ≫ (postnikovTowers X).ι).app (op ⦋0⦌) (opObjEquiv.symm i))) := by
  have hLift : lift (𝟙 (RC N)) (SSet.const i) ≫
      (charter ⊗ₘ (opFunctorCompOpFunctorIso.app I).inv) ≫ (opProdIso T I.op).inv =
      charter ≫ opFunctor.map (lift (𝟙 T) (SSet.const (opObjEquiv.symm i))) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro v
    rfl
  simp only [towerFamily, Category.assoc, reassoc_of% hLift, ← Functor.map_comp,
    (towerSlice s (opObjEquiv.symm i)).2]

set_option backward.isDefEq.respectTransparency false in
private theorem towerFamily_tip {I : SSet.{u + 1}}
    (s : I.op ⟶ (postnikovTowers X).toSSet) :
    lift (SSet.const (simplicialRightConeVertex N)) (𝟙 I) ≫ towerFamily s =
      (opFunctorCompOpFunctorIso.app I).inv ≫ opFunctor.map (s ≫ postnikovEvalTop X) := by
  have ht : charter.app (op ⦋0⦌) (simplicialRightConeVertex N) =
      opObjEquiv.symm postnikovTopVertex.{u + 1} := by
    change SSet.yonedaEquiv (tip N ≫ charter) = _
    have he : tip N ≫ (EndpointChain.topFlagRightConeChart (ULift.{u + 1} ℕ)).hom =
        SSet.const (postnikovTopNerveVertex.{u + 1}) :=
      EndpointChain.topFlagRightConeChart_apex _
    rw [charter, ← Category.assoc, he, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  have hLift : lift (SSet.const (simplicialRightConeVertex N)) (𝟙 I) ≫
      (charter ⊗ₘ (opFunctorCompOpFunctorIso.app I).inv) ≫ (opProdIso T I.op).inv =
      (opFunctorCompOpFunctorIso.app I).inv ≫
        opFunctor.map (lift (SSet.const postnikovTopVertex.{u + 1}) (𝟙 I.op)) := by
    have h : lift (SSet.const (simplicialRightConeVertex N)) (𝟙 I) ≫
        (charter ⊗ₘ (opFunctorCompOpFunctorIso.app I).inv) =
          lift (SSet.const (opObjEquiv.symm postnikovTopVertex.{u + 1}))
            (opFunctorCompOpFunctorIso.app I).inv := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
        exact congrArg SSet.const ht
      · simp
    rw [← Category.assoc, h]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro v
    rfl
  have hTop : s ≫ postnikovEvalTop X = lift (SSet.const postnikovTopVertex.{u + 1}) (𝟙 I.op) ≫
      uncurry (s ≫ (postnikovTowers X).ι) := by
    unfold postnikovEvalTop
    rw [← Category.assoc, comp_towerEvalTop]
  simp only [towerFamily, reassoc_of% hLift, ← Functor.map_comp, hTop]

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_towerFamily_slice {I : SSet.{u + 1}}
    (s : I.op ⟶ (postnikovTowers X).toSSet) (i : I _⦋0⦌)
    {t : X _⦋0⦌} {n : ℤ} (ht : IsTruncatedObject n t) :
    IsColimitDiagram (lift (𝟙 (RC N)) (SSet.const i) ≫ towerFamily s ≫
      spacesCorepresentableFamily ≫ evalAtVertex t X) := by
  rw [← Category.assoc, ← Category.assoc, towerFamily_slice]
  let F := towerVertexDiagram ((s ≫ (postnikovTowers X).ι).app (op ⦋0⦌) (opObjEquiv.symm i))
  simpa only [postnikovMappingCocone, charter, Category.assoc, F] using
    isColimitDiagram_postnikovMappingCocone_eval (F := F) (towerSlice s (opObjEquiv.symm i)).1 ht

set_option backward.isDefEq.respectTransparency false in
private theorem towerFamily_stage {I : SSet.{u + 1}}
    (s : I.op ⟶ (postnikovTowers X).toSSet) (v : (N ⊗ I) _⦋0⦌) :
    ∃ n : ℤ, IsTruncatedObject n (opObjEquiv (((base N ▷ I) ≫ towerFamily s).app (op ⦋0⦌) v)) := by
  rcases v with ⟨a, i⟩
  let j := opObjEquiv.symm i
  let f := towerVertexDiagram ((s ≫ (postnikovTowers X).ι).app (op ⦋0⦌) j)
  let n := (a.obj 0).down
  have ha : a = ComposableArrows.mk₀ (ULift.up n) := ComposableArrows.ext₀ rfl
  have hb : (((base N ▷ I) ≫ towerFamily s).app (op ⦋0⦌) (a, i)) =
      (charter ≫ opFunctor.map f).app (op ⦋0⦌) ((base N).app (op ⦋0⦌) a) := by
    refine Eq.trans ?_ (congrArg (fun g : RC N ⟶ X.op ↦
      g.app (op ⦋0⦌) ((base N).app (op ⦋0⦌) a)) (towerFamily_slice s i))
    have he : base N ≫ lift (𝟙 (RC N)) (SSet.const i) = lift (base N) (SSet.const i) := by
      rw [comp_lift, Category.comp_id, SSet.comp_const]
    have heval : (lift (𝟙 (RC N)) (SSet.const i) ≫ towerFamily s).app (op ⦋0⦌)
        ((base N).app (op ⦋0⦌) a) =
        ((lift (base N) (SSet.const i)) ≫ towerFamily s).app (op ⦋0⦌) a := by
      rw [← NatTrans.comp_app_apply, ← Category.assoc, he]
    rw [heval]
    change (towerFamily s).app (op ⦋0⦌) ((base N).app (op ⦋0⦌) a, i) = _
    have hpair : (lift (base N) (SSet.const i)).app (op ⦋0⦌) a =
        ((base N).app (op ⦋0⦌) a, i) := by
      apply Prod.ext
      · exact congrArg (fun g : N ⟶ RC N ↦ g.app (op ⦋0⦌) a) (lift_fst (base N) (SSet.const i))
      · exact (congrArg (fun g : N ⟶ I ↦ g.app (op ⦋0⦌) a)
          (lift_snd (base N) (SSet.const i))).trans (constant_vertex i a)
    rw [NatTrans.comp_app_apply, hpair]
  rw [hb, ha]
  have hn : opObjEquiv ((charter ≫ opFunctor.map f).app (op ⦋0⦌)
      ((base N).app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up n)))) =
      f.app (op ⦋0⦌) (postnikovNatVertex n) := by
    change opObjEquiv (((base N ≫ charter) ≫ opFunctor.map f).app (op ⦋0⦌) _) = _
    have he : base N ≫ (EndpointChain.topFlagRightConeChart (ULift.{u + 1} ℕ)).hom =
        PostnikovTowers.pretowerNerveIncl.{u + 1} := EndpointChain.topFlagRightConeChart_base _
    rw [charter, ← Category.assoc, he]
    rfl
  rw [hn]
  exact ⟨n, (towerSlice s j).1.isTruncatedObject n⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_productColimit {A I J : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (p : RC A ⊗ I ⟶ (ihom J).obj X) (q : RC I ⟶ (ihom J).obj X)
    (hq : IsColimitDiagram q)
    (hqbase : base I ≫ q = lift (SSet.const (simplicialRightConeVertex A)) (𝟙 I) ≫ p)
    (hp : ∀ i : I _⦋0⦌, IsColimitDiagram (lift (𝟙 (RC A)) (SSet.const i) ≫ p)) :
    ∃ r : RC (A ⊗ I) ⟶ (ihom J).obj X,
      base (A ⊗ I) ≫ r = (base A ▷ I) ≫ p ∧
      IsColimitDiagram r ∧ colimitConeApex r = colimitConeApex q := by
  let D := (ihom J).obj X
  let : D.Quasicategory := quasicategory_ihom _ _
  let hExists (a : (RC A) _⦋0⦌) :=
    exists_colimitDiagram_functorSpaces (curry p ≫ evalAtVertex a D)
  obtain ⟨Q, hQbase, hQ⟩ := exists_colimitDiagram_functorSimplicialSet (curry p) hExists
  change base I ≫ Q = curry p at hQbase
  let H := uncurry Q
  let c := productConeComparison A I ≫ H
  let row := atFirst (tip A) (RC I) ≫ H
  have hH : (RC A ◁ base I) ≫ H = p := by
    rw [← uncurry_natural_left, hQbase, uncurry_curry]
  have hRow : row = Q ≫ evalAtVertex (simplicialRightConeVertex A) D := by
    rw [comp_evalAtVertex]
    change lift (stdSimplex.isTerminalObj₀.from (RC I) ≫ tip A) (𝟙 (RC I)) ≫ H = _
    rw [toPoint_comp_eq_const]
    rfl
  have hRowCol : IsColimitDiagram row := by
    rw [hRow]
    refine (isColimitDiagram_functorSimplicialSet_iff Q (fun a ↦ ?_)).1 hQ _
    rw [show simplicialRightConeDiagram.app I ≫ Q = curry p from hQbase]
    exact hExists a
  have hC : IsColimitDiagram c := by
    apply isColimitDiagram_productCone H _ hRowCol
    intro i
    change IsColimitDiagram (lift (𝟙 (RC A))
      (stdSimplex.isTerminalObj₀.from (RC A) ≫ i ≫ base I) ≫ H)
    have he : lift (𝟙 (RC A)) (stdSimplex.isTerminalObj₀.from (RC A) ≫ i ≫ base I) =
        lift (𝟙 (RC A)) (stdSimplex.isTerminalObj₀.from (RC A) ≫ i) ≫ (RC A ◁ base I) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
    rw [he, Category.assoc, hH, toPoint_comp_eq_const]
    exact hp _
  have hCbase : base (A ⊗ I) ≫ c = (base A ▷ I) ≫ p := by
    rw [← Category.assoc, coneBase_productConeComparison, Category.assoc, hH]
  have hRowBase : base I ≫ row = base I ≫ q := by
    rw [hRow, ← Category.assoc, hQbase, comp_evalAtVertex, uncurry_curry, hqbase]
  have hTip : tip (A ⊗ I) ≫ productConeComparison A I = tip I ≫ atFirst (tip A) (RC I) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [productConeComparison, atFirst, simplicialJoinInr_naturality, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (tip I ≫ stdSimplex.isTerminalObj₀.from (RC I)) (𝟙 _)]
    · simp [productConeComparison, atFirst, simplicialJoinInr_naturality, ← Category.assoc]
  have hApex : colimitConeApex c = colimitConeApex row := by
    change SSet.yonedaEquiv (tip (A ⊗ I) ≫ (productConeComparison A I ≫ H)) =
      SSet.yonedaEquiv (tip I ≫ (atFirst (tip A) (RC I) ≫ H))
    rw [← Category.assoc, hTip, Category.assoc]
  obtain ⟨e⟩ := nonempty_iso_colimitConeApex hq hRowCol hRowBase.symm
  obtain ⟨r, hr, htip, hbase⟩ := LocalEquivalences.exists_colimitCone_with_apex c hC
    (colimitConeApex q) (e ≪≫ eqToIso (congrArg HomotopyCategory.mk hApex.symm))
  exact ⟨r, hbase.trans hCbase, hr, htip⟩

/-- A cofiltered presentation of the restriction of a pro-space to the finitely
truncated tests, by actual finitely truncated spaces. -/
public structure CofilteredProtruncationPresentation (x : proSpaces.{u} _⦋0⦌) where
  /-- Index of the representing spaces. -/
  index : SSet.{u + 1}
  /-- Simplices in the index are small in the universe of the representing spaces. -/
  smallIndex : FunctorToTypes.Small.{u} index
  /-- The opposite of the index is filtered. -/
  filteredOpposite : HigherToposTheory.IsKappaFiltered index.op Cardinal.aleph0.{u}
  /-- The actual finitely truncated stages and transitions. -/
  diagram : index ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet
  /-- The limit cone in the opposite of the test functor quasicategory. -/
  cone : simplicialLeftCone index ⟶ ((ihom (finitelyTruncatedObjects spaces.{u}).toSSet).obj spaces.{u}).op
  /-- The base is the displayed diagram under the original representable inclusion and restriction. -/
  cone_base : simplicialLeftConeDiagram.app index ≫ cone =
    diagram ≫ (finitelyTruncatedObjects spaces.{u}).ι ≫ spacesToProSpaces ≫ (restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι)
  /-- The apex is the restriction of the supplied pro-space. -/
  cone_apex : cone.app (op ⦋0⦌) (simplicialLeftConeVertex index) =
    (restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι).app (op ⦋0⦌) x
  /-- The cone exhibits its apex as the limit of the diagram. -/
  isLimit : IsLimitDiagram cone

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the chosen limit cone to a diagram of finitely truncated tests
preserves its limit property as a cone of functors on that diagram. -/
public theorem CofilteredProtruncationPresentation.isLimitDiagram_pre
    {x : proSpaces.{u} _⦋0⦌} (P : CofilteredProtruncationPresentation x)
    {J : SSet.{u + 1}} (j : J ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet) :
    IsLimitDiagram (P.cone ≫ opFunctor.map ((MonoidalClosed.pre j).app spaces.{u})) := by
  let : FunctorToTypes.Small.{u} P.index.op := fun n ↦ P.smallIndex _
  let A := (ihom (finitelyTruncatedObjects spaces.{u}).toSSet).obj spaces.{u}
  let B := (ihom J).obj spaces.{u}
  let G : A ⟶ B := (MonoidalClosed.pre j).app spaces.{u}
  let : B.Quasicategory := quasicategory_ihom _ _
  let : B.op.Quasicategory := quasicategory_op
  let : B.op.op.Quasicategory := quasicategory_op
  let eA : A.op.op ≅ A := opFunctorCompOpFunctorIso.app A
  let eB : B.op.op ≅ B := opFunctorCompOpFunctorIso.app B
  let q : simplicialRightCone P.index.op ⟶ A.op.op := oppositeLimitConeDiagram P.cone
  have hq : IsColimitDiagram q := (isLimitDiagram_iff_isColimitDiagram_opposite _).1 P.isLimit
  change IsLimitDiagram (P.cone ≫ opFunctor.map G)
  apply (isLimitDiagram_iff_isColimitDiagram_opposite _).2
  apply (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso eB.hom) _).1
  have h : oppositeLimitConeDiagram (P.cone ≫ opFunctor.map G) ≫ eB.hom =
      (q ≫ eA.hom) ≫ G := by
    have hn : opFunctor.map (opFunctor.map G) ≫ eB.hom = eA.hom ≫ G :=
      opFunctorCompOpFunctorIso.hom.naturality G
    simp only [q, oppositeLimitConeDiagram, Functor.map_comp, Category.assoc, hn]
  rw [h]
  exact isColimitDiagram_spaceFamily_pre j (isColimitDiagram_postcomp_iso eA q hq)

/-- The finite stages of a coherent family of Postnikov towers, with both the
Postnikov transitions and the transitions between towers. -/
public def postnikovRefinementStages {I : SSet.{u + 1}}
    (s : I.op ⟶ (postnikovTowers spaces.{u}).toSSet) :
    (pretowerNerve.{u + 1} ⊗ I).op ⟶ spaces.{u} :=
  opFunctor.map ((base N ▷ I) ≫ towerFamily s) ≫ (opFunctorCompOpFunctorIso.app spaces.{u}).hom

/-- A Postnikov refinement over a specified diagram of representing spaces.
The tower at infinity recovers the specified diagram, and the limit cone is
indexed by all the finite stages of the same family. -/
public structure CofilteredPostnikovRefinement {I : SSet.{u + 1}}
    (d : I ⟶ spaces.{u}.op) (x : proSpaces.{u} _⦋0⦌) where
  /-- The coherent family of actual Postnikov towers. -/
  towers : I.op ⟶ (postnikovTowers spaces.{u}).toSSet
  /-- Evaluation at infinity returns the original space diagram. -/
  towers_top : towers ≫ postnikovEvalTop spaces.{u} =
    opFunctor.map d ≫ (opFunctorCompOpFunctorIso.app spaces.{u}).hom
  /-- The limiting diagram of finitely truncated tests. -/
  presentation : CofilteredProtruncationPresentation x
  /-- Its index is the product of the finite Postnikov stages and the original index. -/
  index_eq : presentation.index = (pretowerNerve.{u + 1} ⊗ I).op
  /-- Its diagram reads back the actual finite stages and transitions of the family. -/
  diagram_eq : eqToHom index_eq.symm ≫ presentation.diagram ≫
    (finitelyTruncatedObjects spaces.{u}).ι = postnikovRefinementStages towers

set_option backward.isDefEq.respectTransparency false in
private theorem exists_coherentTowerFamily {I : SSet.{u + 1}} (d : I ⟶ X.op) :
    ∃ s : I.op ⟶ (postnikovTowers X).toSSet,
      (s ≫ postnikovEvalTop X = opFunctor.map d ≫ (opFunctorCompOpFunctorIso.app X).hom) ∧
      lift (SSet.const (simplicialRightConeVertex N)) (𝟙 I) ≫ towerFamily s = d := by
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialKanFibrations
    (trivialKanFibrations_postnikovEvalTop (X := X)
      (fun n ↦ isInfinityTopos_spaces.{u}.isReflectiveSubcategory_truncated (n := (n : ℤ)) (by omega)))
  let e := opFunctorCompOpFunctorIso.{u + 1}
  let s := opFunctor.map d ≫ (e.app X).hom ≫ σ
  have hs : s ≫ postnikovEvalTop X = opFunctor.map d ≫ (e.app X).hom := by
    simp only [s, Category.assoc, hσ]
    exact congrArg (opFunctor.map d ≫ ·) (Category.comp_id (e.app X).hom)
  refine ⟨s, hs, ?_⟩
  have he : opFunctor.map (e.app X).hom = (e.app X.op).hom := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  have hn := e.inv.naturality d
  change d ≫ (e.app X.op).inv = (e.app I).inv ≫ opFunctor.map (opFunctor.map d) at hn
  rw [towerFamily_tip, hs, Functor.map_comp, he, ← Category.assoc, ← hn, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Refine a specified small cofiltered space diagram using its given colimit of
corepresentables. The comparison keeps the specified pro-space at the apex. -/
public theorem exists_cofilteredPostnikovRefinement {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (d : I ⟶ spaces.{u}.op) (x : proSpaces.{u} _⦋0⦌)
    (hI : HigherToposTheory.IsKappaFiltered I Cardinal.aleph0.{u})
    (q : simplicialRightCone I ⟶ (ihom spaces.{u}).obj spaces.{u})
    (hb : simplicialRightConeDiagram.app I ≫ q = d ≫ spacesCorepresentableFamily)
    (hq : IsColimitDiagram q) (htip : colimitConeApex q = (opObjEquiv x).val) :
    Nonempty (CofilteredPostnikovRefinement d x) := by
  let hNsmall : FunctorToTypes.Small.{u} N := small_nerve_uliftNat
  let J := (finitelyTruncatedObjects spaces.{u}).toSSet
  let j : J ⟶ X := (finitelyTruncatedObjects spaces.{u}).ι
  let Q := q ≫ (MonoidalClosed.pre j).app X
  obtain ⟨s, htop, hs⟩ := exists_coherentTowerFamily d
  let D := (base N ▷ I) ≫ towerFamily s
  let p := towerFamily s ≫ spacesCorepresentableFamily ≫ (MonoidalClosed.pre j).app X
  have hQbase : base I ≫ Q = lift (SSet.const (simplicialRightConeVertex N)) (𝟙 I) ≫ p := by
    change base I ≫ q = d ≫ spacesCorepresentableFamily at hb
    change lift (SSet.const (simplicialRightConeVertex N)) (𝟙 I) ≫ towerFamily s = d at hs
    simp only [Q, p, ← Category.assoc, hb]
    rw [hs]
  have hFiber (i : I _⦋0⦌) :
      IsColimitDiagram (lift (𝟙 (RC N)) (SSet.const i) ≫ p) := by
    let : FunctorToTypes.Small.{u} N := hNsmall
    apply (isColimitDiagram_functorSpaces_iff _).2
    intro t
    simp only [p, Category.assoc, evalAtVertex_pre]
    obtain ⟨n, ht⟩ := (mem_fullSubcategory_obj_zero _ _).1 t.property
    exact isColimitDiagram_towerFamily_slice s i ht
  obtain ⟨r, hrbase, hr, hrtip⟩ := exists_productColimit p Q
    (isColimitDiagram_spaceFamily_pre j hq) hQbase hFiber
  let P := N ⊗ I
  let f := postnikovRefinementStages s
  have hRange : Subcomplex.range f ≤ (finitelyTruncatedObjects spaces.{u}) := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    change ∃ n : ℤ, IsTruncatedObject n (opObjEquiv (D.app (op ⦋0⦌) (opObjEquiv v)))
    exact towerFamily_stage s (opObjEquiv v)
  let g := Subcomplex.lift f hRange
  let c := oppositeCoconeDiagram r
  have hPSmall : FunctorToTypes.Small.{u} P.op := by
    intro n
    change Small.{u} (N.obj n × I.obj n)
    let : Small.{u} (N.obj n) := hNsmall n
    let : Small.{u} (I.obj n) := ‹FunctorToTypes.Small.{u} I› n
    infer_instance
  have hFilt : HigherToposTheory.IsKappaFiltered P.op.op Cardinal.aleph0.{u} := by
    have hfI : LeanFormalizations.Quasicategories.IsKappaFiltered I Cardinal.aleph0.{u} :=
      (HigherToposTheory.isKappaFiltered_iff_shared I _).1 hI
    have hfN : LeanFormalizations.Quasicategories.IsKappaFiltered N Cardinal.aleph0.{u} :=
      (HigherToposTheory.isKappaFiltered_iff_shared N _).1
        ((HigherToposTheory.isKappaFiltered_iff_of_iso (opFunctorCompOpFunctorIso.app N) _).1
          isKappaFiltered_pretowerIndex_op)
    let e := ((tensorLeftIsoProd N).app I)
    exact (HigherToposTheory.isKappaFiltered_iff_of_iso (opFunctorCompOpFunctorIso.app P) _).2
      ((HigherToposTheory.isKappaFiltered_iff_shared P _).2
        ((LeanFormalizations.Quasicategories.isKappaFiltered_iff_of_iso e _).2 (hfN.prod hfI)))
  refine ⟨⟨s, htop, ⟨P.op, hPSmall, hFilt, g, c, ?_, ?_,
    (isColimitDiagram_iff_isLimitDiagram_opposite r).1 hr⟩, rfl, ?_⟩⟩
  · change simplicialJoinInr Δ[0] P.op ≫ oppositeCoconeDiagram r =
      g ≫ j ≫ spacesToProSpaces ≫ (restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι)
    have hg : g ≫ j = f := Subcomplex.lift_ι _ _
    have hh : base P ≫ r = D ≫ spacesCorepresentableFamily ≫ (MonoidalClosed.pre j).app X := by
      simpa only [D, p, Category.assoc] using hrbase
    rw [oppositeCoconeDiagram_restrict]
    change opFunctor.map (base P ≫ r) = _
    rw [hh, ← Category.assoc g, hg, spacesToProSpaces_restrict]
    simp [f, postnikovRefinementStages, D]
    rfl
  · have hApex : c.app (op ⦋0⦌) (simplicialLeftConeVertex P.op) =
        opObjEquiv.symm (colimitConeApex r) := oppositeCoconeDiagram_apex r
    change c.app (op ⦋0⦌) (simplicialLeftConeVertex P.op) =
      (restrictProSpaceAlong j).app (op ⦋0⦌) x
    refine hApex.trans ((congrArg opObjEquiv.symm hrtip).trans ?_)
    apply opObjEquiv.injective
    change opObjEquiv (opObjEquiv.symm (colimitConeApex Q)) =
      ((MonoidalClosed.pre j).app X).app (op ⦋0⦌) (opObjEquiv x).val
    rw [Equiv.apply_symm_apply]
    change SSet.yonedaEquiv (tip I ≫ (q ≫ (MonoidalClosed.pre j).app X)) =
      ((MonoidalClosed.pre j).app X).app (op ⦋0⦌) (opObjEquiv x).val
    change SSet.yonedaEquiv (tip I ≫ q) = (opObjEquiv x).val at htip
    rw [← Category.assoc, SSet.yonedaEquiv_comp, htip]
  · change 𝟙 _ ≫ g ≫ j = f
    rw [Category.id_comp]
    exact Subcomplex.lift_ι _ _

set_option backward.isDefEq.respectTransparency false in
/-- Every pro-space admits a small cofiltered Postnikov presentation on finitely truncated tests. -/
public theorem exists_cofilteredProtruncationPresentation (x : proSpaces.{u} _⦋0⦌) :
    Nonempty (CofilteredProtruncationPresentation x) := by
  obtain ⟨F, hF, rfl⟩ := exists_eq_proVertex x
  obtain ⟨K, d, q, hK, hb, hq, htip⟩ := exists_filteredCorepresentableCocone hF
  let I := (SSet.uliftFunctor.{u + 1, u}).obj K
  let : FunctorToTypes.Small.{u} I := fun _ ↦ small_of_injective ULift.down_injective
  have hI : HigherToposTheory.IsKappaFiltered I Cardinal.aleph0.{u} :=
    (HigherToposTheory.isKappaFiltered_iff_shared I _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K _).2
        ((HigherToposTheory.isKappaFiltered_iff_shared K _).1 hK))
  obtain ⟨r⟩ := exists_cofilteredPostnikovRefinement d (proVertex F hF) hI q hb hq (by
    rw [htip, proVertex, Equiv.apply_symm_apply, proSpaceFunctorVertex_val])
  exact ⟨r.presentation⟩

end

end HigherToposTheory.ToposShape
