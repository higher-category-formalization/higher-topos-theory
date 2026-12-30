module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.ColimitDiagramRestriction
import all HigherToposTheory.Chapter5.ColimitDiagramRestriction
public import HigherToposTheory.Chapter5.SiftedColimitPreservation
import all HigherToposTheory.Chapter5.SiftedColimitPreservation

import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter4.LimitConeMorphisms
import HigherToposTheory.Chapter4.FatJoinProduct
import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
import HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import all HigherToposTheory.Chapter6.UniversalColimits
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# Finite products of sifted colimits

[HTT Lemma 5.5.8.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=526),
April 2017, printed p. 508.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

set_option maxHeartbeats 1200000

namespace HigherToposTheory

noncomputable section

private theorem weaklyContractible_of_cofinal_diagonal {K : SSet.{u}}
    (hk : Nonempty (K _⦋0⦌)) (hd : IsCofinal (lift (𝟙 K) (𝟙 K))) :
    IsWeaklyContractible K := by
  obtain ⟨k⟩ := hk
  let pt : (Δ[0] : SSet.{u}) ⟶ K := SSet.const k
  let out := SSet.stdSimplex.isTerminalObj₀.from K
  let L := toKanHomotopyCategory.{u}
  let diag := lift (𝟙 K) (𝟙 K)
  have : IsIso (L.map diag) := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_of_isCofinal hd)
  have hproj : L.map (fst K K) = L.map (snd K K) := by
    apply (cancel_epi (L.map diag)).1
    rw [← Functor.map_comp, ← Functor.map_comp]
    simp [diag]
  have hpt : L.map out ≫ L.map pt = 𝟙 (L.obj K) := by
    apply Eq.symm
    calc
      _ = L.map (lift (𝟙 K) (out ≫ pt)) ≫ L.map (fst K K) := by
        rw [← Functor.map_comp, lift_fst, L.map_id]
      _ = L.map (lift (𝟙 K) (out ≫ pt)) ≫ L.map (snd K K) := by rw [hproj]
      _ = _ := by rw [← Functor.map_comp, lift_snd, Functor.map_comp]
  exact (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map K).2
    ⟨⟨L.map pt, hpt, by rw [← Functor.map_comp,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (pt ≫ out) (𝟙 _), L.map_id]⟩⟩

private theorem colimit_apices_iso {K X : SSet.{u}} [X.Quasicategory]
    {a b : simplicialRightCone K ⟶ X}
    (he : simplicialRightConeDiagram.app K ≫ a = simplicialRightConeDiagram.app K ≫ b)
    (ha : IsColimitDiagram a) (hb : IsColimitDiagram b) :
    Nonempty (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ a)) ≅
      SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ b))) := by
  let p := simplicialRightConeDiagram.app K ≫ a
  let va := (simplicialUndercategoryVertexEquiv p).symm ⟨a, rfl⟩
  let vb := (simplicialUndercategoryVertexEquiv p).symm ⟨b, he.symm⟩
  have ha' : SimplicialMap.IsHInitial va := (isInfinityColimit_iff_isHInitial _ _).1 ha
  have hb' : SimplicialMap.IsHInitial vb := (isInfinityColimit_iff_isHInitial _ _).1
    ((isInfinityColimit_iff_isColimitDiagram _ _).2 (by
      change IsColimitDiagram (simplicialUndercategoryVertexEquiv p
        ((simplicialUndercategoryVertexEquiv p).symm ⟨b, he.symm⟩)).val
      rw [Equiv.apply_symm_apply]
      exact hb))
  obtain ⟨ia⟩ := ha'.isInitial_homotopyCategory
  obtain ⟨ib⟩ := hb'.isInitial_homotopyCategory
  let F := SSet.mapHomotopyCategory (simplicialUndercategoryProjection p)
  have eq (d : simplicialRightCone K ⟶ X) (hd : simplicialRightConeDiagram.app K ≫ d = p) :
      F.obj (SSet.HomotopyCategory.mk ((simplicialUndercategoryVertexEquiv p).symm ⟨d, hd⟩)) =
        SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ d)) := by
    change SSet.HomotopyCategory.mk ((simplicialUndercategoryProjection p).app _
      ((simplicialUndercategoryVertexEquiv p).symm ⟨d, hd⟩)) = _
    congr 1
    rw [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
      simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    rfl
  exact ⟨(eqToIso (eq a rfl)).symm ≪≫ F.mapIso (ia.uniqueUpToIso ib) ≪≫
    eqToIso (eq b he.symm)⟩

private theorem limitDiagram_iff_of_areHomotopic {J X : SSet.{u}} [X.Quasicategory]
    {a b : simplicialLeftCone J ⟶ X} (h : AreHomotopic a b) :
    IsLimitDiagram a ↔ IsLimitDiagram b := by
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq a b).1 h)
  let T : SSet.{u} := SSet.coherentIso.{u}
  let J' := simplicialLeftCone J
  let H' : J' ⟶ (ihom T).obj X := curry ((β_ T J').hom ≫ H)
  let ev (x : T _⦋0⦌) : (ihom T).obj X ⟶ X :=
    (pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ T)).app X ≫ (pointIhomIso X).hom
  have hEvEq (x : T _⦋0⦌) : H' ≫ ev x = lift (𝟙 J') (SSet.const x) ≫ H := by
    change curry ((β_ T J').hom ≫ H) ≫
      (pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ T)).app X ≫ (pointIhomIso X).hom = _
    rw [← Category.assoc]
    dsimp only [pointIhomIso]
    change lift (stdSimplex.isTerminalObj₀.from J') (𝟙 J') ≫
      uncurry (curry ((β_ T J').hom ≫ H) ≫
        (pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ T)).app X) = _
    rw [uncurry_pre_app, uncurry_curry, ← Category.assoc, ← Category.assoc]
    congr 1
  have hEvCat (x : T _⦋0⦌) : SSet.categoricalEquivalences (ev x) :=
    SSet.categoricalEquivalences.comp_mem _ _
      ((SSet.categoricalEquivalences_iff_pre (SSet.const x)).1
        (coherentIso_endpoint_categoricalEquivalence x) X)
      (SSet.categoricalEquivalences.of_isIso _)
  have h0 : H' ≫ ev SSet.coherentIso.x₀ = a := (hEvEq SSet.coherentIso.x₀).trans h₀
  have h1 : H' ≫ ev SSet.coherentIso.x₁ = b := (hEvEq SSet.coherentIso.x₁).trans h₁
  rw [← h0, ← h1]
  exact (isLimitDiagram_comp_iff_of_categoricalEquivalences (hEvCat SSet.coherentIso.x₀) H').trans
    (isLimitDiagram_comp_iff_of_categoricalEquivalences (hEvCat SSet.coherentIso.x₁) H').symm

/-- Transpose a family of diagrams, keeping both parameters in their original order. -/
private def swapDiagrams {T V X : SSet.{u}} (f : V ⟶ (ihom T).obj X) :
    T ⟶ (ihom V).obj X :=
  curry ((β_ V T).hom ≫ uncurry f)

private theorem swapDiagrams_evaluation {T V X : SSet.{u}} (f : V ⟶ (ihom T).obj X)
    (v : V _⦋0⦌) :
    swapDiagrams f ≫ evalAtVertex v X =
      functorSimplicialSetVertexEquiv T X (f.app (op ⦋0⦌) v) := by
  rw [swapDiagrams, comp_evalAtVertex, uncurry_curry, ← Category.assoc]
  rw (config := {transparency := .default}) [functorVertex_eq_simplex]
  change _ = lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T) ≫
    uncurry (SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) v))
  rw [show f.app (op ⦋0⦌) v = SSet.yonedaEquiv (SSet.const v ≫ f) from by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]]
  rw [Equiv.symm_apply_apply, uncurry_natural_left, ← Category.assoc]
  congr 1

private theorem precomp_swapDiagrams {T T' V X : SSet.{u}} (i : T' ⟶ T)
    (f : V ⟶ (ihom T).obj X) :
    i ≫ swapDiagrams f = swapDiagrams (f ≫ (pre i).app X) := by
  apply uncurry_injective
  rw [uncurry_natural_left, swapDiagrams, uncurry_curry, swapDiagrams, uncurry_curry,
    uncurry_pre_app, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem swapDiagrams_swapDiagrams {T V X : SSet.{u}} (f : V ⟶ (ihom T).obj X) :
    swapDiagrams (swapDiagrams f) = f := by
  apply uncurry_injective
  simp only [swapDiagrams, uncurry_curry, ← Category.assoc]
  rw [show (β_ T V).hom ≫ (β_ V T).hom = 𝟙 _ from by simp, Category.id_comp]

private theorem swapDiagrams_point {T V X : SSet.{u}} (f : V ⟶ (ihom T).obj X)
    (t : T _⦋0⦌) :
    functorSimplicialSetVertexEquiv V X ((swapDiagrams f).app (op ⦋0⦌) t) =
      f ≫ evalAtVertex t X := by
  rw [← swapDiagrams_evaluation, swapDiagrams_swapDiagrams]

private theorem exists_colimitConeFamily {K V X : SSet.{u}} [X.Quasicategory]
    (p : V ⟶ (ihom K).obj X)
    (hcol : ∀ d : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c) :
    ∃ c : V ⟶ (ihom (simplicialRightCone K)).obj X,
      c ≫ (pre (simplicialRightConeDiagram.app K)).app X = p ∧
      ∀ v : V _⦋0⦌, IsColimitDiagram (functorSimplicialSetVertexEquiv _ X (c.app (op ⦋0⦌) v)) := by
  obtain ⟨c, hc, hlim⟩ := exists_colimitDiagram_functorSimplicialSet (swapDiagrams p)
    (fun v ↦ hcol (swapDiagrams p ≫ evalAtVertex v X))
  change simplicialRightCone K ⟶ (ihom V).obj X at c
  let i : K ⟶ simplicialRightCone K := simplicialRightConeDiagram.app K
  refine ⟨swapDiagrams c, ?_, ?_⟩
  · change swapDiagrams c ≫ (pre i).app X = p
    have he : i ≫ swapDiagrams (swapDiagrams c) = swapDiagrams p :=
      (congrArg (fun d ↦ i ≫ d) (swapDiagrams_swapDiagrams c)).trans hc
    rw [precomp_swapDiagrams] at he
    exact (swapDiagrams_swapDiagrams _).symm.trans
      ((congrArg swapDiagrams he).trans (swapDiagrams_swapDiagrams p))
  · intro v
    rw (config := {transparency := .default}) [swapDiagrams_point]
    exact (isColimitDiagram_functorSimplicialSet_iff c (fun w ↦ hcol _)).1 hlim v

/-- Existence of colimits of shape `K` supplies a strict section of the original
restriction of colimit diagrams to their bases. -/
theorem exists_colimitDiagramSection_of_colimits {K X : SSet.{u}} [X.Quasicategory]
    (hcol : ∀ d : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c) :
    ∃ s : functorSimplicialSet K X ⟶ (colimitDiagrams K X : SSet.{u}),
      s ≫ colimitDiagramRestriction K X = 𝟙 _ := by
  obtain ⟨c, hc, hlim⟩ := exists_colimitConeFamily (𝟙 ((ihom K).obj X)) hcol
  have hr : Subcomplex.range c ≤ colimitDiagrams K X := by
    rintro n _ ⟨x, rfl⟩
    apply (mem_colimitDiagrams _).2
    intro v
    change IsColimitDiagram (functorSimplicialSetVertexEquiv (simplicialRightCone K) X
      (((ihom (simplicialRightCone K)).obj X).map v.op (c.app n x)))
    have hn := ConcreteCategory.congr_hom (c.naturality v.op) x
    change c.app (op ⦋0⦌) (((ihom K).obj X).map v.op x) =
      ((ihom (simplicialRightCone K)).obj X).map v.op (c.app n x) at hn
    rw (config := {transparency := .default}) [← hn]
    exact hlim _
  refine ⟨Subcomplex.lift c hr, ?_⟩
  unfold colimitDiagramRestriction
  rw (config := {transparency := .default}) [← Category.assoc, Subcomplex.lift_ι]
  exact hc

-- The opposite function-space comparison from OppositeAbsolutePointKan,
-- in the common universe of the two shapes.
private abbrev O := SSet.opFunctor.{u}

private instance : O.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
private instance : PreservesLimits O.{u} :=
  SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
private instance : MonoidalClosedFunctor O.{u} :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts O SSet.opEquivalence.toAdjunction

private def oppositeFunctionSpace (J X : SSet.{u}) :
    ((ihom J).obj X).op ≅ (ihom J.op).obj X.op :=
  asIso ((expComparison O J).app X)

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeFunctionSpace_pre {A B X : SSet.{u}} (i : A ⟶ B) :
    O.map ((pre i).app X) ≫ (oppositeFunctionSpace A X).hom =
      (oppositeFunctionSpace B X).hom ≫ (pre (O.map i)).app X.op :=
  (congrArg (fun t ↦ t.app X) (expComparison_whiskerLeft O i)).symm

private theorem uncurry_vertex {A B : SSet.{u}} (f : A ⟶ B) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)) = fst _ _ ≫ f := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using uncurry_functionSpaceDiagramPoint f Δ[0]

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeFunctionSpace_vertex {J X : SSet.{u}} (f : J ⟶ X) :
    (oppositeFunctionSpace J X).hom.app (op ⦋0⦌)
      (opObjEquiv.symm (functionSpaceVertexEquiv J X f)) =
        functionSpaceVertexEquiv J.op X.op (O.map f) := by
  let v := functionSpaceVertexEquiv J X f
  let q : (Δ[0] : SSet.{u}) ⟶ (ihom J).obj X := SSet.yonedaEquiv.symm v
  let j := stdSimplex.opIso.{u} ⦋0⦌
  have hv : SSet.yonedaEquiv.symm (opObjEquiv.symm v) = j.inv ≫ O.map q := by
    rw [SSet.yonedaEquiv_symm_zero]
    change _ = j.inv ≫ O.map (SSet.yonedaEquiv.symm v)
    rw [SSet.yonedaEquiv_symm_zero, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, hv, Category.assoc]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left]
  change J.op ◁ j.inv ≫ J.op ◁ O.map q ≫ uncurry ((expComparison O J).app X) = _
  rw [uncurry_expComparison, ← prodComparison_inv_natural_whiskerLeft_assoc,
    ← Functor.map_comp, ← uncurry_eq]
  have hq : uncurry q = fst J Δ[0] ≫ f := uncurry_vertex f
  have hf : inv (CartesianMonoidalCategory.prodComparison O J Δ[0]) ≫ O.map (fst J Δ[0]) =
      fst J.op (Δ[0] : SSet.{u}).op := by
    rw [IsIso.inv_comp_eq]
    exact (CartesianMonoidalCategory.prodComparison_fst O J Δ[0]).symm
  rw [hq, Functor.map_comp, ← Category.assoc (inv (CartesianMonoidalCategory.prodComparison O J Δ[0])),
    hf, whiskerLeft_fst_assoc, uncurry_vertex]

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeFunctionSpace_map_vertex {J V X : SSet.{u}}
    (p : V ⟶ (ihom J).obj X) (v : V.op _⦋0⦌) :
    functorSimplicialSetVertexEquiv J.op X.op
      ((O.map p ≫ (oppositeFunctionSpace J X).hom).app (op ⦋0⦌) v) =
        O.map (functorSimplicialSetVertexEquiv J X (p.app (op ⦋0⦌) (opObjEquiv v))) := by
  apply (functorSimplicialSetVertexEquiv J.op X.op).symm.injective
  rw [Equiv.symm_apply_apply,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  have hv : (O.map p).app (op ⦋0⦌) v =
      opObjEquiv.symm (p.app (op ⦋0⦌) (opObjEquiv v)) := rfl
  rw [NatTrans.comp_app, types_comp_apply, hv]
  have h := oppositeFunctionSpace_vertex
    (functorSimplicialSetVertexEquiv J X (p.app (op ⦋0⦌) (opObjEquiv v)))
  rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    Equiv.symm_apply_apply] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem exists_limitConeFamily {J V X : SSet.{u}} [X.Quasicategory]
    (p : V ⟶ (ihom J).obj X)
    (hlim : ∀ d : J ⟶ X, ∃ c : simplicialLeftCone J ⟶ X,
      simplicialLeftConeDiagram.app J ≫ c = d ∧ IsLimitDiagram c) :
    ∃ b : V ⟶ (ihom (simplicialLeftCone J)).obj X,
      b ≫ (pre (simplicialLeftConeDiagram.app J)).app X = p ∧
      ∀ v : V _⦋0⦌, IsLimitDiagram (functorSimplicialSetVertexEquiv _ X (b.app (op ⦋0⦌) v)) := by
  let i : J ⟶ simplicialLeftCone J := simplicialLeftConeDiagram.app J
  let e := simplicialLeftConeOpIso J
  have he : O.map i ≫ e.hom = simplicialRightConeDiagram.app J.op :=
    (Iso.eq_comp_inv e).1 (simplicialLeftConeOpIso_inv_diagram J).symm
  let : X.op.Quasicategory := quasicategory_op
  have hcol (d : J.op ⟶ X.op) : ∃ c : simplicialRightCone J.op ⟶ X.op,
      simplicialRightConeDiagram.app J.op ≫ c = d ∧ IsColimitDiagram c := by
    obtain ⟨c, hc, hl⟩ := hlim (O.preimage d)
    refine ⟨oppositeLimitConeDiagram c, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite c).1 hl⟩
    rw [oppositeLimitConeDiagram, ← Category.assoc, simplicialLeftConeOpIso_inv_diagram,
      ← Functor.map_comp, hc, Functor.map_preimage]
  obtain ⟨c, hc, hcc⟩ := exists_colimitConeFamily (O.map p ≫ (oppositeFunctionSpace J X).hom) hcol
  let b := O.preimage (c ≫ (pre e.hom).app X.op ≫ (oppositeFunctionSpace _ X).inv)
  have hb : O.map b ≫ (oppositeFunctionSpace _ X).hom = c ≫ (pre e.hom).app X.op := by
    simp only [b, Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨b, ?_, ?_⟩
  · apply O.map_injective
    apply (cancel_mono (oppositeFunctionSpace J X).hom).1
    change O.map (b ≫ (pre i).app X) ≫ _ = _
    rw [Functor.map_comp, Category.assoc, oppositeFunctionSpace_pre i, ← Category.assoc, hb]
    rw [Category.assoc, ← NatTrans.comp_app, ← pre_map, he]
    exact hc
  · intro v
    apply (isLimitDiagram_iff_isColimitDiagram_opposite _).2
    have hv := oppositeFunctionSpace_map_vertex b (opObjEquiv.symm v)
    rw [hb, Equiv.apply_symm_apply] at hv
    have hv' : functorSimplicialSetVertexEquiv _ X.op
        ((c ≫ (pre e.hom).app X.op).app (op ⦋0⦌) (opObjEquiv.symm v)) =
        e.hom ≫ functorSimplicialSetVertexEquiv _ X.op (c.app (op ⦋0⦌) (opObjEquiv.symm v)) := by
      rw [← swapDiagrams_evaluation, ← precomp_swapDiagrams, Category.assoc,
        swapDiagrams_evaluation]
    change IsColimitDiagram (e.inv ≫ O.map
      (functorSimplicialSetVertexEquiv (simplicialLeftCone J) X (b.app (op ⦋0⦌) v)))
    rw (config := {transparency := .default}) [← hv, hv', Iso.inv_hom_id_assoc]
    exact hcc _

private def fatConeEvaluation {J Y : SSet.{u}} (p : J ⟶ Y) :
    simplicialOvercategory p ⟶ (ihom (fatJoin (Δ[0] : SSet.{u}) J)).obj Y :=
  let T := simplicialOvercategory p
  curry (fatJoinTensorComparison Δ[0] J T ≫ fatJoin.map (snd Δ[0] T) (fst J T) ≫
    fatJoinComparison T J ≫ (simplicialOvercategoryHomEquiv p T (𝟙 T)).val)

set_option backward.isDefEq.respectTransparency false in
private theorem fatConeEvaluation_obj {J Y : SSet.{u}} (p : J ⟶ Y)
    (d : simplicialLeftCone J ⟶ Y) (hd : simplicialLeftConeDiagram.app J ≫ d = p) :
    (SSet.mapHomotopyCategory (fatConeEvaluation p)).obj
      (SSet.HomotopyCategory.mk ((simplicialOvercategoryVertexEquiv p).symm ⟨d, hd⟩)) =
      diagramHomotopyObject (fatJoinComparison Δ[0] J ≫ d) := by
  let T := simplicialOvercategory p
  let t := (simplicialOvercategoryVertexEquiv p).symm ⟨d, hd⟩
  change SSet.HomotopyCategory.mk ((fatConeEvaluation p).app _ t) = _
  congr 1
  rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  apply (functorSimplicialSetVertexEquiv (fatJoin Δ[0] J) Y).injective
  rw [Equiv.apply_symm_apply]
  have hcalc := swapDiagrams_evaluation (fatConeEvaluation p) t
  rw [← hcalc, swapDiagrams, comp_evalAtVertex, uncurry_curry, fatConeEvaluation, uncurry_curry]
  simp only [← Category.assoc]
  have hswap : lift (SSet.const t) (𝟙 (fatJoin Δ[0] J)) ≫
      (β_ T (fatJoin Δ[0] J)).hom =
      lift (𝟙 (fatJoin Δ[0] J)) (SSet.const t) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, braiding_hom_fst, lift_snd, lift_fst]
    · rw [Category.assoc, braiding_hom_snd, lift_fst, lift_snd]
  rw [hswap, fatJoinTensorComparison_atPoint, ← fatJoin.map_comp, lift_snd, lift_fst,
    fatJoinComparison_naturality, Category.assoc]
  have h := simplicialOvercategoryHomEquiv_naturality p (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T) (𝟙 T)
  rw [Category.comp_id] at h
  have h' : (simplicialOvercategoryHomEquiv p (Δ[0] : SSet.{u}) (SSet.const t)).val = d := by
    rw [← SSet.yonedaEquiv_symm_zero]
    exact congrArg Subtype.val
      ((simplicialOvercategoryVertexEquiv p).apply_symm_apply ⟨d, hd⟩)
  exact congrArg (fatJoinComparison Δ[0] J ≫ ·) (h.symm.trans h')

private theorem limit_cones_areHomotopic {J Y : SSet.{u}} [Y.Quasicategory]
    {a b : simplicialLeftCone J ⟶ Y}
    (he : simplicialLeftConeDiagram.app J ≫ a = simplicialLeftConeDiagram.app J ≫ b)
    (ha : IsLimitDiagram a) (hb : IsLimitDiagram b) : AreHomotopic a b := by
  let p := simplicialLeftConeDiagram.app J ≫ a
  let va := (simplicialOvercategoryVertexEquiv p).symm ⟨a, rfl⟩
  let vb := (simplicialOvercategoryVertexEquiv p).symm ⟨b, he.symm⟩
  have ha' : SimplicialMap.IsHFinal va := (isInfinityLimit_iff_isHFinal _ _).1 ha
  have hb' : SimplicialMap.IsHFinal vb := (isInfinityLimit_iff_isHFinal _ _).1
    ((isInfinityLimit_iff_isLimitDiagram _ _).2 (by
      change IsLimitDiagram (simplicialOvercategoryVertexEquiv p
        ((simplicialOvercategoryVertexEquiv p).symm ⟨b, he.symm⟩)).val
      rw [Equiv.apply_symm_apply]
      exact hb))
  obtain ⟨ia⟩ := ha'.isTerminal_homotopyCategory
  obtain ⟨ib⟩ := hb'.isTerminal_homotopyCategory
  let F := SSet.mapHomotopyCategory (fatConeEvaluation p)
  let j := fatJoinComparison (Δ[0] : SSet.{u}) J
  let G := SSet.mapHomotopyCategory ((pre j).app Y)
  have hG := (isCategoricalEquivalence_fatJoinComparison Δ[0] J).functorSimplicialSet_precomp Y
  have : G.IsEquivalence := hG.isEquivalence_mapHomotopyCategory
  have ea : G.obj (diagramHomotopyObject a) = diagramHomotopyObject (j ≫ a) :=
    diagramHomotopyObject_restriction j a
  have eb : G.obj (diagramHomotopyObject b) = diagramHomotopyObject (j ≫ b) :=
    diagramHomotopyObject_restriction j b
  have fa : F.obj (SSet.HomotopyCategory.mk va) = diagramHomotopyObject (j ≫ a) :=
    fatConeEvaluation_obj p a rfl
  have fb : F.obj (SSet.HomotopyCategory.mk vb) = diagramHomotopyObject (j ≫ b) :=
    fatConeEvaluation_obj p b he.symm
  unfold AreHomotopic
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨G.preimageIso (eqToIso (ea.trans fa.symm) ≪≫ F.mapIso (ia.uniqueUpToIso ib) ≪≫
    eqToIso (fb.trans eb.symm))⟩

private abbrev zeroVertex : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)

private theorem swapDiagrams_of_colimitSection {K V X : SSet.{u}} [X.Quasicategory]
    {s : functorSimplicialSet K X ⟶ (colimitDiagrams K X : SSet.{u})}
    (hs : s ≫ colimitDiagramRestriction K X = 𝟙 _)
    (p : V ⟶ (ihom K).obj X)
    (r : simplicialRightCone K ⟶ (ihom V).obj X)
    (hr : simplicialRightConeDiagram.app K ≫ r = swapDiagrams p)
    (hcol : IsColimitDiagram r) :
    AreHomotopic (p ≫ colimitFunctorFromSection s)
      (functorSimplicialSetVertexEquiv V X
        (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ r))) := by
  let f := p ≫ s
  let g : V ⟶ (ihom (simplicialRightCone K)).obj X := f ≫ (colimitDiagrams K X).ι
  let q := swapDiagrams g
  have hrestriction : simplicialRightConeDiagram.app K ≫ q = swapDiagrams p := by
    dsimp only [q]
    rw [precomp_swapDiagrams]
    have h : g ≫ (pre (simplicialRightConeDiagram.app K)).app X = p := by
      change (p ≫ s) ≫ (colimitDiagrams K X).ι ≫ _ = p
      change p ≫ s ≫ colimitDiagramRestriction K X = p
      exact (congrArg (fun m : functorSimplicialSet K X ⟶ functorSimplicialSet K X ↦
        (show V ⟶ functorSimplicialSet K X from p) ≫ m) hs).trans (Category.comp_id _)
    rw [h]
  let : ((ihom V).obj X).Quasicategory := functorSimplicialSet_quasicategory V X
  have hq : IsColimitDiagram q := by
    refine (isColimitDiagram_functorSimplicialSet_iff q ?_).2 ?_
    · intro v
      obtain ⟨hc, hl, _⟩ := colimitFunctorFromSection_vertex hs (p.app (op ⦋0⦌) v)
      exact ⟨_, by
        rw (config := {transparency := .default}) [hrestriction, swapDiagrams_evaluation]
        exact hc, hl⟩
    · intro v
      change IsColimitDiagram (swapDiagrams g ≫ evalAtVertex v X)
      rw (config := {transparency := .default}) [swapDiagrams_evaluation]
      exact (mem_colimitDiagrams_vertex ((f.app (op ⦋0⦌) v).val)).1
        (f.app (op ⦋0⦌) v).property
  have apexQ : functorSimplicialSetVertexEquiv V X
      (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q)) =
      p ≫ colimitFunctorFromSection s := by
    let t := SSet.yonedaEquiv (simplicialRightConePoint.app K)
    have ht : (SSet.const t : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K) =
        simplicialRightConePoint.app K := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    change functorSimplicialSetVertexEquiv V X (SSet.yonedaEquiv
      (simplicialRightConePoint.app K ≫ swapDiagrams g)) = _
    rw (config := {transparency := .default})
      [SSet.yonedaEquiv_comp, swapDiagrams_point, comp_evalAtVertex]
    let A := simplicialJoin K (Δ[0] : SSet.{u})
    let g' : V ⟶ (ihom A).obj X := f ≫ (colimitDiagrams K X).ι
    change lift (SSet.const t : V ⟶ A) (𝟙 V) ≫ uncurry g' = f ≫ colimitDiagramApex K X
    have hi : (SSet.const t : V ⟶ A) =
        SSet.stdSimplex.isTerminalObj₀.from V ≫ simplicialJoinInr K Δ[0] := by
      have ht' : (SSet.const t : (Δ[0] : SSet.{u}) ⟶ A) = simplicialJoinInr K Δ[0] := ht
      exact (SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from V) t).symm.trans
        (congrArg (SSet.stdSimplex.isTerminalObj₀.from V ≫ ·) ht')
    rw [hi, uncurry_eq, ← Category.assoc]
    have hI : colimitDiagramApexInclusion K V ≫ (A ◁ g') =
        g' ≫ colimitDiagramApexInclusion K ((ihom A).obj X) := by
      apply CartesianMonoidalCategory.hom_ext
      · change (lift (_ ≫ simplicialJoinInr K Δ[0]) (𝟙 V) ≫ (A ◁ g')) ≫ fst A _ =
          (g' ≫ lift (_ ≫ simplicialJoinInr K Δ[0]) (𝟙 _)) ≫ fst A _
        simp only [Category.assoc, whiskerLeft_fst, lift_fst]
        rw [← Category.assoc]
        exact congrArg (· ≫ simplicialJoinInr K Δ[0])
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      · change (lift (_ ≫ simplicialJoinInr K Δ[0]) (𝟙 V) ≫ (A ◁ g')) ≫ snd A _ =
          (g' ≫ lift (_ ≫ simplicialJoinInr K Δ[0]) (𝟙 _)) ≫ snd A _
        rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd,
          Category.id_comp, Category.assoc, lift_snd, Category.comp_id]
    change (colimitDiagramApexInclusion K V ≫ (A ◁ g')) ≫ _ = _
    rw [hI, Category.assoc]
    exact Category.assoc f (colimitDiagrams K X).ι
      (colimitDiagramApexInclusion K _ ≫ (ihom.ev A).app X)
  have hi := colimit_apices_iso (hrestriction.trans hr.symm) hq hcol
  rw [← apexQ]
  unfold AreHomotopic
  simp only [Equiv.symm_apply_apply]
  exact hi

/-- The genuine discrete two-point indexing simplicial set for binary products. -/
abbrev binaryProductShape : SSet.{u} := (Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u})

/-- The prescribed vertex of a binary cone, indexing the selected projection. -/
@[expose] def binaryProductFoot (i : Bool) : (simplicialLeftCone (binaryProductShape.{u})) _⦋0⦌ :=
  SSet.yonedaEquiv ((if i then coprod.inr else coprod.inl) ≫
    simplicialLeftConeDiagram.app binaryProductShape)

/-- A family of binary product cones over the two literal projections. -/
structure IsBinaryProductFamily {X : SSet.{u}}
    (b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X) : Prop where
  fst_eq : b ≫ evalAtVertex (binaryProductFoot false) X = fst X X
  snd_eq : b ≫ evalAtVertex (binaryProductFoot true) X = snd X X
  isLimit : ∀ z : (X ⊗ X) _⦋0⦌,
    IsLimitDiagram (functorSimplicialSetVertexEquiv _ X (b.app (op ⦋0⦌) z))

private theorem exists_binaryProductFamily {X : SSet.{u}} [X.Quasicategory]
    (hprod : ∀ d : binaryProductShape ⟶ X, ∃ c : simplicialLeftCone binaryProductShape ⟶ X,
      simplicialLeftConeDiagram.app binaryProductShape ≫ c = d ∧ IsLimitDiagram c) :
    ∃ b, IsBinaryProductFamily (X := X) b := by
  let V := X ⊗ X
  let A : SSet.{u} := Δ[0]
  let j := simplicialLeftConeDiagram.app binaryProductShape
  let q : binaryProductShape ⟶ (ihom V).obj X := coprod.desc
    (curry (fst V A ≫ fst X X)) (curry (fst V A ≫ snd X X))
  obtain ⟨b, hb, hlim⟩ := exists_limitConeFamily (swapDiagrams q) hprod
  have hbase : j ≫ swapDiagrams b = q := by
    rw [precomp_swapDiagrams, hb, swapDiagrams_swapDiagrams]
  have hfoot (l : A ⟶ binaryProductShape) (f : V ⟶ X)
      (hl : l ≫ q = curry (fst V A ≫ f)) :
      b ≫ evalAtVertex (SSet.yonedaEquiv (l ≫ j)) X = f := by
    rw [← swapDiagrams_point]
    have he : (swapDiagrams b).app (op ⦋0⦌) (SSet.yonedaEquiv (l ≫ j)) =
        SSet.yonedaEquiv (curry (fst V A ≫ f)) := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hbase, hl]
    rw [he]
    apply (functorSimplicialSetVertexEquiv V X).symm.injective
    rw (config := {transparency := .default})
      [Equiv.symm_apply_apply, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨b, hfoot coprod.inl _ (coprod.inl_desc _ _),
    hfoot coprod.inr _ (coprod.inr_desc _ _), hlim⟩

/-- The coherent binary product family chosen from existence of actual binary products. -/
def binaryProductFamily {X : SSet.{u}} [X.Quasicategory]
    (hprod : ∀ d : binaryProductShape ⟶ X, ∃ c : simplicialLeftCone binaryProductShape ⟶ X,
      simplicialLeftConeDiagram.app binaryProductShape ≫ c = d ∧ IsLimitDiagram c) :
    X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X :=
  (exists_binaryProductFamily hprod).choose

/-- The chosen family is limiting at each pair and has both original projections. -/
theorem isBinaryProductFamily_binaryProductFamily {X : SSet.{u}} [X.Quasicategory]
    (hprod : ∀ d : binaryProductShape ⟶ X, ∃ c : simplicialLeftCone binaryProductShape ⟶ X,
      simplicialLeftConeDiagram.app binaryProductShape ≫ c = d ∧ IsLimitDiagram c) :
    IsBinaryProductFamily (binaryProductFamily hprod) :=
  (exists_binaryProductFamily hprod).choose_spec

private theorem binaryCone_vertices (v : (simplicialLeftCone binaryProductShape.{u}) _⦋0⦌) :
    v = simplicialLeftConeVertex _ ∨ ∃ i : Bool, v = binaryProductFoot i := by
  let : Subsingleton ((Δ[0] : SSet.{u}) _⦋0⦌) :=
    ⟨fun x y ↦ SSet.yonedaEquiv.symm.injective
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u}) binaryProductShape v with
    ⟨t, rfl⟩ | ⟨b, rfl⟩
  · left
    rw [Subsingleton.elim t zeroVertex]
    exact (SSet.yonedaEquiv_comp _ _).symm.trans (by
      rw [Category.id_comp]
      rfl)
  · right
    let A : SSet.{u} := Δ[0]
    let d := op ⦋0⦌
    let F := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
    let e : (A ⨿ A).obj d ≅ (A.obj d ⊕ A.obj d) :=
      (PreservesColimitPair.iso F A A).symm ≪≫ Types.binaryCoproductIso (A.obj d) (A.obj d)
    have h₀ : (↾Sum.inl : A.obj d ⟶ (A.obj d ⊕ A.obj d)) ≫ e.inv =
        (coprod.inl : A ⟶ A ⨿ A).app d := by
      change ↾Sum.inl ≫ (Types.binaryCoproductIso (A.obj d) (A.obj d)).inv ≫
        coprodComparison F A A = _
      rw [← Category.assoc, Types.binaryCoproductIso_inl_comp_inv]
      exact inl_coprodComparison F A A
    have h₁ : (↾Sum.inr : A.obj d ⟶ (A.obj d ⊕ A.obj d)) ≫ e.inv =
        (coprod.inr : A ⟶ A ⨿ A).app d := by
      change ↾Sum.inr ≫ (Types.binaryCoproductIso (A.obj d) (A.obj d)).inv ≫
        coprodComparison F A A = _
      rw [← Category.assoc, Types.binaryCoproductIso_inr_comp_inv]
      exact inr_coprodComparison F A A
    have hb : b = e.inv (e.hom b) := by
      simpa only [types_comp_apply, types_id_apply] using
        (ConcreteCategory.congr_hom e.hom_inv_id b).symm
    cases hcase : e.hom b with
    | inl y =>
      refine ⟨false, ?_⟩
      have ha : b = (coprod.inl : A ⟶ A ⨿ A).app d zeroVertex := by
        rw [hcase, Subsingleton.elim y zeroVertex] at hb
        exact hb.trans (ConcreteCategory.congr_hom h₀ zeroVertex)
      rw [ha]
      exact congrArg ((simplicialJoinInr (Δ[0] : SSet.{u}) binaryProductShape).app d)
        ((SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u})) (coprod.inl : A ⟶ A ⨿ A)).symm.trans (by rw [Category.id_comp])) |>.trans
          (SSet.yonedaEquiv_comp (coprod.inl : A ⟶ A ⨿ A) (simplicialJoinInr (Δ[0] : SSet.{u}) binaryProductShape)).symm
    | inr y =>
      refine ⟨true, ?_⟩
      have ha : b = (coprod.inr : A ⟶ A ⨿ A).app d zeroVertex := by
        rw [hcase, Subsingleton.elim y zeroVertex] at hb
        exact hb.trans (ConcreteCategory.congr_hom h₁ zeroVertex)
      rw [ha]
      exact congrArg ((simplicialJoinInr (Δ[0] : SSet.{u}) binaryProductShape).app d)
        ((SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u})) (coprod.inr : A ⟶ A ⨿ A)).symm.trans (by rw [Category.id_comp])) |>.trans
          (SSet.yonedaEquiv_comp (coprod.inr : A ⟶ A ⨿ A) (simplicialJoinInr (Δ[0] : SSet.{u}) binaryProductShape)).symm

private theorem isColimitDiagram_lift {K X : SSet.{u}} [X.Quasicategory] {c₀ c₁ : simplicialRightCone K ⟶ X}
    (h₀ : IsColimitDiagram c₀) (h₁ : IsColimitDiagram c₁) :
    IsColimitDiagram (lift c₀ c₁) := by
  let e := binaryProductIso X X
  have h : IsColimitDiagram (lift c₀ c₁ ≫ e.hom) := by
    apply (isColimitDiagram_pi_iff _).2
    rintro ⟨b⟩
    cases b
    · have hP : (lift c₀ c₁ ≫ e.hom) ≫ Pi.π (binaryFamily X X) ⟨false⟩ = c₀ := by
        rw [Category.assoc, show e.hom ≫ Pi.π _ ⟨false⟩ = fst X X from Pi.lift_comp_π _ _,
          lift_fst]
      exact (congrArg (fun d : simplicialRightCone K ⟶ X ↦ IsColimitDiagram d) hP).mpr h₀
    · have hP : (lift c₀ c₁ ≫ e.hom) ≫ Pi.π (binaryFamily X X) ⟨true⟩ = c₁ := by
        rw [Category.assoc, show e.hom ≫ Pi.π _ ⟨true⟩ = snd X X from Pi.lift_comp_π _ _,
          lift_snd]
      exact (congrArg (fun d : simplicialRightCone K ⟶ X ↦ IsColimitDiagram d) hP).mpr h₁
  have hi := isColimitDiagram_postcomp_iso e.symm _ h
  simpa [Category.assoc] using hi


/-- The coherent cone family on a pair of `K`-diagrams, obtained by applying
the supplied cone family to the actual pair and then transposing. -/
def pointwiseBinaryProductCone {K X : SSet.{u}}
    (b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X)
    (d₀ d₁ : K ⟶ X) : simplicialLeftCone binaryProductShape ⟶ (ihom K).obj X :=
  swapDiagrams (lift d₀ d₁ ≫ b)

/-- Evaluation at each original diagram vertex proves the supplied pointwise
cone family is a binary product cone in the function quasicategory. -/
theorem isLimitDiagram_pointwiseBinaryProductCone {K X : SSet.{u}} [X.Quasicategory]
    (b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X)
    (hb : ∀ z : (X ⊗ X) _⦋0⦌, IsLimitDiagram (functorSimplicialSetVertexEquiv _ X
      (b.app (op ⦋0⦌) z))) (d₀ d₁ : K ⟶ X) :
    IsLimitDiagram (pointwiseBinaryProductCone b d₀ d₁) := by
  apply limitDiagram_of_pointwise
  intro k
  unfold pointwiseBinaryProductCone
  rw (config := {transparency := .default})
    [swapDiagrams_evaluation, NatTrans.comp_app, types_comp_apply]
  exact hb ((lift d₀ d₁).app (op ⦋0⦌) k)

/-- The feet of the pointwise cone are the supplied factors, in order. -/
theorem pointwiseBinaryProductCone_foot {K X : SSet.{u}}
    (b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X)
    (d₀ d₁ : K ⟶ X) (i : Bool)
    (hi : b ≫ evalAtVertex (binaryProductFoot i) X = if i then snd X X else fst X X) :
    functorSimplicialSetVertexEquiv K X
      ((pointwiseBinaryProductCone b d₀ d₁).app (op ⦋0⦌) (binaryProductFoot i)) =
      if i then d₁ else d₀ := by
  unfold pointwiseBinaryProductCone
  rw (config := {transparency := .default}) [← swapDiagrams_evaluation,
    swapDiagrams_swapDiagrams, Category.assoc, hi]
  cases i
  · exact lift_fst _ _
  · exact lift_snd _ _

private theorem binaryCone_base_eq {K X : SSet.{u}}
    {p q : simplicialLeftCone binaryProductShape ⟶ (ihom K).obj X}
    (hfoot : ∀ i : Bool, swapDiagrams p ≫ evalAtVertex (binaryProductFoot i) X =
      swapDiagrams q ≫ evalAtVertex (binaryProductFoot i) X) :
    simplicialLeftConeDiagram.app _ ≫ p = simplicialLeftConeDiagram.app _ ≫ q := by
  let leg (i : Bool) : (Δ[0] : SSet.{u}) ⟶ simplicialLeftCone binaryProductShape :=
    (if i then coprod.inr else coprod.inl) ≫ simplicialLeftConeDiagram.app _
  have hleg (i : Bool) : leg i ≫ p = leg i ≫ q := by
    apply SSet.yonedaEquiv.injective
    apply (functorSimplicialSetVertexEquiv K X).injective
    rw (config := {transparency := .default}) [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    change (functorSimplicialSetVertexEquiv K X) (p.app _ (binaryProductFoot i)) =
      (functorSimplicialSetVertexEquiv K X) (q.app _ (binaryProductFoot i))
    rw (config := {transparency := .default}) [← swapDiagrams_evaluation, ← swapDiagrams_evaluation]
    exact hfoot i
  apply coprod.hom_ext
  · exact (Category.assoc _ _ _).symm.trans ((hleg false).trans (Category.assoc _ _ _))
  · exact (Category.assoc _ _ _).symm.trans ((hleg true).trans (Category.assoc _ _ _))

/-- The two fixed-variable functors of the actual product family preserve all
colimit cones of shape `K`. -/
abbrev BinaryProductPreservesColimitsSeparately (K : SSet.{u}) {X : SSet.{u}}
    (b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X) : Prop :=
  (∀ y : (Δ[0] : SSet.{u}) ⟶ X, ∀ c : simplicialRightCone K ⟶ X,
    IsColimitDiagram c → IsColimitDiagram (c ≫ lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X ≫ y)
      ≫ b ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) X)) ∧
  (∀ x : (Δ[0] : SSet.{u}) ⟶ X, ∀ c : simplicialRightCone K ⟶ X,
    IsColimitDiagram c → IsColimitDiagram (c ≫ lift (stdSimplex.isTerminalObj₀.from X ≫ x) (𝟙 X)
      ≫ b ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) X))

/-- Two families of binary product cones with the same feet have homotopic cone points. -/
theorem areHomotopic_binaryProductApex {V X : SSet.{u}} [X.Quasicategory]
    {f f' : V ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X}
    (hf : ∀ z : V _⦋0⦌,
      IsLimitDiagram (functorSimplicialSetVertexEquiv _ X (f.app (op ⦋0⦌) z)))
    (hf' : ∀ z : V _⦋0⦌,
      IsLimitDiagram (functorSimplicialSetVertexEquiv _ X (f'.app (op ⦋0⦌) z)))
    (hfoot : ∀ i : Bool, f ≫ evalAtVertex (binaryProductFoot i) X =
      f' ≫ evalAtVertex (binaryProductFoot i) X) :
    AreHomotopic (f ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) X)
      (f' ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) X) := by
  let L := simplicialLeftCone binaryProductShape
  let a := simplicialLeftConeVertex binaryProductShape
  let : ((ihom V).obj X).Quasicategory := functorSimplicialSet_quasicategory V X
  have hlim (g : V ⟶ (ihom L).obj X) (hg : ∀ z : V _⦋0⦌,
      IsLimitDiagram (functorSimplicialSetVertexEquiv _ X (g.app (op ⦋0⦌) z))) :
      IsLimitDiagram (swapDiagrams g) := by
    apply limitDiagram_of_pointwise
    intro z
    rw (config := {transparency := .default}) [swapDiagrams_evaluation]
    exact hg z
  have hbase : simplicialLeftConeDiagram.app _ ≫ swapDiagrams f =
      simplicialLeftConeDiagram.app _ ≫ swapDiagrams f' := by
    apply binaryCone_base_eq
    intro i
    rw [swapDiagrams_swapDiagrams, swapDiagrams_swapDiagrams]
    exact hfoot i
  obtain ⟨h⟩ := limit_cones_areHomotopic hbase (hlim f hf) (hlim f' hf')
  let F := SSet.mapHomotopyCategory (evalAtVertex a ((ihom V).obj X))
  have ha (f : V ⟶ (ihom L).obj X) : F.obj (diagramHomotopyObject (swapDiagrams f)) =
      diagramHomotopyObject (f ≫ evalAtVertex a X) := by
    change SSet.HomotopyCategory.mk ((evalAtVertex a ((ihom V).obj X)).app (op ⦋0⦌)
      (functionSpaceVertexEquiv L ((ihom V).obj X) (swapDiagrams f))) = _
    congr 1
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv
      (functionSpaceVertexEquiv L ((ihom V).obj X) (swapDiagrams f)), ← SSet.yonedaEquiv_comp,
      comp_evalAtVertex, uncurry_vertex, lift_fst_assoc, SSet.const_comp, SSet.yonedaEquiv_const]
    rw (config := {transparency := .default})
      [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, ← swapDiagrams_point,
        Equiv.symm_apply_apply]
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨eqToIso (ha f).symm ≪≫ F.mapIso h ≪≫ eqToIso (ha f')⟩

/-- Separate colimit preservation depends only on the product functor up to
the equivalence comparing product cones with the same two projections. -/
theorem binaryProductPreservesColimitsSeparately_iff {K X : SSet.{u}} [X.Quasicategory]
    {b b' : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X}
    (hb : IsBinaryProductFamily b) (hb' : IsBinaryProductFamily b') :
    BinaryProductPreservesColimitsSeparately K b ↔
      BinaryProductPreservesColimitsSeparately K b' := by
  let V := X ⊗ X
  let a := simplicialLeftConeVertex binaryProductShape
  have hh : AreHomotopic (b ≫ evalAtVertex a X) (b' ≫ evalAtVertex a X) :=
    areHomotopic_binaryProductApex hb.isLimit hb'.isLimit fun i ↦ by
      cases i
      · exact hb.fst_eq.trans hb'.fst_eq.symm
      · exact hb.snd_eq.trans hb'.snd_eq.symm
  have hcomp (c : simplicialRightCone K ⟶ X) (i : X ⟶ V) :
      IsColimitDiagram (c ≫ i ≫ b ≫ evalAtVertex a X) ↔
        IsColimitDiagram (c ≫ i ≫ b' ≫ evalAtVertex a X) := by
    have h := isColimitDiagram_comp_iff_of_areHomotopic hh (c ≫ i)
    rw (config := {transparency := .default}) [Category.assoc c i, Category.assoc c i] at h
    exact h
  exact and_congr
    (forall_congr' fun _ ↦ forall_congr' fun c ↦ imp_congr_right fun _ ↦ hcomp c _)
    (forall_congr' fun _ ↦ forall_congr' fun c ↦ imp_congr_right fun _ ↦ hcomp c _)

private theorem binary_cone_family {K X : SSet.{u}} [X.Quasicategory]
    (hK : Nonempty (K _⦋0⦌)) (hdiag : IsCofinal (lift (𝟙 K) (𝟙 K)))
    (hcol : ∀ p : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c)
    (b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X)
    (h₀ : b ≫ evalAtVertex (binaryProductFoot false) X = fst X X)
    (h₁ : b ≫ evalAtVertex (binaryProductFoot true) X = snd X X)
    (hb : ∀ z : (X ⊗ X) _⦋0⦌, IsLimitDiagram (functorSimplicialSetVertexEquiv _ X
      (b.app (op ⦋0⦌) z)))
    (hsep₀ : ∀ y : (Δ[0] : SSet.{u}) ⟶ X, ∀ c : simplicialRightCone K ⟶ X,
      IsColimitDiagram c → IsColimitDiagram (c ≫ lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X ≫ y)
        ≫ b ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) X))
    (hsep₁ : ∀ x : (Δ[0] : SSet.{u}) ⟶ X, ∀ c : simplicialRightCone K ⟶ X,
      IsColimitDiagram c → IsColimitDiagram (c ≫ lift (stdSimplex.isTerminalObj₀.from X ≫ x) (𝟙 X)
        ≫ b ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) X))
    {s : functorSimplicialSet K X ⟶ (colimitDiagrams K X : SSet.{u})}
    (hs : s ≫ colimitDiagramRestriction K X = 𝟙 _)
    (d₀ d₁ : K ⟶ X) :
    IsLimitDiagram (swapDiagrams (lift d₀ d₁ ≫ b) ≫ colimitFunctorFromSection s) := by
  let V := simplicialLeftCone (binaryProductShape : SSet.{u})
  obtain ⟨c₀, hc₀, hl₀⟩ := hcol d₀
  obtain ⟨c₁, hc₁, hl₁⟩ := hcol d₁
  let r : simplicialRightCone K ⟶ (ihom V).obj X := lift c₀ c₁ ≫ b
  let : ((ihom V).obj X).Quasicategory := functorSimplicialSet_quasicategory V X
  have hbase : simplicialRightConeDiagram.app K ≫ r = lift d₀ d₁ ≫ b := by
    simp [r, ← Category.assoc, comp_lift, hc₀, hc₁]
  have hr : IsColimitDiagram r := by
    apply (isColimitDiagram_functorSimplicialSet_iff r
      (fun v ↦ hcol ((simplicialRightConeDiagram.app K ≫ r) ≫ evalAtVertex v X))).2
    intro v
    rcases binaryCone_vertices v with rfl | ⟨i, rfl⟩
    · change IsColimitDiagram ((lift c₀ c₁ ≫ b) ≫
        evalAtVertex (simplicialLeftConeVertex binaryProductShape) X)
      rw [Category.assoc]
      exact isColimitDiagram_postcomp_of_preservesSiftedColimitsSeparately hK hdiag
        hcol hcol hcol (b ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) X)
        hsep₀ hsep₁ _ (isColimitDiagram_lift hl₀ hl₁)
    · cases i
      · change IsColimitDiagram ((lift c₀ c₁ ≫ b) ≫ evalAtVertex (binaryProductFoot false) X)
        rw (config := {transparency := .default}) [Category.assoc, h₀, lift_fst]
        exact hl₀
      · change IsColimitDiagram ((lift c₀ c₁ ≫ b) ≫ evalAtVertex (binaryProductFoot true) X)
        rw (config := {transparency := .default}) [Category.assoc, h₁, lift_snd]
        exact hl₁
  have hh := swapDiagrams_of_colimitSection hs (swapDiagrams (lift d₀ d₁ ≫ b)) r
      (by rw [swapDiagrams_swapDiagrams]; exact hbase) hr
  apply (limitDiagram_iff_of_areHomotopic hh).2
  change IsLimitDiagram (functorSimplicialSetVertexEquiv _ X
    (SSet.yonedaEquiv ((simplicialRightConePoint.app K ≫ lift c₀ c₁) ≫ b)))
  rw (config := {transparency := .default}) [SSet.yonedaEquiv_comp]
  exact hb (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ lift c₀ c₁))

/-- A sifted colimit functor preserves the image of every actual terminal cone. -/
theorem isLimitDiagram_terminal_postcomp_colimitFunctorFromSection_of_sifted
    {K X : SSet.{u}} [X.Quasicategory]
    (hK : Nonempty (K _⦋0⦌)) (hdiag : IsCofinal (lift (𝟙 K) (𝟙 K)))
    (t : simplicialLeftCone (⊥_ SSet.{u}) ⟶ X) (ht : IsLimitDiagram t)
    {s : functorSimplicialSet K X ⟶ (colimitDiagrams K X : SSet.{u})}
    (hs : s ≫ colimitDiagramRestriction K X = 𝟙 _)
    (p : simplicialLeftCone (⊥_ SSet.{u}) ⟶ (ihom K).obj X)
    (hp : IsLimitDiagram p) : IsLimitDiagram (p ≫ colimitFunctorFromSection s) := by
  let V := simplicialLeftCone (⊥_ SSet.{u})
  let y := (functorSimplicialSetVertexEquiv V X).symm t
  let c : K ⟶ (ihom V).obj X := SSet.const y
  let r : simplicialRightCone K ⟶ (ihom V).obj X := SSet.const y
  have hbase : simplicialRightConeDiagram.app K ≫ r = swapDiagrams (swapDiagrams c) := by
    rw [swapDiagrams_swapDiagrams]
    exact SSet.comp_const _ _
  have hK' := weaklyContractible_of_cofinal_diagonal hK hdiag
  let : ((ihom V).obj X).Quasicategory := functorSimplicialSet_quasicategory V X
  let : (functorSimplicialSet V X).Quasicategory := functorSimplicialSet_quasicategory V X
  have hr : IsColimitDiagram r := isColimitDiagram_const_of_isWeaklyContractible' hK' y
  have htemp := swapDiagrams_of_colimitSection hs _ r hbase hr
  have hlimtemp : IsLimitDiagram (swapDiagrams c ≫ colimitFunctorFromSection s) := by
    apply (limitDiagram_iff_of_areHomotopic htemp).2
    rw (config := {transparency := .default}) [SSet.yonedaEquiv_comp]
    change IsLimitDiagram (functorSimplicialSetVertexEquiv V X y)
    simpa [y] using ht
  have hcanonical : IsLimitDiagram (swapDiagrams c) := by
    apply limitDiagram_of_pointwise
    intro k
    rw (config := {transparency := .default}) [swapDiagrams_evaluation]
    change IsLimitDiagram (functorSimplicialSetVertexEquiv V X y)
    simpa [y] using ht
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory K X
  have hsame := limit_cones_areHomotopic (initialIsInitial.hom_ext
    (simplicialLeftConeDiagram.app _ ≫ p) (simplicialLeftConeDiagram.app _ ≫ swapDiagrams c))
    hp hcanonical
  exact (limitDiagram_iff_of_areHomotopic
    (hsame.comp_right (colimitFunctorFromSection s))).2 hlimtemp

/-- A sifted colimit functor preserves the image of each actual binary product
cone. The apex of the supplied product family is the actual product functor.
The two equations identify its evaluation maps with the original factors. -/
theorem isLimitDiagram_binary_postcomp_colimitFunctorFromSection_of_sifted
    {K X : SSet.{u}} [X.Quasicategory]
    (hK : Nonempty (K _⦋0⦌)) (hdiag : IsCofinal (lift (𝟙 K) (𝟙 K)))
    (hcol : ∀ p : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c)
    (b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X)
    (h₀ : b ≫ evalAtVertex (binaryProductFoot false) X = fst X X)
    (h₁ : b ≫ evalAtVertex (binaryProductFoot true) X = snd X X)
    (hb : ∀ z : (X ⊗ X) _⦋0⦌, IsLimitDiagram (functorSimplicialSetVertexEquiv _ X
      (b.app (op ⦋0⦌) z)))
    (hsep₀ : ∀ y : (Δ[0] : SSet.{u}) ⟶ X, ∀ c : simplicialRightCone K ⟶ X,
      IsColimitDiagram c → IsColimitDiagram (c ≫ lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X ≫ y)
        ≫ b ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) X))
    (hsep₁ : ∀ x : (Δ[0] : SSet.{u}) ⟶ X, ∀ c : simplicialRightCone K ⟶ X,
      IsColimitDiagram c → IsColimitDiagram (c ≫ lift (stdSimplex.isTerminalObj₀.from X ≫ x) (𝟙 X)
        ≫ b ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) X))
    {s : functorSimplicialSet K X ⟶ (colimitDiagrams K X : SSet.{u})}
    (hs : s ≫ colimitDiagramRestriction K X = 𝟙 _)
    (p : simplicialLeftCone binaryProductShape ⟶ (ihom K).obj X) (hp : IsLimitDiagram p) :
    IsLimitDiagram (p ≫ colimitFunctorFromSection s) := by
  let d₀ := swapDiagrams p ≫ evalAtVertex (binaryProductFoot false) X
  let d₁ := swapDiagrams p ≫ evalAtVertex (binaryProductFoot true) X
  let q := pointwiseBinaryProductCone b d₀ d₁
  have hq : IsLimitDiagram q := isLimitDiagram_pointwiseBinaryProductCone b hb d₀ d₁
  have hfoot (i : Bool) : swapDiagrams q ≫ evalAtVertex (binaryProductFoot i) X =
      swapDiagrams p ≫ evalAtVertex (binaryProductFoot i) X := by
    dsimp only [q, pointwiseBinaryProductCone]
    rw [swapDiagrams_swapDiagrams, Category.assoc]
    cases i
    · rw [h₀, lift_fst]
    · rw [h₁, lift_snd]
  have he := binaryCone_base_eq (fun i ↦ (hfoot i).symm)
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory K X
  have h := (limit_cones_areHomotopic he hp hq).comp_right (colimitFunctorFromSection s)
  exact (limitDiagram_iff_of_areHomotopic h).2
    (binary_cone_family hK hdiag hcol b h₀ h₁ hb hsep₀ hsep₁ hs d₀ d₁)

/-- HTT Lemma 5.5.8.11. Preservation of finite products is expressed by
preservation of terminal cones and binary product cones. Both statements
apply to the image of the supplied limiting cone under the actual colimit
functor. Thus both projection maps in the binary statement are preserved. -/
theorem colimitFunctorFromSection_preservesFiniteProducts_of_sifted
    {K X : SSet.{u}} [X.Quasicategory]
    (hK : Nonempty (K _⦋0⦌)) (hdiag : IsCofinal (lift (𝟙 K) (𝟙 K)))
    (hcol : ∀ p : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c)
    (t : simplicialLeftCone (⊥_ SSet.{u}) ⟶ X) (ht : IsLimitDiagram t)
    (b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X)
    (h₀ : b ≫ evalAtVertex (binaryProductFoot false) X = fst X X)
    (h₁ : b ≫ evalAtVertex (binaryProductFoot true) X = snd X X)
    (hb : ∀ z : (X ⊗ X) _⦋0⦌, IsLimitDiagram (functorSimplicialSetVertexEquiv _ X
      (b.app (op ⦋0⦌) z)))
    (hsep₀ : ∀ y : (Δ[0] : SSet.{u}) ⟶ X, ∀ c : simplicialRightCone K ⟶ X,
      IsColimitDiagram c → IsColimitDiagram (c ≫ lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X ≫ y)
        ≫ b ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) X))
    (hsep₁ : ∀ x : (Δ[0] : SSet.{u}) ⟶ X, ∀ c : simplicialRightCone K ⟶ X,
      IsColimitDiagram c → IsColimitDiagram (c ≫ lift (stdSimplex.isTerminalObj₀.from X ≫ x) (𝟙 X)
        ≫ b ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) X))
    {s : functorSimplicialSet K X ⟶ (colimitDiagrams K X : SSet.{u})}
    (hs : s ≫ colimitDiagramRestriction K X = 𝟙 _) :
    (∀ p : simplicialLeftCone (⊥_ SSet.{u}) ⟶ (ihom K).obj X,
      IsLimitDiagram p → IsLimitDiagram (p ≫ colimitFunctorFromSection s)) ∧
    (∀ p : simplicialLeftCone binaryProductShape ⟶ (ihom K).obj X,
      IsLimitDiagram p → IsLimitDiagram (p ≫ colimitFunctorFromSection s)) :=
  ⟨isLimitDiagram_terminal_postcomp_colimitFunctorFromSection_of_sifted hK hdiag t ht hs,
    isLimitDiagram_binary_postcomp_colimitFunctorFromSection_of_sifted
      hK hdiag hcol b h₀ h₁ hb hsep₀ hsep₁ hs⟩

/-- HTT Lemma 5.5.8.11 from existence of the printed colimits and products.
The strict section defines a colimit functor on the original shape. This
functor preserves every terminal cone and every binary product cone by
postcomposition of the entire given cone. Separate preservation can be
tested on any product family by `binaryProductPreservesColimitsSeparately_iff`. -/
theorem exists_colimitFunctor_preservesFiniteProducts_of_sifted
    {K X : SSet.{u}} [X.Quasicategory]
    (hK : Nonempty (K _⦋0⦌)) (hdiag : IsCofinal (lift (𝟙 K) (𝟙 K)))
    (hcol : ∀ d : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (hterm : ∃ t : simplicialLeftCone (⊥_ SSet.{u}) ⟶ X, IsLimitDiagram t)
    (hprod : ∀ d : binaryProductShape ⟶ X, ∃ c : simplicialLeftCone binaryProductShape ⟶ X,
      simplicialLeftConeDiagram.app binaryProductShape ≫ c = d ∧ IsLimitDiagram c)
    (hsep : BinaryProductPreservesColimitsSeparately K (binaryProductFamily hprod)) :
    ∃ s : functorSimplicialSet K X ⟶ (colimitDiagrams K X : SSet.{u}),
      s ≫ colimitDiagramRestriction K X = 𝟙 _ ∧
      (∀ p : simplicialLeftCone (⊥_ SSet.{u}) ⟶ (ihom K).obj X,
        IsLimitDiagram p → IsLimitDiagram (p ≫ colimitFunctorFromSection s)) ∧
      (∀ p : simplicialLeftCone binaryProductShape ⟶ (ihom K).obj X,
        IsLimitDiagram p → IsLimitDiagram (p ≫ colimitFunctorFromSection s)) := by
  obtain ⟨s, hs⟩ := exists_colimitDiagramSection_of_colimits hcol
  obtain ⟨t, ht⟩ := hterm
  have hb := isBinaryProductFamily_binaryProductFamily hprod
  exact ⟨s, hs, colimitFunctorFromSection_preservesFiniteProducts_of_sifted
    hK hdiag hcol t ht _ hb.fst_eq hb.snd_eq hb.isLimit hsep.1 hsep.2 hs⟩

end

end HigherToposTheory
