module

import HigherToposTheory.Chapter7.HypercoverSpaceDiagram
import Examples.HypercoverFiniteRefinement
import LeanFormalizations.Quasicategories.CodiscreteNerveVertexLabels
import LeanFormalizations.Quasicategories.ExInfinityUnitMonomorphism
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
The site of finite powers of a two-element set has a strictly nonsplit hypercover.
A generic edge with two different coordinate functions becomes degenerate on the
diagonal. Two sections with different Boolean labels give distinct refinement edges
in the full hypercover space diagram.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.NonsplitHypercoverSpaceDiagramExample

open HypercoverFiniteRefinement StrictLocalLifting SplitHypercoverResolution
open HypercoverIndex CoherentHypercoverIndex DerivedHypercoverColimit

noncomputable section

private structure Site where
  arity : ℕ

private abbrev Points (T : Site) := Fin T.arity → Bool

private instance : SmallCategory Site where
  Hom T U := Points T → Points U
  id _ := id
  comp f g := g ∘ f

private abbrev base : Site := ⟨0⟩
private abbrev J : GrothendieckTopology Site := ⊥
private abbrev Y := representableSSet base

private instance (T : Site) : Subsingleton (T ⟶ base) :=
  inferInstanceAs (Subsingleton (Points T → Points base))

private abbrev Label (T : Site) := Bool × (Points T → Bool)

private def restrict {T U : Site} (f : T ⟶ U) (a : Label U) : Label T :=
  (a.1, a.2 ∘ f)

private def W : Siteᵒᵖ ⥤ SSet where
  obj T := nerve (Codiscrete (Label T.unop))
  map f := nerveMap (Codiscrete.functorOfFun (restrict f.unop))
  map_id _ := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro z
    apply Codiscrete.equivFun.injective
    rfl
  map_comp _ _ := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro z
    apply Codiscrete.equivFun.injective
    rfl

private def words (T : Siteᵒᵖ) (d : SimplexCategoryᵒᵖ) :
    (W.obj T).obj d ≃ (Fin (d.unop.len + 1) → Label T.unop) :=
  Codiscrete.equivFun

private def augmentation : W ⟶ Y where
  app _ := { app _ := TypeCat.ofHom (fun _ _ i => i.elim0) }

private theorem hypercover : IsHypercover J augmentation := by
  refine ⟨?_, ?_⟩
  · intro n
    rw [locallyLift_iff_exists]
    intro T a b _
    let i := (∂Δ[n] : (Δ[n] : SSet).Subcomplex).ι
    let assignment := codiscreteNerveHomEquivVertices (∂Δ[n] : SSet) (Label T) a
    let v := Function.extend (i.app (op ⦋0⦌)) assignment (fun _ ↦ ⟨false, fun _ ↦ false⟩)
    let l : Δ[n] ⟶ W.obj (op T) := (codiscreteNerveHomEquivVertices Δ[n] (Label T)).symm v
    have hl : i ≫ l = a := by
      apply (codiscreteNerveHomEquivVertices _ (Label T)).injective
      funext x
      change codiscreteNerveHomEquivVertices _ _ (i ≫
        (codiscreteNerveHomEquivVertices Δ[n] (Label T)).symm v) x = assignment x
      rw [codiscreteNerveHomEquivVertices_comp_apply, Equiv.apply_symm_apply]
      exact (show Function.Injective (i.app (op ⦋0⦌)) from Subtype.val_injective)
        |>.extend_apply _ _ _
    refine ⟨⊤, J.top_mem T, fun V g _ ↦ ⟨l ≫ W.map g.op, ?_, ?_⟩⟩
    · exact congrArg (· ≫ W.map g.op) hl
    · ext d x
      exact Subsingleton.elim (α := V ⟶ base) _ _
  · intro n
    let power : Site := ⟨n + 1⟩
    let simplex (w : Fin (n + 1) → Bool) : (W.obj (op power)).obj (op ⦋n⦌) :=
      (words _ _).symm (fun i ↦ (w i, fun x ↦ x i))
    apply isCoproductOfRepresentables_of_bijective _ (fun _ ↦ power) simplex
    intro T
    have coordinate (x : Σ _ : Fin (n + 1) → Bool, T.unop ⟶ power) :
        words T (op ⦋n⦌) ((W.map x.2.op).app (op ⦋n⦌) (simplex x.1)) =
          fun i ↦ (x.1 i, fun t ↦ x.2 t i) := by
      funext i
      change restrict x.2 (words _ _ (simplex x.1) i) = _
      rw [show words _ _ (simplex x.1) = _ from (words _ _).apply_symm_apply _]
      rfl
    constructor
    · intro x y h
      have h' := congrArg (words T (op ⦋n⦌)) h
      change words T (op ⦋n⦌) ((W.map x.2.op).app _ (simplex x.1)) =
        words T (op ⦋n⦌) ((W.map y.2.op).app _ (simplex y.1)) at h'
      rw [coordinate, coordinate] at h'
      have htag : x.1 = y.1 := funext fun i ↦ congrArg (fun z ↦ (z i).1) h'
      have hfun : x.2 = y.2 := funext fun t ↦ funext fun i ↦ congrArg (fun z ↦ (z i).2 t) h'
      exact Sigma.ext htag (heq_of_eq hfun)
    · intro x
      let w := words T (op ⦋n⦌) x
      refine ⟨⟨fun i ↦ (w i).1, fun t i ↦ (w i).2 t⟩, (words _ _).injective ?_⟩
      let y : Σ _ : Fin (n + 1) → Bool, T.unop ⟶ power :=
        ⟨fun i ↦ (w i).1, fun t i ↦ (w i).2 t⟩
      change words T (op ⦋n⦌) ((W.map y.2.op).app _ (simplex y.1)) = w
      exact (coordinate y).trans (funext fun i ↦ Prod.eta _)

private abbrev splitIndex (n : ℕ) := SimplicialObject.Splitting.IndexSet (op ⦋n⦌)

private def evaluatedCofan (s : (levels W).Splitting) (n : ℕ) (T : Siteᵒᵖ) :
    Cofan (fun i : splitIndex n ↦ (s.N i.1.unop.len).obj T) :=
  Cofan.mk ((W.obj T).obj (op ⦋n⦌)) fun i ↦ ((s.cofan (op ⦋n⦌)).inj i).app T

private def evaluatedIsColimit (s : (levels W).Splitting) (n : ℕ) (T : Siteᵒᵖ) :
    IsColimit (evaluatedCofan s n T) := by
  let E := (evaluation Siteᵒᵖ (Type 0)).obj T
  let c := s.cofan (op ⦋n⦌)
  let e := Discrete.natIsoFunctor (F := Discrete.functor
    (fun i : splitIndex n ↦ s.N i.1.unop.len) ⋙ E)
  refine IsColimit.ofIsoColimit
    ((IsColimit.precomposeHomEquiv e.symm (E.mapCocone c)).2
      (isColimitOfPreserves E (s.isColimit (op ⦋n⦌)))) ?_
  refine Cofan.ext (Iso.refl _) fun i ↦ ?_
  change (𝟙 _ ≫ (c.inj i).app T) ≫ 𝟙 _ = (c.inj i).app T
  simp only [Category.id_comp, Category.comp_id]

private def genericEdge : (W.obj (op (⟨2⟩ : Site))) _⦋1⦌ :=
  (words _ _).symm (fun j ↦ (false, fun p ↦ p j))

private def diagonal : (⟨1⟩ : Site) ⟶ ⟨2⟩ := fun p _ ↦ p 0

private def diagonalVertex : (W.obj (op (⟨1⟩ : Site))) _⦋0⦌ :=
  (words _ _).symm (fun _ ↦ (false, fun p ↦ p 0))

set_option maxHeartbeats 800000 in
private theorem nonsplit : ¬ IsSplitHypercover J augmentation := by
  rintro ⟨_, s, _⟩
  obtain ⟨i, x, hx⟩ := Cofan.inj_jointly_surjective_of_isColimit
    (evaluatedIsColimit s 1 (op ⟨2⟩)) genericEdge
  have hi : i.1.unop.len ≠ 0 := by
    intro hz
    let p := (s.ι i.1.unop.len).app (op ⟨2⟩) x
    have hx' : (W.obj (op ⟨2⟩)).map i.e.op p = genericEdge := hx
    have hw : words _ i.1 p (i.e.toOrderHom 0) = words _ i.1 p (i.e.toOrderHom 1) :=
      congrArg (words _ i.1 p) (Fin.ext (by omega))
    have h := congrArg (fun a : (W.obj (op (⟨2⟩ : Site))) _⦋1⦌ ↦
      (words _ _ a 0).2 (fun j ↦ decide (j = 1))) hx'
    have h' := congrArg (fun a : (W.obj (op (⟨2⟩ : Site))) _⦋1⦌ ↦
      (words _ _ a 1).2 (fun j ↦ decide (j = 1))) hx'
    rw [show words _ _ genericEdge = _ from (words _ _).apply_symm_apply _] at h h'
    exact Bool.false_ne_true (h.symm.trans
      ((congrArg (fun a : Label ⟨2⟩ ↦ a.2 (fun j ↦ decide (j = 1))) hw).trans h'))
  obtain ⟨k, z, hz⟩ := Cofan.inj_jointly_surjective_of_isColimit
    (evaluatedIsColimit s 0 (op ⟨1⟩)) diagonalVertex
  let j : splitIndex 1 := ⟨k.1, (SimplexCategory.σ 0) ≫ k.e, inferInstance⟩
  have hk : j.1.unop.len = 0 :=
    Nat.le_zero.mp (SimplexCategory.len_le_of_epi k.e)
  have hd : (W.map diagonal.op).app (op ⦋1⦌) genericEdge =
      (W.obj (op ⟨1⟩)).map (SimplexCategory.σ 0).op diagonalVertex := by
    apply (words _ _).injective
    funext t
    change restrict diagonal (words _ _ genericEdge t) =
      words _ _ diagonalVertex ((SimplexCategory.σ 0).toOrderHom t)
    rw [show words _ _ genericEdge = _ from (words _ _).apply_symm_apply _,
      show words _ _ diagonalVertex = _ from (words _ _).apply_symm_apply _]
    rfl
  let x' := (s.N i.1.unop.len).map diagonal.op x
  have hr : (evaluatedCofan s 1 (op ⟨1⟩)).inj i x' =
      (W.map diagonal.op).app (op ⦋1⦌) genericEdge := by
    change ((s.cofan _).inj i).app _ x' = _
    rw [← hx]
    exact NatTrans.naturality_apply ((s.cofan _).inj i) diagonal.op x
  have hs : (evaluatedCofan s 1 (op ⟨1⟩)).inj j z =
      (W.obj (op ⟨1⟩)).map (SimplexCategory.σ 0).op diagonalVertex := by
    change (W.obj _).map (k.e.op ≫ (SimplexCategory.σ 0).op)
      ((s.ι k.1.unop.len).app _ z) = _
    rw [Functor.map_comp]
    change (W.obj (op ⟨1⟩)).map (SimplexCategory.σ 0).op
      ((evaluatedCofan s 0 (op ⟨1⟩)).inj k z) = _
    rw [hz]
  have hij := Cofan.eq_of_inj_apply_eq_of_isColimit (evaluatedIsColimit s 1 (op ⟨1⟩))
    (i₁ := i) (i₂ := j) x' z (hr.trans (hd.trans hs.symm))
  exact hi ((congrArg (fun t : splitIndex 1 ↦ t.1.unop.len) hij).trans hk)

private abbrev fullClass := ObjectClass.all J base

private def source : Index fullClass :=
  ofAugmentation fullClass (𝟙 Y)
    (HypercoverFiniteRefinementExample.Split.id_isSplitHypercover base J).1

private def target : Index fullClass := ofAugmentation fullClass augmentation hypercover

private def chosenSection (b : Bool) : Y ⟶ W where
  app _ := { app _ := TypeCat.ofHom (fun _ ↦ (words _ _).symm (fun _ ↦ (b, fun _ ↦ false))) }

private def refinement (b : Bool) : source ⟶ target :=
  ObjectProperty.homMk (Over.homMk (chosenSection b) (by
    ext T n x
    exact Subsingleton.elim (α := T.unop ⟶ base) _ _))

private abbrev labels := nerve (Codiscrete Bool)

private def labelCocone : Cocone W where
  pt := labels
  ι :=
    { app _ := nerveMap (Codiscrete.functorOfFun Prod.fst)
      naturality _ _ _ := by
        apply NatTrans.ext
        funext n
        apply ConcreteCategory.hom_ext
        intro x
        apply Codiscrete.equivFun.injective
        rfl }

/-- Two actual refinements of a genuinely nonsplit target have different space edges. -/
private theorem nonsplit_refinements_move :
    (¬ IsSplitHypercover J target.obj.hom) ∧
      toSpaces.app (op ⦋1⦌) (refinementSimplex (refinement false)) ≠
        toSpaces.app (op ⦋1⦌) (refinementSimplex (refinement true)) := by
  refine ⟨nonsplit, ?_⟩
  rw [toSpaces_refinement, toSpaces_refinement]
  intro h
  have hm := congrArg spacesHom (Edge.ext h :
    spacesEdgeOfHom (refinementMap (refinement false)) =
      spacesEdgeOfHom (refinementMap (refinement true)))
  rw [spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom] at hm
  let η := exInfinityUnit.app (colimit W)
  let : Mono η := mono_exInfinityUnit_app _
  have hc : colimMap (chosenSection false) = colimMap (chosenSection true) :=
    (cancel_mono η).1 <|
      (exInfinityUnit.naturality (colimMap (chosenSection false))).trans <|
        (congrArg (fun f ↦ exInfinityUnit.app (colimit Y) ≫ f.hom) hm).trans
          (exInfinityUnit.naturality (colimMap (chosenSection true))).symm
  have compare (b : Bool) :
      colimit.ι Y (op base) ≫ colimMap (chosenSection b) ≫ colimit.desc W labelCocone =
        (chosenSection b).app (op base) ≫ labelCocone.ι.app (op base) := by
    rw [← Category.assoc, ι_colimMap, Category.assoc, colimit.ι_desc]
  have hlabels := (compare false).symm.trans <|
    (congrArg (fun f : colimit Y ⟶ colimit W ↦
      colimit.ι Y (op base) ≫ f ≫ colimit.desc W labelCocone) hc).trans (compare true)
  have hv := congrArg
    (fun f : Y.obj (op base) ⟶ labels ↦
      Codiscrete.equivFun (f.app (op ⦋0⦌) (𝟙 base)) 0) hlabels
  exact Bool.false_ne_true hv

end

end HigherToposTheory.NonsplitHypercoverSpaceDiagramExample
