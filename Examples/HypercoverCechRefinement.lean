module

import Examples.HypercoverFiniteRefinement
import HigherToposTheory.Chapter7.RelativeNerveMappingSections
import LeanFormalizations.Quasicategories.CodiscreteNerveVertexLabels
import Mathlib.AlgebraicTopology.CechNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Splitting

/-!
# The augmented Čech refinement on the two-point site

For the cover of the discrete space `Bool` by its two singletons, the ordinary augmented
Čech nerve has no vertex over the whole space. Over the empty open it has two different
vertices and both orders of the mixed edge. Its augmentation gives the strict local
acyclic fibration in the point-parameter regression of Hub #4070. The square with
`∅ ⟶ Δ[0]` has no lift on the terminal representable. On the split Čech refinement
it has the identity lift under tensor with the point.
-/

open CategoryTheory Limits Opposite SSet TopologicalSpace
open scoped Simplicial

namespace HigherToposTheory.HypercoverCechRefinementExample

open HypercoverFiniteRefinement StrictLocalLifting
open HypercoverFiniteRefinementExample (pt small_pt not_small_top G hom_ext_const bot_empty
  K₀ bot₀)

noncomputable section

private abbrev C := Opens Bool
private abbrev X : C := ⊤
private abbrev J := Opens.grothendieckTopology Bool

private abbrev pieces (b : Bool) : Cᵒᵖ ⥤ Type := yoneda.obj (pt b)
private abbrev P : Cᵒᵖ ⥤ Type := ∐ pieces

private def cover : P ⟶ yoneda.obj X :=
  Sigma.desc (fun b => yoneda.map (homOfLE (le_top : pt b ≤ X)))

private abbrev augmented := (Arrow.mk cover).augmentedCechNerve

private abbrev Labels (T : Cᵒᵖ) := {b : Bool // T.unop ≤ pt b}

private def coproductCoords {I : Type} (O : I → C) (T : Cᵒᵖ) :
    ((∐ fun i => yoneda.obj (O i)) : Cᵒᵖ ⥤ Type).obj T ≃
      (Σ i, T.unop ⟶ O i) :=
  (PreservesCoproduct.iso ((evaluation Cᵒᵖ (Type 0)).obj T)
    (fun i => yoneda.obj (O i)) ≪≫ Types.coproductIso _).toEquiv

private theorem coproductCoords_symm_mk {I : Type} (O : I → C) (T : Cᵒᵖ)
    (i : I) (h : T.unop ⟶ O i) :
    (coproductCoords O T).symm ⟨i, h⟩ =
      (Sigma.ι (fun j => yoneda.obj (O j)) i).app T h := by
  change (PreservesCoproduct.iso ((evaluation Cᵒᵖ (Type 0)).obj T)
    (fun i => yoneda.obj (O i))).inv ((Types.coproductIso _).inv ⟨i, h⟩) = _
  rw [Types.coproductIso_mk_comp_inv_apply, PreservesCoproduct.inv_hom]
  exact ConcreteCategory.congr_hom (ι_comp_sigmaComparison
    ((evaluation Cᵒᵖ (Type 0)).obj T) (fun j => yoneda.obj (O j)) i) h

private def labelCoords (T : Cᵒᵖ) : P.obj T ≃ Labels T :=
  (coproductCoords pt T).trans
    { toFun := fun a => ⟨a.1, a.2.le⟩
      invFun := fun a => ⟨a.1, homOfLE a.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private theorem labelCoords_symm_mk (T : Cᵒᵖ) (b : Bool) (h : T.unop ≤ pt b) :
    (labelCoords T).symm ⟨b, h⟩ = (Sigma.ι pieces b).app T (homOfLE h) :=
  coproductCoords_symm_mk pt T b (homOfLE h)

private theorem labelCoords_restrict {T V : Cᵒᵖ} (g : T ⟶ V) (a : P.obj T) :
    labelCoords V (P.map g a) = ⟨(labelCoords T a).1, g.unop.le.trans (labelCoords T a).2⟩ := by
  obtain ⟨⟨b, hb⟩, rfl⟩ := (labelCoords T).symm.surjective a
  rw [Equiv.apply_symm_apply, labelCoords_symm_mk]
  apply (labelCoords V).symm.injective
  rw [Equiv.symm_apply_apply, labelCoords_symm_mk]
  exact (congrArg (fun f : (pieces b).obj T ⟶ P.obj V => f (homOfLE hb : T.unop ⟶ pt b))
    ((Sigma.ι pieces b).naturality g)).symm

/-- The simplicial presheaf underlying Mathlib's augmented Čech nerve. -/
private abbrev F : Cᵒᵖ ⥤ SSet.{0} := augmented.left.flip

/-- The actual Čech augmentation, in the simplicial presheaf variable order. -/
private def q : F ⟶ G where
  app T :=
    { app d := (augmented.hom.app d).app T
      naturality _ _ θ := NatTrans.congr_app (augmented.hom.naturality θ) T }
  naturality _ _ g := by
    apply NatTrans.ext
    funext d
    exact (augmented.hom.app d).naturality g

private abbrev evaluatedCospan (T : Cᵒᵖ) (d : SimplexCategoryᵒᵖ) :=
  WidePullbackShape.wideCospan (yoneda.obj X) (fun _ : Fin (d.unop.len + 1) => P)
    (fun _ => cover) ⋙ (evaluation Cᵒᵖ (Type 0)).obj T

/-- A section of the evaluated wide cospan is determined by its vertex labels.
The base component and its compatibility conditions are unique. -/
private def wordCoords (T : Cᵒᵖ) (d : SimplexCategoryᵒᵖ) :
    (F.obj T).obj d ≃ (Fin (d.unop.len + 1) → Labels T) :=
  (Types.isLimitEquivSections (F := evaluatedCospan T d)
    (isLimitOfPreserves ((evaluation Cᵒᵖ (Type 0)).obj T) (limit.isLimit _))).trans
    { toFun := fun s j => labelCoords T (s.val (.some j))
      invFun := fun w =>
        ⟨fun j => match j with
          | none => homOfLE (le_top : T.unop ≤ X)
          | some i => (labelCoords T).symm (w i), by
          intro j k f
          change WidePullbackShape.Hom j k at f
          cases f with
          | id => exact ConcreteCategory.congr_hom ((evaluatedCospan T d).map_id j) _
          | term => exact Subsingleton.elim (α := T.unop ⟶ X) _ _⟩
      left_inv := by
        intro s
        apply Subtype.ext
        funext j
        cases j with
        | none => exact Subsingleton.elim (α := T.unop ⟶ X) _ _
        | some j => exact (labelCoords T).symm_apply_apply (s.val (.some j))
      right_inv := fun w => funext fun j => (labelCoords T).apply_symm_apply (w j) }

private theorem wordCoords_apply (T : Cᵒᵖ) (d : SimplexCategoryᵒᵖ)
    (x : (F.obj T).obj d) (j : Fin (d.unop.len + 1)) :
    wordCoords T d x j = labelCoords T ((WidePullback.π (fun _ => cover) j).app T x) :=
  rfl

private theorem wordCoords_map (T : Cᵒᵖ) {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e)
    (x : (F.obj T).obj d) (j : Fin (e.unop.len + 1)) :
    wordCoords T e ((F.obj T).map θ x) j = wordCoords T d x (θ.unop.toOrderHom j) := by
  rw [wordCoords_apply, wordCoords_apply]
  congr 1
  have h : augmented.left.map θ ≫ WidePullback.π (fun _ => cover) j =
      WidePullback.π (fun _ => cover) (θ.unop.toOrderHom j) :=
    WidePullback.lift_π _ _ _ _ j
  exact congrArg (fun f : (augmented.left.obj d).obj T ⟶ P.obj T => f x)
    (NatTrans.congr_app h T)

private theorem wordCoords_restrict {T V : Cᵒᵖ} (g : T ⟶ V) (d : SimplexCategoryᵒᵖ)
    (x : (F.obj T).obj d) (j : Fin (d.unop.len + 1)) :
    wordCoords V d ((F.map g).app d x) j =
      ⟨(wordCoords T d x j).1, g.unop.le.trans (wordCoords T d x j).2⟩ := by
  rw [wordCoords_apply, wordCoords_apply]
  have h := ConcreteCategory.congr_hom ((WidePullback.π (fun _ => cover) j).naturality g) x
  change (WidePullback.π (fun _ => cover) j).app V ((F.map g).app d x) =
    P.map g ((WidePullback.π (fun _ => cover) j).app T x) at h
  rw [h, labelCoords_restrict]

private theorem augmentation_apply (T : Cᵒᵖ) (d : SimplexCategoryᵒᵖ) (x : (F.obj T).obj d) :
    (q.app T).app d x = homOfLE (le_top : T.unop ≤ X) :=
  Subsingleton.elim (α := T.unop ⟶ X) _ _

private def codiscreteChart (T : Cᵒᵖ) : F.obj T ≅ nerve (Codiscrete (Labels T)) :=
  NatIso.ofComponents (fun d => ((wordCoords T d).trans Codiscrete.equivFun.symm).toIso)
    (by
      intro d e θ
      apply ConcreteCategory.hom_ext
      intro x
      apply Codiscrete.equivFun.injective
      funext j
      change wordCoords T e ((F.obj T).map θ x) j = wordCoords T d x (θ.unop.toOrderHom j)
      exact wordCoords_map T θ x j)

private def vertex (T : Cᵒᵖ) (b : Labels T) : (F.obj T) _⦋0⦌ :=
  (wordCoords T (op ⦋0⦌)).symm (fun _ => b)

private def mixedEdge (b : Bool) : (F.obj (op ⊥)) _⦋1⦌ :=
  (wordCoords (op ⊥) (op ⦋1⦌)).symm
    (fun j => ⟨if j = 0 then b else !b, bot_le⟩)

private abbrev vertexMap {n : ℕ} (j : Fin (n + 1)) : ⦋0⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.const _ _ j

/-- Each order of the mixed edge has its prescribed endpoint on the empty open. -/
private theorem mixedEdge_endpoint (b : Bool) (j : Fin 2) :
    (F.obj (op ⊥)).map (vertexMap j).op (mixedEdge b) =
      vertex (op ⊥) ⟨if j = 0 then b else !b, bot_le⟩ := by
  apply (wordCoords (op ⊥) (op ⦋0⦌)).injective
  funext k
  rw [wordCoords_map]
  change wordCoords (op ⊥) (op ⦋1⦌) (mixedEdge b) j = _
  rw [mixedEdge, vertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem mixedEdge_endpoints_ne (b : Bool) :
    (F.obj (op ⊥)).map (vertexMap (0 : Fin 2)).op (mixedEdge b) ≠
      (F.obj (op ⊥)).map (vertexMap (1 : Fin 2)).op (mixedEdge b) := by
  rw [mixedEdge_endpoint, mixedEdge_endpoint]
  intro h
  have h' := congrArg (fun x => (wordCoords (op ⊥) (op ⦋0⦌) x 0).1) h
  cases b <;> simp [vertex] at h'

private theorem mixedEdge_augmentation (b : Bool) :
    (q.app (op ⊥)).app (op ⦋1⦌) (mixedEdge b) = homOfLE (bot_le : ⊥ ≤ X) :=
  augmentation_apply _ _ _

/-- A singleton's vertex restricts to the corresponding endpoint of a mixed edge. -/
private theorem restrict_vertex (b : Bool) :
    (F.map (homOfLE (bot_le : ⊥ ≤ pt b)).op).app (op ⦋0⦌)
      (vertex (op (pt b)) ⟨b, le_rfl⟩) =
      (F.obj (op ⊥)).map (vertexMap (0 : Fin 2)).op (mixedEdge b) := by
  rw [mixedEdge_endpoint]
  apply (wordCoords (op ⊥) (op ⦋0⦌)).injective
  funext j
  rw [wordCoords_restrict]
  simp [vertex]

/-- In positive degree a Čech boundary extends over the original open, by its vertices. -/
private theorem extendBoundary (T : Cᵒᵖ) (n : ℕ)
    (a : (∂Δ[n + 1] : SSet.{0}) ⟶ F.obj T) :
    ∃ l : Δ[n + 1] ⟶ F.obj T, (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).ι ≫ l = a := by
  let l' := (codiscreteNerveHomEquivVertices Δ[n + 1] (Labels T)).symm fun x =>
    codiscreteNerveHomEquivVertices (∂Δ[n + 1] : SSet.{0}) (Labels T)
      (a ≫ (codiscreteChart T).hom) ⟨x, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩
  have h : (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).ι ≫ l' =
      a ≫ (codiscreteChart T).hom := by
    apply (codiscreteNerveHomEquivVertices _ (Labels T)).injective
    funext x
    rw [codiscreteNerveHomEquivVertices_comp_apply, Equiv.apply_symm_apply]
    rfl
  refine ⟨l' ≫ (codiscreteChart T).inv, ?_⟩
  rw [← Category.assoc, h]
  simp

/-- The actual Čech augmentation is strict local acyclic. -/
private theorem cech_strict : StrictLocalAcyclic J q := by
  intro n
  rw [locallyLift_iff_exists]
  intro T a b _
  cases n with
  | zero =>
    refine ⟨⟨fun V _ => HypercoverFiniteRefinementExample.Small V, fun {_ _} {_} hV g => hV.mono g.le⟩, ?_, ?_⟩
    · rw [Opens.mem_grothendieckTopology]
      intro x hx
      refine ⟨pt x, homOfLE ?_, small_pt x, rfl⟩
      intro y hy
      rw [show y = x from hy]
      exact hx
    · intro V g hg
      have hlabel : Nonempty (Labels (op V)) :=
        hg.elim (fun h => ⟨⟨true, h⟩⟩) (fun h => ⟨⟨false, h⟩⟩)
      obtain ⟨label⟩ := hlabel
      refine ⟨yonedaEquiv.symm (vertex (op V) label), ?_, hom_ext_const _ _⟩
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro x
      exact False.elim (by simpa only [boundary_zero, Subfunctor.bot_obj, Set.mem_empty_iff_false] using x.2)
  | succ n =>
    obtain ⟨l, hl⟩ := extendBoundary (op T) n a
    exact ⟨⊤, J.top_mem T, fun V g _ =>
      ⟨l ≫ F.map g.op, by rw [← Category.assoc, hl], hom_ext_const _ _⟩⟩

private theorem no_vertex_top : IsEmpty ((F.obj (op X)) _⦋0⦌) := by
  refine ⟨fun x => not_small_top ?_⟩
  obtain ⟨b, hb⟩ := wordCoords (op X) (op ⦋0⦌) x 0
  cases b
  · exact Or.inr hb
  · exact Or.inl hb

private abbrev i₀ : K₀ ⟶ Δ[0] := (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι

private def topArrow : presheafTensor G K₀ ⟶ F where
  app _ :=
    { app _ := TypeCat.ofHom fun x => (bot_empty x.2).elim
      naturality _ _ _ := by ext x; exact (bot_empty x.2).elim }
  naturality _ _ _ := by ext d x; exact (bot_empty x.2).elim

private theorem original_square :
    topArrow ≫ q = presheafTensorMapRight G i₀ ≫ bot₀ := by
  ext T : 2
  exact hom_ext_const _ _

/-- The original base `y⊤` admits no diagonal. -/
private theorem no_lift_on_base : IsEmpty (presheafTensor G Δ[0] ⟶ F) :=
  ⟨fun l => no_vertex_top.false ((l.app (op X)).app (op ⦋0⦌)
    (𝟙 X, stdSimplex.objEquiv.symm (𝟙 _)))⟩

private def pointLift : presheafTensor F Δ[0] ⟶ F := presheafTensorFst F Δ[0]

/-- With refinement map `q`, the identity under point tensor satisfies both original equations. -/
private theorem lift_equations :
    q ≫ 𝟙 G = q ∧
      presheafTensorMapRight F i₀ ≫ pointLift = presheafTensorMapLeft q K₀ ≫ topArrow ∧
      pointLift ≫ q = presheafTensorMapLeft q Δ[0] ≫ bot₀ := by
  refine ⟨Category.comp_id _, ?_, ?_⟩
  · ext T d x
    exact (bot_empty x.2).elim
  · ext T : 2
    exact hom_ext_const _ _

/-- The point-tensor lift preserves a singleton vertex, including after restriction. -/
private theorem pointLift_restrict_vertex (b : Bool) :
    (F.map (homOfLE (bot_le : ⊥ ≤ pt b)).op).app (op ⦋0⦌)
      ((pointLift.app (op (pt b))).app (op ⦋0⦌)
        (vertex (op (pt b)) ⟨b, le_rfl⟩, stdSimplex.objEquiv.symm (𝟙 _))) =
      (F.obj (op ⊥)).map (vertexMap (0 : Fin 2)).op (mixedEdge b) :=
  restrict_vertex b

/-! ### The split mark on the actual Čech presheaf -/

private abbrev boolNerve : SSet.{0} := nerve (Codiscrete Bool)

/-- Forget the containment proofs on the labels. -/
private def forgetLabels (T : Cᵒᵖ) : F.obj T ⟶ boolNerve :=
  (codiscreteChart T).hom ≫ nerveMap (Codiscrete.functorOfFun Subtype.val)

private theorem forgetLabels_word (T : Cᵒᵖ) (d : SimplexCategoryᵒᵖ)
    (x : (F.obj T).obj d) (j : Fin (d.unop.len + 1)) :
    Codiscrete.equivFun ((forgetLabels T).app d x) j = (wordCoords T d x j).1 := rfl

private instance (T : Cᵒᵖ) : Mono (forgetLabels T) := by
  let appMono (d : SimplexCategoryᵒᵖ) : Mono ((forgetLabels T).app d) := by
    apply (mono_iff_injective _).2
    intro x y h
    apply (wordCoords T d).injective
    funext j
    apply Subtype.ext
    exact congrArg (fun z => Codiscrete.equivFun z j) h
  exact NatTrans.mono_of_mono_app _

private theorem forgetLabels_restrict {T V : Cᵒᵖ} (g : T ⟶ V) (d : SimplexCategoryᵒᵖ)
    (x : (F.obj T).obj d) :
    (forgetLabels V).app d ((F.map g).app d x) = (forgetLabels T).app d x := by
  apply Codiscrete.equivFun.injective
  funext j
  rw [forgetLabels_word, forgetLabels_word, wordCoords_restrict]

private def nondegenerate (n : ℕ) : Cᵒᵖ ⥤ Type where
  obj T := (F.obj T).nonDegenerate n
  map {T V} g := TypeCat.ofHom fun x => ⟨(F.map g).app _ x.val, by
    rw [← nonDegenerate_iff_of_mono (forgetLabels V), forgetLabels_restrict]
    exact (nonDegenerate_iff_of_mono (forgetLabels T) x.val).2 x.property⟩
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change (F.map (𝟙 T)).app _ x.val = x.val
    simp
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change (F.map (g ≫ h)).app _ x.val = (F.map h).app _ ((F.map g).app _ x.val)
    simp

private def includeNondegenerate (n : ℕ) : nondegenerate n ⟶ (levels F).obj (op ⦋n⦌) where
  app _ := TypeCat.ofHom Subtype.val
  naturality _ _ _ := rfl

/-- The presheaf splitting evaluates to Mathlib's splitting at every open. -/
private def cechSplitting : (levels F).Splitting where
  N := nondegenerate
  ι := includeNondegenerate
  isColimit' d := by
    apply evaluationJointlyReflectsColimits
    intro T
    refine (isColimitMapCoconeCofanMkEquiv ((evaluation Cᵒᵖ (Type 0)).obj T) _ _).symm ?_
    exact (F.obj T).splitting.isColimit d

private def wordOpen {n : ℕ} (w : Fin (n + 1) → Bool) : C := ⨅ j, pt (w j)

private def simplexOfWord {T : Cᵒᵖ} {n : ℕ} (w : Fin (n + 1) → Bool)
    (h : T.unop ⟶ wordOpen w) : (F.obj T) _⦋n⦌ :=
  (wordCoords T (op ⦋n⦌)).symm (fun j => ⟨w j, h.le.trans (iInf_le _ j)⟩)

private theorem simplexOfWord_coord {T : Cᵒᵖ} {n : ℕ} (w : Fin (n + 1) → Bool)
    (h : T.unop ⟶ wordOpen w) (j : Fin (n + 1)) :
    (wordCoords T (op ⦋n⦌) (simplexOfWord w h) j).1 = w j := by
  simp [simplexOfWord]

private theorem sigma_open_ext {I : Type} {T : Cᵒᵖ} {O : I → C}
    {x y : Σ i, T.unop ⟶ O i} (h : x.1 = y.1) : x = y := by
  obtain ⟨i, u⟩ := x
  obtain ⟨j, v⟩ := y
  change i = j at h
  subst j
  congr 1
  exact Subsingleton.elim _ _

/-- A pointwise word chart with restriction preserving the index gives a coproduct of opens. -/
private def coproductOfOpens {I : Type} (O : I → C) (Q : Cᵒᵖ ⥤ Type)
    (coord : ∀ T, Q.obj T ≃ Σ i, T.unop ⟶ O i)
    (restrict : ∀ {T V : Cᵒᵖ} (g : T ⟶ V) (x : Q.obj T),
      (coord V (Q.map g x)).1 = (coord T x).1) :
    Q ≅ ∐ fun i => yoneda.obj (O i) :=
  (NatIso.ofComponents (fun T => ((coproductCoords O T).trans (coord T).symm).toIso)
    (by
      intro T V g
      apply ConcreteCategory.hom_ext
      intro x
      obtain ⟨⟨i, h⟩, rfl⟩ := (coproductCoords O T).symm.surjective x
      change (coord V).symm (coproductCoords O V
        ((∐ fun j => yoneda.obj (O j) : Cᵒᵖ ⥤ Type).map g ((coproductCoords O T).symm ⟨i, h⟩))) =
          Q.map g ((coord T).symm (coproductCoords O T ((coproductCoords O T).symm ⟨i, h⟩)))
      rw [Equiv.apply_symm_apply, coproductCoords_symm_mk]
      have hι := congrArg (fun f : (yoneda.obj (O i)).obj T ⟶
        (∐ fun j => yoneda.obj (O j) : Cᵒᵖ ⥤ Type).obj V => f h)
        ((Sigma.ι (fun j => yoneda.obj (O j)) i).naturality g)
      change (Sigma.ι (fun j => yoneda.obj (O j)) i).app V (g.unop ≫ h) =
        (∐ fun j => yoneda.obj (O j) : Cᵒᵖ ⥤ Type).map g
          ((Sigma.ι (fun j => yoneda.obj (O j)) i).app T h) at hι
      rw [← hι, ← coproductCoords_symm_mk, Equiv.apply_symm_apply]
      apply (coord V).injective
      rw [Equiv.apply_symm_apply]
      apply sigma_open_ext
      rw [restrict, Equiv.apply_symm_apply])).symm

private def levelCoords (n : ℕ) (T : Cᵒᵖ) :
    (F.obj T) _⦋n⦌ ≃ Σ w : Fin (n + 1) → Bool, T.unop ⟶ wordOpen w where
  toFun x := ⟨fun j => (wordCoords T (op ⦋n⦌) x j).1, homOfLE (le_iInf fun j =>
    (wordCoords T (op ⦋n⦌) x j).2)⟩
  invFun a := simplexOfWord a.1 a.2
  left_inv x := by
    apply (wordCoords T (op ⦋n⦌)).injective
    funext j
    exact Subtype.ext (simplexOfWord_coord _ _ _)
  right_inv a := sigma_open_ext (funext (simplexOfWord_coord a.1 a.2))

private theorem levels_coproduct (n : ℕ) :
    IsCoproductOfRepresentables ((levels F).obj (op ⦋n⦌)) := by
  refine ⟨_, wordOpen, ⟨coproductOfOpens _ _ (levelCoords n) ?_⟩⟩
  intro T V g x
  funext j
  exact congrArg Subtype.val (wordCoords_restrict g (op ⦋n⦌) x j)

private abbrev nondegWord {n : ℕ} (a : boolNerve.nonDegenerate n) : Fin (n + 1) → Bool :=
  Codiscrete.equivFun a.val

private theorem forgetLabels_simplexOfWord {T : Cᵒᵖ} {n : ℕ} (a : boolNerve _⦋n⦌)
    (h : T.unop ⟶ wordOpen (Codiscrete.equivFun a)) :
    (forgetLabels T).app (op ⦋n⦌) (simplexOfWord (Codiscrete.equivFun a) h) = a := by
  apply Codiscrete.equivFun.injective
  funext j
  exact (forgetLabels_word T (op ⦋n⦌) _ j).trans (simplexOfWord_coord _ h j)

private def nondegCoords (n : ℕ) (T : Cᵒᵖ) :
    (nondegenerate n).obj T ≃ Σ a : boolNerve.nonDegenerate n, T.unop ⟶ wordOpen (nondegWord a) where
  toFun x :=
    ⟨⟨(forgetLabels T).app _ x.val, (nonDegenerate_iff_of_mono (forgetLabels T) x.val).2 x.property⟩,
      homOfLE (le_iInf fun j => (wordCoords T (op ⦋n⦌) x.val j).2)⟩
  invFun a := ⟨simplexOfWord (nondegWord a.1) a.2, by
    rw [← nonDegenerate_iff_of_mono (forgetLabels T), forgetLabels_simplexOfWord]
    exact a.1.property⟩
  left_inv x := by
    apply Subtype.ext
    apply (wordCoords T (op ⦋n⦌)).injective
    funext j
    apply Subtype.ext
    simp only [simplexOfWord, Equiv.apply_symm_apply]
    exact forgetLabels_word T (op ⦋n⦌) x.val j
  right_inv a := sigma_open_ext (Subtype.ext (forgetLabels_simplexOfWord a.1.val a.2))

private theorem nondeg_coproduct (n : ℕ) : IsCoproductOfRepresentables (cechSplitting.N n) := by
  refine ⟨_, fun a => wordOpen (nondegWord a),
    ⟨coproductOfOpens _ _ (nondegCoords n) ?_⟩⟩
  intro T V g x
  exact Subtype.ext (forgetLabels_restrict g (op ⦋n⦌) x.val)

/-- Both mixed edges are nondegenerate and survive the split mark. -/
private theorem mixedEdge_nondegenerate (b : Bool) :
    mixedEdge b ∈ (F.obj (op ⊥)).nonDegenerate 1 := by
  rw [mem_nonDegenerate_iff_notMem_degenerate]
  rintro ⟨m, hm, f, y, hy⟩
  obtain rfl : m = 0 := by omega
  apply mixedEdge_endpoints_ne b
  rw [← hy, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
  rw [Subsingleton.elim (vertexMap (0 : Fin 2) ≫ f) (vertexMap (1 : Fin 2) ≫ f)]

/-- The split generator for each mixed edge is represented by the empty open. -/
private theorem mixedEdge_summand (b : Bool) :
    wordOpen (nondegWord ((nondegCoords 1 (op ⊥)) ⟨mixedEdge b, mixedEdge_nondegenerate b⟩).1) =
      ⊥ := by
  let w := nondegWord ((nondegCoords 1 (op ⊥)) ⟨mixedEdge b, mixedEdge_nondegenerate b⟩).1
  have hw (j : Fin 2) : w j = if j = 0 then b else !b := by
    change Codiscrete.equivFun ((forgetLabels (op ⊥)).app _ (mixedEdge b)) j = _
    rw [forgetLabels_word (op ⊥) (op ⦋1⦌)]
    simp [mixedEdge]
  apply le_antisymm _ bot_le
  intro p hp
  have h₀ := (iInf_le (fun j => pt (w j)) 0) hp
  have h₁ := (iInf_le (fun j => pt (w j)) 1) hp
  rw [hw] at h₀ h₁
  cases b <;> simp_all [pt]

private theorem cech_split : IsSplitHypercover J q :=
  ⟨⟨cech_strict, levels_coproduct⟩, ⟨cechSplitting, nondeg_coproduct⟩⟩

/-- The literal Čech object is the marked split refinement, with the point-tensor identity lift. -/
private theorem cech_identity_refines :
    IsSplitHypercover J q ∧ q ≫ 𝟙 G = q ∧
      presheafTensorMapRight F i₀ ≫ pointLift = presheafTensorMapLeft q K₀ ≫ topArrow ∧
      pointLift ≫ q = presheafTensorMapLeft q Δ[0] ≫ bot₀ :=
  ⟨cech_split, lift_equations⟩

end

end HigherToposTheory.HypercoverCechRefinementExample
