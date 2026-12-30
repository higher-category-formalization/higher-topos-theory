module

public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TwoCylinderCoherence
public import HigherToposTheory.Chapter5.PrintedYonedaMapping
public import HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
public import HigherToposTheory.Chapter6.YonedaPointClasses
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter6.FunctorFamilies
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import all HigherToposTheory.Chapter5.AdjointFunctorPairingEquivalences
import all HigherToposTheory.Chapter5.AdjointMappingSpaceComponents
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
import all HigherToposTheory.Chapter6.YonedaPointClasses

/-!
# Invertibility of the representable base-change unit adjunct

This module proves that for every geometric morphism `f : GeometricMorphism.{u, u + 1} Q P`
and every counit `ε` realizing the adjunction `f̂^* ⊣ f̂_*` on `largeSheaves`, the adjunct
`representableUnitAdjunct f ε : smallToLargeSheaves P ≫ f̂^* ⟶ U₂(f^*) ≫ smallToLargeSheaves Q`
is an isomorphism in `Ho(Fun(U₂ P, largeSheaves Q))` (`isIso_representableUnitAdjunct`).

The proof evaluates the two-variable formula `twoVarHoFunctor_map_representableUnitNatTrans f`
on path components via `spacesπ₀`, uses 1-categorical Yoneda on `Ho(Z)` to show that
`printedYonedaLiftIso Z` acts on `Hom_{Ho(Z)}(-, v)` by postcomposition with a fixed
automorphism `a_v : v ≅ v` in `Ho(Z)`, and concludes by `YonedaPointClasses` and
`PointwiseIsomorphisms.isIso_iff`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open HigherToposTheory.SiteSheaves (uliftEdge yonedaEdge)
open scoped Simplicial

universe u v

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### General naturality in homotopy categories of functor quasicategories -/

private theorem evalAtVertex_eq_pointwiseEval (A B : SSet.{v}) (a : A _⦋0⦌) :
    evalAtVertex a B = PointwiseIsomorphisms.evaluation A B a := by
  unfold evalAtVertex PointwiseIsomorphisms.evaluation
  rfl

private theorem const_app_zero {T A : SSet.{v}} (a : A _⦋0⦌) (x : T _⦋0⦌) :
    (SSet.const a : T ⟶ A).app (op ⦋0⦌) x = a := by
  change A.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a = a
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    ext i; fin_cases i; rfl
  rw [h, op_id, CategoryTheory.Functor.map_id]
  rfl

private theorem eval_functorHomotopyObj {A B : SSet.{v}} (F : A ⟶ B) (a : A _⦋0⦌) :
    (evalAtVertex a B).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv A B F) =
      F.app (op ⦋0⦌) a := by
  have hev := presheaves.ev_app (SSet.functionSpaceVertexEquiv A B F) a
  rw [const_app_zero, Equiv.symm_apply_apply] at hev
  exact (congrArg (fun x ↦ ((ihom.ev A).app B).app (op ⦋0⦌) (x, SSet.functionSpaceVertexEquiv A B F))
    (const_app_zero a (SSet.functionSpaceVertexEquiv A B F))).trans hev

private theorem mapHo_eval_functorHomotopyObj {A B : SSet.{v}} [B.Quasicategory]
    (F : A ⟶ B) (a : A _⦋0⦌) :
    (SSet.mapHomotopyCategory (evalAtVertex a B)).obj (functorHomotopyObj F) =
      SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) a) :=
  (SSet.mapHomotopyCategory_obj_mk (evalAtVertex a B) (SSet.functionSpaceVertexEquiv A B F)).trans
    (congrArg SSet.HomotopyCategory.mk (eval_functorHomotopyObj F a))

/-- Evaluating a morphism `α : F ⟶ G` in `Ho(Fun(A, B))` at a vertex `a : A _⦋0⦌`, as a morphism
`F(a) ⟶ G(a)` in `Ho(B)`. -/
def evalNatTrans {A B : SSet.{v}} [B.Quasicategory] {F G : A ⟶ B}
    (α : functorHomotopyObj F ⟶ functorHomotopyObj G) (a : A _⦋0⦌) :
    SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) a) ⟶ SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) a) :=
  eqToHom (mapHo_eval_functorHomotopyObj F a).symm ≫
    (SSet.mapHomotopyCategory (evalAtVertex a B)).map α ≫
    eqToHom (mapHo_eval_functorHomotopyObj G a)

theorem evalNatTrans_comp {A B : SSet.{v}} [B.Quasicategory] {F G H : A ⟶ B}
    (α : functorHomotopyObj F ⟶ functorHomotopyObj G)
    (β : functorHomotopyObj G ⟶ functorHomotopyObj H) (a : A _⦋0⦌) :
    evalNatTrans (α ≫ β) a = evalNatTrans α a ≫ evalNatTrans β a := by
  dsimp only [evalNatTrans]
  rw [Functor.map_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem evalNatTrans_id {A B : SSet.{v}} [B.Quasicategory] (F : A ⟶ B) (a : A _⦋0⦌) :
    evalNatTrans (𝟙 (functorHomotopyObj F)) a = 𝟙 _ := by
  dsimp only [evalNatTrans]
  rw [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem isIso_evalNatTrans_iff {A B : SSet.{v}} [B.Quasicategory] {F G : A ⟶ B}
    (α : functorHomotopyObj F ⟶ functorHomotopyObj G) (a : A _⦋0⦌) :
    IsIso (evalNatTrans α a) ↔
      IsIso ((SSet.mapHomotopyCategory (PointwiseIsomorphisms.evaluation A B a)).map α) := by
  rw [← evalAtVertex_eq_pointwiseEval]
  dsimp only [evalNatTrans]
  constructor
  · intro h
    have h1 : IsIso ((SSet.mapHomotopyCategory (evalAtVertex a B)).map α ≫
        eqToHom (mapHo_eval_functorHomotopyObj G a)) :=
      IsIso.of_isIso_comp_left (eqToHom (mapHo_eval_functorHomotopyObj F a).symm) _
    exact IsIso.of_isIso_comp_right _ (eqToHom (mapHo_eval_functorHomotopyObj G a))
  · intro h
    infer_instance

theorem eqToHom_homMk_eqToHom {C : SSet.{v}} {x y x' y' : C _⦋0⦌}
    (e : C.Edge x y) (e' : C.Edge x' y') (h : e.edge = e'.edge)
    (hx : SSet.HomotopyCategory.mk x' = SSet.HomotopyCategory.mk x)
    (hy : SSet.HomotopyCategory.mk y = SSet.HomotopyCategory.mk y') :
    eqToHom hx ≫ SSet.HomotopyCategory.homMk e ≫ eqToHom hy =
      SSet.HomotopyCategory.homMk e' := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg (C.δ 1) h).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans e'.tgt_eq)
  obtain rfl : e = e' := SSet.Edge.ext h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

theorem evalNatTrans_natTransHom {A B : SSet.{v}} [B.Quasicategory] {F G : A ⟶ B}
    (H : SSet.Homotopy F G) (a : A _⦋0⦌) :
    evalNatTrans (natTransHom H) a = SSet.HomotopyCategory.homMk (homEdge H a) := by
  have : ((ihom A).obj B).Quasicategory := functorSimplicialSet_quasicategory A B
  dsimp only [evalNatTrans, natTransHom]
  rw [SSet.mapHomotopyCategory_map_homMk]
  refine eqToHom_homMk_eqToHom _ _ ?_ _ _
  have h1 : SSet.yonedaEquiv.symm
      (((functorSimplicialSetEdgeEquiv F G).symm H).map (evalAtVertex a B)).edge =
      lift (SSet.const a) (𝟙 (Δ[1] : SSet.{v})) ≫ H.h := by
    change SSet.yonedaEquiv.symm
        ((evalAtVertex a B).app (op ⦋1⦌) (SSet.yonedaEquiv (curry H.h))) = _
    rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, comp_evalAtVertex, uncurry_curry]
  apply SSet.yonedaEquiv.symm.injective
  rw [homEdge_yoneda]
  exact h1

theorem evalNatTrans_natTransWhiskerLeft {K A B : SSet.{v}} [B.Quasicategory]
    (r : K ⟶ A) {F G : A ⟶ B} {F' G' : K ⟶ B}
    (hF : r ≫ F = F') (hG : r ≫ G = G')
    (α : functorHomotopyObj F ⟶ functorHomotopyObj G) (k : K _⦋0⦌) :
    evalNatTrans (natTransWhiskerLeft r hF hG α) k =
      eqToHom (by rw [← hF]; rfl) ≫
        evalNatTrans α (r.app (op ⦋0⦌) k) ≫
      eqToHom (by rw [← hG]; rfl) := by
  subst hF hG
  have : ((ihom A).obj B).Quasicategory := functorSimplicialSet_quasicategory A B
  obtain ⟨H, rfl⟩ := HigherToposTheory.exists_natTransHom_eq α
  rw [natTransWhiskerLeft_natTransHom r rfl rfl H (SliceClassification.homotopyPrecomp r H) rfl,
    evalNatTrans_natTransHom, evalNatTrans_natTransHom]
  refine (eqToHom_homMk_eqToHom _ _ ?_ _ _).symm
  apply SSet.yonedaEquiv.symm.injective
  rw [homEdge_yoneda, homEdge_yoneda]
  dsimp only [SliceClassification.homotopyPrecomp]
  rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]

theorem evalNatTrans_natTransWhiskerRight {A B C : SSet.{v}} [B.Quasicategory]
    [C.Quasicategory] (k : B ⟶ C) {F G : A ⟶ B} {F' G' : A ⟶ C}
    (hF : F ≫ k = F') (hG : G ≫ k = G')
    (α : functorHomotopyObj F ⟶ functorHomotopyObj G) (a : A _⦋0⦌) :
    evalNatTrans (natTransWhiskerRight k hF hG α) a =
      eqToHom (by rw [← hF]; rfl) ≫
        (SSet.mapHomotopyCategory k).map (evalNatTrans α a) ≫
      eqToHom (by rw [← hG]; rfl) := by
  subst hF hG
  have : ((ihom A).obj B).Quasicategory := functorSimplicialSet_quasicategory A B
  obtain ⟨H, rfl⟩ := HigherToposTheory.exists_natTransHom_eq α
  let H' : SSet.Homotopy (F ≫ k) (G ≫ k) :=
    LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder (H.h ≫ k)
      (by rw [← Category.assoc, H.h₀]) (by rw [← Category.assoc, H.h₁])
  rw [natTransWhiskerRight_natTransHom k rfl rfl H H' rfl,
    evalNatTrans_natTransHom, evalNatTrans_natTransHom, SSet.mapHomotopyCategory_map_homMk]
  refine (eqToHom_homMk_eqToHom _ _ ?_ _ _).symm
  apply SSet.yonedaEquiv.symm.injective
  rw [homEdge_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, Category.assoc]
  rfl

/-- Naturality square in `Ho(B)` obtained by evaluating `α : F ⟶ G` in `Ho(Fun(A, B))` along an
edge `e : a₀ ⟶ a₁` of `A`. -/
theorem evalNatTrans_naturality {A B : SSet.{v}} [B.Quasicategory] {F G : A ⟶ B}
    (α : functorHomotopyObj F ⟶ functorHomotopyObj G) {a₀ a₁ : A _⦋0⦌} (e : A.Edge a₀ a₁) :
    SSet.HomotopyCategory.homMk (e.map F) ≫ evalNatTrans α a₁ =
      evalNatTrans α a₀ ≫ SSet.HomotopyCategory.homMk (e.map G) := by
  have : ((ihom A).obj B).Quasicategory := functorSimplicialSet_quasicategory A B
  obtain ⟨p, hp⟩ := exists_edge_of_homotopyCategory_hom α
  rw [← hp]
  dsimp only [evalNatTrans]
  rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk]
  have hev₀ : eqToHom (mapHo_eval_functorHomotopyObj F a₀).symm ≫
      SSet.HomotopyCategory.homMk (p.map (evalAtVertex a₀ B)) ≫
      eqToHom (mapHo_eval_functorHomotopyObj G a₀) =
      SSet.HomotopyCategory.homMk ((p.map (evalAtVertex a₀ B)).ofEq
        (eval_functorHomotopyObj F a₀) (eval_functorHomotopyObj G a₀)) :=
    eqToHom_homMk_eqToHom (p.map (evalAtVertex a₀ B))
      ((p.map (evalAtVertex a₀ B)).ofEq (eval_functorHomotopyObj F a₀)
        (eval_functorHomotopyObj G a₀)) rfl _ _
  have hev₁ : eqToHom (mapHo_eval_functorHomotopyObj F a₁).symm ≫
      SSet.HomotopyCategory.homMk (p.map (evalAtVertex a₁ B)) ≫
      eqToHom (mapHo_eval_functorHomotopyObj G a₁) =
      SSet.HomotopyCategory.homMk ((p.map (evalAtVertex a₁ B)).ofEq
        (eval_functorHomotopyObj F a₁) (eval_functorHomotopyObj G a₁)) :=
    eqToHom_homMk_eqToHom (p.map (evalAtVertex a₁ B))
      ((p.map (evalAtVertex a₁ B)).ofEq (eval_functorHomotopyObj F a₁)
        (eval_functorHomotopyObj G a₁)) rfl _ _
  rw [hev₀, hev₁]
  have hσ (K : A ⟶ B) (x : A _⦋1⦌) :
      ((ihom.ev A).app B).app (op ⦋1⦌) (x, ((ihom A).obj B).σ 0 (SSet.functionSpaceVertexEquiv A B K)) =
        K.app (op ⦋1⦌) x := by
    rw [← presheaves.const_app_eq_σ (K := A) (SSet.functionSpaceVertexEquiv A B K) x,
      presheaves.ev_app, Equiv.symm_apply_apply]
  have hσ' (a : A _⦋0⦌) :
      ((ihom.ev A).app B).app (op ⦋1⦌) (A.σ 0 a, p.edge) =
        (p.map (evalAtVertex a B)).edge := by
    rw [← presheaves.const_app_eq_σ (K := (ihom A).obj B) a p.edge]
    rfl
  exact presheaves.homMk_comp_eq_of_map_product ((ihom.ev A).app B) e p
    (e.map F) ((p.map (evalAtVertex a₁ B)).ofEq _ _)
    ((p.map (evalAtVertex a₀ B)).ofEq _ _) (e.map G)
    (hσ F e.edge) (hσ' a₁) (hσ' a₀) (hσ G e.edge)

/-! ### Part A: `hoEquivRS`, `printedYonedaLiftIso`, and `actionHom` on `π₀` -/

/-- Naturality of `singularEdgePoint` under a simplicial map `g : A ⟶ B`. -/
private theorem singularEdgePoint_map {A B : SSet.{v}} (g : A ⟶ B) {x y : A _⦋0⦌}
    (e : A.Edge x y) :
    singularEdgePoint e ≫
        RightMappingComparison.homMap (realizationSingularFunctor g)
          (realizationSingularFunctor_obj g x) (realizationSingularFunctor_obj g y) =
      singularEdgePoint (e.map g) := by
  dsimp only [singularEdgePoint]
  rw [Category.assoc]
  have hnat : (realizationSingularUnit A).map
        (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso x)
        (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso y) ≫
      RightMappingComparison.homMap (realizationSingularFunctor g)
        (realizationSingularFunctor_obj g x) (realizationSingularFunctor_obj g y) =
      RightMappingComparison.realizedHomMap coherentRealization coherentRealizationObjectsIso g
          (x := x) (y := y) rfl rfl ≫
        (realizationSingularUnit B).map
          (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
            (g.app (op ⦋0⦌) x))
          (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
            (g.app (op ⦋0⦌) y)) := by
    have h := RightMappingComparison.homMap_comp (realizationSingularUnit_naturality g)
      (a := RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso x)
      (b := RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso y)
      rfl rfl (realizationSingularFunctor_obj g x) (realizationSingularFunctor_obj g y)
      (realizationSingularFunctor_obj g x) (realizationSingularFunctor_obj g y)
    have h' := RightMappingComparison.homMap_comp (F := coherentRealization.map g)
      (G := realizationSingularUnit B) rfl
      (a := RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso x)
      (b := RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso y)
      (RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso g x)
      (RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso g y)
      rfl rfl (realizationSingularFunctor_obj g x) (realizationSingularFunctor_obj g y)
    have he := h.trans h'.symm
    simp only [RightMappingComparison.homMap, eqToHom_refl, Category.comp_id] at he
    exact he
  rw [hnat, ← Category.assoc]
  congr 1
  dsimp only [realizedEdgePoint]
  rw [Category.assoc]
  congr 1
  have hmap : SSet.yonedaEquiv.symm e.edge ≫ g = SSet.yonedaEquiv.symm (e.map g).edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have hc := RightMappingComparison.realizedHomMap_comp coherentRealization
    coherentRealizationObjectsIso (f := SSet.yonedaEquiv.symm e.edge) (g := g)
    hmap (edgeMap_source e) (edgeMap_target e) rfl rfl
    (edgeMap_source (e.map g)) (edgeMap_target (e.map g))
  exact hc

/-- Bijection between morphisms in `Ho(C)` and `Ho(U C)`. -/
def hoULiftHomEquiv (C : SSet.{v}) [C.Quasicategory] (w x : C _⦋0⦌) :
    (SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk x) ≃
      (SSet.HomotopyCategory.mk (X := (SSet.uliftFunctor.{v + 1, v}).obj C) (ULift.up w) ⟶
        SSet.HomotopyCategory.mk (X := (SSet.uliftFunctor.{v + 1, v}).obj C) (ULift.up x)) :=
  (homotopyCategoryULiftEquivalence.{v + 1} C).symm.fullyFaithfulFunctor.homEquiv

theorem hoULiftHomEquiv_homMk (C : SSet.{v}) [C.Quasicategory] {w x : C _⦋0⦌}
    (g : C.Edge w x) :
    hoULiftHomEquiv C w x (SSet.HomotopyCategory.homMk g) =
      SSet.HomotopyCategory.homMk (uliftEdge g) :=
  homotopyCategoryULiftUp_map C g

private theorem hoULiftHomEquiv_comp (C : SSet.{v}) [C.Quasicategory] {w' w x : C _⦋0⦌}
    (k : C.Edge w' w) (φ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk x) :
    hoULiftHomEquiv C w' x (SSet.HomotopyCategory.homMk k ≫ φ) =
      SSet.HomotopyCategory.homMk (uliftEdge k) ≫ hoULiftHomEquiv C w x φ := by
  change (homotopyCategoryULiftUp.{v + 1} C).map (SSet.HomotopyCategory.homMk k ≫ φ) = _
  rw [Functor.map_comp, homotopyCategoryULiftUp_map C k]
  rfl

/-- Bijection `Hom_{Ho(C)}(w, x) ≃ Hom_{Ho(presheaves C)}(j(w), j(x))` sending `homMk g` to
`homMk (yonedaEdge g)` without unfolding `printedYonedaEmbedding`. -/
private def yonedaHomEquiv (C : SSet.{v}) [C.Quasicategory] (w x : C _⦋0⦌) :
    (SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk x) ≃
      (SSet.HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex w) ⟶
        SSet.HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex x)) :=
  Equiv.ofBijective
    (fun φ ↦ SSet.HomotopyCategory.homMk (yonedaEdge (exists_edge_of_homotopyCategory_hom φ).choose))
    ⟨fun φ₁ φ₂ h ↦ by
      have h1 := (exists_edge_of_homotopyCategory_hom φ₁).choose_spec
      have h2 := (exists_edge_of_homotopyCategory_hom φ₂).choose_spec
      rw [← h1, ← h2]
      exact SiteSheaves.homMk_yonedaEdge_eq_iff.1 h,
     fun ψ ↦ by
      obtain ⟨e, rfl⟩ := SiteSheaves.exists_homMk_yonedaEdge ψ
      refine ⟨SSet.HomotopyCategory.homMk e, ?_⟩
      exact SiteSheaves.homMk_yonedaEdge_eq_iff.2
        (exists_edge_of_homotopyCategory_hom (SSet.HomotopyCategory.homMk e)).choose_spec⟩

private theorem yonedaHomEquiv_homMk (C : SSet.{v}) [C.Quasicategory] {w x : C _⦋0⦌}
    (g : C.Edge w x) :
    yonedaHomEquiv C w x (SSet.HomotopyCategory.homMk g) =
      SSet.HomotopyCategory.homMk (yonedaEdge g) :=
  SiteSheaves.homMk_yonedaEdge_eq_iff.2
    (exists_edge_of_homotopyCategory_hom (SSet.HomotopyCategory.homMk g)).choose_spec

private theorem yonedaHomEquiv_comp (C : SSet.{v}) [C.Quasicategory] {w' w x : C _⦋0⦌}
    (k : C.Edge w' w) (φ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk x) :
    yonedaHomEquiv C w' x (SSet.HomotopyCategory.homMk k ≫ φ) =
      SSet.HomotopyCategory.homMk (yonedaEdge k) ≫ yonedaHomEquiv C w x φ := by
  obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  obtain ⟨c, hc⟩ := exists_edge_of_homotopyCategory_hom
    (SSet.HomotopyCategory.homMk k ≫ SSet.HomotopyCategory.homMk g)
  rw [← hc, yonedaHomEquiv_homMk, yonedaHomEquiv_homMk]
  exact (SiteSheaves.homMk_yonedaEdge_comp_iff.2 hc.symm).symm

/-- The canonical bijection `Hom_{Ho(C)}(w, x) ≃ π₀(RS(C)(w, x))` sending `homMk g` to the path
component of `singularEdgePoint g`. -/
def hoEquivRS (C : SSet.{v}) [C.Quasicategory] (w x : C _⦋0⦌) :
    (SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk x) ≃
      π₀ (printedYonedaObject w ⟶[SSet.{v}] printedYonedaObject x) :=
  (yonedaHomEquiv C w x).trans
    ((Equiv.ofBijective _ (presheaves.bijective_yonedaClass w (printedYonedaVertex x))).trans
      (Equiv.cast (congrArg (fun K : KanCat.{v} ↦ π₀ K.obj)
        (presheaves.kanValue_yoneda x w))))

theorem smallToLargeSheaves_app_val {Z : SSet.{u + 1}} [Z.Quasicategory] (v : Z _⦋0⦌) :
    ((smallToLargeSheaves.{u} Z).app (op ⦋0⦌) (ULift.up v)).1 = printedYonedaVertex v :=
  congrArg (fun m ↦ m.app (op ⦋0⦌) (ULift.up.{u + 2, u + 1} v)) (smallToLargeSheaves_ι Z)

theorem kanValue_smallToLargeSheaves {Z : SSet.{u + 1}} [Z.Quasicategory] (v w : Z _⦋0⦌) :
    presheaves.kanValue ((smallToLargeSheaves.{u} Z).app (op ⦋0⦌) (ULift.up v)).1 w =
      ⟨printedYonedaObject w ⟶[SSet.{u + 1}] printedYonedaObject v,
        realizationSingularCategory_kanComplex Z _ _⟩ := by
  rw [smallToLargeSheaves_app_val, presheaves.kanValue_yoneda]

theorem kanValue_largeDirectImage_app {P Q : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Q P) (x : (largeSheaves.{u} Q : SSet.{u + 2}) _⦋0⦌)
    (w : P _⦋0⦌) :
    presheaves.kanValue ((largeDirectImage.{u} f).app (op ⦋0⦌) x).1 w =
      presheaves.kanValue x.1 (f.inverseImage.app (op ⦋0⦌) w) := by
  apply ObjectProperty.FullSubcategory.ext
  change (spaces.vertexEquiv _).obj = (spaces.vertexEquiv _).obj
  congr 1

theorem hoEquivRS_homMk (C : SSet.{v}) [C.Quasicategory] {w x : C _⦋0⦌}
    (g : C.Edge w x) :
    hoEquivRS C w x (SSet.HomotopyCategory.homMk g) =
      π₀.mk (SSet.unitHomEquiv _ (singularEdgePoint g)) := by
  dsimp only [hoEquivRS, Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.cast_apply]
  rw [yonedaHomEquiv_homMk, presheaves.yonedaClass_homMk]
  dsimp only [presheaves.yonedaPoint]
  rw [presheaves.mapπ₀_kanValueMap_pointClass]
  dsimp only [presheaves.pointClass]
  rw [cast_cast, cast_eq]

private theorem hoEquivRS_comp (C : SSet.{v}) [C.Quasicategory] {w' w x : C _⦋0⦌}
    (k : C.Edge w' w) (φ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk x) :
    hoEquivRS C w' x (SSet.HomotopyCategory.homMk k ≫ φ) =
      mapπ₀ (precomposeVertex (singularEdgePoint k) (printedYonedaObject x))
        (hoEquivRS C w x φ) := by
  dsimp only [hoEquivRS, Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.cast_apply]
  rw [yonedaHomEquiv_comp, presheaves.yonedaClass_yonedaEdge_comp]
  have hRes := presheaves.mapπ₀_spacesHom_of_edge_eq
    (presheaves.restrictionEdge (printedYonedaVertex x) k)
    (ObjectProperty.homMk (precomposeVertex (singularEdgePoint k) (printedYonedaObject x)) :
      presheaves.homSpace w x ⟶ presheaves.homSpace w' x)
    (presheaves.restrictionEdge_yoneda x k)
    (presheaves.kanValue_yoneda x w).symm (presheaves.kanValue_yoneda x w').symm
    (cast (congrArg (fun K : KanCat.{v} ↦ π₀ K.obj) (presheaves.kanValue_yoneda x w))
      (presheaves.yonedaClass (yonedaHomEquiv C w x φ)))
  rw [cast_cast, cast_eq] at hRes
  change cast (congrArg (fun K : KanCat.{v} ↦ π₀ K.obj) (presheaves.kanValue_yoneda x w'))
      (mapπ₀ (spacesHom (presheaves.restrictionEdge (printedYonedaVertex x) k)).hom _) = _
  rw [hRes, cast_cast, cast_eq]
  rfl

private theorem hoEquivRS_map {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    (g : A ⟶ B) {w x : A _⦋0⦌} (φ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk x) :
    mapπ₀ (RightMappingComparison.homMap (realizationSingularFunctor g)
        (realizationSingularFunctor_obj g w) (realizationSingularFunctor_obj g x))
        (hoEquivRS A w x φ) =
      hoEquivRS B (g.app (op ⦋0⦌) w) (g.app (op ⦋0⦌) x) ((SSet.mapHomotopyCategory g).map φ) := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  rw [SSet.mapHomotopyCategory_map_homMk, hoEquivRS_homMk, hoEquivRS_homMk, mapπ₀_mk]
  refine congrArg π₀.mk ?_
  exact congrArg (SSet.unitHomEquiv _) (singularEdgePoint_map g e)

/-- `π₀` equivalence between `X` and `(SSet.uliftFunctor.obj X)`. -/
private def uliftPi0Equiv (X : SSet.{u + 1}) :
    π₀ X ≃ π₀ ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) :=
  { toFun := π₀.lift (fun x ↦ π₀.mk (ULift.up x)) (fun _ _ e ↦
      π₀.sound (SSet.Truncated.Edge.mk (ULift.up e.edge)
        (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)))
    invFun := π₀.lift (fun x ↦ π₀.mk x.down) (fun _ _ e ↦
      π₀.sound (SSet.Truncated.Edge.mk e.edge.down
        (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)))
    left_inv := fun s ↦ by obtain ⟨x, rfl⟩ := π₀.mk_surjective s; rfl
    right_inv := fun s ↦ by obtain ⟨⟨x⟩, rfl⟩ := π₀.mk_surjective s; rfl }

private theorem yonedaEquiv_uliftStdIso_inv_map {X : SSet.{v}} {n : SimplexCategory}
    (x : X.obj (op n)) :
    SSet.yonedaEquiv ((uliftStdIso.{v, v + 1} n).inv ≫
        (SSet.uliftFunctor.{v + 1, v}).map (SSet.yonedaEquiv.symm x)) = ULift.up x := by
  rw [SSet.yonedaEquiv_comp]
  apply ULift.ext
  change (SSet.yonedaEquiv.symm x).app (op n) (stdSimplex.objEquiv.symm (𝟙 n)) = x
  exact Equiv.apply_symm_apply SSet.yonedaEquiv x

private theorem spacesValueUniverseLift_app_vertex (K : KanCat.{u + 1}) :
    spacesValueUniverseLift.{u + 1}.app (op ⦋0⦌) (ULift.up (spaces.ofKan K)) =
      spaces.ofKan (kanValueUniverseLift.{u + 1}.obj K) := by
  have h := congrArg (fun m ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m))
    (spacesValueUniverseLift_spacesEdgeOfHom (𝟙 K))
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply, (spacesEdgeOfHom _).src_eq] at h
  refine Eq.trans ?_ h
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc,
    SSet.yonedaEquiv_comp]
  refine congrArg (spacesValueUniverseLift.{u + 1}.app (op ⦋0⦌)) ?_
  rw [Category.assoc, SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_uliftStdIso_inv_map]
  exact congrArg ULift.up (spacesEdgeOfHom (𝟙 K)).src_eq.symm

/-- `π₀` equivalence between a Kan complex `K` and its universe lift `kanValueUniverseLift K`. -/
def kanLiftPi0Equiv (K : KanCat.{u + 1}) :
    π₀ K.obj ≃ π₀ (spaces.vertexEquiv
      (spacesValueUniverseLift.{u + 1}.app (op ⦋0⦌) (ULift.up (spaces.ofKan K)))).obj :=
  let eObj : spaces.vertexEquiv
      (spacesValueUniverseLift.{u + 1}.app (op ⦋0⦌) (ULift.up (spaces.ofKan K))) =
      kanValueUniverseLift.{u + 1}.obj K := by
    rw [spacesValueUniverseLift_app_vertex, spaces.vertexEquiv_ofKan]
  let eIso : π₀ (rawKanLift.{u + 1}.obj K).obj ≃ π₀ (kanValueUniverseLift.{u + 1}.obj K).obj :=
    { toFun := mapπ₀ (liftKanObjIso K).hom.hom
      invFun := mapπ₀ (liftKanObjIso K).inv.hom
      left_inv := fun s ↦ by
        obtain ⟨x, rfl⟩ := π₀.mk_surjective s
        rw [mapπ₀_mk, mapπ₀_mk]
        exact congrArg π₀.mk (ConcreteCategory.congr_hom
          (NatTrans.congr_app (congrArg (fun f : rawKanLift.{u + 1}.obj K ⟶ _ ↦ f.hom)
            (liftKanObjIso K).hom_inv_id) (op ⦋0⦌)) x)
      right_inv := fun s ↦ by
        obtain ⟨x, rfl⟩ := π₀.mk_surjective s
        rw [mapπ₀_mk, mapπ₀_mk]
        exact congrArg π₀.mk (ConcreteCategory.congr_hom
          (NatTrans.congr_app (congrArg (fun f : kanValueUniverseLift.{u + 1}.obj K ⟶ _ ↦ f.hom)
            (liftKanObjIso K).inv_hom_id) (op ⦋0⦌)) x) }
  (uliftPi0Equiv K.obj).trans
    (eIso.trans (Equiv.cast (congrArg (fun M : KanCat.{u + 2} ↦ π₀ M.obj) eObj.symm)))

private theorem kanLiftPi0Equiv_naturality {A B : KanCat.{u + 1}} (r : A ⟶ B)
    (e : spaces.{u + 2}.Edge
      (spacesValueUniverseLift.{u + 1}.app (op ⦋0⦌) (ULift.up (spaces.ofKan A)))
      (spacesValueUniverseLift.{u + 1}.app (op ⦋0⦌) (ULift.up (spaces.ofKan B))))
    (he : e.edge = spacesValueUniverseLift.{u + 1}.app (op ⦋1⦌) (ULift.up (spacesEdgeOfHom r).edge))
    (s : π₀ A.obj) :
    mapπ₀ (spacesHom e).hom (kanLiftPi0Equiv A s) = kanLiftPi0Equiv B (mapπ₀ r.hom s) := by
  let r_raw : rawKanLift.{u + 1}.obj A ⟶ rawKanLift.{u + 1}.obj B :=
    ObjectProperty.homMk ((SSet.uliftFunctor.{u + 2, u + 1}).map r.hom)
  let r_lift : kanValueUniverseLift.{u + 1}.obj A ⟶ kanValueUniverseLift.{u + 1}.obj B :=
    (liftKanObjIso A).inv ≫ r_raw ≫ (liftKanObjIso B).hom
  have hEdgeEq : e.edge = (spacesEdgeOfHom r_lift).edge := by
    have hL := congrArg SSet.yonedaEquiv (spacesValueUniverseLift_spacesEdgeOfHom r)
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp,
      yonedaEquiv_uliftStdIso_inv_map] at hL
    exact he.trans hL
  have hObjA : kanValueUniverseLift.{u + 1}.obj A =
      spaces.vertexEquiv
        (spacesValueUniverseLift.{u + 1}.app (op ⦋0⦌) (ULift.up (spaces.ofKan A))) := by
    rw [spacesValueUniverseLift_app_vertex, spaces.vertexEquiv_ofKan]
  have hObjB : kanValueUniverseLift.{u + 1}.obj B =
      spaces.vertexEquiv
        (spacesValueUniverseLift.{u + 1}.app (op ⦋0⦌) (ULift.up (spaces.ofKan B))) := by
    rw [spacesValueUniverseLift_app_vertex, spaces.vertexEquiv_ofKan]
  have hMap := presheaves.mapπ₀_spacesHom_of_edge_eq e r_lift hEdgeEq hObjA hObjB
    (mapπ₀ (liftKanObjIso A).hom.hom (uliftPi0Equiv A.obj s))
  dsimp only [kanLiftPi0Equiv, Equiv.trans_apply, Equiv.cast_apply]
  refine hMap.trans (congrArg (cast _) ?_)
  obtain ⟨x, rfl⟩ := π₀.mk_surjective s
  change mapπ₀ r_lift.hom (mapπ₀ (liftKanObjIso A).hom.hom (π₀.mk (ULift.up x))) =
    mapπ₀ (liftKanObjIso B).hom.hom (π₀.mk (ULift.up (r.hom.app (op ⦋0⦌) x)))
  have hComp : (liftKanObjIso A).hom ≫ r_lift = r_raw ≫ (liftKanObjIso B).hom := by
    dsimp only [r_lift]
    rw [Iso.hom_inv_id_assoc]
  have h1 : mapπ₀ r_lift.hom (mapπ₀ (liftKanObjIso A).hom.hom (π₀.mk (ULift.up x))) =
      mapπ₀ ((liftKanObjIso A).hom ≫ r_lift).hom (π₀.mk (ULift.up x)) := by
    rw [mapπ₀_mk, mapπ₀_mk, mapπ₀_mk]; rfl
  rw [h1, hComp, mapπ₀_mk, mapπ₀_mk]
  rfl

/-- Vertex value of `twoVarUncurry F` at `ULift.up (opObjEquiv.symm (ULift.up w), k)`. -/
theorem twoVarUncurry_app_vertex {K : SSet.{u + 2}} {Z : SSet.{u + 1}}
    (F : K ⟶ (largeSheaves.{u} Z : SSet.{u + 2})) (w : Z _⦋0⦌) (k : K _⦋0⦌) :
    (twoVarUncurry F).app (op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv.symm (ULift.up w), k)) =
      spacesValueUniverseLift.{u + 1}.app (op ⦋0⦌)
        (ULift.up (spaces.ofKan (presheaves.kanValue (F.app (op ⦋0⦌) k).1 w))) := by
  dsimp only [twoVarUncurry]
  change spacesValueUniverseLift.{u + 1}.app (op ⦋0⦌) (ULift.up _) = _
  congr 2
  have h1 : (uncurry (F ≫ (largeSheaves.{u} Z).ι)).app (op ⦋0⦌)
      (printedYonedaEvaluationVertex w, k) =
      ((SSet.functionSpaceVertexEquiv _ _).symm (F.app (op ⦋0⦌) k).1).app (op ⦋0⦌)
        (printedYonedaEvaluationVertex w) := by
    have hev := presheaves.ev_app (K := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z.op)
      (X := spaces.{u + 1}) (F.app (op ⦋0⦌) k).1 (printedYonedaEvaluationVertex w)
    rw [const_app_zero] at hev
    rw [MonoidalClosed.uncurry_eq]
    exact hev
  change (uncurry (F ≫ (largeSheaves.{u} Z).ι)).app (op ⦋0⦌)
      (printedYonedaEvaluationVertex w, k) = _
  rw [h1]
  exact (spaces.ofKan_vertexEquiv _).symm

/-- Canonical identification of `spacesπ₀.obj (mk ((twoVarUncurry F) (w, k)))` with
`π₀ (kanValue (F k).1 w).obj`. -/
def twoVarPi0Equiv {K : SSet.{u + 2}} {Z : SSet.{u + 1}}
    (F : K ⟶ (largeSheaves.{u} Z : SSet.{u + 2})) (w : Z _⦋0⦌) (k : K _⦋0⦌) :
    π₀ (presheaves.kanValue (F.app (op ⦋0⦌) k).1 w).obj ≃
      spacesπ₀.obj (SSet.HomotopyCategory.mk ((twoVarUncurry F).app (op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv.symm (ULift.up w), k)))) :=
  (kanLiftPi0Equiv (presheaves.kanValue (F.app (op ⦋0⦌) k).1 w)).trans
    (Equiv.cast (congrArg (fun x ↦ spacesπ₀.obj (SSet.HomotopyCategory.mk x))
      (twoVarUncurry_app_vertex F w k).symm))

/-- Endpoints of the lifted uncurried cylinder for a homotopy `H : F ⟹ G` in `Fun(K, largeSheaves Z)`. -/
private theorem twoVarCyl_endpoints {K : SSet.{u + 2}} {Z : SSet.{u + 1}}
    {F G : K ⟶ (largeSheaves.{u} Z : SSet.{u + 2})} (H : SSet.Homotopy F G) :
    let cyl := (SSet.uliftFunctor.{u + 3, u + 2}).map
      ((α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op K (Δ[1] : SSet.{u + 2})).hom ≫
        uncurry (H.h ≫ (largeSheaves.{u} Z).ι)) ≫ spacesValueUniverseLift.{u + 1}
    (SSet.uliftFunctor.{u + 3, u + 2}).map (coherentCylinderEndpoint _ 0) ≫ cyl = twoVarUncurry F ∧
      (SSet.uliftFunctor.{u + 3, u + 2}).map (coherentCylinderEndpoint _ 1) ≫ cyl = twoVarUncurry G := by
  constructor
  · dsimp only [twoVarUncurry]
    rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc]
    refine congrArg (· ≫ spacesValueUniverseLift.{u + 1})
      (congrArg (SSet.uliftFunctor.{u + 3, u + 2}).map ?_)
    have hEnd : coherentCylinderEndpoint (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K) 0 ≫
        (α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op K (Δ[1] : SSet.{u + 2})).hom =
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ◁ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [coherentCylinderEndpoint]
      · apply CartesianMonoidalCategory.hom_ext <;> simp [coherentCylinderEndpoint, SSet.comp_const]
    rw [← Category.assoc, hEnd, MonoidalClosed.uncurry_natural_left,
      ← MonoidalCategory.whiskerLeft_comp_assoc, H.h₀, ← MonoidalClosed.uncurry_natural_left]
  · dsimp only [twoVarUncurry]
    rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc]
    refine congrArg (· ≫ spacesValueUniverseLift.{u + 1})
      (congrArg (SSet.uliftFunctor.{u + 3, u + 2}).map ?_)
    have hEnd : coherentCylinderEndpoint (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K) 1 ≫
        (α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op K (Δ[1] : SSet.{u + 2})).hom =
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ◁ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [coherentCylinderEndpoint]
      · apply CartesianMonoidalCategory.hom_ext <;> simp [coherentCylinderEndpoint, SSet.comp_const]
    rw [← Category.assoc, hEnd, MonoidalClosed.uncurry_natural_left,
      ← MonoidalCategory.whiskerLeft_comp_assoc, H.h₁, ← MonoidalClosed.uncurry_natural_left]

/-- Edge comparison for `twoVarHoFunctor_evalNatTrans_pi0`. -/
private theorem twoVarHoFunctor_evalNatTrans_pi0_edge {K : SSet.{u + 2}} {Z : SSet.{u + 1}}
    {F G : K ⟶ (largeSheaves.{u} Z : SSet.{u + 2})} (H : SSet.Homotopy F G)
    (k : K _⦋0⦌) (w : Z _⦋0⦌) :
    let Hcyl : SSet.Homotopy (twoVarUncurry F) (twoVarUncurry G) := twoVarNatTransHomotopy H
    let pt : ((SSet.uliftFunctor.{u + 3, u + 2}).obj
        (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K)) _⦋0⦌ :=
      ULift.up (SSet.opObjEquiv.symm (ULift.up w), k)
    (homEdge Hcyl pt).edge =
      spacesValueUniverseLift.{u + 1}.app (op ⦋1⦌)
        (ULift.up (spacesEdgeOfHom
          (presheaves.kanValueMap ((homEdge H k).map (largeSheaves.{u} Z).ι) w)).edge) := by
  intro Hcyl pt
  rw [presheaves.spacesEdgeOfHom_kanValueMap]
  have hE : (homEdge Hcyl pt).edge = SSet.yonedaEquiv (lift (SSet.const pt) (𝟙 _) ≫ Hcyl.h) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, homEdge_yoneda]
  rw [hE]
  have hComp : lift (SSet.const pt) (𝟙 (Δ[1] : SSet.{u + 3})) ≫ Hcyl.h =
      (uliftStdIso.{u + 2, u + 3} ⦋1⦌).inv ≫
      (SSet.uliftFunctor.{u + 3, u + 2}).map
        (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ H.h ≫ (largeSheaves.{u} Z).ι ≫
          evalAtVertex (printedYonedaEvaluationVertex w) spaces.{u + 1}) ≫
      spacesValueUniverseLift.{u + 1} := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    exact (twoVarNatTransHomotopy_app H _ _).trans rfl
  rw [hComp, ← Category.assoc, SSet.yonedaEquiv_comp]
  refine congrArg (spacesValueUniverseLift.{u + 1}.app (op ⦋1⦌)) ?_
  have hK : SSet.yonedaEquiv.symm ((homEdge H k).map (largeSheaves.{u} Z).ι).edge =
      lift (SSet.const k) (𝟙 _) ≫ H.h ≫ (largeSheaves.{u} Z).ι := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, Category.assoc]
  have hVal : SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ H.h ≫ (largeSheaves.{u} Z).ι ≫
        evalAtVertex (printedYonedaEvaluationVertex w) spaces.{u + 1}) =
      (((homEdge H k).map (largeSheaves.{u} Z).ι).map
        (evalAtVertex (printedYonedaEvaluationVertex w) spaces.{u + 1})).edge := by
    rw [← Category.assoc H.h, ← Category.assoc (lift _ _), ← hK, Edge.map_edge,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hSymm : lift (SSet.const k) (𝟙 _) ≫ H.h ≫ (largeSheaves.{u} Z).ι ≫
        evalAtVertex (printedYonedaEvaluationVertex w) spaces.{u + 1} =
      SSet.yonedaEquiv.symm (((homEdge H k).map (largeSheaves.{u} Z).ι).map
        (evalAtVertex (printedYonedaEvaluationVertex w) spaces.{u + 1})).edge := by
    rw [← hVal, Equiv.symm_apply_apply]
  rw [hSymm]
  exact yonedaEquiv_uliftStdIso_inv_map _

/-- Action of `twoVarHoFunctor K Z` on `spacesπ₀` at a vertex `(w, k)` equals `mapπ₀ (kanValueMap ...)`. -/
theorem twoVarHoFunctor_evalNatTrans_pi0 {K : SSet.{u + 2}} {Z : SSet.{u + 1}}
    {F G : K ⟶ (largeSheaves.{u} Z : SSet.{u + 2})}
    (φ : functorHomotopyObj F ⟶ functorHomotopyObj G) (k : K _⦋0⦌) (w : Z _⦋0⦌)
    (e : (largeSheaves.{u} Z : SSet.{u + 2}).Edge (F.app (op ⦋0⦌) k) (G.app (op ⦋0⦌) k))
    (he : SSet.HomotopyCategory.homMk e = evalNatTrans φ k)
    (s : π₀ (presheaves.kanValue (F.app (op ⦋0⦌) k).1 w).obj) :
    spacesπ₀.map (evalNatTrans (eqToHom (twoVarHoFunctor_obj F).symm ≫
        (twoVarHoFunctor K Z).map φ ≫ eqToHom (twoVarHoFunctor_obj G))
        (ULift.up (SSet.opObjEquiv.symm (ULift.up w), k)))
      (twoVarPi0Equiv F w k s) =
    twoVarPi0Equiv G w k (mapπ₀ (presheaves.kanValueMap (e.map (largeSheaves.{u} Z).ι) w).hom s) := by
  obtain ⟨H, rfl⟩ := HigherToposTheory.exists_natTransHom_eq φ
  rw [evalNatTrans_natTransHom] at he
  have heEq : mapπ₀ (presheaves.kanValueMap (e.map (largeSheaves.{u} Z).ι) w).hom s =
      mapπ₀ (presheaves.kanValueMap ((homEdge H k).map (largeSheaves.{u} Z).ι) w).hom s := by
    have hι : SSet.HomotopyCategory.homMk (e.map (largeSheaves.{u} Z).ι) =
        SSet.HomotopyCategory.homMk ((homEdge H k).map (largeSheaves.{u} Z).ι) := by
      have := congrArg (SSet.mapHomotopyCategory (largeSheaves.{u} Z).ι).map he
      simpa only [SSet.mapHomotopyCategory_map_homMk] using this
    have hVal := congrArg (fun m ↦ (presheaves.valueIso (G.app (op ⦋0⦌) k).1 w).hom
        ((presheaves.valueFunctor w).map m ((presheaves.valueIso (F.app (op ⦋0⦌) k).1 w).inv s)))
      hι
    have hNat1 := presheaves.valueIso_naturality (e.map (largeSheaves.{u} Z).ι) w
      ((presheaves.valueIso (F.app (op ⦋0⦌) k).1 w).inv s)
    have hNat2 := presheaves.valueIso_naturality ((homEdge H k).map (largeSheaves.{u} Z).ι) w
      ((presheaves.valueIso (F.app (op ⦋0⦌) k).1 w).inv s)
    have hInv : (presheaves.valueIso ((largeSheaves.{u} Z).ι.app (op ⦋0⦌) (F.app (op ⦋0⦌) k)) w).hom
        ((presheaves.valueIso (F.app (op ⦋0⦌) k).1 w).inv s) = s :=
      ConcreteCategory.congr_hom (presheaves.valueIso (F.app (op ⦋0⦌) k).1 w).inv_hom_id s
    rw [hInv] at hNat1 hNat2
    exact hNat1.symm.trans (hVal.trans hNat2)
  rw [heEq, twoVarHoFunctor_map_natTransHom_eq, evalNatTrans_natTransHom]
  let pt : ((SSet.uliftFunctor.{u + 3, u + 2}).obj
      (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K)) _⦋0⦌ :=
    ULift.up (SSet.opObjEquiv.symm (ULift.up w), k)
  let Hcyl : SSet.Homotopy (twoVarUncurry F) (twoVarUncurry G) := twoVarNatTransHomotopy H
  let eSpaces := homEdge Hcyl pt
  let r := presheaves.kanValueMap ((homEdge H k).map (largeSheaves.{u} Z).ι) w
  have heSpaces : eSpaces.edge =
      spacesValueUniverseLift.{u + 1}.app (op ⦋1⦌) (ULift.up (spacesEdgeOfHom r).edge) :=
    twoVarHoFunctor_evalNatTrans_pi0_edge H k w
  let e' : spaces.{u + 2}.Edge
      (spacesValueUniverseLift.{u + 1}.app (op ⦋0⦌)
        (ULift.up (spaces.ofKan (presheaves.kanValue (F.app (op ⦋0⦌) k).1 w))))
      (spacesValueUniverseLift.{u + 1}.app (op ⦋0⦌)
        (ULift.up (spaces.ofKan (presheaves.kanValue (G.app (op ⦋0⦌) k).1 w)))) :=
    eSpaces.ofEq (twoVarUncurry_app_vertex F w k) (twoVarUncurry_app_vertex G w k)
  have h1 := kanLiftPi0Equiv_naturality r e' heSpaces s
  have h2 := spacesπ₀_map_homMk eSpaces (twoVarPi0Equiv F w k s)
  rw [h2]
  dsimp only [twoVarPi0Equiv, Equiv.trans_apply, Equiv.cast_apply]
  have hCast := presheaves.mapπ₀_spacesHom_of_edge_eq eSpaces (spacesHom e')
    (presheaves.spacesEdgeOfHom_spacesHom_edge e').symm
    (congrArg spaces.vertexEquiv (twoVarUncurry_app_vertex F w k).symm)
    (congrArg spaces.vertexEquiv (twoVarUncurry_app_vertex G w k).symm)
    (kanLiftPi0Equiv (presheaves.kanValue (F.app (op ⦋0⦌) k).1 w) s)
  exact hCast.trans (congrArg (cast _) h1)

/-- Vertex value of `mappingSpaceDiagram (fst A.op A) (snd A.op A)` at `(op w, x)`. -/
private theorem mappingSpaceDiagram_app_vertex {A : SSet.{u + 2}} [A.Quasicategory]
    (w x : A _⦋0⦌) :
    (mappingSpaceDiagram (fst A.op A) (snd A.op A)).app (op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv.symm w, x)) =
      spaces.ofKan (⟨printedYonedaObject w ⟶[SSet.{u + 2}] printedYonedaObject x,
        realizationSingularCategory_kanComplex A _ _⟩ : KanCat.{u + 2}) := by
  have h1 : (mappingSpaceDiagram (fst A.op A) (snd A.op A)).app (op ⦋0⦌)
      (ULift.up (SSet.opObjEquiv.symm w, x)) =
      (printedYonedaMap A).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm w, x)) := by
    rw [printedYonedaMap_eq_mappingSpaceDiagram]
  rw [h1]
  have h2 := printedYonedaPresheaf_vertex x w
  have h3 : (printedYonedaPresheaf x).app (op ⦋0⦌) (printedYonedaEvaluationVertex w) =
      (printedYonedaMap A).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm w, x)) := by
    refine (congrArg (fun m ↦ m.app (op ⦋0⦌) (printedYonedaEvaluationVertex w))
      (HigherToposTheory.printedYonedaPresheaf_eq_restriction x)).trans ?_
    change (printedYonedaMap A).app (op ⦋0⦌) ((Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 3, u + 2}
      A.op A).app (op ⦋0⦌) (_, _)) = _
    rw [ulift_μ_app]
    congr 2
    exact Prod.ext rfl (const_app_zero x (SSet.opObjEquiv.symm w))
  rw [← h3]
  exact (spaces.ofKan_vertexEquiv _).symm.trans
    (congrArg spaces.ofKan (ObjectProperty.FullSubcategory.ext h2))

/-- Canonical identification of `π₀(RS(A)(w, x))` with `spacesπ₀.obj (mk (mappingSpaceDiagram (w, x)))`. -/
def mapDiagPi0Equiv {A : SSet.{u + 2}} [A.Quasicategory] (w x : A _⦋0⦌) :
    π₀ (printedYonedaObject w ⟶[SSet.{u + 2}] printedYonedaObject x) ≃
      spacesπ₀.obj (SSet.HomotopyCategory.mk
        ((mappingSpaceDiagram (fst A.op A) (snd A.op A)).app (op ⦋0⦌)
          (ULift.up (SSet.opObjEquiv.symm w, x)))) :=
  (Equiv.cast (congrArg (fun K : KanCat.{u + 2} ↦ π₀ K.obj)
    (spaces.vertexEquiv_ofKan _).symm)).trans
    (Equiv.cast (congrArg (fun z ↦ spacesπ₀.obj (SSet.HomotopyCategory.mk z))
      (mappingSpaceDiagram_app_vertex w x).symm))

/-- Action of `actionHom g (fst A.op A) (snd A.op A)` on `spacesπ₀` at `(op w, x)`. -/
theorem actionHom_evalNatTrans_pi0 {A B : SSet.{u + 2}} [A.Quasicategory] [B.Quasicategory]
    (g : A ⟶ B) (w x : A _⦋0⦌)
    (φ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk x) :
    spacesπ₀.map (evalNatTrans (natTransHom (twoVarActionHomotopy g))
        (ULift.up (SSet.opObjEquiv.symm w, x)))
      (mapDiagPi0Equiv w x (hoEquivRS A w x φ)) =
    cast (congrArg (fun z ↦ spacesπ₀.obj (SSet.HomotopyCategory.mk z))
        (by
          have h := congrArg (fun m ↦ m.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm w, x)))
            (map_mappingSpaceDiagram (SSet.opFunctor.map g ⊗ₘ g) (fst B.op B) (snd B.op B))
          rw [tensorHom_fst, tensorHom_snd] at h
          have hop : (SSet.opFunctor.map g).app (op ⦋0⦌) (SSet.opObjEquiv.symm w) =
              SSet.opObjEquiv.symm (g.app (op ⦋0⦌) w) := by
            apply SSet.opObjEquiv.injective; rfl
          refine Eq.trans ?_ h
          change (mappingSpaceDiagram (fst B.op B) (snd B.op B)).app (op ⦋0⦌)
            (ULift.up (SSet.opObjEquiv.symm (g.app (op ⦋0⦌) w), g.app (op ⦋0⦌) x)) =
            (mappingSpaceDiagram (fst B.op B) (snd B.op B)).app (op ⦋0⦌)
            (ULift.up ((SSet.opFunctor.map g).app (op ⦋0⦌) (SSet.opObjEquiv.symm w),
              g.app (op ⦋0⦌) x))
          rw [hop]))
      (mapDiagPi0Equiv (g.app (op ⦋0⦌) w) (g.app (op ⦋0⦌) x)
        (hoEquivRS B (g.app (op ⦋0⦌) w) (g.app (op ⦋0⦌) x)
          ((SSet.mapHomotopyCategory g).map φ))) := by
  let pt : ((SSet.uliftFunctor.{u + 3, u + 2}).obj (A.op ⊗ A)) _⦋0⦌ :=
    ULift.up (SSet.opObjEquiv.symm w, x)
  have hEval : evalNatTrans (natTransHom (twoVarActionHomotopy g)) pt =
      SSet.HomotopyCategory.homMk (homEdge (twoVarActionHomotopy g) pt) :=
    evalNatTrans_natTransHom (twoVarActionHomotopy g) pt
  rw [hEval, spacesπ₀_map_homMk]
  let eAct := homEdge (twoVarActionHomotopy g) pt
  let m : (⟨printedYonedaObject w ⟶[SSet.{u + 2}] printedYonedaObject x,
      realizationSingularCategory_kanComplex A _ _⟩ : KanCat.{u + 2}) ⟶
      ⟨printedYonedaObject (g.app (op ⦋0⦌) w) ⟶[SSet.{u + 2}]
        printedYonedaObject (g.app (op ⦋0⦌) x),
        realizationSingularCategory_kanComplex B _ _⟩ :=
    ObjectProperty.homMk (RightMappingComparison.homMap (realizationSingularFunctor g)
      (realizationSingularFunctor_obj g w) (realizationSingularFunctor_obj g x))
  have hEdge : eAct.edge = (spacesEdgeOfHom m).edge := by
    have hE : eAct.edge = SSet.yonedaEquiv (lift (SSet.const pt) (𝟙 _) ≫
        (twoVarActionHomotopy g).h) := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply, homEdge_yoneda]
    rw [hE]
    have h1 := nerveHomTransformation_edge (realizationSingularFunctor g)
      (realizationSingularCategory_kanComplex A) (realizationSingularCategory_kanComplex B)
      (fst A.op A ≫ oppositeNerveUnit A) (snd A.op A ≫ realizationSingularNerveUnit A)
      (SSet.opObjEquiv.symm w, x) (printedYonedaObject w) (printedYonedaObject x)
      (oppositeNerveUnit_vertex w) (realizationSingularNerveUnit_vertex x)
    refine Eq.trans ?_ (h1.trans (spacesEdgeOfHom_homMap (realizationSingularFunctor g)
      (realizationSingularCategory_kanComplex A) (realizationSingularCategory_kanComplex B)
      (realizationSingularFunctor_obj g w) (realizationSingularFunctor_obj g x)))
    exact twoVarActionHomotopy_app g _ _
  have hSrc : (⟨printedYonedaObject w ⟶[SSet.{u + 2}] printedYonedaObject x,
      realizationSingularCategory_kanComplex A _ _⟩ : KanCat.{u + 2}) =
      spaces.vertexEquiv ((mappingSpaceDiagram (fst A.op A) (snd A.op A)).app (op ⦋0⦌) pt) := by
    rw [mappingSpaceDiagram_app_vertex, spaces.vertexEquiv_ofKan]
  have hTgt : (⟨printedYonedaObject (g.app (op ⦋0⦌) w) ⟶[SSet.{u + 2}]
      printedYonedaObject (g.app (op ⦋0⦌) x),
      realizationSingularCategory_kanComplex B _ _⟩ : KanCat.{u + 2}) =
      spaces.vertexEquiv ((mappingSpaceDiagram (fst A.op A ≫ SSet.opFunctor.map g)
        (snd A.op A ≫ g)).app (op ⦋0⦌) pt) := by
    have h := congrArg (fun m ↦ m.app (op ⦋0⦌) pt)
      (map_mappingSpaceDiagram (SSet.opFunctor.map g ⊗ₘ g) (fst B.op B) (snd B.op B))
    rw [tensorHom_fst, tensorHom_snd] at h
    rw [← h]
    change _ = spaces.vertexEquiv ((mappingSpaceDiagram (fst B.op B) (snd B.op B)).app (op ⦋0⦌)
      (ULift.up ((SSet.opFunctor.map g).app (op ⦋0⦌) (SSet.opObjEquiv.symm w), g.app (op ⦋0⦌) x)))
    have hop : (SSet.opFunctor.map g).app (op ⦋0⦌) (SSet.opObjEquiv.symm w) =
        SSet.opObjEquiv.symm (g.app (op ⦋0⦌) w) := by
      apply SSet.opObjEquiv.injective; rfl
    rw [hop, mappingSpaceDiagram_app_vertex, spaces.vertexEquiv_ofKan]
  have hMap := presheaves.mapπ₀_spacesHom_of_edge_eq eAct m hEdge hSrc hTgt (hoEquivRS A w x φ)
  dsimp only [mapDiagPi0Equiv, Equiv.trans_apply, Equiv.cast_apply]
  rw [cast_cast]
  refine hMap.trans ?_
  have hm : mapπ₀ m.hom (hoEquivRS A w x φ) =
      hoEquivRS B (g.app (op ⦋0⦌) w) (g.app (op ⦋0⦌) x) ((SSet.mapHomotopyCategory g).map φ) :=
    hoEquivRS_map g φ
  rw [hm, cast_cast, cast_cast]

/-! ### Invertibility of the representable unit adjunct -/

/-- Generic helper edge `(op k, id_x)` in `U₃ ((U₂ Z)ᵒᵖ ⊗ K)`. -/
private def twoVarOpEdgeGeneric {Z : SSet.{u + 1}} {K : SSet.{u + 2}} {w' w : Z _⦋0⦌}
    (x : K _⦋0⦌) (k : Z.Edge w' w) :
    ((SSet.uliftFunctor.{u + 3, u + 2}).obj
      (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K)).Edge
      (ULift.up.{u + 3, u + 2} (SSet.opObjEquiv.symm (ULift.up.{u + 2, u + 1} w), x))
      (ULift.up.{u + 3, u + 2} (SSet.opObjEquiv.symm (ULift.up.{u + 2, u + 1} w'), x)) :=
  let U₂Z : SSet.{u + 2} := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z
  let eL : U₂Z.op.Edge (SSet.opObjEquiv.symm (ULift.up.{u + 2, u + 1} w))
      (SSet.opObjEquiv.symm (ULift.up.{u + 2, u + 1} w')) := opEdge (uliftEdge k)
  let eR : K.Edge x x := SSet.Edge.id (X := K) x
  let prodEdge : (U₂Z.op ⊗ K).Edge (SSet.opObjEquiv.symm (ULift.up.{u + 2, u + 1} w), x)
      (SSet.opObjEquiv.symm (ULift.up.{u + 2, u + 1} w'), x) :=
    SSet.Edge.mk (X := U₂Z.op ⊗ K) (eL.edge, eR.edge)
      (Prod.ext eL.src_eq eR.src_eq) (Prod.ext eL.tgt_eq eR.tgt_eq)
  uliftEdge prodEdge

/-- Helper edge `(op k, id_v)` in `U₃ ((U₂ Z)ᵒᵖ ⊗ U₂ Z)`. -/
private abbrev twoVarOpEdge {Z : SSet.{u + 1}} {w' w : Z _⦋0⦌} (v : Z _⦋0⦌) (k : Z.Edge w' w) :=
  twoVarOpEdgeGeneric (K := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z)
    (ULift.up.{u + 2, u + 1} v) k

/-- Generic evaluation of `(ihom.ev A).app B` on a degenerate presheaf edge `σ 0 F`. -/
private theorem ev_app_sigma_generic {A B : SSet.{u + 2}} (F : ((ihom A).obj B) _⦋0⦌)
    (e : A _⦋1⦌) :
    ((ihom.ev A).app B).app (op ⦋1⦌) (e, ((ihom A).obj B).σ 0 F) =
      ((SSet.functionSpaceVertexEquiv A B).symm F).app (op ⦋1⦌) e := by
  rw [← presheaves.const_app_eq_σ (K := A) (X := (ihom A).obj B) F e]
  exact presheaves.ev_app F e

/-- Generic edge identification for `twoVarUncurry Φ` along `(op k, id_x)`. -/
private theorem twoVarUncurry_opEdge_generic {Z : SSet.{u + 1}} {K : SSet.{u + 2}}
    (Φ : K ⟶ (largeSheaves.{u} Z : SSet.{u + 2})) {w' w : Z _⦋0⦌} (x : K _⦋0⦌)
    (k : Z.Edge w' w) :
    ((twoVarOpEdgeGeneric x k).map (twoVarUncurry Φ)).edge =
      spacesValueUniverseLift.{u + 1}.app (op ⦋1⦌)
        (ULift.up (spacesEdgeOfHom (presheaves.kanRestriction (Φ.app (op ⦋0⦌) x).1 k)).edge) := by
  rw [presheaves.spacesEdgeOfHom_kanRestriction]
  change spacesValueUniverseLift.{u + 1}.app (op ⦋1⦌) (ULift.up _) = _
  congr 2
  let G := Φ ≫ (largeSheaves.{u} Z).ι
  have hNat : G.app (op ⦋1⦌) (K.σ 0 x) = (printedPresheaves Z).σ 0 (G.app (op ⦋0⦌) x) :=
    NatTrans.naturality_apply G (SimplexCategory.σ (0 : Fin 1)).op x
  change ((ihom.ev _).app spaces.{u + 1}).app (op ⦋1⦌)
    ((opEdge (uliftEdge k)).edge, G.app (op ⦋1⦌) (K.σ 0 x)) = _
  rw [hNat]
  exact ev_app_sigma_generic (G.app (op ⦋0⦌) x) (opEdge (uliftEdge k)).edge

/-- Edge identification for `twoVarUncurry (smallToLargeSheaves Z)` along `twoVarOpEdge v k`. -/
private theorem twoVarUncurry_smallToLargeSheaves_opEdge {Z : SSet.{u + 1}} [Z.Quasicategory]
    {w' w : Z _⦋0⦌} (v : Z _⦋0⦌) (k : Z.Edge w' w) :
    ((twoVarOpEdge v k).map (twoVarUncurry (smallToLargeSheaves.{u} Z))).edge =
      spacesValueUniverseLift.{u + 1}.app (op ⦋1⦌)
        (ULift.up (spacesEdgeOfHom (presheaves.kanRestriction
          ((smallToLargeSheaves.{u} Z).app (op ⦋0⦌) (ULift.up v)).1 k)).edge) :=
  twoVarUncurry_opEdge_generic (smallToLargeSheaves.{u} Z) (ULift.up v) k

/-- Generic left-vertical action of `twoVarUncurry Φ` on `π₀` along `k : Z.Edge w' w`. -/
private theorem twoVarPi0Equiv_vertL_generic {Z : SSet.{u + 1}} [Z.Quasicategory] {K : SSet.{u + 2}}
    (Φ : K ⟶ (largeSheaves.{u} Z : SSet.{u + 2})) {w' w : Z _⦋0⦌} (x : K _⦋0⦌) (k : Z.Edge w' w)
    (t : π₀ (presheaves.kanValue (Φ.app (op ⦋0⦌) x).1 w).obj) :
    spacesπ₀.map (SSet.HomotopyCategory.homMk
        ((twoVarOpEdgeGeneric x k).map (twoVarUncurry Φ)))
      (twoVarPi0Equiv Φ w x t) =
    twoVarPi0Equiv Φ w' x
      (mapπ₀ (presheaves.kanRestriction (Φ.app (op ⦋0⦌) x).1 k).hom t) := by
  let eK := twoVarOpEdgeGeneric x k
  rw [spacesπ₀_map_homMk]
  let rK := presheaves.kanRestriction (Φ.app (op ⦋0⦌) x).1 k
  have heK := twoVarUncurry_opEdge_generic Φ x k
  let eK' := (eK.map (twoVarUncurry Φ)).ofEq
    (twoVarUncurry_app_vertex Φ w x)
    (twoVarUncurry_app_vertex Φ w' x)
  have hLift := kanLiftPi0Equiv_naturality rK eK' heK t
  have hCast := presheaves.mapπ₀_spacesHom_of_edge_eq
    (eK.map (twoVarUncurry Φ)) (spacesHom eK')
    (presheaves.spacesEdgeOfHom_spacesHom_edge eK').symm
    (congrArg spaces.vertexEquiv (twoVarUncurry_app_vertex Φ w x).symm)
    (congrArg spaces.vertexEquiv (twoVarUncurry_app_vertex Φ w' x).symm)
    (kanLiftPi0Equiv _ t)
  dsimp only [twoVarPi0Equiv, Equiv.trans_apply, Equiv.cast_apply]
  exact hCast.trans (congrArg (cast _) hLift)

/-- Left vertical edge action of `twoVarUncurry (smallToLargeSheaves Z)` on `π₀`. -/
private theorem printedYonedaLiftIso_vertL {Z : SSet.{u + 1}} [Z.Quasicategory]
    {w' w : Z _⦋0⦌} (v : Z _⦋0⦌) (k : Z.Edge w' w)
    (φ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v) :
    spacesπ₀.map (SSet.HomotopyCategory.homMk
        ((twoVarOpEdge v k).map (twoVarUncurry (smallToLargeSheaves.{u} Z))))
      (twoVarPi0Equiv (smallToLargeSheaves.{u} Z) w (ULift.up v)
        (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
            (kanValue_smallToLargeSheaves v w).symm)
          (hoEquivRS Z w v φ))) =
    twoVarPi0Equiv (smallToLargeSheaves.{u} Z) w' (ULift.up v)
      (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
          (kanValue_smallToLargeSheaves v w').symm)
        (hoEquivRS Z w' v (SSet.HomotopyCategory.homMk k ≫ φ))) := by
  refine (twoVarPi0Equiv_vertL_generic (smallToLargeSheaves.{u} Z) (ULift.up v) k _).trans
    (congrArg (twoVarPi0Equiv (smallToLargeSheaves.{u} Z) w' (ULift.up v)) ?_)
  rw [hoEquivRS_comp Z k φ]
  have hResEq : (presheaves.restrictionEdge
      ((smallToLargeSheaves.{u} Z).app (op ⦋0⦌) (ULift.up v)).1 k).edge =
      (spacesEdgeOfHom (ObjectProperty.homMk
        (precomposeVertex (singularEdgePoint k) (printedYonedaObject v)) :
          presheaves.homSpace w v ⟶ presheaves.homSpace w' v)).edge := by
    rw [← presheaves.restrictionEdge_yoneda v k, smallToLargeSheaves_app_val v]
  exact presheaves.mapπ₀_spacesHom_of_edge_eq
    (presheaves.restrictionEdge ((smallToLargeSheaves.{u} Z).app (op ⦋0⦌) (ULift.up v)).1 k)
    (ObjectProperty.homMk (precomposeVertex (singularEdgePoint k) (printedYonedaObject v)) :
      presheaves.homSpace w v ⟶ presheaves.homSpace w' v)
    hResEq
    (kanValue_smallToLargeSheaves v w).symm (kanValue_smallToLargeSheaves v w').symm
    (hoEquivRS Z w v φ)

/-- Right vertical edge action of `mappingSpaceDiagram` on `π₀`. -/
private theorem printedYonedaLiftIso_vertR {Z : SSet.{u + 1}} [Z.Quasicategory]
    [((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory]
    {w' w : Z _⦋0⦌} (v : Z _⦋0⦌) (k : Z.Edge w' w)
    (ψ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v) :
    spacesπ₀.map (SSet.HomotopyCategory.homMk
        ((twoVarOpEdge v k).map (mappingSpaceDiagram
          (fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z))
          (snd ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)))))
      (mapDiagPi0Equiv (A := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z) (ULift.up w) (ULift.up v)
        (hoEquivRS ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) (ULift.up w) (ULift.up v)
          (hoULiftHomEquiv Z w v ψ))) =
    mapDiagPi0Equiv (A := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z) (ULift.up w') (ULift.up v)
      (hoEquivRS ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) (ULift.up w') (ULift.up v)
        (hoULiftHomEquiv Z w' v (SSet.HomotopyCategory.homMk k ≫ ψ))) := by
  let U₂ := SSet.uliftFunctor.{u + 2, u + 1}
  let eK := twoVarOpEdge v k
  rw [spacesπ₀_map_homMk]
  let eN := realizationSingularNerveEdge (uliftEdge k)
  let mR : (⟨printedYonedaObject (ULift.up w) ⟶[SSet.{u + 2}] printedYonedaObject (ULift.up v),
      realizationSingularCategory_kanComplex (U₂.obj Z) _ _⟩ : KanCat.{u + 2}) ⟶
      ⟨printedYonedaObject (ULift.up w') ⟶[SSet.{u + 2}] printedYonedaObject (ULift.up v),
        realizationSingularCategory_kanComplex (U₂.obj Z) _ _⟩ :=
    ObjectProperty.homMk (precomposeVertex (singularEdgePoint (uliftEdge k))
      (printedYonedaObject (ULift.up v)))
  have hEdgeR : (eK.map (mappingSpaceDiagram (fst (U₂.obj Z).op (U₂.obj Z))
      (snd (U₂.obj Z).op (U₂.obj Z)))).edge = (spacesEdgeOfHom mR).edge := by
    have h1 : (eK.map (mappingSpaceDiagram (fst (U₂.obj Z).op (U₂.obj Z))
        (snd (U₂.obj Z).op (U₂.obj Z)))).edge =
        (printedYonedaMap (U₂.obj Z)).app (op ⦋1⦌)
          (ULift.up (SSet.yonedaEquiv (opEdgeMap (SSet.yonedaEquiv.symm (uliftEdge k).edge)),
            SSet.yonedaEquiv (SSet.const (ULift.up v)))) := by
      rw [printedYonedaMap_eq_mappingSpaceDiagram, presheaves.opEdgeMap_edge,
        Equiv.apply_symm_apply, Edge.map_edge]
      refine congrArg ((mappingSpaceDiagram (fst (U₂.obj Z).op (U₂.obj Z))
        (snd (U₂.obj Z).op (U₂.obj Z))).app (op ⦋1⦌)) ?_
      apply ULift.ext
      apply Prod.ext
      · rfl
      · exact (presheaves.const_app_eq_σ (K := (Δ[1] : SSet.{u + 2})) (X := U₂.obj Z)
          (ULift.up.{u + 2, u + 1} v) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm
    rw [h1, presheaves.printedYonedaMap_edge]
    have hOpp : opEdgeMap (SSet.yonedaEquiv.symm (uliftEdge k).edge) ≫
        oppositeNerveUnit (U₂.obj Z) = eN.op.val := by
      rw [oppositeNerveUnit, ← Category.assoc, ← opEdgeMap_comp]; rfl
    have hConst : (SSet.const (ULift.up v) : (Δ[1] : SSet.{u + 2}) ⟶ U₂.obj Z) ≫
        realizationSingularNerveUnit (U₂.obj Z) =
        SSet.const ((coherentNerveVertexEquiv (realizationSingularCategory (U₂.obj Z))).symm
          (printedYonedaObject (ULift.up v))) := by
      rw [SSet.const_comp]
      exact congrArg SSet.const
        (realizationSingularNerveUnit_vertex (A := U₂.obj Z) (ULift.up v))
    rw [hOpp, hConst]
    exact nerveHomDiagram_edge_precompose _ _ eN.op (singularEdgePoint (uliftEdge k))
      ((coherentNerveEdgeEquiv_op eN).trans
        (coherentNerveEdgeEquiv_realizationSingularNerveEdge (uliftEdge k)))
  have hSrcR : (⟨printedYonedaObject (ULift.up w) ⟶[SSet.{u + 2}]
        printedYonedaObject (ULift.up v),
        realizationSingularCategory_kanComplex (U₂.obj Z) _ _⟩ : KanCat.{u + 2}) =
      spaces.vertexEquiv ((mappingSpaceDiagram (fst (U₂.obj Z).op (U₂.obj Z))
        (snd (U₂.obj Z).op (U₂.obj Z))).app (op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv.symm (ULift.up w), ULift.up v))) := by
    rw [mappingSpaceDiagram_app_vertex, spaces.vertexEquiv_ofKan]
  have hTgtR : (⟨printedYonedaObject (ULift.up w') ⟶[SSet.{u + 2}]
        printedYonedaObject (ULift.up v),
        realizationSingularCategory_kanComplex (U₂.obj Z) _ _⟩ : KanCat.{u + 2}) =
      spaces.vertexEquiv ((mappingSpaceDiagram (fst (U₂.obj Z).op (U₂.obj Z))
        (snd (U₂.obj Z).op (U₂.obj Z))).app (op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv.symm (ULift.up w'), ULift.up v))) := by
    rw [mappingSpaceDiagram_app_vertex, spaces.vertexEquiv_ofKan]
  have hMapR := presheaves.mapπ₀_spacesHom_of_edge_eq
    (eK.map (mappingSpaceDiagram (fst (U₂.obj Z).op (U₂.obj Z))
      (snd (U₂.obj Z).op (U₂.obj Z)))) mR hEdgeR hSrcR hTgtR
    (hoEquivRS (U₂.obj Z) (ULift.up w) (ULift.up v) (hoULiftHomEquiv Z w v ψ))
  dsimp only [mapDiagPi0Equiv, Equiv.trans_apply, Equiv.cast_apply]
  rw [cast_cast]
  refine hMapR.trans ?_
  have hmR : mapπ₀ mR.hom (hoEquivRS (U₂.obj Z) (ULift.up w) (ULift.up v) (hoULiftHomEquiv Z w v ψ)) =
      hoEquivRS (U₂.obj Z) (ULift.up w') (ULift.up v)
        (hoULiftHomEquiv Z w' v (SSet.HomotopyCategory.homMk k ≫ ψ)) := by
    rw [hoULiftHomEquiv_comp, hoEquivRS_comp (U₂.obj Z) (uliftEdge k)]
    rfl
  rw [hmR, cast_cast]

/-- Generic `spacesπ₀` naturality square along an edge `e : K.Edge x y`. -/
private theorem spacesπ₀_evalNatTrans_naturality_generic {K : SSet.{u + 3}}
    {F G : K ⟶ spaces.{u + 2}} (α : functorHomotopyObj F ⟶ functorHomotopyObj G)
    {x y : K _⦋0⦌} (e : K.Edge x y)
    (a : spacesπ₀.obj (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) x)))
    (a' : spacesπ₀.obj (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) y)))
    (b : spacesπ₀.obj (SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) x)))
    (b' : spacesπ₀.obj (SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) y)))
    (hL : spacesπ₀.map (SSet.HomotopyCategory.homMk (e.map F)) a = a')
    (hR : spacesπ₀.map (SSet.HomotopyCategory.homMk (e.map G)) b = b')
    (hTop : spacesπ₀.map (evalNatTrans α x) a = b) :
    spacesπ₀.map (evalNatTrans α y) a' = b' := by
  have hSq := congrArg spacesπ₀.map (evalNatTrans_naturality α e)
  rw [Functor.map_comp, Functor.map_comp] at hSq
  have hSqAt := ConcreteCategory.congr_hom hSq a
  rw [← hL, ← hR, ← hTop]
  exact hSqAt

/-- Naturality square of `printedYonedaLiftIso Z` on `π₀` along `k : Edge w' w`. -/
theorem printedYonedaLiftIso_nat_pi0 {Z : SSet.{u + 1}} [Z.Quasicategory]
    [((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory]
    {w' w : Z _⦋0⦌} (v : Z _⦋0⦌) (k : Z.Edge w' w)
    (φ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v)
    (ψ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v)
    (hψ : spacesπ₀.map (evalNatTrans (printedYonedaLiftIso Z).hom
        (ULift.up (SSet.opObjEquiv.symm (ULift.up w), ULift.up v)))
      (twoVarPi0Equiv (smallToLargeSheaves.{u} Z) w (ULift.up v)
        (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
            (kanValue_smallToLargeSheaves v w).symm)
          (hoEquivRS Z w v φ))) =
      mapDiagPi0Equiv (A := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z) (ULift.up w) (ULift.up v)
        (hoEquivRS ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) (ULift.up w) (ULift.up v)
          (hoULiftHomEquiv Z w v ψ))) :
    spacesπ₀.map (evalNatTrans (printedYonedaLiftIso Z).hom
        (ULift.up (SSet.opObjEquiv.symm (ULift.up w'), ULift.up v)))
      (twoVarPi0Equiv (smallToLargeSheaves.{u} Z) w' (ULift.up v)
        (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
            (kanValue_smallToLargeSheaves v w').symm)
          (hoEquivRS Z w' v (SSet.HomotopyCategory.homMk k ≫ φ)))) =
    mapDiagPi0Equiv (A := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z) (ULift.up w') (ULift.up v)
      (hoEquivRS ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) (ULift.up w') (ULift.up v)
        (hoULiftHomEquiv Z w' v (SSet.HomotopyCategory.homMk k ≫ ψ))) :=
  spacesπ₀_evalNatTrans_naturality_generic (printedYonedaLiftIso Z).hom (twoVarOpEdge v k)
    _ _ _ _ (printedYonedaLiftIso_vertL v k φ) (printedYonedaLiftIso_vertR v k ψ) hψ

/-- Generic evaluation of a functor-category isomorphism at a vertex on `spacesπ₀`. -/
def evalNatTransPi0Iso {K : SSet.{u + 3}} {F G : K ⟶ spaces.{u + 2}}
    (e : functorHomotopyObj F ≅ functorHomotopyObj G) (pt : K _⦋0⦌) :
    spacesπ₀.obj (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) pt)) ≅
      spacesπ₀.obj (SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) pt)) :=
  spacesπ₀.mapIso
    { hom := evalNatTrans e.hom pt
      inv := evalNatTrans e.inv pt
      hom_inv_id := by rw [← evalNatTrans_comp, Iso.hom_inv_id, evalNatTrans_id]
      inv_hom_id := by rw [← evalNatTrans_comp, Iso.inv_hom_id, evalNatTrans_id] }

private theorem bijective_spacesπ₀_evalNatTrans_iso {A : SSet.{u + 3}} {F G : A ⟶ spaces.{u + 2}}
    (e : functorHomotopyObj F ≅ functorHomotopyObj G) (pt : A _⦋0⦌) :
    Function.Bijective (spacesπ₀.map (evalNatTrans e.hom pt)) :=
  (isIso_iff_bijective (spacesπ₀.map (evalNatTrans e.hom pt))).1
    (show IsIso (evalNatTransPi0Iso e pt).hom from inferInstance)


theorem evalNatTransPi0Iso_toEquiv_apply {K : SSet.{u + 3}} {F G : K ⟶ spaces.{u + 2}}
    (e : functorHomotopyObj F ≅ functorHomotopyObj G) (pt : K _⦋0⦌)
    (x : spacesπ₀.obj (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) pt))) :
    (evalNatTransPi0Iso e pt).toEquiv x = spacesπ₀.map (evalNatTrans e.hom pt) x := by
  rfl

/-- Helper transport for `kanLiftPi0Equiv`. -/
theorem kanLiftPi0Equiv_cast {A B : KanCat.{u + 1}} (h : A = B)
    (s : π₀ A.obj) {z₁ z₂ : spaces.{u + 2} _⦋0⦌}
    (hz₁ : spacesValueUniverseLift.{u + 1}.app (op ⦋0⦌) (ULift.up (spaces.ofKan A)) = z₁)
    (hz₂ : spacesValueUniverseLift.{u + 1}.app (op ⦋0⦌) (ULift.up (spaces.ofKan B)) = z₂)
    (hz : z₁ = z₂) :
    cast (congrArg (fun z ↦ spacesπ₀.obj (SSet.HomotopyCategory.mk z)) hz)
      (cast (congrArg (fun z ↦ spacesπ₀.obj (SSet.HomotopyCategory.mk z)) hz₁)
        (kanLiftPi0Equiv A s)) =
    cast (congrArg (fun z ↦ spacesπ₀.obj (SSet.HomotopyCategory.mk z)) hz₂)
      (kanLiftPi0Equiv B (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj) h) s)) := by
  subst h hz₁ hz₂
  rfl

/-- Generic transport of `twoVarPi0Equiv` across an equality of Kan values. -/
theorem twoVarPi0Equiv_eq_of_val_eq {K₁ K₂ : SSet.{u + 2}} {Z₁ Z₂ : SSet.{u + 1}}
    (F₁ : K₁ ⟶ (largeSheaves.{u} Z₁ : SSet.{u + 2})) (w₁ : Z₁ _⦋0⦌) (k₁ : K₁ _⦋0⦌)
    (F₂ : K₂ ⟶ (largeSheaves.{u} Z₂ : SSet.{u + 2})) (w₂ : Z₂ _⦋0⦌) (k₂ : K₂ _⦋0⦌)
    (hVal : presheaves.kanValue (F₁.app (op ⦋0⦌) k₁).1 w₁ =
            presheaves.kanValue (F₂.app (op ⦋0⦌) k₂).1 w₂)
    (hApp : (twoVarUncurry F₁).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm (ULift.up w₁), k₁)) =
            (twoVarUncurry F₂).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm (ULift.up w₂), k₂)))
    (s : π₀ (presheaves.kanValue (F₁.app (op ⦋0⦌) k₁).1 w₁).obj) :
    cast (congrArg (fun z ↦ spacesπ₀.obj (SSet.HomotopyCategory.mk z)) hApp)
      (twoVarPi0Equiv F₁ w₁ k₁ s) =
    twoVarPi0Equiv F₂ w₂ k₂ (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj) hVal) s) :=
  kanLiftPi0Equiv_cast hVal s
    (twoVarUncurry_app_vertex F₁ w₁ k₁).symm (twoVarUncurry_app_vertex F₂ w₂ k₂).symm hApp

end

end HigherToposTheory.EtaleRepresentableUniversal
