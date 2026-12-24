module

public import HigherToposTheory.Chapter2.HomotopySubcategories
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter4.FullKappaSmallColimitPreservation
public import HigherToposTheory.Chapter4.FullKappaSmallColimits
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter2.HomotopySubcategories
import all HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter4.CoproductColimits
import all HigherToposTheory.Chapter4.PushoutPasting
import all LeanFormalizations.Quasicategories.SimplicialJoin
import all LeanFormalizations.Quasicategories.JoinCutIndex
import all LeanFormalizations.Quasicategories.SimplicialJoinDegreewise
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite

/-!
# Small limit reduction and subcategory limit detection

This module dualizes
[HTT Propositions 4.4.2.6 and 4.4.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=314)
to reduce `u`-small limits and their preservation in any quasicategory to pullbacks and
`u`-small products. It also proves an edge-detection criterion for limits and colimits in
a vertex-edge-determined subcomplex (in particular, any homotopy subcategory).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial Cardinal CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Small limit predicates and dual reduction (HTT Propositions 4.4.2.6 and 4.4.2.7) -/

/-- A functor preserves finite limits if postcomposition carries every limit diagram
indexed by a finite simplicial set to a limit diagram. -/
def PreservesFiniteLimits {C D : SSet.{v}} (f : C ⟶ D) : Prop :=
  ∀ (K : SSet.{v}) [K.Finite] (q : simplicialLeftCone K ⟶ C),
    IsLimitDiagram q → IsLimitDiagram (q ≫ f)

/-- A simplicial set admits pullbacks if every cospan `Λ²₂ ⟶ C` extends to a limit diagram. -/
def AdmitsPullbacks (C : SSet.{v}) : Prop :=
  ∀ p : (Λ[2, 2] : SSet.{v}) ⟶ C,
    ∃ q : simplicialLeftCone (Λ[2, 2] : SSet.{v}) ⟶ C,
      simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{v}) ≫ q = p ∧ IsLimitDiagram q

/-- A functor preserves pullbacks if postcomposition carries every pullback limit diagram
to a pullback limit diagram. -/
def PreservesPullbacks {C D : SSet.{v}} (f : C ⟶ D) : Prop :=
  ∀ q : simplicialLeftCone (Λ[2, 2] : SSet.{v}) ⟶ C,
    IsLimitDiagram q → IsLimitDiagram (q ≫ f)

/-- A simplicial set admits `u`-small products if every `u`-small family of vertices
admits a limit cone over its discrete nerve. -/
def AdmitsSmallProducts (C : SSet.{v}) : Prop :=
  ∀ (A : Type v) [Small.{u} A] (X : A → C _⦋0⦌),
    ∃ q : simplicialLeftCone (nerve (Discrete A)) ⟶ C,
      simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ q = discreteDiagram X ∧
        IsLimitDiagram q

/-- A functor preserves `u`-small products if it preserves every limit cone indexed by
the nerve of a `u`-small discrete category. -/
def PreservesSmallProducts {C D : SSet.{v}} (f : C ⟶ D) : Prop :=
  ∀ (A : Type v) [Small.{u} A] (q : simplicialLeftCone (nerve (Discrete A)) ⟶ C),
    IsLimitDiagram q → IsLimitDiagram (q ≫ f)

/-- A simplicial set admits `u`-small limits if every diagram indexed by a degreewise
`u`-small simplicial set admits a limit cone. -/
def AdmitsSmallLimitsOfSize (C : SSet.{v}) : Prop :=
  ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (d : K ⟶ C),
    ∃ q : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q

/-- A functor preserves `u`-small limits if it preserves every limit cone indexed by a
degreewise `u`-small simplicial set. -/
def PreservesSmallLimitsOfSize {C D : SSet.{v}} (f : C ⟶ D) : Prop :=
  ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (q : simplicialLeftCone K ⟶ C),
    IsLimitDiagram q → IsLimitDiagram (q ≫ f)

/-- The identity functor preserves finite limits. -/
theorem preservesFiniteLimits_id (C : SSet.{v}) : PreservesFiniteLimits (𝟙 C) := by
  intro K _ q hq
  rw [Category.comp_id]
  exact hq

/-- A composite of finite-limit-preserving functors preserves finite limits. -/
theorem PreservesFiniteLimits.comp {B C D : SSet.{v}} {f : B ⟶ C} {g : C ⟶ D}
    (hf : PreservesFiniteLimits f) (hg : PreservesFiniteLimits g) :
    PreservesFiniteLimits (f ≫ g) := by
  intro K _ q hq
  rw [← Category.assoc]
  exact hg K (q ≫ f) (hf K q hq)

/-- Homotopic functors preserve finite limits together. -/
theorem preservesFiniteLimits_iff_of_areHomotopic {C D : SSet.{v}} [D.Quasicategory]
    {f g : C ⟶ D} (h : AreHomotopic f g) :
    PreservesFiniteLimits f ↔ PreservesFiniteLimits g :=
  forall₃_congr fun _ _ q ↦
    ⟨fun hq hLim ↦ (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).1 (hq hLim),
     fun hq hLim ↦ (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).2 (hq hLim)⟩

/-- Left exactness (HTT Remark 5.3.2.2) implies preservation of finite limits. -/
theorem IsLeftExact.preservesFiniteLimits {C D : SSet.{v}} {f : C ⟶ D} (hf : IsLeftExact f) :
    PreservesFiniteLimits f := fun _ _ _ hq ↦
  HigherToposTheory.IsLeftExact.isLimitDiagram_postcomp hf inferInstance hq

section DualLimitReduction

private theorem small_of_hasCardinalLT {A : Type v} {κ : Cardinal.{u}}
    (hA : HasCardinalLT A κ) : Small.{u} A := by
  obtain ⟨α, hα⟩ := Quotient.exists_rep κ
  have hle : Cardinal.lift.{u} (#A) ≤ Cardinal.lift.{v} (#α) := by
    change Cardinal.lift.{u} (#A) ≤ Cardinal.lift.{v} (Quotient.mk _ α)
    rw [hα]
    exact le_of_lt hA
  have hle' : #(ULift.{u} A) ≤ #(ULift.{v} α) := by
    simpa only [Cardinal.mk_uLift] using hle
  obtain ⟨f⟩ := (Cardinal.le_def (ULift.{u} A) (ULift.{v} α)).1 hle'
  exact small_of_injective (f := fun a : A ↦ (f (ULift.up a)).down) fun a b h ↦ by
    have h' : f (ULift.up a) = f (ULift.up b) := ULift.ext h
    exact ULift.up.inj (f.injective h')

private theorem small_op_of_small (K : SSet.{v}) [hK : FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} K.op := fun d ↦ by
  have : Small.{u} (K.obj d) := hK d
  exact small_of_injective SSet.opObjEquiv.injective

private theorem small_nonDegenerate_of_small (K : SSet.{v}) [hK : FunctorToTypes.Small.{u} K] :
    Small.{u} K.N := by
  have : ∀ n : ℕ, Small.{u} (K _⦋n⦌) := fun n ↦ hK (op ⦋n⦌)
  let e : K.N → Σ n : ℕ, K _⦋n⦌ := fun x ↦ ⟨x.dim, x.simplex⟩
  have he : Function.Injective e := by
    intro x y h
    obtain ⟨dx, ⟨sx, hnx⟩, rfl⟩ := SSet.N.mk_surjective x
    obtain ⟨dy, ⟨sy, hny⟩, rfl⟩ := SSet.N.mk_surjective y
    simp only [e, SSet.N.mk_dim, SSet.N.mk_simplex, Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, h'⟩
    cases eq_of_heq h'
    rfl
  exact small_of_injective he

private theorem exists_regular_cardinal_hasCardinalLT (K : SSet.{v})
    [FunctorToTypes.Small.{u} K] :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ HasCardinalLT K.N κ := by
  have : Small.{u} K.N := small_nonDegenerate_of_small.{u, v} K
  let μ : Cardinal.{u} := max Cardinal.aleph0 (Cardinal.mk (Shrink.{u} K.N))
  refine ⟨Order.succ μ, Cardinal.isRegular_succ (le_max_left _ _), ?_⟩
  change Cardinal.lift.{u} (#K.N) < Cardinal.lift.{v} (Order.succ μ)
  have h1 : Cardinal.lift.{u} (#K.N) = Cardinal.lift.{v} (#(Shrink.{u} K.N)) := by
    rw [← Cardinal.mk_uLift.{u, v}, ← Cardinal.mk_uLift.{v, u}]
    exact Cardinal.mk_congr
      (Equiv.ulift.trans ((equivShrink.{u} K.N).trans Equiv.ulift.symm))
  rw [h1]
  exact Cardinal.lift_lt.2 (lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ μ))

private theorem opFunctor_double_naturality {A B : SSet.{v}} (k : A ⟶ B) :
    (opFunctorCompOpFunctorIso.app A).inv ≫ opFunctor.map (opFunctor.map k) ≫
      (opFunctorCompOpFunctorIso.app B).hom = k := by
  have h : k ≫ (opFunctorCompOpFunctorIso.app B).inv =
      (opFunctorCompOpFunctorIso.app A).inv ≫ opFunctor.map (opFunctor.map k) :=
    (opFunctorCompOpFunctorIso.{v}).inv.naturality k
  rw [← Category.assoc, ← h, Category.assoc]
  exact (congrArg (k ≫ ·) (opFunctorCompOpFunctorIso.app B).inv_hom_id).trans (Category.comp_id k)

private theorem opFunctor_map_injective {A B : SSet.{v}} {f g : A ⟶ B}
    (h : opFunctor.map f = opFunctor.map g) : f = g := by
  have h' := congrArg (fun k ↦ (opFunctorCompOpFunctorIso.app A).inv ≫
    opFunctor.map k ≫ (opFunctorCompOpFunctorIso.app B).hom) h
  rw [opFunctor_double_naturality f, opFunctor_double_naturality g] at h'
  exact h'

private theorem discreteNerveOpIso_inv_op_discreteDiagram_op {A : Type v} {C : SSet.{v}}
    (X : A → C.op _⦋0⦌) :
    (discreteNerveOpIso A).inv ≫ opFunctor.map (discreteDiagram X) ≫
        (opFunctorCompOpFunctorIso.app C).hom =
      discreteDiagram (fun a ↦ SSet.opObjEquiv (X a)) := by
  rw [← Category.assoc, discreteNerveOpIso_inv_comp_op_discreteDiagram X]
  apply (cancel_epi (discreteNerveIsoCoproduct A).inv).1
  apply Sigma.hom_ext
  intro a
  rw [← Category.assoc, ← Category.assoc, discreteNerveIsoCoproduct_inv_comp_ι,
    discreteNerveVertex_comp_discreteDiagram]
  rw [← Category.assoc, discreteNerveIsoCoproduct_inv_comp_ι,
    discreteNerveVertex_comp_discreteDiagram]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

private theorem oppositeLimitConeDiagram_doubleOp {K C : SSet.{v}}
    (r : simplicialRightCone K.op ⟶ C.op) :
    oppositeLimitConeDiagram
        ((opFunctorCompOpFunctorIso.app (simplicialLeftCone K)).inv ≫
          opFunctor.map ((simplicialLeftConeOpIso K).hom ≫ r) ≫
          (opFunctorCompOpFunctorIso.app C).hom) = r := by
  unfold oppositeLimitConeDiagram
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  have h1 : (simplicialLeftConeOpIso K).inv ≫
      opFunctor.map (opFunctorCompOpFunctorIso.app (simplicialLeftCone K)).inv =
      (opFunctorCompOpFunctorIso.app (simplicialRightCone K.op)).inv ≫
        opFunctor.map (opFunctor.map (simplicialLeftConeOpIso K).inv) :=
    (opFunctorCompOpFunctorIso.{v}).inv.naturality (simplicialLeftConeOpIso K).inv
  have h2 : opFunctor.map (opFunctor.map (simplicialLeftConeOpIso K).inv) ≫
      opFunctor.map (opFunctor.map ((simplicialLeftConeOpIso K).hom ≫ r)) =
      opFunctor.map (opFunctor.map r) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hcomp : opFunctor.map (opFunctorCompOpFunctorIso.app C).hom =
      (opFunctorCompOpFunctorIso.app C.op).hom := rfl
  have hn : r ≫ (opFunctorCompOpFunctorIso.app C.op).inv =
      (opFunctorCompOpFunctorIso.app (simplicialRightCone K.op)).inv ≫
        opFunctor.map (opFunctor.map r) :=
    (opFunctorCompOpFunctorIso.{v}).inv.naturality r
  calc
    (simplicialLeftConeOpIso K).inv ≫
        opFunctor.map (opFunctorCompOpFunctorIso.app (simplicialLeftCone K)).inv ≫
        opFunctor.map (opFunctor.map ((simplicialLeftConeOpIso K).hom ≫ r)) ≫
        opFunctor.map (opFunctorCompOpFunctorIso.app C).hom
        = ((simplicialLeftConeOpIso K).inv ≫
            opFunctor.map (opFunctorCompOpFunctorIso.app (simplicialLeftCone K)).inv) ≫
          opFunctor.map (opFunctor.map ((simplicialLeftConeOpIso K).hom ≫ r)) ≫
          (opFunctorCompOpFunctorIso.app C.op).hom := by
          simp only [hcomp, Category.assoc]
    _ = (opFunctorCompOpFunctorIso.app (simplicialRightCone K.op)).inv ≫
          (opFunctor.map (opFunctor.map (simplicialLeftConeOpIso K).inv) ≫
            opFunctor.map (opFunctor.map ((simplicialLeftConeOpIso K).hom ≫ r))) ≫
          (opFunctorCompOpFunctorIso.app C.op).hom := by
          rw [h1, Category.assoc, Category.assoc]
    _ = ((opFunctorCompOpFunctorIso.app (simplicialRightCone K.op)).inv ≫
          opFunctor.map (opFunctor.map r)) ≫ (opFunctorCompOpFunctorIso.app C.op).hom := by
          rw [h2, Category.assoc]
    _ = (r ≫ (opFunctorCompOpFunctorIso.app C.op).inv) ≫
          (opFunctorCompOpFunctorIso.app C.op).hom := by
          rw [hn]
    _ = r := by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Pullbacks in `C` become pushouts in `C.op`. -/
theorem admitsPushouts_op_of_admitsPullbacks {C : SSet.{v}} (hC : AdmitsPullbacks C) :
    AdmitsPushouts C.op := by
  intro p
  let p' : (Λ[2, 2] : SSet.{v}) ⟶ C :=
    horn20OpIsoHorn22.inv ≫ opFunctor.map p ≫ (opFunctorCompOpFunctorIso.app C).hom
  obtain ⟨q, hq, hLim⟩ := hC p'
  let e : (Λ[2, 0] : SSet.{v}) ≅ (Λ[2, 2] : SSet.{v}).op :=
    (opFunctorCompOpFunctorIso.app (Λ[2, 0] : SSet.{v})).symm ≪≫ opFunctor.mapIso horn20OpIsoHorn22
  refine ⟨simplicialRightConeFunctor.map e.hom ≫ oppositeLimitConeDiagram q, ?_, ?_⟩
  · have hstep : simplicialRightConeDiagram.app (Λ[2, 2] : SSet.{v}).op ≫
        oppositeLimitConeDiagram q = opFunctor.map p' := by
      rw [oppositeLimitConeDiagram, ← Category.assoc, simplicialLeftConeOpIso_inv_diagram,
        ← CategoryTheory.Functor.map_comp, hq]
    calc
      simplicialJoinInl (Λ[2, 0] : SSet.{v}) Δ[0] ≫
          simplicialRightConeFunctor.map e.hom ≫ oppositeLimitConeDiagram q
          = (simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{v}) ≫
              simplicialRightConeFunctor.map e.hom) ≫ oppositeLimitConeDiagram q :=
            (Category.assoc _ _ _).symm
      _ = (e.hom ≫ simplicialRightConeDiagram.app (Λ[2, 2] : SSet.{v}).op) ≫
            oppositeLimitConeDiagram q := by
            rw [← simplicialRightConeDiagram.naturality e.hom]; rfl
      _ = e.hom ≫ opFunctor.map p' := by rw [Category.assoc, hstep]
      _ = p := by
            dsimp only [e, p']
            have hcancel : opFunctor.map horn20OpIsoHorn22.hom ≫
                opFunctor.map horn20OpIsoHorn22.inv = 𝟙 _ := by
              rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
            simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
              CategoryTheory.Functor.map_comp, Category.assoc]
            rw [← Category.assoc (opFunctor.map horn20OpIsoHorn22.hom), hcancel, Category.id_comp]
            have hcomp : opFunctor.map (opFunctorCompOpFunctorIso.app C).hom =
                (opFunctorCompOpFunctorIso.app C.op).hom := rfl
            rw [hcomp]
            exact opFunctor_double_naturality p
  · exact (isColimitDiagram_iff_of_iso e _).1 ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hLim)

/-- `u`-small products in `C` become `κ`-small coproducts in `C.op` for every `κ : Cardinal.{u}`. -/
theorem admitsKappaSmallCoproducts_op_of_admitsSmallProducts {C : SSet.{v}}
    (hC : AdmitsSmallProducts.{u, v} C) (κ : Cardinal.{u}) :
    AdmitsKappaSmallCoproducts C.op κ := by
  intro A hA X
  have : Small.{u} A := small_of_hasCardinalLT hA
  let X' : A → C _⦋0⦌ := fun a ↦ SSet.opObjEquiv (X a)
  obtain ⟨q, hq, hLim⟩ := hC A X'
  let e : nerve (Discrete A) ≅ (nerve (Discrete A)).op := (discreteNerveOpIso A).symm
  let r : simplicialRightCone (nerve (Discrete A)) ⟶ C.op :=
    simplicialRightConeFunctor.map e.hom ≫ oppositeLimitConeDiagram q
  have hr : simplicialRightConeDiagram.app (nerve (Discrete A)) ≫ r = discreteDiagram X := by
    have hstep : simplicialRightConeDiagram.app (nerve (Discrete A)).op ≫
        oppositeLimitConeDiagram q = opFunctor.map (discreteDiagram X') := by
      rw [oppositeLimitConeDiagram, ← Category.assoc, simplicialLeftConeOpIso_inv_diagram,
        ← CategoryTheory.Functor.map_comp, hq]
    calc
      simplicialRightConeDiagram.app (nerve (Discrete A)) ≫ r
          = (simplicialRightConeDiagram.app (nerve (Discrete A)) ≫
              simplicialRightConeFunctor.map e.hom) ≫ oppositeLimitConeDiagram q :=
            (Category.assoc _ _ _).symm
      _ = (e.hom ≫ simplicialRightConeDiagram.app (nerve (Discrete A)).op) ≫
            oppositeLimitConeDiagram q := by
            rw [← simplicialRightConeDiagram.naturality e.hom]; rfl
      _ = e.hom ≫ opFunctor.map (discreteDiagram X') := by rw [Category.assoc, hstep]
      _ = discreteDiagram X := by
            rw [← discreteNerveOpIso_inv_op_discreteDiagram_op X]
            dsimp only [e]
            simp only [Iso.symm_hom, CategoryTheory.Functor.map_comp]
            have heq : (discreteNerveOpIso A).inv ≫ opFunctor.map (discreteNerveOpIso A).inv =
                (opFunctorCompOpFunctorIso.app (nerve (Discrete A))).inv := by
              ext d y
              refine CategoryTheory.Functor.ext (C := Fin (d.unop.len + 1)) (D := Discrete A)
                (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
              dsimp only [discreteNerveOpIso, opFunctor, opFunctorCompOpFunctorIso,
                constDiscreteSimplex]
              change ((CategoryTheory.Functor.const _).obj
                (((CategoryTheory.Functor.const _).obj (y.obj 0)).obj 0)).obj i = y.obj i
              exact (discreteNerve_obj_eq y i).symm
            rw [← Category.assoc, ← Category.assoc, heq, Category.assoc]
            have hcomp : opFunctor.map (opFunctorCompOpFunctorIso.app C).hom =
                (opFunctorCompOpFunctorIso.app C.op).hom := rfl
            rw [hcomp]
            exact opFunctor_double_naturality (discreteDiagram X)
  refine ⟨(simplicialUndercategoryVertexEquiv (discreteDiagram X)).symm ⟨r, hr⟩, ?_⟩
  rw [IsCoproduct, isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  exact (isColimitDiagram_iff_of_iso e _).1 ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hLim)

/-- **Dual of HTT Proposition 4.4.2.6 for `u`-small limits.** A quasicategory admitting
pullbacks and `u`-small products admits all `u`-small limits. -/
theorem admitsSmallLimitsOfSize_of_admitsPullbacks_and_products {C : SSet.{v}} [C.Quasicategory]
    (hPb : AdmitsPullbacks C) (hProd : AdmitsSmallProducts.{u, v} C) :
    AdmitsSmallLimitsOfSize.{u, v} C := by
  intro K _ d
  have : FunctorToTypes.Small.{u} K.op := small_op_of_small.{u, v} K
  let : C.op.Quasicategory := quasicategory_op
  obtain ⟨κ, _, hK⟩ := exists_regular_cardinal_hasCardinalLT.{u, v} K.op
  obtain ⟨r, hr, hCol⟩ := exists_isColimitDiagram_of_admitsKappaSmallCoproducts
    (admitsPushouts_op_of_admitsPullbacks hPb)
    (admitsKappaSmallCoproducts_op_of_admitsSmallProducts.{u, v} hProd κ) hK (opFunctor.map d)
  let q : simplicialLeftCone K ⟶ C :=
    (opFunctorCompOpFunctorIso.app (simplicialLeftCone K)).inv ≫
      opFunctor.map ((simplicialLeftConeOpIso K).hom ≫ r) ≫
      (opFunctorCompOpFunctorIso.app C).hom
  have hop : oppositeLimitConeDiagram q = r := oppositeLimitConeDiagram_doubleOp r
  refine ⟨q, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite q).2 (hop.symm ▸ hCol)⟩
  apply opFunctor_map_injective
  rw [CategoryTheory.Functor.map_comp, ← simplicialLeftConeOpIso_inv_diagram K,
    Category.assoc, ← oppositeLimitConeDiagram, hop]
  exact hr

/-- Preservation of pullbacks dualizes to preservation of pushouts on the opposite. -/
theorem preservesPushouts_op_of_preservesPullbacks {C D : SSet.{v}} {f : C ⟶ D}
    (hf : PreservesPullbacks f) : PreservesPushouts (opFunctor.map f) := by
  intro r hr
  let e : (Λ[2, 0] : SSet.{v}) ≅ (Λ[2, 2] : SSet.{v}).op :=
    (opFunctorCompOpFunctorIso.app (Λ[2, 0] : SSet.{v})).symm ≪≫ opFunctor.mapIso horn20OpIsoHorn22
  let r' : simplicialRightCone (Λ[2, 2] : SSet.{v}).op ⟶ C.op :=
    simplicialRightConeFunctor.map e.inv ≫ r
  have hr' : IsColimitDiagram r' := (isColimitDiagram_iff_of_iso e.symm r).1 hr
  let q : simplicialLeftCone (Λ[2, 2] : SSet.{v}) ⟶ C :=
    (opFunctorCompOpFunctorIso.app (simplicialLeftCone (Λ[2, 2] : SSet.{v}))).inv ≫
      opFunctor.map ((simplicialLeftConeOpIso _).hom ≫ r') ≫
      (opFunctorCompOpFunctorIso.app C).hom
  have hop : oppositeLimitConeDiagram q = r' := oppositeLimitConeDiagram_doubleOp r'
  have hLim : IsLimitDiagram q := (isLimitDiagram_iff_isColimitDiagram_opposite q).2 (hop.symm ▸ hr')
  have hImg : IsColimitDiagram (oppositeLimitConeDiagram (q ≫ f)) :=
    (isLimitDiagram_iff_isColimitDiagram_opposite (q ≫ f)).1 (hf q hLim)
  have hEq : oppositeLimitConeDiagram (q ≫ f) = r' ≫ opFunctor.map f := by
    rw [oppositeLimitConeDiagram, CategoryTheory.Functor.map_comp, ← Category.assoc,
      ← oppositeLimitConeDiagram, hop]
  rw [hEq] at hImg
  have hBack : simplicialRightConeFunctor.map e.hom ≫ (r' ≫ opFunctor.map f) =
      r ≫ opFunctor.map f := by
    dsimp only [r']
    rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      e.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← hBack]
  exact (isColimitDiagram_iff_of_iso e _).1 hImg

/-- Preservation of `u`-small products dualizes to preservation of `κ`-small coproducts
on the opposite for every `κ : Cardinal.{u}`. -/
theorem preservesKappaSmallCoproducts_op_of_preservesSmallProducts {C D : SSet.{v}} {f : C ⟶ D}
    (hf : PreservesSmallProducts.{u, v} f) (κ : Cardinal.{u}) :
    PreservesKappaSmallCoproducts (opFunctor.map f) κ := by
  intro A hA r hr
  have : Small.{u} A := small_of_hasCardinalLT hA
  let e : nerve (Discrete A) ≅ (nerve (Discrete A)).op := (discreteNerveOpIso A).symm
  let r' : simplicialRightCone (nerve (Discrete A)).op ⟶ C.op :=
    simplicialRightConeFunctor.map e.inv ≫ r
  have hr' : IsColimitDiagram r' := (isColimitDiagram_iff_of_iso e.symm r).1 hr
  let q : simplicialLeftCone (nerve (Discrete A)) ⟶ C :=
    (opFunctorCompOpFunctorIso.app (simplicialLeftCone (nerve (Discrete A)))).inv ≫
      opFunctor.map ((simplicialLeftConeOpIso _).hom ≫ r') ≫
      (opFunctorCompOpFunctorIso.app C).hom
  have hop : oppositeLimitConeDiagram q = r' := oppositeLimitConeDiagram_doubleOp r'
  have hLim : IsLimitDiagram q := (isLimitDiagram_iff_isColimitDiagram_opposite q).2 (hop.symm ▸ hr')
  have hImg : IsColimitDiagram (oppositeLimitConeDiagram (q ≫ f)) :=
    (isLimitDiagram_iff_isColimitDiagram_opposite (q ≫ f)).1 (hf A q hLim)
  have hEq : oppositeLimitConeDiagram (q ≫ f) = r' ≫ opFunctor.map f := by
    rw [oppositeLimitConeDiagram, CategoryTheory.Functor.map_comp, ← Category.assoc,
      ← oppositeLimitConeDiagram, hop]
  rw [hEq] at hImg
  have hBack : simplicialRightConeFunctor.map e.hom ≫ (r' ≫ opFunctor.map f) =
      r ≫ opFunctor.map f := by
    dsimp only [r']
    rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      e.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [IsCoproductDiagram, ← hBack]
  exact (isColimitDiagram_iff_of_iso e _).1 hImg

/-- **Dual of HTT Proposition 4.4.2.7 for `u`-small limits.** A functor out of a quasicategory
admitting pullbacks and `u`-small products preserves all `u`-small limits as soon as it
preserves pullbacks and `u`-small products. -/
theorem preservesSmallLimitsOfSize_of_preservesPullbacks_and_products
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (hPb : AdmitsPullbacks C) (hProd : AdmitsSmallProducts.{u, v} C)
    {f : C ⟶ D} (hfPb : PreservesPullbacks f) (hfProd : PreservesSmallProducts.{u, v} f) :
    PreservesSmallLimitsOfSize.{u, v} f := by
  intro K _ q hq
  have : FunctorToTypes.Small.{u} K.op := small_op_of_small.{u, v} K
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  obtain ⟨κ, hReg, hK⟩ := exists_regular_cardinal_hasCardinalLT.{u, v} K.op
  have hClosed : IsKappaClosed C.op κ :=
    isKappaClosed_of_admitsKappaSmallCoproducts hReg
      (admitsPushouts_op_of_admitsPullbacks hPb)
      (admitsKappaSmallCoproducts_op_of_admitsSmallProducts.{u, v} hProd κ)
  have hCol : IsColimitDiagram (oppositeLimitConeDiagram q ≫ opFunctor.map f) :=
    isColimitDiagram_postcomp_of_preservesKappaSmallCoproducts hClosed
      (preservesPushouts_op_of_preservesPullbacks hfPb)
      (preservesKappaSmallCoproducts_op_of_preservesSmallProducts.{u, v} hfProd κ)
      hK (oppositeLimitConeDiagram q) ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq)
  apply (isLimitDiagram_iff_isColimitDiagram_opposite (q ≫ f)).2
  have hEq : oppositeLimitConeDiagram (q ≫ f) = oppositeLimitConeDiagram q ≫ opFunctor.map f := by
    simp only [oppositeLimitConeDiagram, CategoryTheory.Functor.map_comp, Category.assoc]
  rwa [hEq]

end DualLimitReduction

/-! ### Edge-detection criterion for limits in a homotopy subcategory -/

section SubcategoryLimits

/-- A subcomplex `S ⊆ C` is determined by its vertices and edges if a simplex lies in `S`
whenever all its vertices and edges do. -/
def IsVertexEdgeDetermined {C : SSet.{v}} (S : C.Subcomplex) : Prop :=
  ∀ {m : ℕ} (σ : C _⦋m⦌),
    (∀ i : Fin (m + 1), C.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op σ ∈ S.obj (op ⦋0⦌)) →
    (∀ e : ⦋1⦌ ⟶ ⦋m⦌, C.map e.op σ ∈ S.obj (op ⦋1⦌)) →
    σ ∈ S.obj (op ⦋m⦌)

theorem functor_congr_hom_of_eq {A B : Type*} [Category A] [Category B]
    {F G : A ⥤ B} (h : F = G) {x y : A} (f : x ⟶ y) :
    eqToHom (congrArg (fun K : A ⥤ B ↦ K.obj x) h).symm ≫ F.map f ≫
      eqToHom (congrArg (fun K : A ⥤ B ↦ K.obj y) h) = G.map f := by
  cases h
  simp

private theorem map_eqToHom_apply {A B : Type*} [Category A] [Category B]
    (F : A ⥤ B) {x y : A} (h : x = y) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  cases h
  exact F.map_id x

/-- Every homotopy subcategory determined by a faithful, object-injective functor into the
homotopy category is determined by its vertices and edges. -/
theorem isVertexEdgeDetermined_homotopySubcategory {C : SSet.{v}} {D : Type v} [Category.{v} D]
    (F : D ⥤ C.HomotopyCategory) [F.Faithful] (hF : Function.Injective F.obj) :
    IsVertexEdgeDetermined (homotopySubcategory F) := by
  intro m σ hVert hEdge
  change (nerveAdjunction.unit.app C).app (op ⦋m⦌) σ ∈
    (Subcomplex.range (nerveMap F)).obj (op ⦋m⦌)
  let s : ComposableArrows C.HomotopyCategory m := (nerveAdjunction.unit.app C).app (op ⦋m⦌) σ
  have hv (i : Fin (m + 1)) : ∃ d : D, F.obj d = s.obj i := by
    have hi := hVert i
    change (nerveAdjunction.unit.app C).app (op ⦋0⦌) (C.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op σ) ∈
      (Subcomplex.range (nerveMap F)).obj (op ⦋0⦌) at hi
    rcases hi with ⟨r, hr⟩
    refine ⟨r.obj 0, ?_⟩
    have hNat := NatTrans.naturality_apply (nerveAdjunction.unit.app C)
      (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op σ
    exact congrArg (fun t : ComposableArrows C.HomotopyCategory 0 ↦ t.obj 0) (hr.trans hNat)
  choose objD hObj using hv
  have he : ∀ (a b : Fin (m + 1)) (hab : a ⟶ b),
      ∃ g : objD a ⟶ objD b,
        F.map g = eqToHom (hObj a) ≫ s.map hab ≫ eqToHom (hObj b).symm := by
    intro a b hab
    let eHom : ⦋1⦌ ⟶ ⦋m⦌ :=
      SimplexCategory.Hom.mk ⟨fun t ↦ if t = 0 then a else b, by
        intro x y hxy
        fin_cases x <;> fin_cases y
        · exact le_rfl
        · exact leOfHom hab
        · exact (Nat.not_succ_le_zero 0 hxy).elim
        · exact le_rfl⟩
    have hmem := hEdge eHom
    change (nerveAdjunction.unit.app C).app (op ⦋1⦌) (C.map eHom.op σ) ∈
      (Subcomplex.range (nerveMap F)).obj (op ⦋1⦌) at hmem
    rcases hmem with ⟨r, hr⟩
    have hNat := NatTrans.naturality_apply (nerveAdjunction.unit.app C) eHom.op σ
    have hEq : r ⋙ F = (nerve C.HomotopyCategory).map eHom.op s := hr.trans hNat
    have h0 : F.obj (r.obj 0) = F.obj (objD a) :=
      (congrArg (fun t : ComposableArrows C.HomotopyCategory 1 ↦ t.obj 0) hEq).trans (hObj a).symm
    have h1 : F.obj (r.obj 1) = F.obj (objD b) :=
      (congrArg (fun t : ComposableArrows C.HomotopyCategory 1 ↦ t.obj 1) hEq).trans (hObj b).symm
    have ha' : r.obj 0 = objD a := hF h0
    have hb' : r.obj 1 = objD b := hF h1
    let g₀ : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
    refine ⟨eqToHom ha'.symm ≫ r.map g₀ ≫ eqToHom hb', ?_⟩
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      map_eqToHom_apply, map_eqToHom_apply]
    have hArr := functor_congr_hom_of_eq hEq g₀
    have hsm : ((nerve C.HomotopyCategory).map eHom.op s).map g₀ = s.map hab := by
      change s.map _ = s.map hab
      congr 1
    rw [hsm] at hArr
    calc
      eqToHom (congrArg F.obj ha'.symm) ≫ F.map (r.map g₀) ≫ eqToHom (congrArg F.obj hb')
          = eqToHom (hObj a) ≫
            (eqToHom (congrArg (fun t : ComposableArrows C.HomotopyCategory 1 ↦ t.obj 0) hEq).symm ≫
              (r ⋙ F).map g₀ ≫
              eqToHom (congrArg (fun t : ComposableArrows C.HomotopyCategory 1 ↦ t.obj 1) hEq)) ≫
            eqToHom (hObj b).symm := by
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
            rfl
      _ = eqToHom (hObj a) ≫ s.map hab ≫ eqToHom (hObj b).symm := by
            rw [hArr]
  choose homD hHom using he
  let r : ComposableArrows D m :=
    { obj := objD
      map := fun {a b} f ↦ homD a b f
      map_id := fun a ↦ F.map_injective (by
        rw [CategoryTheory.Functor.map_id, hHom, s.map_id, Category.id_comp,
          eqToHom_trans, eqToHom_refl])
      map_comp := fun {a b c} f g ↦ F.map_injective (by
        rw [CategoryTheory.Functor.map_comp, hHom, hHom, hHom, s.map_comp]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]) }
  refine ⟨r, ?_⟩
  change r ⋙ F = s
  refine CategoryTheory.Functor.ext hObj fun a b f ↦ ?_
  change F.map (homD a b f) = eqToHom (hObj a) ≫ s.map f ≫ eqToHom (hObj b).symm
  exact hHom a b f

/-- The vertex-edge property passes to the opposite subcomplex. -/
theorem isVertexEdgeDetermined_op {C : SSet.{v}} {S : C.Subcomplex}
    (hS : IsVertexEdgeDetermined S) : IsVertexEdgeDetermined S.op := by
  intro m σ hVert hEdge
  change SSet.opObjEquiv σ ∈ S.obj (op ⦋m⦌)
  apply hS
  · intro i
    have hi := hVert i.rev
    have hconst : SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i.rev) =
        SimplexCategory.const ⦋0⦌ ⦋m⦌ i := by
      ext t
      fin_cases t
      change ((i.rev).rev : ℕ) = (i : ℕ)
      rw [Fin.rev_rev]
    change C.map (SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i.rev)).op
      (SSet.opObjEquiv σ) ∈ S.obj (op ⦋0⦌) at hi
    rwa [hconst] at hi
  · intro e
    have he := hEdge (SimplexCategory.rev.map e)
    change C.map (SimplexCategory.rev.map (SimplexCategory.rev.map e)).op
      (SSet.opObjEquiv σ) ∈ S.obj (op ⦋1⦌) at he
    have hrev : SimplexCategory.rev.map (SimplexCategory.rev.map e) = e := by
      ext t
      change ((((SimplexCategory.Hom.toOrderHom e) t.rev.rev).rev).rev : ℕ) =
        ((SimplexCategory.Hom.toOrderHom e) t : ℕ)
      rw [Fin.rev_rev, Fin.rev_rev]
    rwa [hrev] at he

private theorem ofVertexCount_succ_eq (n : ℕ) :
    AugmentedSimplexCategory.ofVertexCount (n + 1) = WithInitial.of ⦋n⦌ := rfl

private theorem join_inl_eq_cut_eq {X Y : SSet.{v}} {n : ℕ} :
    LeanFormalizations.Quasicategories.simplicialJoinCutTerms X Y (op ⦋n⦌)
      ⟨n + 1, Nat.lt_succ_self _⟩ = (X _⦋n⦌ × PUnit.{v + 1}) := by
  rw [LeanFormalizations.Quasicategories.simplicialJoinCutTerms_eq]
  simp only [Nat.sub_self]
  rfl

private theorem join_inr_eq_cut_eq {X Y : SSet.{v}} {n : ℕ} :
    LeanFormalizations.Quasicategories.simplicialJoinCutTerms X Y (op ⦋n⦌)
      ⟨0, Nat.zero_lt_succ _⟩ = (PUnit.{v + 1} × Y _⦋n⦌) := by
  rw [LeanFormalizations.Quasicategories.simplicialJoinCutTerms_eq]
  rfl

private theorem join_inl_eq_cut {X Y : SSet.{v}} {n : ℕ} (x : X _⦋n⦌) :
    (LeanFormalizations.Quasicategories.simplicialJoinInl X Y).app (op ⦋n⦌) x =
      LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv X Y (op ⦋n⦌)
        ⟨⟨n + 1, Nat.lt_succ_self _⟩,
          cast (join_inl_eq_cut_eq (X := X) (Y := Y) (n := n)).symm (x, PUnit.unit)⟩ := by
  rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_mk]
  let TX := LeanFormalizations.Quasicategories.terminalAugmentation.obj X
  let TY := LeanFormalizations.Quasicategories.terminalAugmentation.obj Y
  let J := LeanFormalizations.Quasicategories.augmentedJoinBifunctor.obj (TX, TY)
  let c : Fin (AugmentedSimplexCategory.vertexCount (WithInitial.of ⦋n⦌) + 1) :=
    ⟨n + 1, Nat.lt_succ_self _⟩
  let j := LeanFormalizations.Quasicategories.joinCutObject (WithInitial.of ⦋n⦌) c
  have hjLeft : j.left = (op (WithInitial.of ⦋n⦌), op WithInitial.star) := by
    dsimp only [j, LeanFormalizations.Quasicategories.joinCutObject]
    change (op (AugmentedSimplexCategory.ofVertexCount (n + 1)),
      op (AugmentedSimplexCategory.ofVertexCount ((n + 1) - (n + 1)))) = _
    rw [Nat.sub_self]; rfl
  have hAux : ∀ (a : AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ)
      (ha : a = (op (WithInitial.of ⦋n⦌), op WithInitial.star))
      (f : (LeanFormalizations.Quasicategories.augmentedOrdinalSum.obj a) ⟶ op (WithInitial.of ⦋n⦌))
      (hf : f = eqToHom (congrArg LeanFormalizations.Quasicategories.augmentedOrdinalSum.obj ha))
      (heqT : (TX.obj a.1 × TY.obj a.2) = (X _⦋n⦌ × PUnit.{v + 1})),
      ((LeanFormalizations.Quasicategories.augmentedOrdinalSum.lanUnit.app (TX ⊠ TY)).app a ≫ J.map f)
        (cast heqT.symm (x, PUnit.unit)) =
      (LeanFormalizations.Quasicategories.simplicialJoinInl X Y).app (op ⦋n⦌) x := by
    intro a ha f hf heqT
    subst ha; subst hf
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, cast_eq]
    rfl
  exact (hAux j.left hjLeft j.hom (by
    dsimp only [j, LeanFormalizations.Quasicategories.joinCutObject]
    rw [eqToHom_op]; rfl) (join_inl_eq_cut_eq (X := X) (Y := Y) (n := n))).symm

private theorem join_inr_eq_cut {X Y : SSet.{v}} {n : ℕ} (y : Y _⦋n⦌) :
    (LeanFormalizations.Quasicategories.simplicialJoinInr X Y).app (op ⦋n⦌) y =
      LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv X Y (op ⦋n⦌)
        ⟨⟨0, Nat.zero_lt_succ _⟩,
          cast (join_inr_eq_cut_eq (X := X) (Y := Y) (n := n)).symm (PUnit.unit, y)⟩ := by
  rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_mk]
  let TX := LeanFormalizations.Quasicategories.terminalAugmentation.obj X
  let TY := LeanFormalizations.Quasicategories.terminalAugmentation.obj Y
  let J := LeanFormalizations.Quasicategories.augmentedJoinBifunctor.obj (TX, TY)
  let c : Fin (AugmentedSimplexCategory.vertexCount (WithInitial.of ⦋n⦌) + 1) :=
    ⟨0, Nat.zero_lt_succ _⟩
  let j := LeanFormalizations.Quasicategories.joinCutObject (WithInitial.of ⦋n⦌) c
  have hjLeft : j.left = (op WithInitial.star, op (WithInitial.of ⦋n⦌)) := rfl
  have hAux : ∀ (a : AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ)
      (ha : a = (op WithInitial.star, op (WithInitial.of ⦋n⦌)))
      (f : (LeanFormalizations.Quasicategories.augmentedOrdinalSum.obj a) ⟶ op (WithInitial.of ⦋n⦌))
      (hf : f = eqToHom (congrArg LeanFormalizations.Quasicategories.augmentedOrdinalSum.obj ha))
      (heqT : (TX.obj a.1 × TY.obj a.2) = (PUnit.{v + 1} × Y _⦋n⦌)),
      ((LeanFormalizations.Quasicategories.augmentedOrdinalSum.lanUnit.app (TX ⊠ TY)).app a ≫ J.map f)
        (cast heqT.symm (PUnit.unit, y)) =
      (LeanFormalizations.Quasicategories.simplicialJoinInr X Y).app (op ⦋n⦌) y := by
    intro a ha f hf heqT
    subst ha; subst hf
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, cast_eq]
    rfl
  exact (hAux j.left hjLeft j.hom (by
    dsimp only [j, LeanFormalizations.Quasicategories.joinCutObject]
    rw [eqToHom_op]; rfl) (join_inr_eq_cut_eq (X := X) (Y := Y) (n := n))).symm

/-- Helper: every vertex of a simplicial join lies in either the left or the right factor. -/
private theorem simplicialJoin_vertex_cases {X Y : SSet.{v}} (v : (simplicialJoin X Y) _⦋0⦌) :
    (∃ x : X _⦋0⦌, (simplicialJoinInl X Y).app (op ⦋0⦌) x = v) ∨
      (∃ y : Y _⦋0⦌, (simplicialJoinInr X Y).app (op ⦋0⦌) y = v) := by
  obtain ⟨⟨⟨k, hk⟩, p⟩, rfl⟩ :=
    (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv X Y (op ⦋0⦌)).surjective v
  match k, hk with
  | 0, _ =>
    right
    let p' : PUnit × Y _⦋0⦌ := cast (join_inr_eq_cut_eq (X := X) (Y := Y) (n := 0)) p
    refine ⟨p'.2, ?_⟩
    change (LeanFormalizations.Quasicategories.simplicialJoinInr X Y).app (op ⦋0⦌) p'.2 = _
    rw [join_inr_eq_cut]
    congr 1
  | 1, _ =>
    left
    let p' : X _⦋0⦌ × PUnit := cast (join_inl_eq_cut_eq (X := X) (Y := Y) (n := 0)) p
    refine ⟨p'.1, ?_⟩
    change (LeanFormalizations.Quasicategories.simplicialJoinInl X Y).app (op ⦋0⦌) p'.1 = _
    rw [join_inl_eq_cut]
    congr 1
  | k + 2, hk =>
    change k + 2 < 0 + 2 at hk
    omega

/-- Helper: every edge of a simplicial join either lies in the left factor, lies in the right
factor, or is the unique cross-edge joining a vertex of the left factor to a vertex of the
right factor. -/
private theorem simplicialJoin_edge_cases {X Y : SSet.{v}} (e : (simplicialJoin X Y) _⦋1⦌) :
    (∃ eX : X _⦋1⦌, (simplicialJoinInl X Y).app (op ⦋1⦌) eX = e) ∨
      (∃ eY : Y _⦋1⦌, (simplicialJoinInr X Y).app (op ⦋1⦌) eY = e) ∨
      (∃ (x : X _⦋0⦌) (y : Y _⦋0⦌),
        SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm x ×ₘ SSet.yonedaEquiv.symm y)) = e) := by
  obtain ⟨⟨⟨k, hk⟩, p⟩, rfl⟩ :=
    (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv X Y (op ⦋1⦌)).surjective e
  match k, hk with
  | 0, _ =>
    right; left
    let p' : PUnit × Y _⦋1⦌ := cast (join_inr_eq_cut_eq (X := X) (Y := Y) (n := 1)) p
    refine ⟨p'.2, ?_⟩
    change (LeanFormalizations.Quasicategories.simplicialJoinInr X Y).app (op ⦋1⦌) p'.2 = _
    rw [join_inr_eq_cut]
    congr 1
  | 1, _ =>
    right; right
    let p' : X _⦋0⦌ × Y _⦋0⦌ :=
      cast (LeanFormalizations.Quasicategories.simplicialJoinCutTerms_eq X Y (op ⦋1⦌) ⟨1, by omega⟩) p
    refine ⟨p'.1, p'.2, ?_⟩
    have h00 : ∃ q : LeanFormalizations.Quasicategories.simplicialJoinCutTerms
        (Δ[0] : SSet.{v}) Δ[0] (op ⦋1⦌) ⟨1, by omega⟩,
        SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0).inv =
          LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv (Δ[0] : SSet.{v}) Δ[0] (op ⦋1⦌)
            ⟨⟨1, by omega⟩, q⟩ := by
      obtain ⟨⟨⟨c, hc⟩, q⟩, hq⟩ :=
        (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv
          (Δ[0] : SSet.{v}) Δ[0] (op ⦋1⦌)).surjective
          (SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0).inv)
      have hl : (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0).hom.app (op ⦋1⦌)
          (SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0).inv) =
          stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
        rw [← SSet.yonedaEquiv_comp, Iso.inv_hom_id]
        rfl
      have hInv : (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0).hom.app (op ⦋1⦌)
          (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv
            (Δ[0] : SSet.{v}) Δ[0] (op ⦋1⦌) ⟨⟨c, hc⟩, q⟩) =
          stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := hq.symm ▸ hl
      match c, hc with
      | 0, _ =>
        exfalso
        let q' : PUnit × (Δ[0] : SSet.{v}) _⦋1⦌ :=
          cast (join_inr_eq_cut_eq (X := (Δ[0] : SSet.{v})) (Y := Δ[0]) (n := 1)) q
        have hmem : LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv
            (Δ[0] : SSet.{v}) Δ[0] (op ⦋1⦌) ⟨⟨0, by omega⟩, q⟩ =
            (LeanFormalizations.Quasicategories.simplicialJoinInr
              (Δ[0] : SSet.{v}) Δ[0]).app (op ⦋1⦌) q'.2 := by
          rw [join_inr_eq_cut]
          congr 1
        rw [hmem] at hInv
        have h2 : ((LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] ≫
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).app (op ⦋1⦌)) q'.2 =
            stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := hInv
        rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr] at h2
        have hEq := congrArg stdSimplex.objEquiv h2
        rw [Equiv.apply_symm_apply] at hEq
        have h0 := congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) hEq
        have h1 := congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 1) hEq
        have hConst : (stdSimplex.objEquiv ((stdSimplex.map
            (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)).app (op ⦋1⦌) q'.2)).toOrderHom 0 =
            (stdSimplex.objEquiv ((stdSimplex.map
            (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)).app (op ⦋1⦌) q'.2)).toOrderHom 1 :=
          congrArg (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom
            ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        have h01 : (0 : Fin 2) = 1 := h0.symm.trans (hConst.trans h1)
        exact absurd h01 (by decide)
      | 1, _ => exact ⟨q, hq.symm⟩
      | 2, _ =>
        exfalso
        let q' : (Δ[0] : SSet.{v}) _⦋1⦌ × PUnit :=
          cast (join_inl_eq_cut_eq (X := (Δ[0] : SSet.{v})) (Y := Δ[0]) (n := 1)) q
        have hmem : LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv
            (Δ[0] : SSet.{v}) Δ[0] (op ⦋1⦌) ⟨⟨2, by omega⟩, q⟩ =
            (LeanFormalizations.Quasicategories.simplicialJoinInl
              (Δ[0] : SSet.{v}) Δ[0]).app (op ⦋1⦌) q'.1 := by
          rw [join_inl_eq_cut]
          congr 1
        rw [hmem] at hInv
        have h2 : ((LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] ≫
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).app (op ⦋1⦌)) q'.1 =
            stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := hInv
        rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl] at h2
        have hEq := congrArg stdSimplex.objEquiv h2
        rw [Equiv.apply_symm_apply] at hEq
        have h0 := congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) hEq
        have h1 := congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 1) hEq
        have hConst : (stdSimplex.objEquiv ((stdSimplex.map
            (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)).app (op ⦋1⦌) q'.1)).toOrderHom 0 =
            (stdSimplex.objEquiv ((stdSimplex.map
            (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)).app (op ⦋1⦌) q'.1)).toOrderHom 1 :=
          congrArg (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).toOrderHom
            ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        have h01 : (0 : Fin 2) = 1 := h0.symm.trans (hConst.trans h1)
        exact absurd h01 (by decide)
      | c + 3, hc =>
        change c + 3 < 1 + 2 at hc
        omega
    rcases h00 with ⟨q, hq⟩
    change SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (SSet.yonedaEquiv.symm p'.1 ×ₘ SSet.yonedaEquiv.symm p'.2)) = _
    rw [SSet.yonedaEquiv_comp, hq,
      LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map]
    congr 1
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply (Equiv.cast (LeanFormalizations.Quasicategories.simplicialJoinCutTerms_eq X Y (op ⦋1⦌)
      ⟨1, by omega⟩)).injective
    refine Prod.ext ?_ ?_
    · change (SSet.yonedaEquiv.symm p'.1).app (op ⦋0⦌) _ = p'.1
      have h0 : (cast (LeanFormalizations.Quasicategories.simplicialJoinCutTerms_eq
          (Δ[0] : SSet.{v}) Δ[0] (op ⦋1⦌) ⟨1, by omega⟩) q).1 =
          stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
        apply stdSimplex.ext; intro t; exact Fin.ext (by omega)
      exact (congrArg ((SSet.yonedaEquiv.symm p'.1).app (op ⦋0⦌)) h0).trans
        (Equiv.apply_symm_apply SSet.yonedaEquiv p'.1)
    · change (SSet.yonedaEquiv.symm p'.2).app (op ⦋0⦌) _ = p'.2
      have h0 : (cast (LeanFormalizations.Quasicategories.simplicialJoinCutTerms_eq
          (Δ[0] : SSet.{v}) Δ[0] (op ⦋1⦌) ⟨1, by omega⟩) q).2 =
          stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
        apply stdSimplex.ext; intro t; exact Fin.ext (by omega)
      exact (congrArg ((SSet.yonedaEquiv.symm p'.2).app (op ⦋0⦌)) h0).trans
        (Equiv.apply_symm_apply SSet.yonedaEquiv p'.2)
  | 2, _ =>
    left
    let p' : X _⦋1⦌ × PUnit := cast (join_inl_eq_cut_eq (X := X) (Y := Y) (n := 1)) p
    refine ⟨p'.1, ?_⟩
    change (LeanFormalizations.Quasicategories.simplicialJoinInl X Y).app (op ⦋1⦌) p'.1 = _
    rw [join_inl_eq_cut]
    congr 1
  | k + 3, hk =>
    change k + 3 < 1 + 2 at hk
    omega

theorem stdSimplex_δ_one_joinStdIso_inv :
    stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
      simplicialJoinInl Δ[0] Δ[0] := by
  rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl

theorem stdSimplex_δ_zero_joinStdIso_inv :
    stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
      simplicialJoinInr Δ[0] Δ[0] := by
  rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl

/-- Uniqueness of cross-edges in a left cone: an edge in `Δ⁰ ⋆ K` from the cone vertex to
`k ∈ K` is unique. -/
private theorem eq_leftConeCrossEdge {K : SSet.{v}} {k : K _⦋0⦌}
    (e : (Δ[1] : SSet.{v}) ⟶ simplicialLeftCone K)
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ e = simplicialLeftConePoint.app K)
    (h1 : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.yonedaEquiv.symm k ≫ simplicialLeftConeDiagram.app K) :
    e = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ SSet.yonedaEquiv.symm k) := by
  rcases simplicialJoin_edge_cases (SSet.yonedaEquiv e) with ⟨eL, hL⟩ | ⟨eR, hR⟩ | ⟨x, y, hXY⟩
  · exfalso
    have h := congrArg (fun s ↦ (simplicialLeftCone K).δ (0 : Fin 2) s) hL
    have hLHS : (simplicialLeftCone K).δ (0 : Fin 2) ((simplicialJoinInl Δ[0] K).app (op ⦋1⦌) eL) =
        (simplicialJoinInl Δ[0] K).app (op ⦋0⦌) ((Δ[0] : SSet.{v}).δ (0 : Fin 2) eL) :=
      (NatTrans.naturality_apply (simplicialJoinInl Δ[0] K) (SimplexCategory.δ (0 : Fin 2)).op eL).symm
    have hRHS : (simplicialLeftCone K).δ (0 : Fin 2) (SSet.yonedaEquiv e) =
        (simplicialJoinInr Δ[0] K).app (op ⦋0⦌) k := by
      have h' : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e) =
          (simplicialJoinInr Δ[0] K).app (op ⦋0⦌) k := by
        rw [h1, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      exact (SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2)) e).trans h'
    have hEq := hLHS.symm.trans (h.trans hRHS)
    have hCut := congrArg
      (fun t ↦ ((LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv
        (Δ[0] : SSet.{v}) K (op ⦋0⦌)).symm t).1) hEq
    change ((LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv
        (Δ[0] : SSet.{v}) K (op ⦋0⦌)).symm
        ((LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K).app (op ⦋0⦌) _)).1 =
      ((LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv
        (Δ[0] : SSet.{v}) K (op ⦋0⦌)).symm
        ((LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K).app (op ⦋0⦌) k)).1 at hCut
    rw [join_inl_eq_cut, join_inr_eq_cut, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hCut
    have hVal : (1 : ℕ) = 0 := congrArg Fin.val hCut
    omega
  · exfalso
    have h := congrArg (fun s ↦ (simplicialLeftCone K).δ (1 : Fin 2) s) hR
    have hLHS : (simplicialLeftCone K).δ (1 : Fin 2) ((simplicialJoinInr Δ[0] K).app (op ⦋1⦌) eR) =
        (simplicialJoinInr Δ[0] K).app (op ⦋0⦌) (K.δ (1 : Fin 2) eR) :=
      (NatTrans.naturality_apply (simplicialJoinInr Δ[0] K) (SimplexCategory.δ (1 : Fin 2)).op eR).symm
    have hRHS : (simplicialLeftCone K).δ (1 : Fin 2) (SSet.yonedaEquiv e) =
        (simplicialJoinInl Δ[0] K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      have h' : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e) =
          (simplicialJoinInl Δ[0] K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
        rw [h0]
        change (simplicialJoinInl Δ[0] K).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = _
        congr 1; apply stdSimplex.ext; intro t; fin_cases t; rfl
      exact (SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2)) e).trans h'
    have hEq := hLHS.symm.trans (h.trans hRHS)
    have hCut := congrArg
      (fun t ↦ ((LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv
        (Δ[0] : SSet.{v}) K (op ⦋0⦌)).symm t).1) hEq
    change ((LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv
        (Δ[0] : SSet.{v}) K (op ⦋0⦌)).symm
        ((LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K).app (op ⦋0⦌) _)).1 =
      ((LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv
        (Δ[0] : SSet.{v}) K (op ⦋0⦌)).symm
        ((LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K).app (op ⦋0⦌) _)).1 at hCut
    rw [join_inr_eq_cut, join_inl_eq_cut, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hCut
    have hVal : (0 : ℕ) = 1 := congrArg Fin.val hCut
    omega
  · have hx : SSet.yonedaEquiv.symm x = 𝟙 (Δ[0] : SSet.{v}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have he : e = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm x ×ₘ SSet.yonedaEquiv.symm y) :=
      SSet.yonedaEquiv.injective hXY.symm
    have hy : y = k := by
      have h2 : SSet.yonedaEquiv.symm y ≫ simplicialJoinInr Δ[0] K =
          SSet.yonedaEquiv.symm k ≫ simplicialJoinInr Δ[0] K := by
        calc
          _ = simplicialJoinInr Δ[0] Δ[0] ≫
              simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm x ×ₘ SSet.yonedaEquiv.symm y) :=
            (simplicialJoinInr_naturality _ _).symm
          _ = stdSimplex.δ (0 : Fin 2) ≫ e := by
            rw [he, ← Category.assoc, stdSimplex_δ_zero_joinStdIso_inv]
          _ = SSet.yonedaEquiv.symm k ≫ simplicialJoinInr Δ[0] K := h1
      have : Mono (simplicialJoinInr (Δ[0] : SSet.{v}) K) :=
        LeanFormalizations.Quasicategories.mono_inr _ _
      exact SSet.yonedaEquiv.symm.injective ((cancel_mono (simplicialJoinInr Δ[0] K)).1 h2)
    rw [he, hx, hy]; rfl

private theorem stdSimplex_edge_eval {n : ℕ} (f : (Δ[1] : SSet.{v}) ⟶ Δ[n]) :
    (SSet.yonedaEquiv f) 0 =
      (stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f))).toOrderHom 0 ∧
    (SSet.yonedaEquiv f) 1 =
      (stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f))).toOrderHom 0 := by
  constructor
  · have h := SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2)) f
    change (SSet.yonedaEquiv f) 0 = (stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ f))).toOrderHom 0
    rw [← h]; rfl
  · have h := SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2)) f
    change (SSet.yonedaEquiv f) 1 = (stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ f))).toOrderHom 0
    rw [← h]; rfl

private theorem stdSimplex_edge_ext {n : ℕ} {f g : (Δ[1] : SSet.{v}) ⟶ Δ[n]}
    (h1 : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g)
    (h0 : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (0 : Fin 2) ≫ g) : f = g := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro t
  fin_cases t
  · change (SSet.yonedaEquiv f) 0 = (SSet.yonedaEquiv g) 0
    rw [(stdSimplex_edge_eval f).1, (stdSimplex_edge_eval g).1, h1]
  · change (SSet.yonedaEquiv f) 1 = (SSet.yonedaEquiv g) 1
    rw [(stdSimplex_edge_eval f).2, (stdSimplex_edge_eval g).2, h0]

private theorem triIso_face_two :
    stdSimplex.δ (2 : Fin 3) ≫
        ((simplicialJoinStdIso.{v} 1 0).symm ≪≫
          simplicialJoinBifunctor.mapIso ((simplicialJoinStdIso 0 0).symm.prod (Iso.refl _))).hom =
      (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinInl _ _ := by
  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    show stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{v} 1 0).inv =
      simplicialJoinInl (Δ[1] : SSet.{v}) Δ[0] by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t <;> rfl,
    CategoryTheory.Functor.mapIso_hom]
  exact simplicialJoinInl_naturality (simplicialJoinStdIso 0 0).inv (𝟙 Δ[0])

private theorem triIso_face_zero :
    stdSimplex.δ (0 : Fin 3) ≫
        ((simplicialJoinStdIso.{v} 1 0).symm ≪≫
          simplicialJoinBifunctor.mapIso ((simplicialJoinStdIso 0 0).symm.prod (Iso.refl _))).hom =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (simplicialJoinInr Δ[0] Δ[0] ×ₘ 𝟙 Δ[0]) := by
  apply (cancel_mono (simplicialJoinBifunctor.mapIso
      ((simplicialJoinStdIso 0 0).prod (Iso.refl _)) ≪≫
    simplicialJoinStdIso 1 0).hom).1
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.prod_hom, Iso.refl_hom,
    CategoryTheory.Functor.mapIso_hom, Category.assoc]
  have hc : simplicialJoinBifunctor.map ((simplicialJoinStdIso.{v} 0 0).inv ×ₘ 𝟙 Δ[0]) ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 Δ[0]) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp]
    exact (congrArg simplicialJoinBifunctor.map
      (Prod.ext (Iso.inv_hom_id _) (Category.id_comp _))).trans
      (CategoryTheory.Functor.map_id _ _)
  rw [← Category.assoc (simplicialJoinBifunctor.map _), hc, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]
  have hl : simplicialJoinBifunctor.map (simplicialJoinInr Δ[0] Δ[0] ×ₘ 𝟙 Δ[0]) ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso.{v} 0 0).hom ×ₘ 𝟙 Δ[0]) =
      simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0]) := by
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    refine Prod.ext ?_ (Category.id_comp _)
    change simplicialJoinInr Δ[0] Δ[0] ≫ (simplicialJoinStdIso 0 0).hom = stdSimplex.δ (0 : Fin 2)
    rw [← stdSimplex_δ_zero_joinStdIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc (simplicialJoinBifunctor.map (simplicialJoinInr _ _ ×ₘ _)),
    hl, ← Category.assoc]
  apply stdSimplex_edge_ext
  · calc
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)
          = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro s; fin_cases s; rfl
      _ = (stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{v}) Δ[0]) ≫
            (simplicialJoinStdIso 1 0).hom := by
            rw [Category.assoc, simplicialJoinStdIso_inl]
            congr 1; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro s; fin_cases s <;> rfl
      _ = (simplicialJoinInl Δ[0] Δ[0] ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0])) ≫
            (simplicialJoinStdIso 1 0).hom := by
            rw [simplicialJoinInl_naturality]
      _ = stdSimplex.δ (1 : Fin 2) ≫ ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0])) ≫
            (simplicialJoinStdIso 1 0).hom := by
            rw [← Category.assoc, ← Category.assoc, stdSimplex_δ_one_joinStdIso_inv]
  · calc
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)
          = simplicialJoinInr (Δ[1] : SSet.{v}) Δ[0] ≫ (simplicialJoinStdIso 1 0).hom := by
            rw [simplicialJoinStdIso_inr]
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro s; fin_cases s; rfl
      _ = (simplicialJoinInr Δ[0] Δ[0] ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0])) ≫
            (simplicialJoinStdIso 1 0).hom := by
            rw [simplicialJoinInr_naturality, Category.id_comp]
      _ = stdSimplex.δ (0 : Fin 2) ≫ ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0])) ≫
            (simplicialJoinStdIso 1 0).hom := by
            rw [← Category.assoc, ← Category.assoc, stdSimplex_δ_zero_joinStdIso_inv]

private theorem triIso_face_one :
    stdSimplex.δ (1 : Fin 3) ≫
        ((simplicialJoinStdIso.{v} 1 0).symm ≪≫
          simplicialJoinBifunctor.mapIso ((simplicialJoinStdIso 0 0).symm.prod (Iso.refl _))).hom =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (simplicialJoinInl Δ[0] Δ[0] ×ₘ 𝟙 Δ[0]) := by
  apply (cancel_mono (simplicialJoinBifunctor.mapIso
      ((simplicialJoinStdIso 0 0).prod (Iso.refl _)) ≪≫
    simplicialJoinStdIso 1 0).hom).1
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.prod_hom, Iso.refl_hom,
    CategoryTheory.Functor.mapIso_hom, Category.assoc]
  have hc : simplicialJoinBifunctor.map ((simplicialJoinStdIso.{v} 0 0).inv ×ₘ 𝟙 Δ[0]) ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 Δ[0]) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp]
    exact (congrArg simplicialJoinBifunctor.map
      (Prod.ext (Iso.inv_hom_id _) (Category.id_comp _))).trans
      (CategoryTheory.Functor.map_id _ _)
  rw [← Category.assoc (simplicialJoinBifunctor.map _), hc, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]
  have hl : simplicialJoinBifunctor.map (simplicialJoinInl Δ[0] Δ[0] ×ₘ 𝟙 Δ[0]) ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso.{v} 0 0).hom ×ₘ 𝟙 Δ[0]) =
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 Δ[0]) := by
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    refine Prod.ext ?_ (Category.id_comp _)
    change simplicialJoinInl Δ[0] Δ[0] ≫ (simplicialJoinStdIso 0 0).hom = stdSimplex.δ (1 : Fin 2)
    rw [← stdSimplex_δ_one_joinStdIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc (simplicialJoinBifunctor.map (simplicialJoinInl _ _ ×ₘ _)),
    hl, ← Category.assoc]
  apply stdSimplex_edge_ext
  · calc
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3)
          = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro s; fin_cases s; rfl
      _ = (stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{v}) Δ[0]) ≫
            (simplicialJoinStdIso 1 0).hom := by
            rw [Category.assoc, simplicialJoinStdIso_inl]
            congr 1; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro s; fin_cases s <;> rfl
      _ = (simplicialJoinInl Δ[0] Δ[0] ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 Δ[0])) ≫
            (simplicialJoinStdIso 1 0).hom := by
            rw [simplicialJoinInl_naturality]
      _ = stdSimplex.δ (1 : Fin 2) ≫ ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 Δ[0])) ≫
            (simplicialJoinStdIso 1 0).hom := by
            rw [← Category.assoc, ← Category.assoc, stdSimplex_δ_one_joinStdIso_inv]
  · calc
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3)
          = simplicialJoinInr (Δ[1] : SSet.{v}) Δ[0] ≫ (simplicialJoinStdIso 1 0).hom := by
            rw [simplicialJoinStdIso_inr]
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro s; fin_cases s; rfl
      _ = (simplicialJoinInr Δ[0] Δ[0] ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 Δ[0])) ≫
            (simplicialJoinStdIso 1 0).hom := by
            rw [simplicialJoinInr_naturality, Category.id_comp]
      _ = stdSimplex.δ (0 : Fin 2) ≫ ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 Δ[0])) ≫
            (simplicialJoinStdIso 1 0).hom := by
            rw [← Category.assoc, ← Category.assoc, stdSimplex_δ_zero_joinStdIso_inv]

/-- The cross-edge of a right cone from `k : K _⦋0⦌` to the cone vertex. -/
def rightConeDiagramEdge {K C : SSet.{v}} (q : simplicialRightCone K ⟶ C) (k : K _⦋0⦌) :
    (Δ[1] : SSet.{v}) ⟶ C :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm k ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ q

/-- The cross-edge of a left cone from the cone vertex to `k : K _⦋0⦌`. -/
def leftConeEdge {K C : SSet.{v}} (q : simplicialLeftCone K ⟶ C) (k : K _⦋0⦌) :
    (Δ[1] : SSet.{v}) ⟶ C :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ SSet.yonedaEquiv.symm k) ≫ q

/-- **Subcategory Colimit Detection.** For a vertex-edge-determined subcomplex `S ⊆ C`
(in particular any homotopy subcategory), a right cone `q` in `S` whose image in `C` is a
colimit diagram is already a colimit diagram in `S`, provided that an edge out of the cone
vertex lies in `S` whenever all its composites with the cone edges do. -/
theorem isColimitDiagram_of_subcomplex_edgeDetection {K C : SSet.{v}} {S : C.Subcomplex}
    (hS : IsVertexEdgeDetermined S) (q : simplicialRightCone K ⟶ S)
    (hCol : IsColimitDiagram (q ≫ S.ι))
    (hDetect : ∀ (y : S _⦋0⦌) (e : (Δ[1] : SSet.{v}) ⟶ C),
      stdSimplex.δ (1 : Fin 2) ≫ e = simplicialRightConePoint.app K ≫ q ≫ S.ι →
      stdSimplex.δ (0 : Fin 2) ≫ e = SSet.yonedaEquiv.symm (S.ι.app (op ⦋0⦌) y) →
      (∀ k : K _⦋0⦌, ∃ σ : (Δ[2] : SSet.{v}) ⟶ C,
        stdSimplex.δ (2 : Fin 3) ≫ σ = rightConeDiagramEdge (q ≫ S.ι) k ∧
        stdSimplex.δ (0 : Fin 3) ≫ σ = e ∧
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ) ∈ S.obj (op ⦋1⦌)) →
      SSet.yonedaEquiv e ∈ S.obj (op ⦋1⦌)) :
    IsColimitDiagram q := by
  rw [isColimitDiagram_iff_trivialKanFibrations_coneRestriction] at hCol ⊢
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hCol ⊢
  let i := simplicialJoinInl K (Δ[0] : SSet.{v})
  let p := i ≫ q
  let rS := simplicialUndercategoryChange (r := p) q i (𝟙 (S : SSet.{v})) (by rw [Category.comp_id])
  let rC := simplicialUndercategoryChange (r := p ≫ S.ι) (q ≫ S.ι) i (𝟙 C)
    (by rw [Category.comp_id, Category.assoc])
  let postQ := simplicialUndercategoryPostcomp q S.ι
  let postP := simplicialUndercategoryPostcomp p S.ι
  have hNat : postQ ≫ rC = rS ≫ postP := by
    apply (simplicialUndercategoryHomEquiv (p ≫ S.ι) _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, ← Category.id_comp postQ,
      simplicialUndercategoryHomEquiv_postcomp, simplicialUndercategoryHomEquiv_postcomp,
      ← Category.id_comp rS, simplicialUndercategoryHomEquiv_change]
    simp only [Category.comp_id, Category.assoc]
  have hCol' : (MorphismProperty.rlp (MorphismProperty.monomorphisms SSet.{v})) rC := by
    have hp : p ≫ S.ι = colimitConeDiagram (q ≫ S.ι) := (Category.assoc i q S.ι).symm
    cases hp
    exact hCol
  intro A B f hf
  constructor
  intro u v sq
  have hsqC : CommSq (u ≫ postQ) f rC (v ≫ postP) := ⟨by
    calc
      (u ≫ postQ) ≫ rC = u ≫ (postQ ≫ rC) := Category.assoc u postQ rC
      _ = u ≫ (rS ≫ postP) := congrArg (u ≫ ·) hNat
      _ = (u ≫ rS) ≫ postP := (Category.assoc u rS postP).symm
      _ = (f ≫ v) ≫ postP := congrArg (· ≫ postP) sq.w
      _ = f ≫ (v ≫ postP) := Category.assoc f v postP⟩
  obtain ⟨lC⟩ := ((hCol' f hf).sq_hasLift hsqC).exists_lift
  let τ : simplicialJoin (simplicialRightCone K) B ⟶ C :=
    (simplicialUndercategoryHomEquiv (q ≫ S.ι) B lC.l).val
  have hτ_inl : simplicialJoinInl (simplicialRightCone K) B ≫ τ = q ≫ S.ι :=
    (simplicialUndercategoryHomEquiv (q ≫ S.ι) B lC.l).property
  have hτ_base : simplicialJoinBifunctor.map (i ×ₘ 𝟙 B) ≫ τ =
      (simplicialUndercategoryHomEquiv p B v).val ≫ S.ι := by
    have h1 := congrArg (fun g ↦ (simplicialUndercategoryHomEquiv (p ≫ S.ι) B g).val)
      lC.fac_right
    have h2 : (simplicialUndercategoryHomEquiv (p ≫ S.ι) B (lC.l ≫ rC)).val =
        simplicialJoinBifunctor.map (i ×ₘ 𝟙 B) ≫ τ := by
      rw [simplicialUndercategoryHomEquiv_change, Category.comp_id]
    have h3 : (simplicialUndercategoryHomEquiv (p ≫ S.ι) B (v ≫ postP)).val =
        (simplicialUndercategoryHomEquiv p B v).val ≫ S.ι :=
      simplicialUndercategoryHomEquiv_postcomp p S.ι v
    exact h2.symm.trans (h1.trans h3)
  have hτ_mem : ∀ {m : ℕ} (σ : (simplicialJoin (simplicialRightCone K) B) _⦋m⦌),
      τ.app (op ⦋m⦌) σ ∈ S.obj (op ⦋m⦌) := by
    intro m σ
    apply hS
    · intro idx
      rw [← NatTrans.naturality_apply]
      generalize (simplicialJoin (simplicialRightCone K) B).map
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ idx).op σ = w
      rcases simplicialJoin_vertex_cases w with ⟨x, rfl⟩ | ⟨b, rfl⟩
      · have h := ConcreteCategory.congr_hom (congr_app hτ_inl (op ⦋0⦌)) x
        change τ.app (op ⦋0⦌) ((simplicialJoinInl _ _).app (op ⦋0⦌) x) =
          S.ι.app (op ⦋0⦌) (q.app (op ⦋0⦌) x) at h
        rw [h]
        exact (q.app (op ⦋0⦌) x).property
      · have hb : (simplicialJoinInr (simplicialRightCone K) B).app (op ⦋0⦌) b =
            (simplicialJoinBifunctor.map (i ×ₘ 𝟙 B)).app (op ⦋0⦌)
              ((simplicialJoinInr K B).app (op ⦋0⦌) b) := by
          have := ConcreteCategory.congr_hom
            (congr_app (simplicialJoinInr_naturality i (𝟙 B)) (op ⦋0⦌)) b
          exact this.symm
        rw [hb]
        have h : τ.app (op ⦋0⦌) ((simplicialJoinBifunctor.map (i ×ₘ 𝟙 B)).app (op ⦋0⦌)
            ((simplicialJoinInr K B).app (op ⦋0⦌) b)) =
            S.ι.app (op ⦋0⦌) ((simplicialUndercategoryHomEquiv p B v).val.app (op ⦋0⦌)
              ((simplicialJoinInr K B).app (op ⦋0⦌) b)) :=
          ConcreteCategory.congr_hom (congr_app hτ_base (op ⦋0⦌))
            ((simplicialJoinInr K B).app (op ⦋0⦌) b)
        rw [h]
        exact ((simplicialUndercategoryHomEquiv p B v).val.app (op ⦋0⦌) _).property
    · intro eHom
      rw [← NatTrans.naturality_apply]
      generalize (simplicialJoin (simplicialRightCone K) B).map eHom.op σ = e
      rcases simplicialJoin_edge_cases e with ⟨eL, rfl⟩ | ⟨eR, rfl⟩ | ⟨x, b, rfl⟩
      · have h := ConcreteCategory.congr_hom (congr_app hτ_inl (op ⦋1⦌)) eL
        change τ.app (op ⦋1⦌) ((simplicialJoinInl _ _).app (op ⦋1⦌) eL) =
          S.ι.app (op ⦋1⦌) (q.app (op ⦋1⦌) eL) at h
        rw [h]
        exact (q.app (op ⦋1⦌) eL).property
      · have hb : (simplicialJoinInr (simplicialRightCone K) B).app (op ⦋1⦌) eR =
            (simplicialJoinBifunctor.map (i ×ₘ 𝟙 B)).app (op ⦋1⦌)
              ((simplicialJoinInr K B).app (op ⦋1⦌) eR) := by
          have := ConcreteCategory.congr_hom
            (congr_app (simplicialJoinInr_naturality i (𝟙 B)) (op ⦋1⦌)) eR
          exact this.symm
        rw [hb]
        have h : τ.app (op ⦋1⦌) ((simplicialJoinBifunctor.map (i ×ₘ 𝟙 B)).app (op ⦋1⦌)
            ((simplicialJoinInr K B).app (op ⦋1⦌) eR)) =
            S.ι.app (op ⦋1⦌) ((simplicialUndercategoryHomEquiv p B v).val.app (op ⦋1⦌)
              ((simplicialJoinInr K B).app (op ⦋1⦌) eR)) :=
          ConcreteCategory.congr_hom (congr_app hτ_base (op ⦋1⦌))
            ((simplicialJoinInr K B).app (op ⦋1⦌) eR)
        rw [h]
        exact ((simplicialUndercategoryHomEquiv p B v).val.app (op ⦋1⦌) _).property
      · rcases simplicialJoin_vertex_cases (X := K) (Y := (Δ[0] : SSet.{v})) x with ⟨k, rfl⟩ | ⟨pt, rfl⟩
        · have hx : SSet.yonedaEquiv.symm ((simplicialJoinInl K (Δ[0] : SSet.{v})).app (op ⦋0⦌) k) =
              SSet.yonedaEquiv.symm k ≫ i := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          have hfac : simplicialJoinBifunctor.map
              (SSet.yonedaEquiv.symm ((simplicialJoinInl K (Δ[0] : SSet.{v})).app (op ⦋0⦌) k) ×ₘ
                SSet.yonedaEquiv.symm b) =
              simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm k ×ₘ SSet.yonedaEquiv.symm b) ≫
                simplicialJoinBifunctor.map (i ×ₘ 𝟙 B) := by
            rw [hx, ← CategoryTheory.Functor.map_comp]
            exact congrArg simplicialJoinBifunctor.map (Prod.ext rfl (Category.comp_id _).symm)
          have hEdgeEq : τ.app (op ⦋1⦌) (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
              simplicialJoinBifunctor.map
                (SSet.yonedaEquiv.symm ((simplicialJoinInl K (Δ[0] : SSet.{v})).app (op ⦋0⦌) k) ×ₘ
                  SSet.yonedaEquiv.symm b))) =
              S.ι.app (op ⦋1⦌) (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
                simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm k ×ₘ SSet.yonedaEquiv.symm b) ≫
                (simplicialUndercategoryHomEquiv p B v).val)) := by
            rw [← SSet.yonedaEquiv_comp, Category.assoc]
            change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
              (simplicialJoinBifunctor.map
                (SSet.yonedaEquiv.symm ((simplicialJoinInl K (Δ[0] : SSet.{v})).app (op ⦋0⦌) k) ×ₘ
                  SSet.yonedaEquiv.symm b) ≫ τ)) = _
            rw [hfac, Category.assoc, hτ_base, ← Category.assoc, ← Category.assoc,
              SSet.yonedaEquiv_comp, Category.assoc]
          change τ.app (op ⦋1⦌) (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
              simplicialJoinBifunctor.map
                (SSet.yonedaEquiv.symm ((simplicialJoinInl K (Δ[0] : SSet.{v})).app (op ⦋0⦌) k) ×ₘ
                  SSet.yonedaEquiv.symm b))) ∈ S.obj (op ⦋1⦌)
          rw [hEdgeEq]
          exact (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm k ×ₘ SSet.yonedaEquiv.symm b) ≫
            (simplicialUndercategoryHomEquiv p B v).val)).property
        · have hpt : SSet.yonedaEquiv.symm pt = 𝟙 (Δ[0] : SSet.{v}) :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          have hx : SSet.yonedaEquiv.symm ((simplicialJoinInr K (Δ[0] : SSet.{v})).app (op ⦋0⦌) pt) =
              simplicialRightConePoint.app K := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply]
            have h1 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm pt ≫ simplicialJoinInr K (Δ[0] : SSet.{v})) =
                SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{v})) := by
              rw [hpt, Category.id_comp]
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
            exact h1
          let eMap : (Δ[1] : SSet.{v}) ⟶ C :=
            (simplicialJoinStdIso 0 0).inv ≫
              simplicialJoinBifunctor.map (simplicialRightConePoint.app K ×ₘ SSet.yonedaEquiv.symm b) ≫ τ
          have heEq : τ.app (op ⦋1⦌) (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
              simplicialJoinBifunctor.map
                (SSet.yonedaEquiv.symm ((simplicialJoinInr K (Δ[0] : SSet.{v})).app (op ⦋0⦌) pt) ×ₘ
                  SSet.yonedaEquiv.symm b))) = SSet.yonedaEquiv eMap := by
            dsimp only [eMap]
            rw [← SSet.yonedaEquiv_comp, Category.assoc]
            change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
              simplicialJoinBifunctor.map
                (SSet.yonedaEquiv.symm ((simplicialJoinInr K (Δ[0] : SSet.{v})).app (op ⦋0⦌) pt) ×ₘ
                  SSet.yonedaEquiv.symm b) ≫ τ) = _
            rw [hx]
          change τ.app (op ⦋1⦌) (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
              simplicialJoinBifunctor.map
                (SSet.yonedaEquiv.symm ((simplicialJoinInr K (Δ[0] : SSet.{v})).app (op ⦋0⦌) pt) ×ₘ
                  SSet.yonedaEquiv.symm b))) ∈ S.obj (op ⦋1⦌)
          rw [heEq]
          let yS : S _⦋0⦌ := (simplicialUndercategoryHomEquiv p B v).val.app (op ⦋0⦌)
            ((simplicialJoinInr K B).app (op ⦋0⦌) b)
          apply hDetect yS eMap
          · dsimp only [eMap]
            rw [← Category.assoc, stdSimplex_δ_one_joinStdIso_inv, ← Category.assoc,
              simplicialJoinInl_naturality, Category.assoc, hτ_inl]
          · dsimp only [eMap]
            rw [← Category.assoc, stdSimplex_δ_zero_joinStdIso_inv, ← Category.assoc,
              simplicialJoinInr_naturality, Category.assoc]
            have hb : SSet.yonedaEquiv.symm b ≫ simplicialJoinInr (simplicialRightCone K) B =
                (SSet.yonedaEquiv.symm b ≫ simplicialJoinInr K B) ≫
                  simplicialJoinBifunctor.map (i ×ₘ 𝟙 B) := by
              rw [Category.assoc, simplicialJoinInr_naturality, Category.id_comp]; rfl
            rw [← Category.assoc, hb, Category.assoc, hτ_base]
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp,
              SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          · intro k
            let triIso : (Δ[2] : SSet.{v}) ≅
                simplicialJoin (simplicialJoin (Δ[0] : SSet.{v}) Δ[0]) Δ[0] :=
              (simplicialJoinStdIso 1 0).symm ≪≫
                simplicialJoinBifunctor.mapIso ((simplicialJoinStdIso 0 0).symm.prod (Iso.refl _))
            let σMap : (Δ[2] : SSet.{v}) ⟶ C :=
              triIso.hom ≫
                simplicialJoinBifunctor.map
                  (simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm k ×ₘ 𝟙 (Δ[0] : SSet.{v})) ×ₘ
                    SSet.yonedaEquiv.symm b) ≫ τ
            refine ⟨σMap, ?_, ?_, ?_⟩
            · dsimp only [σMap, triIso, rightConeDiagramEdge]
              rw [← Category.assoc, triIso_face_two, Category.assoc]
              congr 1
              rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
              exact congrArg (_ ≫ ·) hτ_inl
            · dsimp only [σMap, triIso, eMap]
              rw [← Category.assoc, triIso_face_zero, Category.assoc,
                ← Category.assoc (simplicialJoinBifunctor.map _), ← CategoryTheory.Functor.map_comp]
              congr 2
              congr 1
              refine Prod.ext ?_ (Category.id_comp _)
              exact (simplicialJoinInr_naturality _ _).trans (Category.id_comp _)
            · dsimp only [σMap, triIso]
              rw [← Category.assoc, triIso_face_one, Category.assoc,
                ← Category.assoc (simplicialJoinBifunctor.map _), ← CategoryTheory.Functor.map_comp]
              have hfac : simplicialJoinBifunctor.map
                  ((simplicialJoinInl Δ[0] Δ[0] ×ₘ 𝟙 Δ[0]) ≫
                    (simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm k ×ₘ 𝟙 Δ[0]) ×ₘ
                      SSet.yonedaEquiv.symm b)) =
                  simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm k ×ₘ SSet.yonedaEquiv.symm b) ≫
                    simplicialJoinBifunctor.map (i ×ₘ 𝟙 B) := by
                rw [← CategoryTheory.Functor.map_comp]
                exact congrArg simplicialJoinBifunctor.map
                  (Prod.ext (simplicialJoinInl_naturality _ _)
                    ((Category.id_comp _).trans (Category.comp_id _).symm))
              rw [hfac, Category.assoc, hτ_base, ← Category.assoc, SSet.yonedaEquiv_comp]
              exact ((simplicialUndercategoryHomEquiv p B v).val.app (op ⦋1⦌) _).property
  let τS : simplicialJoin (simplicialRightCone K) B ⟶ (S : SSet.{v}) :=
    Subcomplex.lift τ (by
      rintro ⟨d⟩ _ ⟨x, rfl⟩
      induction d using SimplexCategory.rec with | _ m =>
      exact hτ_mem x)
  have hτS_ι : τS ≫ S.ι = τ := Subcomplex.lift_ι τ _
  have hτS_inl : simplicialJoinInl (simplicialRightCone K) B ≫ τS = q := by
    apply (cancel_mono S.ι).1
    rw [Category.assoc, hτS_ι, hτ_inl]
  let lS : B ⟶ simplicialUndercategory q :=
    (simplicialUndercategoryHomEquiv q B).symm ⟨τS, hτS_inl⟩
  have hlS_post : lS ≫ postQ = lC.l := by
    apply (simplicialUndercategoryHomEquiv (q ≫ S.ι) B).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_postcomp, Equiv.apply_symm_apply]
    exact hτS_ι
  have hMonoQ : Mono postQ := by
    constructor
    intro Z g₁ g₂ h
    apply (simplicialUndercategoryHomEquiv q Z).injective
    apply Subtype.ext
    apply (cancel_mono S.ι).1
    have h' := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv (q ≫ S.ι) Z k).val) h
    rwa [simplicialUndercategoryHomEquiv_postcomp q S.ι g₁,
      simplicialUndercategoryHomEquiv_postcomp q S.ι g₂] at h'
  have hMonoP : Mono postP := by
    constructor
    intro Z g₁ g₂ h
    apply (simplicialUndercategoryHomEquiv p Z).injective
    apply Subtype.ext
    apply (cancel_mono S.ι).1
    have h' := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv (p ≫ S.ι) Z k).val) h
    rwa [simplicialUndercategoryHomEquiv_postcomp p S.ι g₁,
      simplicialUndercategoryHomEquiv_postcomp p S.ι g₂] at h'
  refine ⟨⟨lS, ?_, ?_⟩⟩
  · apply (cancel_mono postQ).1
    rw [Category.assoc, hlS_post, lC.fac_left]
  · apply (cancel_mono postP).1
    calc
      (lS ≫ rS) ≫ postP = lS ≫ (rS ≫ postP) := Category.assoc lS rS postP
      _ = lS ≫ (postQ ≫ rC) := congrArg (lS ≫ ·) hNat.symm
      _ = (lS ≫ postQ) ≫ rC := (Category.assoc lS postQ rC).symm
      _ = lC.l ≫ rC := congrArg (· ≫ rC) hlS_post
      _ = v ≫ postP := lC.fac_right

private theorem yonedaEquiv_op_simplex {C : SSet.{v}} {n : ℕ} (e : (Δ[n] : SSet.{v}) ⟶ C.op) :
    SSet.yonedaEquiv ((stdSimplex.opIso ⦋n⦌).inv ≫ opFunctor.map e ≫
      (opFunctorCompOpFunctorIso.app C).hom) = SSet.opObjEquiv (SSet.yonedaEquiv e) := by
  rw [SSet.yonedaEquiv_comp]
  change SSet.opObjEquiv (e.app (op ⦋n⦌) (SSet.opObjEquiv
    ((stdSimplex.opIso ⦋n⦌).inv.app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))))) =
    SSet.opObjEquiv (e.app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)))
  congr 2
  have h : (stdSimplex.opIso ⦋n⦌).hom.app (op ⦋n⦌)
      (SSet.opObjEquiv.symm (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) =
      stdSimplex.objEquiv.symm (𝟙 ⦋n⦌) := by
    apply stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    change SimplexCategory.rev.map (𝟙 ⦋n⦌) = 𝟙 ⦋n⦌
    exact SimplexCategory.rev.map_id ⦋n⦌
  have hinv := ConcreteCategory.congr_hom (congr_app (stdSimplex.opIso ⦋n⦌).hom_inv_id (op ⦋n⦌))
    (SSet.opObjEquiv.symm (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)))
  change (stdSimplex.opIso ⦋n⦌).inv.app (op ⦋n⦌)
    ((stdSimplex.opIso ⦋n⦌).hom.app (op ⦋n⦌)
      (SSet.opObjEquiv.symm (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)))) =
    SSet.opObjEquiv.symm (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) at hinv
  rw [h] at hinv
  rw [hinv, Equiv.apply_symm_apply]

private theorem simplicialRightConePoint_comp_leftConeOpIso_inv (K : SSet.{v}) :
    simplicialRightConePoint.app K.op ≫ (simplicialLeftConeOpIso K).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialLeftConePoint.app K) := by
  rw [Iso.comp_inv_eq]
  have h1 : opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{v}) K) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{v}) K).hom =
      LeanFormalizations.Quasicategories.simplicialJoinInr K.op (Δ[0] : SSet.{v}).op :=
    LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl (Δ[0] : SSet.{v}) K
  calc
    simplicialRightConePoint.app K.op
        = (stdSimplex.opIso ⦋0⦌).inv ≫ (stdSimplex.opIso ⦋0⦌).hom ≫
            simplicialJoinInr K.op (Δ[0] : SSet.{v}) := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]; rfl
    _ = (stdSimplex.opIso ⦋0⦌).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinInr K.op (Δ[0] : SSet.{v}).op ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom) := by
          rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]; rfl
    _ = (stdSimplex.opIso ⦋0⦌).inv ≫
          (opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{v}) K) ≫
            (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{v}) K).hom) ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom) := by
          rw [h1]
    _ = ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialLeftConePoint.app K)) ≫
          (simplicialLeftConeOpIso K).hom := by
          simp only [simplicialLeftConeOpIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
            Category.assoc]; rfl

private theorem opIso_zero_inv_double :
    (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.opIso ⦋0⦌).inv =
      (opFunctorCompOpFunctorIso.app (Δ[0] : SSet.{v})).inv := by
  apply (cancel_mono (opFunctorCompOpFunctorIso.app (Δ[0] : SSet.{v})).hom).1
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **Subcategory Limit Detection.** Dual of `isColimitDiagram_of_subcomplex_edgeDetection`:
for a vertex-edge-determined subcomplex `S ⊆ C`, a left cone `q` in `S` whose image in `C`
is a limit diagram is a limit diagram in `S` whenever an edge into the cone vertex lies in `S`
as soon as all its composites with the cone edges do. -/
theorem isLimitDiagram_of_subcomplex_edgeDetection {K C : SSet.{v}} {S : C.Subcomplex}
    (hS : IsVertexEdgeDetermined S) (q : simplicialLeftCone K ⟶ S)
    (hLim : IsLimitDiagram (q ≫ S.ι))
    (hDetect : ∀ (z : S _⦋0⦌) (e : (Δ[1] : SSet.{v}) ⟶ C),
      stdSimplex.δ (1 : Fin 2) ≫ e = SSet.yonedaEquiv.symm (S.ι.app (op ⦋0⦌) z) →
      stdSimplex.δ (0 : Fin 2) ≫ e = simplicialLeftConePoint.app K ≫ q ≫ S.ι →
      (∀ k : K _⦋0⦌, ∃ σ : (Δ[2] : SSet.{v}) ⟶ C,
        stdSimplex.δ (2 : Fin 3) ≫ σ = e ∧
        stdSimplex.δ (0 : Fin 3) ≫ σ = leftConeEdge (q ≫ S.ι) k ∧
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ) ∈ S.obj (op ⦋1⦌)) →
      SSet.yonedaEquiv e ∈ S.obj (op ⦋1⦌)) :
    IsLimitDiagram q := by
  apply (isLimitDiagram_iff_isColimitDiagram_opposite q).2
  let qOp : simplicialRightCone K.op ⟶ (S.op : SSet.{v}) := oppositeLimitConeDiagram q
  have hOpLim : IsColimitDiagram (qOp ≫ S.op.ι) := by
    have hEq : qOp ≫ S.op.ι = oppositeLimitConeDiagram (q ≫ S.ι) := by
      simp only [qOp, oppositeLimitConeDiagram, CategoryTheory.Functor.map_comp, Category.assoc]
      rfl
    rw [hEq]
    exact (isLimitDiagram_iff_isColimitDiagram_opposite (q ≫ S.ι)).1 hLim
  change IsColimitDiagram qOp
  apply isColimitDiagram_of_subcomplex_edgeDetection (isVertexEdgeDetermined_op hS) qOp hOpLim
  intro y e he₁ he₀ hComp
  let z : S _⦋0⦌ := SSet.opObjEquiv y
  let e' : (Δ[1] : SSet.{v}) ⟶ C :=
    (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e ≫ (opFunctorCompOpFunctorIso.app C).hom
  change SSet.opObjEquiv (SSet.yonedaEquiv e) ∈ S.obj (op ⦋1⦌)
  rw [← yonedaEquiv_op_simplex e]
  apply hDetect z e'
  · dsimp only [e']
    have hrev : stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv =
        (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (0 : Fin 2)) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro t; fin_cases t; rfl
    rw [← Category.assoc, hrev, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, he₀]
    apply SSet.yonedaEquiv.injective
    have hY := yonedaEquiv_op_simplex (C := C)
      (SSet.yonedaEquiv.symm (S.op.ι.app (op ⦋0⦌) y))
    exact hY.trans (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)
  · dsimp only [e']
    have hrev : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv =
        (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2)) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro t; fin_cases t; rfl
    rw [← Category.assoc, hrev, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, he₁]
    have hpt : simplicialRightConePoint.app K.op ≫ qOp ≫ S.op.ι =
        (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialLeftConePoint.app K ≫ q ≫ S.ι) := by
      have hEq : qOp ≫ S.op.ι = oppositeLimitConeDiagram (q ≫ S.ι) := by
        simp only [qOp, oppositeLimitConeDiagram, CategoryTheory.Functor.map_comp, Category.assoc]
        rfl
      rw [hEq, oppositeLimitConeDiagram, ← Category.assoc,
        simplicialRightConePoint_comp_leftConeOpIso_inv, Category.assoc,
        ← CategoryTheory.Functor.map_comp]
    rw [hpt, CategoryTheory.Functor.map_comp, Category.assoc, ← Category.assoc,
      opIso_zero_inv_double]
    exact opFunctor_double_naturality (simplicialLeftConePoint.app K ≫ q ≫ S.ι)
  · intro k
    obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := hComp (SSet.opObjEquiv.symm k)
    let σ' : (Δ[2] : SSet.{v}) ⟶ C :=
      (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map σ ≫ (opFunctorCompOpFunctorIso.app C).hom
    refine ⟨σ', ?_, ?_, ?_⟩
    · dsimp only [σ', e']
      have hrev : stdSimplex.δ (2 : Fin 3) ≫ (stdSimplex.opIso ⦋2⦌).inv =
          (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ (0 : Fin 3)) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t <;> rfl
      rw [← Category.assoc, hrev, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, hσ₀]
    · dsimp only [σ', leftConeEdge]
      have hrev : stdSimplex.δ (0 : Fin 3) ≫ (stdSimplex.opIso ⦋2⦌).inv =
          (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ (2 : Fin 3)) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t <;> rfl
      rw [← Category.assoc, hrev, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, hσ₂]
      have hEq : qOp ≫ S.op.ι = oppositeLimitConeDiagram (q ≫ S.ι) := by
        simp only [qOp, oppositeLimitConeDiagram, CategoryTheory.Functor.map_comp, Category.assoc]
        rfl
      rw [hEq, rightConeDiagramEdge, oppositeLimitConeDiagram]
      let rawEdge : (Δ[1] : SSet.{v}) ⟶ simplicialLeftCone K :=
        (stdSimplex.opIso ⦋1⦌).inv ≫
          opFunctor.map ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm k) ×ₘ 𝟙 Δ[0]) ≫
            (simplicialLeftConeOpIso K).inv) ≫
          (opFunctorCompOpFunctorIso.app (simplicialLeftCone K)).hom
      have hraw : rawEdge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ SSet.yonedaEquiv.symm k) := by
        apply eq_leftConeCrossEdge
        · dsimp only [rawEdge]
          have hrev1 : stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv =
              (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (0 : Fin 2)) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
          have hin : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
              simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm k) ×ₘ 𝟙 Δ[0]) ≫
              (simplicialLeftConeOpIso K).inv =
              (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialLeftConePoint.app K) := by
            calc
              _ = (stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv) ≫
                    simplicialJoinBifunctor.map
                      (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm k) ×ₘ 𝟙 Δ[0]) ≫
                    (simplicialLeftConeOpIso K).inv := by
                  simp only [Category.assoc]
              _ = (simplicialJoinInr Δ[0] Δ[0] ≫
                    simplicialJoinBifunctor.map
                      (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm k) ×ₘ 𝟙 Δ[0])) ≫
                    (simplicialLeftConeOpIso K).inv := by
                  rw [stdSimplex_δ_zero_joinStdIso_inv, Category.assoc]
              _ = simplicialRightConePoint.app K.op ≫ (simplicialLeftConeOpIso K).inv := by
                  rw [simplicialJoinInr_naturality, Category.id_comp]; rfl
              _ = _ := simplicialRightConePoint_comp_leftConeOpIso_inv K
          rw [← Category.assoc, hrev1, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
            hin, CategoryTheory.Functor.map_comp, Category.assoc, ← Category.assoc,
            opIso_zero_inv_double]
          have hn : simplicialLeftConePoint.app K ≫
              (opFunctorCompOpFunctorIso.app (simplicialLeftCone K)).inv =
              (opFunctorCompOpFunctorIso.app (Δ[0] : SSet.{v})).inv ≫
                opFunctor.map (opFunctor.map (simplicialLeftConePoint.app K)) :=
            (opFunctorCompOpFunctorIso.{v}).inv.naturality (simplicialLeftConePoint.app K)
          rw [← Category.assoc, ← hn, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        · dsimp only [rawEdge]
          have hrev0 : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv =
              (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2)) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
          have hin : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
              simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm k) ×ₘ 𝟙 Δ[0]) ≫
              (simplicialLeftConeOpIso K).inv =
              SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm k) ≫
                opFunctor.map (simplicialLeftConeDiagram.app K) := by
            calc
              _ = (stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv) ≫
                    simplicialJoinBifunctor.map
                      (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm k) ×ₘ 𝟙 Δ[0]) ≫
                    (simplicialLeftConeOpIso K).inv := by
                  simp only [Category.assoc]
              _ = (simplicialJoinInl Δ[0] Δ[0] ≫
                    simplicialJoinBifunctor.map
                      (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm k) ×ₘ 𝟙 Δ[0])) ≫
                    (simplicialLeftConeOpIso K).inv := by
                  rw [stdSimplex_δ_one_joinStdIso_inv, Category.assoc]
              _ = SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm k) ≫
                    (simplicialRightConeDiagram.app K.op ≫ (simplicialLeftConeOpIso K).inv) := by
                  rw [simplicialJoinInl_naturality, Category.assoc]; rfl
              _ = _ := congrArg (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm k) ≫ ·)
                    (simplicialLeftConeOpIso_inv_diagram K)
          rw [← Category.assoc, hrev0, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
            hin, CategoryTheory.Functor.map_comp, Category.assoc]
          have hk : (stdSimplex.opIso ⦋0⦌).inv ≫
              opFunctor.map (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm k)) =
              (opFunctorCompOpFunctorIso.app (Δ[0] : SSet.{v})).inv ≫
                opFunctor.map (opFunctor.map (SSet.yonedaEquiv.symm k)) := by
            apply (cancel_mono (opFunctorCompOpFunctorIso.app K).hom).1
            rw [Category.assoc, Category.assoc]
            rw [opFunctor_double_naturality (SSet.yonedaEquiv.symm k)]
            apply SSet.yonedaEquiv.injective
            have hY := yonedaEquiv_op_simplex (C := K)
              (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm k))
            exact hY.trans (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact (Equiv.apply_symm_apply _ _).symm)
          rw [← Category.assoc, hk, Category.assoc, ← Category.assoc (opFunctor.map _),
            ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
          exact opFunctor_double_naturality (SSet.yonedaEquiv.symm k ≫ simplicialLeftConeDiagram.app K)
      have hStep : opFunctor.map (opFunctor.map (q ≫ S.ι)) ≫ (opFunctorCompOpFunctorIso.app C).hom =
          (opFunctorCompOpFunctorIso.app (simplicialLeftCone K)).hom ≫ (q ≫ S.ι) :=
        (opFunctorCompOpFunctorIso.{v}).hom.naturality (q ≫ S.ι)
      calc
        ((stdSimplex.opIso ⦋1⦌).inv ≫
            opFunctor.map ((simplicialJoinStdIso 0 0).inv ≫
              simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm k) ×ₘ 𝟙 Δ[0]) ≫
              (simplicialLeftConeOpIso K).inv ≫ opFunctor.map (q ≫ S.ι))) ≫
            (opFunctorCompOpFunctorIso.app C).hom
            = (stdSimplex.opIso ⦋1⦌).inv ≫
                opFunctor.map ((simplicialJoinStdIso 0 0).inv ≫
                  simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm k) ×ₘ 𝟙 Δ[0]) ≫
                  (simplicialLeftConeOpIso K).inv) ≫
                (opFunctor.map (opFunctor.map (q ≫ S.ι)) ≫
                  (opFunctorCompOpFunctorIso.app C).hom) := by
              simp only [CategoryTheory.Functor.map_comp, Category.assoc]
        _ = rawEdge ≫ q ≫ S.ι := by
              rw [hStep]
              dsimp only [rawEdge]
              simp only [Category.assoc]
        _ = _ := by rw [hraw, Category.assoc]
    · dsimp only [σ']
      have hrev : stdSimplex.δ (1 : Fin 3) ≫ (stdSimplex.opIso ⦋2⦌).inv =
          (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 3)) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t <;> rfl
      rw [← Category.assoc, hrev, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc]
      have hY : SSet.yonedaEquiv ((stdSimplex.opIso ⦋1⦌).inv ≫
          opFunctor.map (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫
          (opFunctorCompOpFunctorIso.app C).hom) =
          SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) :=
        yonedaEquiv_op_simplex (C := C) (stdSimplex.δ (1 : Fin 3) ≫ σ)
      exact hY.symm ▸ hσ₁

end SubcategoryLimits

end

end HigherToposTheory
