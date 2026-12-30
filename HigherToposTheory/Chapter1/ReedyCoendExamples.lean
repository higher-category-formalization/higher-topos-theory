module

public import HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
public import HigherToposTheory.Chapter1.BisimplicialReedyInjective
public import HigherToposTheory.Chapter1.CosimplicialSimplexReedy
public import HigherToposTheory.Chapter1.EnrichedModelCategories
public import HigherToposTheory.Chapter1.LeftQuillenBifunctors
public import HigherToposTheory.Chapter1.ReedyCoendQuillenBifunctor
public import HigherToposTheory.Chapter1.ReedyModelStructure
public import HigherToposTheory.Chapter1.SimplicialHomotopyColimitRealization
public import Mathlib.CategoryTheory.Limits.Shapes.End

import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Limits.Opposites

/-!
# Coend left Quillen bifunctors and geometric realization on simplicial objects

This module formalizes:
- [HTT Example A.2.9.28](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=867) (April 9, 2017,
  printed p. 849): for any simplicial model category `A` with small limits and colimits, the coend
  `∫_Δ : Fun(Δ, A) × Fun(Δᵒᵖ, Set_Δ) → A` is a left Quillen bifunctor with respect to the Reedy
  model structures; fixing a Reedy cofibrant cosimplicial object `X•` yields a left Quillen
  functor from bisimplicial sets (with the Reedy = injective model structure of Example A.2.9.21)
  to `A`.
- [HTT Example A.2.9.29](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=867) (April 9, 2017,
  printed p. 849): for any simplicial model category `A` with small limits and colimits, the coend
  `∫_{Δᵒᵖ} : Fun(Δᵒᵖ, A) × Fun(Δ, Set_Δ) → A` is a left Quillen bifunctor with respect to the
  Reedy model structures; `Δ• → 1` is a Reedy cofibrant replacement; `X• ↦ ∫_{Δᵒᵖ} (X•, 1)` is
  naturally isomorphic to `colim X•`, which is left Quillen for the projective model structure
  but not for the Reedy model structure (witnessed explicitly on `A = Set_Δ`); and geometric
  realization `|X•| = ∫_{Δᵒᵖ} (X•, Δ•)` is a left Quillen functor for the Reedy model structure.

## Reuse and consolidation

All Reedy model structures and coend bifunctors reuse the mounted general providers
`ReedyCategory.reedyModelCategory` (`ReedyModelStructure.lean`) and
`ReedyCategory.coendBifunctor` / `ReedyCategory.pushoutProductModelAxiom_coendBifunctor`
(`ReedyCoendQuillenBifunctor.lean`).

Following the small-colimit consolidation route proposed by `Yonoha` in
`https://github.com/higher-category-formalization/higher-topos-theory/pull/1690#issuecomment-8023306491`,
lifting the two parametrized adjunctions `a : B ⊣₂ G` and `b : B.flip ⊣₂ H` directly onto the
mounted `ReedyCategory.coendBifunctor` supplies both full `PreservesColimits` fields of
`IsLeftQuillenBifunctor`, while `ReedyCategory.pushoutProductModelAxiom_coendBifunctor` supplies
the pushout-product axiom at `{0, 0}` without requiring large colimits in `A` or `E`.
We also provide the cowedge-leg-preserving comparison `coendBifunctorIsoWeightedCoend`
identifying `ReedyCategory.coendBifunctor` on `Δ` with
`SimplicialHomotopyColimitRealization.weightedCoendFunctor` (HTT Corollary A.2.9.30).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra MorphismProperty
open scoped Simplicial

namespace HigherToposTheory.ReedyCoendExamples

open ReedyCategory

noncomputable section

/-! ## Section 1: Small-colimit Reedy coend left Quillen bifunctor via parametrized adjunctions -/

section CoendBifunctor

variable {J : Type} [SmallCategory J]
variable {A : Type u₁} [Category.{v₁} A]
variable {E : Type u₂} [Category.{v₂} E]
variable {C : Type u₃} [Category.{v₃} C]

/-- The parametrized right adjoint to `ReedyCategory.coendBifunctor B` built from
`G : Aᵒᵖ ⥤ C ⥤ E`, sending `(op F, Y)` to `op j ↦ (G.obj (op (F.obj j))).obj Y`. -/
def coendRightAdjoint (G : Aᵒᵖ ⥤ C ⥤ E) : (J ⥤ A)ᵒᵖ ⥤ C ⥤ (Jᵒᵖ ⥤ E) where
  obj F :=
    { obj Y := F.unop.op ⋙ G.flip.obj Y
      map {Y₁ Y₂} g :=
        { app j := (G.obj (op (F.unop.obj j.unop))).map g
          naturality {j₁ j₂} u := ((G.map (F.unop.map u.unop).op).naturality g).symm }
      map_id Y := by ext j; simp
      map_comp g₁ g₂ := by ext j; simp }
  map {F₁ F₂} f :=
    { app Y :=
        { app j := (G.map (f.unop.app j.unop).op).app Y
          naturality {j₁ j₂} u := by
            dsimp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map,
              Functor.flip_obj_obj, Functor.flip_obj_map]
            rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← G.map_comp, ← G.map_comp,
              ← op_comp, ← op_comp, f.unop.naturality u.unop] }
      naturality {Y₁ Y₂} g := by
        ext j
        exact (G.map (f.unop.app j.unop).op).naturality g }
  map_id F := by ext Y j; simp
  map_comp f₁ f₂ := by ext Y j; simp

/-- The parametrized right adjoint to `(ReedyCategory.coendBifunctor B).flip` built from
`H : Eᵒᵖ ⥤ C ⥤ A`, sending `(op K, Y)` to `j ↦ (H.obj (op (K.obj (op j)))).obj Y`. -/
def coendFlipRightAdjoint (H : Eᵒᵖ ⥤ C ⥤ A) : (Jᵒᵖ ⥤ E)ᵒᵖ ⥤ C ⥤ (J ⥤ A) where
  obj K :=
    { obj Y :=
        { obj j := (H.obj (op (K.unop.obj (op j)))).obj Y
          map {j₁ j₂} u := (H.map (K.unop.map u.op).op).app Y
          map_id j := by simp
          map_comp u v := by
            rw [op_comp, Functor.map_comp, op_comp, Functor.map_comp, NatTrans.comp_app] }
      map {Y₁ Y₂} g :=
        { app j := (H.obj (op (K.unop.obj (op j)))).map g
          naturality {j₁ j₂} u := ((H.map (K.unop.map u.op).op).naturality g).symm }
      map_id Y := by ext j; simp
      map_comp g₁ g₂ := by ext j; simp }
  map {K₁ K₂} g :=
    { app Y :=
        { app j := (H.map (g.unop.app (op j)).op).app Y
          naturality {j₁ j₂} u := by
            dsimp only
            rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← H.map_comp, ← H.map_comp,
              ← op_comp, ← op_comp, g.unop.naturality u.op] }
      naturality {Y₁ Y₂} h := by
        ext j
        exact (H.map (g.unop.app (op j)).op).naturality h }
  map_id K := by ext Y j; simp
  map_comp g₁ g₂ := by ext Y j; simp

/-- A parametrized adjunction `a : B ⊣₂ G` lifts to a parametrized adjunction
`ReedyCategory.coendBifunctor B ⊣₂ coendRightAdjoint G`. -/
def coendParametrizedAdjunction [HasColimitsOfSize.{0, 0} C]
    {B : A ⥤ E ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ E} (a : B ⊣₂ G) :
    ReedyCategory.coendBifunctor (J := J) B ⊣₂ coendRightAdjoint (J := J) G :=
  ParametrizedAdjunction.mk'
    (fun F ↦ Adjunction.mkOfHomEquiv
      { homEquiv K Y :=
          { toFun φ :=
              { app j := (a.adj (F.obj j.unop)).homEquiv (K.obj j) Y
                  (coendBifunctor.ι B F K j.unop ≫ φ)
                naturality {j₁ j₂} u := by
                  dsimp only [coendRightAdjoint, Functor.comp_obj, Functor.comp_map,
                    Functor.op_obj, Functor.op_map, Functor.flip_obj_obj, Functor.flip_obj_map]
                  have h1 := ((a.adj (F.obj j₂.unop)).homEquiv_naturality_left
                    (K.map u) (coendBifunctor.ι B F K j₂.unop ≫ φ)).symm
                  have h2 := (a.homEquiv_naturality_one (F.map u.unop)
                    (coendBifunctor.ι B F K j₁.unop ≫ φ)).symm
                  have hcond := coend_condition B F K u.unop
                  rw [Quiver.Hom.op_unop] at hcond
                  have h3 : (B.obj (F.obj j₂.unop)).map (K.map u) ≫
                        coendBifunctor.ι B F K j₂.unop ≫ φ =
                      (B.map (F.map u.unop)).app (K.obj j₁) ≫
                        coendBifunctor.ι B F K j₁.unop ≫ φ := by
                    rw [← Category.assoc, ← Category.assoc, hcond]
                  exact h1.trans ((congrArg ((a.adj (F.obj j₂.unop)).homEquiv (K.obj j₁) Y) h3).trans
                    h2.symm) }
            invFun ψ :=
              coendBifunctor.desc B F K
                (fun j ↦ ((a.adj (F.obj j)).homEquiv _ _).symm (ψ.app (op j)))
                (fun j₁ j₂ u ↦ by
                  have h1 := ((a.adj (F.obj j₁)).homEquiv_naturality_left_symm
                    (K.map u.op) (ψ.app (op j₁))).symm
                  have h2 := (a.homEquiv_symm_naturality_one
                    (F.map u) (ψ.app (op j₂))).symm
                  have hnat := ψ.naturality u.op
                  dsimp only [coendRightAdjoint, Functor.comp_obj, Functor.comp_map,
                    Functor.op_obj, Functor.op_map, Functor.flip_obj_obj, Functor.flip_obj_map] at hnat
                  exact h1.trans ((congrArg ((a.adj (F.obj j₁)).homEquiv _ _).symm hnat).trans
                    h2.symm))
            left_inv φ := by
              apply coendBifunctor.hom_ext
              intro j
              rw [coendBifunctor.ι_desc]
              exact ((a.adj (F.obj j)).homEquiv _ _).symm_apply_apply _
            right_inv ψ := by
              apply NatTrans.ext
              funext j
              dsimp only
              rw [coendBifunctor.ι_desc]
              exact ((a.adj (F.obj j.unop)).homEquiv _ _).apply_symm_apply _ }
        homEquiv_naturality_left_symm {K₁ K₂ Y} g ψ := by
          apply coendBifunctor.hom_ext
          intro j
          dsimp only [Equiv.coe_fn_symm_mk]
          rw [coendBifunctor.ι_desc, coend_ι_mapRight_assoc, coendBifunctor.ι_desc]
          exact (a.adj (F.obj j)).homEquiv_naturality_left_symm _ _
        homEquiv_naturality_right {K Y₁ Y₂} φ g := by
          apply NatTrans.ext
          funext j
          change (a.adj (F.obj j.unop)).homEquiv _ _
              (coendBifunctor.ι B F K j.unop ≫ φ ≫ g) =
            (a.adj (F.obj j.unop)).homEquiv _ _ (coendBifunctor.ι B F K j.unop ≫ φ) ≫
              (G.obj (op (F.obj j.unop))).map g
          rw [← Category.assoc]
          exact (a.adj (F.obj j.unop)).homEquiv_naturality_right _ g })
    (fun {F₁ F₂} f K Y φ ↦ by
      rw [Adjunction.mkOfHomEquiv_homEquiv, Adjunction.mkOfHomEquiv_homEquiv]
      apply NatTrans.ext
      funext j
      change (a.adj (F₁.obj j.unop)).homEquiv _ _
          (coendBifunctor.ι B F₁ K j.unop ≫
            ((ReedyCategory.coendBifunctor B).map f).app K ≫ φ) =
        (a.adj (F₂.obj j.unop)).homEquiv _ _ (coendBifunctor.ι B F₂ K j.unop ≫ φ) ≫
          (G.map (f.app j.unop).op).app Y
      rw [coend_ι_mapLeft_assoc]
      exact a.homEquiv_naturality_one (f.app j.unop) (coendBifunctor.ι B F₂ K j.unop ≫ φ))

/-- A parametrized adjunction `b : B.flip ⊣₂ H` lifts to a parametrized adjunction
`(ReedyCategory.coendBifunctor B).flip ⊣₂ coendFlipRightAdjoint H`. -/
def coendFlipParametrizedAdjunction [HasColimitsOfSize.{0, 0} C]
    {B : A ⥤ E ⥤ C} {H : Eᵒᵖ ⥤ C ⥤ A} (b : B.flip ⊣₂ H) :
    (ReedyCategory.coendBifunctor (J := J) B).flip ⊣₂ coendFlipRightAdjoint (J := J) H :=
  ParametrizedAdjunction.mk'
    (fun K ↦ Adjunction.mkOfHomEquiv
      { homEquiv F Y :=
          { toFun φ :=
              { app j := (b.adj (K.obj (op j))).homEquiv (F.obj j) Y
                  (coendBifunctor.ι B F K j ≫ φ)
                naturality {j₁ j₂} u := by
                  dsimp only [coendFlipRightAdjoint]
                  have h1 := ((b.adj (K.obj (op j₂))).homEquiv_naturality_left
                    (F.map u) (coendBifunctor.ι B F K j₂ ≫ φ)).symm
                  have h2 := (b.homEquiv_naturality_one (K.map u.op)
                    (coendBifunctor.ι B F K j₁ ≫ φ)).symm
                  have hcond := coend_condition B F K u
                  have h3 : (B.flip.obj (K.obj (op j₂))).map (F.map u) ≫
                        coendBifunctor.ι B F K j₂ ≫ φ =
                      (B.flip.map (K.map u.op)).app (F.obj j₁) ≫
                        coendBifunctor.ι B F K j₁ ≫ φ := by
                    rw [← Category.assoc, ← Category.assoc]
                    exact congrArg (· ≫ φ) hcond.symm
                  exact h1.trans ((congrArg ((b.adj (K.obj (op j₂))).homEquiv (F.obj j₁) Y) h3).trans
                    h2.symm) }
            invFun ψ :=
              coendBifunctor.desc B F K
                (fun j ↦ ((b.adj (K.obj (op j))).homEquiv _ _).symm (ψ.app j))
                (fun j₁ j₂ u ↦ by
                  have h1 := ((b.adj (K.obj (op j₂))).homEquiv_naturality_left_symm
                    (F.map u) (ψ.app j₂)).symm
                  have h2 := (b.homEquiv_symm_naturality_one
                    (K.map u.op) (ψ.app j₁)).symm
                  have hnat := (ψ.naturality u).symm
                  dsimp only [coendFlipRightAdjoint] at hnat
                  exact h2.trans ((congrArg ((b.adj (K.obj (op j₂))).homEquiv _ _).symm hnat).trans
                    h1.symm))
            left_inv φ := by
              apply coendBifunctor.hom_ext
              intro j
              rw [coendBifunctor.ι_desc]
              exact ((b.adj (K.obj (op j))).homEquiv _ _).symm_apply_apply _
            right_inv ψ := by
              apply NatTrans.ext
              funext j
              dsimp only
              rw [coendBifunctor.ι_desc]
              exact ((b.adj (K.obj (op j))).homEquiv _ _).apply_symm_apply _ }
        homEquiv_naturality_left_symm {F₁ F₂ Y} f ψ := by
          apply coendBifunctor.hom_ext
          intro j
          dsimp only [Equiv.coe_fn_symm_mk, Functor.flip_obj_map]
          rw [coendBifunctor.ι_desc, coend_ι_mapLeft_assoc, coendBifunctor.ι_desc]
          exact (b.adj (K.obj (op j))).homEquiv_naturality_left_symm _ _
        homEquiv_naturality_right {F Y₁ Y₂} φ g := by
          apply NatTrans.ext
          funext j
          change (b.adj (K.obj (op j))).homEquiv _ _
              (coendBifunctor.ι B F K j ≫ φ ≫ g) =
            (b.adj (K.obj (op j))).homEquiv _ _ (coendBifunctor.ι B F K j ≫ φ) ≫
              (H.obj (op (K.obj (op j)))).map g
          rw [← Category.assoc]
          exact (b.adj (K.obj (op j))).homEquiv_naturality_right _ g })
    (fun {K₁ K₂} g F Y φ ↦ by
      rw [Adjunction.mkOfHomEquiv_homEquiv, Adjunction.mkOfHomEquiv_homEquiv]
      apply NatTrans.ext
      funext j
      change (b.adj (K₁.obj (op j))).homEquiv _ _
          (coendBifunctor.ι B F K₁ j ≫
            ((ReedyCategory.coendBifunctor B).obj F).map g ≫ φ) =
        (b.adj (K₂.obj (op j))).homEquiv _ _ (coendBifunctor.ι B F K₂ j ≫ φ) ≫
          (H.map (g.app (op j)).op).app Y
      rw [coend_ι_mapRight_assoc]
      exact b.homEquiv_naturality_one (g.app (op j)) (coendBifunctor.ι B F K₂ j ≫ φ))

/-- **Small-colimit Reedy Coend Left Quillen Bifunctor Theorem**:
for any small Reedy category `R : ReedyCategory J` with trivial distinguished endomorphisms
(`hEndo : R.HasTrivialEndomorphisms`) and any left Quillen bifunctor `B : A ⥤ E ⥤ C` admitting
both parametrized right adjoints `a : B ⊣₂ G` and `b : B.flip ⊣₂ H`, the mounted coend bifunctor
`ReedyCategory.coendBifunctor B : (J ⥤ A) ⥤ (Jᵒᵖ ⥤ E) ⥤ C` is a left Quillen bifunctor for the
mounted Reedy model structures `reedyModelCategory R A hEndo` and
`reedyModelCategory R.op E hEndo.op`, requiring only small (`{0, 0}`) limits and colimits. -/
theorem isLeftQuillenBifunctor_coendBifunctor (R : ReedyCategory J)
    (hEndo : R.HasTrivialEndomorphisms)
    [ModelCategory A] [ModelCategory E] [ModelCategory C]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    [HasLimitsOfSize.{0, 0} E] [HasColimitsOfSize.{0, 0} E]
    [HasColimitsOfSize.{0, 0} C]
    {B : A ⥤ E ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ E} {H : Eᵒᵖ ⥤ C ⥤ A}
    (a : B ⊣₂ G) (b : B.flip ⊣₂ H) (hB : IsLeftQuillenBifunctor B) :
    letI : CategoryWithCofibrations (J ⥤ A) := reedyCategoryWithCofibrations R A
    letI : CategoryWithFibrations (J ⥤ A) := reedyCategoryWithFibrations R A
    letI : CategoryWithWeakEquivalences (J ⥤ A) := reedyCategoryWithWeakEquivalences J A
    letI : ModelCategory (J ⥤ A) := reedyModelCategory R A hEndo
    letI : CategoryWithCofibrations (Jᵒᵖ ⥤ E) := reedyCategoryWithCofibrations R.op E
    letI : CategoryWithFibrations (Jᵒᵖ ⥤ E) := reedyCategoryWithFibrations R.op E
    letI : CategoryWithWeakEquivalences (Jᵒᵖ ⥤ E) := reedyCategoryWithWeakEquivalences Jᵒᵖ E
    letI : ModelCategory (Jᵒᵖ ⥤ E) := reedyModelCategory R.op E hEndo.op
    IsLeftQuillenBifunctor (ReedyCategory.coendBifunctor (J := J) B) := by
  have : ∀ x : A, PreservesColimits (B.obj x) := hB.1
  have : ∀ y : E, PreservesColimits (B.flip.obj y) := hB.2.1
  have : ∀ x : A, PreservesColimitsOfSize.{0, 0} (B.obj x) :=
    fun x ↦ preservesSmallestColimits_of_preservesColimits (B.obj x)
  have : ∀ y : E, PreservesColimitsOfSize.{0, 0} (B.flip.obj y) :=
    fun y ↦ preservesSmallestColimits_of_preservesColimits (B.flip.obj y)
  refine ⟨fun F ↦ ((coendParametrizedAdjunction (J := J) a).adj F).leftAdjoint_preservesColimits,
    fun K ↦ ((coendFlipParametrizedAdjunction (J := J) b).adj K).leftAdjoint_preservesColimits,
    pushoutProductModelAxiom_coendBifunctor R hEndo B hB.2.2⟩

/-- Uncurried (HTT Definition A.3.1.1) form of `isLeftQuillenBifunctor_coendBifunctor`. -/
theorem isLeftQuillenProductBifunctor_coendBifunctor (R : ReedyCategory J)
    (hEndo : R.HasTrivialEndomorphisms)
    [ModelCategory A] [ModelCategory E] [ModelCategory C]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    [HasLimitsOfSize.{0, 0} E] [HasColimitsOfSize.{0, 0} E]
    [HasColimitsOfSize.{0, 0} C]
    {B : A ⥤ E ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ E} {H : Eᵒᵖ ⥤ C ⥤ A}
    (a : B ⊣₂ G) (b : B.flip ⊣₂ H) (hB : IsLeftQuillenBifunctor B) :
    letI : CategoryWithCofibrations (J ⥤ A) := reedyCategoryWithCofibrations R A
    letI : CategoryWithFibrations (J ⥤ A) := reedyCategoryWithFibrations R A
    letI : CategoryWithWeakEquivalences (J ⥤ A) := reedyCategoryWithWeakEquivalences J A
    letI : ModelCategory (J ⥤ A) := reedyModelCategory R A hEndo
    letI : CategoryWithCofibrations (Jᵒᵖ ⥤ E) := reedyCategoryWithCofibrations R.op E
    letI : CategoryWithFibrations (Jᵒᵖ ⥤ E) := reedyCategoryWithFibrations R.op E
    letI : CategoryWithWeakEquivalences (Jᵒᵖ ⥤ E) := reedyCategoryWithWeakEquivalences Jᵒᵖ E
    letI : ModelCategory (Jᵒᵖ ⥤ E) := reedyModelCategory R.op E hEndo.op
    IsLeftQuillenProductBifunctor.{v₃}
      (Functor.uncurry.obj (ReedyCategory.coendBifunctor (J := J) B)) := by
  let : CategoryWithCofibrations (J ⥤ A) := reedyCategoryWithCofibrations R A
  let : CategoryWithFibrations (J ⥤ A) := reedyCategoryWithFibrations R A
  let : CategoryWithWeakEquivalences (J ⥤ A) := reedyCategoryWithWeakEquivalences J A
  let : ModelCategory (J ⥤ A) := reedyModelCategory R A hEndo
  let : CategoryWithCofibrations (Jᵒᵖ ⥤ E) := reedyCategoryWithCofibrations R.op E
  let : CategoryWithFibrations (Jᵒᵖ ⥤ E) := reedyCategoryWithFibrations R.op E
  let : CategoryWithWeakEquivalences (Jᵒᵖ ⥤ E) := reedyCategoryWithWeakEquivalences Jᵒᵖ E
  let : ModelCategory (Jᵒᵖ ⥤ E) := reedyModelCategory R.op E hEndo.op
  exact (isLeftQuillenBifunctor_iff_uncurry _).1
    (isLeftQuillenBifunctor_coendBifunctor R hEndo a b hB)

end CoendBifunctor

/-! ## Section 2: HTT Example A.2.9.28

Let `A` be a simplicial model category (with small limits and colimits). The coend
`∫_Δ : Fun(Δ, A) × Fun(Δᵒᵖ, Set_Δ) → A` is a left Quillen bifunctor with respect to the Reedy
model structures. In particular, fixing a Reedy cofibrant cosimplicial object `X• ∈ Fun(Δ, A)`
determines a left Quillen functor from bisimplicial sets (with the Reedy = injective model
structure of HTT Example A.2.9.21) to `A`.
-/

section ExampleA2928

open SSet

universe s

variable {A : Type u₁} [Category.{v₁} A] [EnrichedOrdinaryCategory SSet.{s} A]

/-- The cosimplicial × bisimplicial coend bifunctor
`∫_Δ : (SimplexCategory ⥤ A) ⥤ (SimplexCategoryᵒᵖ ⥤ SSet.{s}) ⥤ A`
associated to enriched tensors `T : EnrichedTensors SSet.{s} A`, defined directly via the mounted
`ReedyCategory.coendBifunctor`. -/
def cosimplicialCoendBifunctor [HasColimitsOfSize.{0, 0} A] (T : EnrichedTensors SSet.{s} A) :
    (SimplexCategory ⥤ A) ⥤ (SimplexCategoryᵒᵖ ⥤ SSet.{s}) ⥤ A :=
  ReedyCategory.coendBifunctor (J := SimplexCategory) T.tensorBifunctor

/-- The right adjoint `Y ↦ (op [n] ↦ Map_A(Xⁿ, Y))` to `K ↦ ∫_Δ (X•, K)`. -/
def cosimplicialSingular (X : SimplexCategory ⥤ A) :
    A ⥤ (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
  (coendRightAdjoint (J := SimplexCategory) (eHomFunctor SSet.{s} A)).obj (op X)

/-- The adjunction `∫_Δ (X•, -) ⊣ (Y ↦ Map_A(X•, Y))` for any cosimplicial object `X•`. -/
def cosimplicialCoendAdjunction [HasColimitsOfSize.{0, 0} A] (T : EnrichedTensors SSet.{s} A)
    (X : SimplexCategory ⥤ A) :
    (cosimplicialCoendBifunctor T).obj X ⊣ cosimplicialSingular X :=
  (coendParametrizedAdjunction (J := SimplexCategory) T.tensorHomAdjunction).adj X

/-- **Comparison with HTT Example A.2.9.21**: on bisimplicial sets `SimplexCategoryᵒᵖ ⥤ SSet.{s}`,
the mounted Reedy model structure `reedyModelCategory simplexReedyCategory.op SSet.{s}` (for
Kan–Quillen on `SSet.{s}`) coincides with the injective model structure (same cofibrations,
fibrations, and weak equivalences). -/
theorem bisimplicialReedyModelCategory_eq_injective :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{s}
    letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithFibrations simplexReedyCategory.op SSet.{s}
    letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{s}
    letI : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyModelCategory simplexReedyCategory.op SSet.{s}
        simplexReedyCategory_hasTrivialEndomorphisms.op
    cofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) =
        injectiveCofibrations SimplexCategoryᵒᵖ SSet.{s} ∧
      fibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) =
        injectiveFibrations SimplexCategoryᵒᵖ SSet.{s} ∧
      weakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{s}) =
        diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{s} := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{s}
  let : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyCategoryWithFibrations simplexReedyCategory.op SSet.{s}
  let : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{s}
  let M₀ : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyModelCategory simplexReedyCategory.op SSet.{s}
      simplexReedyCategory_hasTrivialEndomorphisms.op
  have hc : cofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) =
      injectiveCofibrations SimplexCategoryᵒᵖ SSet.{s} := by
    ext X Y f
    change reedyCofibrations simplexReedyCategory.op SSet.{s} f ↔ _
    rw [BisimplicialReedy.injectiveCofibrations_iff_mono,
      BisimplicialReedy.mono_iff_literalRelativeLatching_mono]
    constructor
    · intro h n
      exact (SSet.modelCategoryQuillen.cofibration_iff _).1 ((cofibration_iff _).2 (h (op ⦋n⦌)))
    · intro h j
      exact (cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 (h j.unop.len))
  have hw : weakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{s}) =
      diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{s} := rfl
  have hf : fibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) =
      injectiveFibrations SimplexCategoryᵒᵖ SSet.{s} := by
    have hrlp1 : (@trivialCofibrations _ _ M₀.categoryWithCofibrations
          M₀.categoryWithWeakEquivalences).rlp =
        @fibrations _ _ M₀.categoryWithFibrations := by
      let := M₀
      exact trivialCofibrations_rlp (SimplexCategoryᵒᵖ ⥤ SSet.{s})
    obtain ⟨M, hcM, hfM, hwM, _, _⟩ := BisimplicialReedy.exists_bisimplicialReedyInjectiveModel.{s}
    have htc : @trivialCofibrations _ _ M₀.categoryWithCofibrations
          M₀.categoryWithWeakEquivalences =
        @trivialCofibrations _ _ M.categoryWithCofibrations M.categoryWithWeakEquivalences := by
      ext X Y f
      have hcf := congrArg (fun P : MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{s}) ↦ P f) hc
      have hwf := congrArg (fun P : MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{s}) ↦ P f) hw
      have hcMf := congrArg (fun P : MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{s}) ↦ P f) hcM
      have hwMf := congrArg (fun P : MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{s}) ↦ P f) hwM
      exact and_congr (iff_of_eq (hcf.trans hcMf.symm)) (iff_of_eq (hwf.trans hwMf.symm))
    have hrlp2 : (@trivialCofibrations _ _ M.categoryWithCofibrations M.categoryWithWeakEquivalences).rlp =
        @fibrations _ _ M.categoryWithFibrations := by
      let : CategoryWithCofibrations (SimplicialObject SSet.{s}) := M.categoryWithCofibrations
      let : CategoryWithFibrations (SimplicialObject SSet.{s}) := M.categoryWithFibrations
      let : CategoryWithWeakEquivalences (SimplicialObject SSet.{s}) :=
        M.categoryWithWeakEquivalences
      let : ModelCategory (SimplicialObject SSet.{s}) := M
      exact trivialCofibrations_rlp (SimplicialObject SSet.{s})
    exact hrlp1.symm.trans ((congrArg MorphismProperty.rlp htc).trans (hrlp2.trans hfM))
  exact ⟨hc, hf, hw⟩

/-- **HTT Example A.2.9.28 (Part 1)**: For any simplicial model category `A` (formulated via
`IsEnrichedModelCategory SSet.{s} A`, equivalent to `IsSimplicialModelCategory.{s} A`) with small
limits and colimits, the coend bifunctor
`∫_Δ : (SimplexCategory ⥤ A) ⥤ (SimplexCategoryᵒᵖ ⥤ SSet.{s}) ⥤ A` is a left Quillen bifunctor
for the mounted Reedy model structures. -/
theorem isLeftQuillenBifunctor_cosimplicialCoend [ModelCategory A]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    (hA : letI := kanQuillenModelCategory.{s}; haveI := kanQuillen_isMonoidalModelCategory.{s};
      IsEnrichedModelCategory SSet.{s} A)
    (T : EnrichedTensors SSet.{s} A) :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI : CategoryWithCofibrations (SimplexCategory ⥤ A) :=
      reedyCategoryWithCofibrations simplexReedyCategory A
    letI : CategoryWithFibrations (SimplexCategory ⥤ A) :=
      reedyCategoryWithFibrations simplexReedyCategory A
    letI : CategoryWithWeakEquivalences (SimplexCategory ⥤ A) :=
      reedyCategoryWithWeakEquivalences SimplexCategory A
    letI : ModelCategory (SimplexCategory ⥤ A) :=
      reedyModelCategory simplexReedyCategory A simplexReedyCategory_hasTrivialEndomorphisms
    letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{s}
    letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithFibrations simplexReedyCategory.op SSet.{s}
    letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{s}
    letI : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyModelCategory simplexReedyCategory.op SSet.{s}
        simplexReedyCategory_hasTrivialEndomorphisms.op
    IsLeftQuillenBifunctor (cosimplicialCoendBifunctor T) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : IsMonoidalModelCategory SSet.{s} := kanQuillen_isMonoidalModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  obtain ⟨R⟩ := hA.cotensored
  exact isLeftQuillenBifunctor_coendBifunctor simplexReedyCategory
    simplexReedyCategory_hasTrivialEndomorphisms
    T.tensorHomAdjunction (R.tensorCotensorBifunctorAdjunction T) (hA.tensor T)

/-- Uncurried (product-bifunctor) form of HTT Example A.2.9.28. -/
theorem isLeftQuillenProductBifunctor_cosimplicialCoend [ModelCategory A]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    (hA : letI := kanQuillenModelCategory.{s}; haveI := kanQuillen_isMonoidalModelCategory.{s};
      IsEnrichedModelCategory SSet.{s} A)
    (T : EnrichedTensors SSet.{s} A) :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI : CategoryWithCofibrations (SimplexCategory ⥤ A) :=
      reedyCategoryWithCofibrations simplexReedyCategory A
    letI : CategoryWithFibrations (SimplexCategory ⥤ A) :=
      reedyCategoryWithFibrations simplexReedyCategory A
    letI : CategoryWithWeakEquivalences (SimplexCategory ⥤ A) :=
      reedyCategoryWithWeakEquivalences SimplexCategory A
    letI : ModelCategory (SimplexCategory ⥤ A) :=
      reedyModelCategory simplexReedyCategory A simplexReedyCategory_hasTrivialEndomorphisms
    letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{s}
    letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithFibrations simplexReedyCategory.op SSet.{s}
    letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{s}
    letI : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyModelCategory simplexReedyCategory.op SSet.{s}
        simplexReedyCategory_hasTrivialEndomorphisms.op
    IsLeftQuillenProductBifunctor.{v₁} (Functor.uncurry.obj (cosimplicialCoendBifunctor T)) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let : CategoryWithCofibrations (SimplexCategory ⥤ A) :=
    reedyCategoryWithCofibrations simplexReedyCategory A
  let : CategoryWithFibrations (SimplexCategory ⥤ A) :=
    reedyCategoryWithFibrations simplexReedyCategory A
  let : CategoryWithWeakEquivalences (SimplexCategory ⥤ A) :=
    reedyCategoryWithWeakEquivalences SimplexCategory A
  let : ModelCategory (SimplexCategory ⥤ A) :=
    reedyModelCategory simplexReedyCategory A simplexReedyCategory_hasTrivialEndomorphisms
  let : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{s}
  let : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyCategoryWithFibrations simplexReedyCategory.op SSet.{s}
  let : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{s}
  let : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyModelCategory simplexReedyCategory.op SSet.{s}
      simplexReedyCategory_hasTrivialEndomorphisms.op
  exact (isLeftQuillenBifunctor_iff_uncurry _).1
    (isLeftQuillenBifunctor_cosimplicialCoend hA T)

/-- Variant of HTT Example A.2.9.28 taking `IsSimplicialModelCategory.{s} A` directly. -/
theorem isLeftQuillenBifunctor_cosimplicialCoend_of_isSimplicialModelCategory [ModelCategory A]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    (hA : IsSimplicialModelCategory.{s} A) (T : EnrichedTensors SSet.{s} A) :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI : CategoryWithCofibrations (SimplexCategory ⥤ A) :=
      reedyCategoryWithCofibrations simplexReedyCategory A
    letI : CategoryWithFibrations (SimplexCategory ⥤ A) :=
      reedyCategoryWithFibrations simplexReedyCategory A
    letI : CategoryWithWeakEquivalences (SimplexCategory ⥤ A) :=
      reedyCategoryWithWeakEquivalences SimplexCategory A
    letI : ModelCategory (SimplexCategory ⥤ A) :=
      reedyModelCategory simplexReedyCategory A simplexReedyCategory_hasTrivialEndomorphisms
    letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{s}
    letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithFibrations simplexReedyCategory.op SSet.{s}
    letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{s}
    letI : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyModelCategory simplexReedyCategory.op SSet.{s}
        simplexReedyCategory_hasTrivialEndomorphisms.op
    IsLeftQuillenBifunctor (cosimplicialCoendBifunctor T) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : IsMonoidalModelCategory SSet.{s} := kanQuillen_isMonoidalModelCategory.{s}
  exact isLeftQuillenBifunctor_cosimplicialCoend
    (isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hA) T

/-- **HTT Example A.2.9.28 (Part 2)**: Fixing a Reedy cofibrant cosimplicial object
`X• : SimplexCategory ⥤ A` determines a Quillen adjunction
`∫_Δ (X•, -) ⊣ (Y ↦ Map_A(X•, Y))` from bisimplicial sets (with the Reedy = injective model
structure) to `A`. -/
theorem isQuillenAdjunction_cosimplicialCoend [ModelCategory A]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    (hA : letI := kanQuillenModelCategory.{s}; haveI := kanQuillen_isMonoidalModelCategory.{s};
      IsEnrichedModelCategory SSet.{s} A)
    (T : EnrichedTensors SSet.{s} A)
    (X : SimplexCategory ⥤ A)
    (hX : letI : CategoryWithCofibrations (SimplexCategory ⥤ A) :=
        reedyCategoryWithCofibrations simplexReedyCategory A;
      letI : CategoryWithFibrations (SimplexCategory ⥤ A) :=
        reedyCategoryWithFibrations simplexReedyCategory A;
      letI : CategoryWithWeakEquivalences (SimplexCategory ⥤ A) :=
        reedyCategoryWithWeakEquivalences SimplexCategory A;
      letI := reedyModelCategory simplexReedyCategory A
        simplexReedyCategory_hasTrivialEndomorphisms;
      IsCofibrant X) :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{s}
    letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithFibrations simplexReedyCategory.op SSet.{s}
    letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{s}
    letI : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyModelCategory simplexReedyCategory.op SSet.{s}
        simplexReedyCategory_hasTrivialEndomorphisms.op
    IsQuillenAdjunction (cosimplicialCoendAdjunction T X) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let : CategoryWithCofibrations (SimplexCategory ⥤ A) :=
    reedyCategoryWithCofibrations simplexReedyCategory A
  let : CategoryWithFibrations (SimplexCategory ⥤ A) :=
    reedyCategoryWithFibrations simplexReedyCategory A
  let : CategoryWithWeakEquivalences (SimplexCategory ⥤ A) :=
    reedyCategoryWithWeakEquivalences SimplexCategory A
  let : ModelCategory (SimplexCategory ⥤ A) :=
    reedyModelCategory simplexReedyCategory A simplexReedyCategory_hasTrivialEndomorphisms
  let : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{s}
  let : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyCategoryWithFibrations simplexReedyCategory.op SSet.{s}
  let : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{s}
  let : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyModelCategory simplexReedyCategory.op SSet.{s}
      simplexReedyCategory_hasTrivialEndomorphisms.op
  have : IsCofibrant X := hX
  have hB := isLeftQuillenBifunctor_cosimplicialCoend hA T
  refine ⟨fun K L g hg ↦ ?_, fun K L g hg ↦ ?_⟩
  · exact (cofibration_iff _).1 (hB.map_cofibration X g ((cofibration_iff g).2 hg)).1
  · obtain ⟨hgc, hgw⟩ := (mem_trivialCofibrations_iff g).1 hg
    exact (hB.map_cofibration X g hgc).2 hgw

end ExampleA2928

/-! ## Section 3: HTT Example A.2.9.29

For any simplicial model category `A` (with small limits and colimits):
1. The coend `∫_{Δᵒᵖ} : Fun(Δᵒᵖ, A) × Fun(Δ, Set_Δ) → A` is a left Quillen bifunctor for the
   mounted Reedy model structures.
2. The standard cosimplicial simplex `Δ• : Δ ⥤ Set_Δ` is Reedy cofibrant and
   `Δ• → 1` is a weak equivalence (so `Δ•` is a Reedy cofibrant replacement of `1`).
3. `X• ↦ ∫_{Δᵒᵖ}(X•, 1)` is naturally isomorphic to `colim X•`, which is left Quillen for the
   projective model structure on `Fun(Δᵒᵖ, A)` but NOT for the Reedy model structure (witnessed
   explicitly on `A = Set_Δ`).
4. Geometric realization `|X•| = ∫_{Δᵒᵖ}(X•, Δ•)` is a left Quillen functor for the Reedy model
   structure on `Fun(Δᵒᵖ, A)`.
-/

section ExampleA2929

open SSet MonoidalCategory
open scoped MonoidalClosed

universe s

variable {A : Type u₁} [Category.{v₁} A] [EnrichedOrdinaryCategory SSet.{s} A]

/-- The simplicial × cosimplicial coend bifunctor
`∫_{Δᵒᵖ} : (SimplexCategoryᵒᵖ ⥤ A) ⥤ (SimplexCategory ⥤ SSet.{s}) ⥤ A`,
sending `(X•, K•)` to `∫^{[n]} X_n ⊗ K^n`, defined directly via the mounted
`ReedyCategory.coendBifunctor`. -/
def simplicialCoendBifunctor [HasColimitsOfSize.{0, 0} A] (T : EnrichedTensors SSet.{s} A) :
    (SimplexCategoryᵒᵖ ⥤ A) ⥤ (SimplexCategory ⥤ SSet.{s}) ⥤ A :=
  (ReedyCategory.coendBifunctor (J := SimplexCategory) T.tensorBifunctor.flip).flip

/-- The right adjoint `Y ↦ (op [n] ↦ Y^{K^n})` to `X• ↦ ∫_{Δᵒᵖ}(X•, K•)`. -/
def simplicialCotensorDiagram (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
    (K : SimplexCategory ⥤ SSet.{s}) :
    A ⥤ (SimplexCategoryᵒᵖ ⥤ A) :=
  (coendRightAdjoint (J := SimplexCategory) (R.cotensorBifunctor T)).obj (op K)

/-- The adjunction `∫_{Δᵒᵖ}(-, K•) ⊣ (Y ↦ Y^{K•})` for any cosimplicial simplicial set `K•`. -/
def simplicialCoendAdjunction [HasColimitsOfSize.{0, 0} A]
    (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
    (K : SimplexCategory ⥤ SSet.{s}) :
    (simplicialCoendBifunctor T).flip.obj K ⊣ simplicialCotensorDiagram T R K :=
  (coendParametrizedAdjunction (J := SimplexCategory) (R.tensorCotensorBifunctorAdjunction T)).adj K

/-- **Geometric realization** `|X•| = ∫_{Δᵒᵖ}(X•, Δ•)` of a simplicial object in `A`. -/
def geometricRealization [HasColimitsOfSize.{0, 0} A] (T : EnrichedTensors SSet.{s} A) :
    (SimplexCategoryᵒᵖ ⥤ A) ⥤ A :=
  (simplicialCoendBifunctor T).flip.obj SSet.stdSimplex.{s}

/-- The adjunction `|·| ⊣ (Y ↦ Y^{Δ•})` for geometric realization. -/
def geometricRealizationAdjunction [HasColimitsOfSize.{0, 0} A]
    (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A) :
    geometricRealization T ⊣ simplicialCotensorDiagram T R SSet.stdSimplex.{s} :=
  simplicialCoendAdjunction T R SSet.stdSimplex.{s}

/-- **HTT Example A.2.9.29 (Part 1)**: The coend bifunctor
`∫_{Δᵒᵖ} : (SimplexCategoryᵒᵖ ⥤ A) ⥤ (SimplexCategory ⥤ SSet.{s}) ⥤ A` is a left Quillen
bifunctor for the mounted Reedy model structures. -/
theorem isLeftQuillenBifunctor_simplicialCoend [ModelCategory A]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    (hA : letI := kanQuillenModelCategory.{s}; haveI := kanQuillen_isMonoidalModelCategory.{s};
      IsEnrichedModelCategory SSet.{s} A)
    (T : EnrichedTensors SSet.{s} A) :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ A) :=
      reedyCategoryWithCofibrations simplexReedyCategory.op A
    letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ A) :=
      reedyCategoryWithFibrations simplexReedyCategory.op A
    letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ A) :=
      reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ A
    letI : ModelCategory (SimplexCategoryᵒᵖ ⥤ A) :=
      reedyModelCategory simplexReedyCategory.op A simplexReedyCategory_hasTrivialEndomorphisms.op
    letI : CategoryWithCofibrations (SimplexCategory ⥤ SSet.{s}) :=
      reedyCategoryWithCofibrations simplexReedyCategory SSet.{s}
    letI : CategoryWithFibrations (SimplexCategory ⥤ SSet.{s}) :=
      reedyCategoryWithFibrations simplexReedyCategory SSet.{s}
    letI : CategoryWithWeakEquivalences (SimplexCategory ⥤ SSet.{s}) :=
      reedyCategoryWithWeakEquivalences SimplexCategory SSet.{s}
    letI : ModelCategory (SimplexCategory ⥤ SSet.{s}) :=
      reedyModelCategory simplexReedyCategory SSet.{s} simplexReedyCategory_hasTrivialEndomorphisms
    IsLeftQuillenBifunctor (simplicialCoendBifunctor T) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : IsMonoidalModelCategory SSet.{s} := kanQuillen_isMonoidalModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ A) :=
    reedyCategoryWithCofibrations simplexReedyCategory.op A
  let : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ A) :=
    reedyCategoryWithFibrations simplexReedyCategory.op A
  let : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ A) :=
    reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ A
  let : ModelCategory (SimplexCategoryᵒᵖ ⥤ A) :=
    reedyModelCategory simplexReedyCategory.op A simplexReedyCategory_hasTrivialEndomorphisms.op
  let : CategoryWithCofibrations (SimplexCategory ⥤ SSet.{s}) :=
    reedyCategoryWithCofibrations simplexReedyCategory SSet.{s}
  let : CategoryWithFibrations (SimplexCategory ⥤ SSet.{s}) :=
    reedyCategoryWithFibrations simplexReedyCategory SSet.{s}
  let : CategoryWithWeakEquivalences (SimplexCategory ⥤ SSet.{s}) :=
    reedyCategoryWithWeakEquivalences SimplexCategory SSet.{s}
  let : ModelCategory (SimplexCategory ⥤ SSet.{s}) :=
    reedyModelCategory simplexReedyCategory SSet.{s} simplexReedyCategory_hasTrivialEndomorphisms
  obtain ⟨R⟩ := hA.cotensored
  exact isLeftQuillenBifunctor_flip.2 <|
    isLeftQuillenBifunctor_coendBifunctor simplexReedyCategory
      simplexReedyCategory_hasTrivialEndomorphisms
      (R.tensorCotensorBifunctorAdjunction T) T.tensorHomAdjunction
      (isLeftQuillenBifunctor_flip.2 (hA.tensor T))

/-- Uncurried (product-bifunctor) form of `isLeftQuillenBifunctor_simplicialCoend`. -/
theorem isLeftQuillenProductBifunctor_simplicialCoend [ModelCategory A]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    (hA : letI := kanQuillenModelCategory.{s}; haveI := kanQuillen_isMonoidalModelCategory.{s};
      IsEnrichedModelCategory SSet.{s} A)
    (T : EnrichedTensors SSet.{s} A) :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ A) :=
      reedyCategoryWithCofibrations simplexReedyCategory.op A
    letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ A) :=
      reedyCategoryWithFibrations simplexReedyCategory.op A
    letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ A) :=
      reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ A
    letI : ModelCategory (SimplexCategoryᵒᵖ ⥤ A) :=
      reedyModelCategory simplexReedyCategory.op A simplexReedyCategory_hasTrivialEndomorphisms.op
    letI : CategoryWithCofibrations (SimplexCategory ⥤ SSet.{s}) :=
      reedyCategoryWithCofibrations simplexReedyCategory SSet.{s}
    letI : CategoryWithFibrations (SimplexCategory ⥤ SSet.{s}) :=
      reedyCategoryWithFibrations simplexReedyCategory SSet.{s}
    letI : CategoryWithWeakEquivalences (SimplexCategory ⥤ SSet.{s}) :=
      reedyCategoryWithWeakEquivalences SimplexCategory SSet.{s}
    letI : ModelCategory (SimplexCategory ⥤ SSet.{s}) :=
      reedyModelCategory simplexReedyCategory SSet.{s} simplexReedyCategory_hasTrivialEndomorphisms
    IsLeftQuillenProductBifunctor.{v₁} (Functor.uncurry.obj (simplicialCoendBifunctor T)) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ A) :=
    reedyCategoryWithCofibrations simplexReedyCategory.op A
  let : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ A) :=
    reedyCategoryWithFibrations simplexReedyCategory.op A
  let : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ A) :=
    reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ A
  let : ModelCategory (SimplexCategoryᵒᵖ ⥤ A) :=
    reedyModelCategory simplexReedyCategory.op A simplexReedyCategory_hasTrivialEndomorphisms.op
  let : CategoryWithCofibrations (SimplexCategory ⥤ SSet.{s}) :=
    reedyCategoryWithCofibrations simplexReedyCategory SSet.{s}
  let : CategoryWithFibrations (SimplexCategory ⥤ SSet.{s}) :=
    reedyCategoryWithFibrations simplexReedyCategory SSet.{s}
  let : CategoryWithWeakEquivalences (SimplexCategory ⥤ SSet.{s}) :=
    reedyCategoryWithWeakEquivalences SimplexCategory SSet.{s}
  let : ModelCategory (SimplexCategory ⥤ SSet.{s}) :=
    reedyModelCategory simplexReedyCategory SSet.{s} simplexReedyCategory_hasTrivialEndomorphisms
  exact (isLeftQuillenBifunctor_iff_uncurry _).1
    (isLeftQuillenBifunctor_simplicialCoend hA T)

/-- **HTT Example A.2.9.29 (Part 2a)**: `Δ• : SimplexCategory ⥤ SSet.{s}` is Reedy cofibrant
in the mounted `reedyModelCategory simplexReedyCategory SSet.{s}`. -/
theorem isCofibrant_stdSimplex_reedy :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI : CategoryWithCofibrations (SimplexCategory ⥤ SSet.{s}) :=
      reedyCategoryWithCofibrations simplexReedyCategory SSet.{s}
    letI : CategoryWithFibrations (SimplexCategory ⥤ SSet.{s}) :=
      reedyCategoryWithFibrations simplexReedyCategory SSet.{s}
    letI : CategoryWithWeakEquivalences (SimplexCategory ⥤ SSet.{s}) :=
      reedyCategoryWithWeakEquivalences SimplexCategory SSet.{s}
    letI : ModelCategory (SimplexCategory ⥤ SSet.{s}) :=
      reedyModelCategory simplexReedyCategory SSet.{s} simplexReedyCategory_hasTrivialEndomorphisms
    IsCofibrant SSet.stdSimplex.{s} := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let : CategoryWithCofibrations (SimplexCategory ⥤ SSet.{s}) :=
    reedyCategoryWithCofibrations simplexReedyCategory SSet.{s}
  let : CategoryWithFibrations (SimplexCategory ⥤ SSet.{s}) :=
    reedyCategoryWithFibrations simplexReedyCategory SSet.{s}
  let : CategoryWithWeakEquivalences (SimplexCategory ⥤ SSet.{s}) :=
    reedyCategoryWithWeakEquivalences SimplexCategory SSet.{s}
  let : ModelCategory (SimplexCategory ⥤ SSet.{s}) :=
    reedyModelCategory simplexReedyCategory SSet.{s} simplexReedyCategory_hasTrivialEndomorphisms
  exact ⟨fun n ↦ (cofibration_iff _).1 (stdSimplex_relativeLatching_cofibration.{s} n.len)⟩

/-- **HTT Example A.2.9.29 (Part 2b)**: The canonical augmentation `Δ• ⟶ 1` is a weak equivalence
in the mounted `reedyModelCategory simplexReedyCategory SSet.{s}`, so `Δ•` is a Reedy cofibrant
replacement of `1`. -/
theorem weakEquivalence_simplexTerminalAugmentation_reedy :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI : CategoryWithCofibrations (SimplexCategory ⥤ SSet.{s}) :=
      reedyCategoryWithCofibrations simplexReedyCategory SSet.{s}
    letI : CategoryWithFibrations (SimplexCategory ⥤ SSet.{s}) :=
      reedyCategoryWithFibrations simplexReedyCategory SSet.{s}
    letI : CategoryWithWeakEquivalences (SimplexCategory ⥤ SSet.{s}) :=
      reedyCategoryWithWeakEquivalences SimplexCategory SSet.{s}
    letI : ModelCategory (SimplexCategory ⥤ SSet.{s}) :=
      reedyModelCategory simplexReedyCategory SSet.{s} simplexReedyCategory_hasTrivialEndomorphisms
    WeakEquivalence simplexTerminalAugmentation.{s} := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let : CategoryWithCofibrations (SimplexCategory ⥤ SSet.{s}) :=
    reedyCategoryWithCofibrations simplexReedyCategory SSet.{s}
  let : CategoryWithFibrations (SimplexCategory ⥤ SSet.{s}) :=
    reedyCategoryWithFibrations simplexReedyCategory SSet.{s}
  let : CategoryWithWeakEquivalences (SimplexCategory ⥤ SSet.{s}) :=
    reedyCategoryWithWeakEquivalences SimplexCategory SSet.{s}
  let : ModelCategory (SimplexCategory ⥤ SSet.{s}) :=
    reedyModelCategory simplexReedyCategory SSet.{s} simplexReedyCategory_hasTrivialEndomorphisms
  exact (weakEquivalence_iff _).2 stdSimplex_terminalAugmentation_weakEquivalence.{s}

private theorem eHomEquiv_comp_eq_whiskerLeft {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet.{s} (f ≫ g) = eHomEquiv SSet.{s} f ≫ eHomWhiskerLeft SSet.{s} X g := by
  rw [eHomEquiv_comp, eHomWhiskerLeft, rightUnitor_inv_naturality_assoc,
    ← tensorHom_def_assoc, unitors_inv_equal]

private theorem eId_comp_eHomWhiskerLeft {X Y : A} (g : X ⟶ Y) :
    eId SSet.{s} X ≫ eHomWhiskerLeft SSet.{s} X g = eHomEquiv SSet.{s} g := by
  rw [← eHomEquiv_id, ← eHomEquiv_comp_eq_whiskerLeft, Category.id_comp]

/-- Tensoring with the terminal simplicial set `Δ[0]` is naturally isomorphic to the identity
functor on `A`. -/
def tensorTerminalIso (T : EnrichedTensors SSet.{s} A) :
    T.tensorBifunctor.flip.obj Δ[0] ≅ 𝟭 A := by
  let e₀ : Δ[0] ≅ 𝟙_ SSet.{s} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  let hX (X : A) : T.tensor X Δ[0] ⟶ X :=
    (T.homEquiv X Δ[0] X).symm (e₀.hom ≫ eId SSet.{s} X)
  let iX (X : A) : X ⟶ T.tensor X Δ[0] :=
    (eHomEquiv SSet.{s}).symm (e₀.inv ≫ T.unit X Δ[0])
  refine NatIso.ofComponents (fun X ↦
    { hom := hX X
      inv := iX X
      hom_inv_id := by
        apply (T.homEquiv X Δ[0] (T.tensor X Δ[0])).injective
        change T.homEquiv X Δ[0] (T.tensor X Δ[0]) (hX X ≫ iX X) =
          T.homEquiv X Δ[0] (T.tensor X Δ[0]) (𝟙 (T.tensor X Δ[0]))
        rw [T.homEquiv_apply, T.homEquiv_apply, eHomWhiskerLeft_id, Category.comp_id,
          eHomWhiskerLeft_comp SSet.{s} X (hX X) (iX X), ← Category.assoc, ← T.homEquiv_apply,
          show T.homEquiv X Δ[0] X (hX X) = e₀.hom ≫ eId SSet.{s} X from Equiv.apply_symm_apply _ _,
          Category.assoc, eId_comp_eHomWhiskerLeft,
          show eHomEquiv SSet.{s} (iX X) = e₀.inv ≫ T.unit X Δ[0] from Equiv.apply_symm_apply _ _,
          Iso.hom_inv_id_assoc]
      inv_hom_id := by
        apply (eHomEquiv SSet.{s}).injective
        change eHomEquiv SSet.{s} (iX X ≫ hX X) = eHomEquiv SSet.{s} (𝟙 X)
        rw [eHomEquiv_id, eHomEquiv_comp_eq_whiskerLeft (iX X) (hX X),
          show eHomEquiv SSet.{s} (iX X) = e₀.inv ≫ T.unit X Δ[0] from Equiv.apply_symm_apply _ _,
          Category.assoc, ← T.homEquiv_apply,
          show T.homEquiv X Δ[0] X (hX X) = e₀.hom ≫ eId SSet.{s} X from Equiv.apply_symm_apply _ _,
          Iso.inv_hom_id_assoc] })
    (fun {X Y} f ↦ by
      apply (T.homEquiv X Δ[0] Y).injective
      change T.homEquiv X Δ[0] Y (T.coefficientMap f Δ[0] ≫ hX Y) =
        T.homEquiv X Δ[0] Y (hX X ≫ f)
      rw [T.homEquiv_coefficientMap_comp,
        show T.homEquiv Y Δ[0] Y (hX Y) = e₀.hom ≫ eId SSet.{s} Y from Equiv.apply_symm_apply _ _,
        T.homEquiv_naturality,
        show T.homEquiv X Δ[0] X (hX X) = e₀.hom ≫ eId SSet.{s} X from Equiv.apply_symm_apply _ _]
      change e₀.hom ≫ eId SSet.{s} Y ≫ eHomWhiskerRight SSet.{s} f Y =
        e₀.hom ≫ eId SSet.{s} X ≫ eHomWhiskerLeft SSet.{s} X f
      rw [eId_comp_eHomWhiskerLeft]
      congr 1
      rw [← eHomEquiv_id, eHomWhiskerRight, leftUnitor_inv_naturality_assoc,
        ← tensorHom_def'_assoc, ← eHomEquiv_comp, Category.comp_id])

/-- **HTT Example A.2.9.29 (Part 3a)**: The functor `X• ↦ ∫_{Δᵒᵖ}(X•, 1)` is naturally
isomorphic to `colim : (SimplexCategoryᵒᵖ ⥤ A) ⥤ A`. -/
def simplicialCoendTerminalIso [HasColimitsOfSize.{0, 0} A] (T : EnrichedTensors SSet.{s} A) :
    (simplicialCoendBifunctor T).flip.obj simplexTerminalDiagram.{s} ≅ colim :=
  NatIso.ofComponents
    (fun X ↦
      { hom := coendBifunctor.desc T.tensorBifunctor.flip simplexTerminalDiagram.{s} X
          (fun n ↦ (tensorTerminalIso T).hom.app (X.obj (op n)) ≫ colimit.ι X (op n))
          (fun m n f ↦ by
            have h1 : simplexTerminalDiagram.{s}.map f = 𝟙 Δ[0] :=
              stdSimplex.isTerminalObj₀.hom_ext _ _
            have hmid : (T.tensorBifunctor.flip.map (simplexTerminalDiagram.{s}.map f)).app
                (X.obj (op n)) = 𝟙 _ := by
              rw [h1]
              exact congrArg (fun α ↦ α.app (X.obj (op n))) (T.tensorBifunctor.flip.map_id Δ[0])
            rw [hmid]
            dsimp only [simplexTerminalDiagram, Functor.const_obj_obj]
            erw [Category.id_comp]
            rw [← Category.assoc]
            have hnat := (tensorTerminalIso T).hom.naturality (X.map f.op)
            dsimp only [Functor.id_map] at hnat
            rw [hnat, Category.assoc, colimit.w])
        inv := colimit.desc X
          { pt := ((ReedyCategory.coendBifunctor T.tensorBifunctor.flip).obj
              simplexTerminalDiagram.{s}).obj X
            ι :=
              { app n := (tensorTerminalIso T).inv.app (X.obj n) ≫
                  coendBifunctor.ι T.tensorBifunctor.flip simplexTerminalDiagram.{s} X n.unop
                naturality {m n} f := by
                  dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
                  rw [Category.comp_id, ← Category.assoc]
                  have hnat := (tensorTerminalIso T).inv.naturality (X.map f)
                  dsimp only [Functor.id_map] at hnat
                  rw [hnat, Category.assoc]
                  have hcond := coend_condition T.tensorBifunctor.flip
                    simplexTerminalDiagram.{s} X f.unop
                  have h1 : simplexTerminalDiagram.{s}.map f.unop = 𝟙 Δ[0] :=
                    stdSimplex.isTerminalObj₀.hom_ext _ _
                  have hmid : (T.tensorBifunctor.flip.map
                      (simplexTerminalDiagram.{s}.map f.unop)).app (X.obj m) = 𝟙 _ := by
                    rw [h1]
                    exact congrArg (fun α ↦ α.app (X.obj m)) (T.tensorBifunctor.flip.map_id Δ[0])
                  have hcond' : (T.tensorBifunctor.flip.obj Δ[0]).map (X.map f) ≫
                        coendBifunctor.ι T.tensorBifunctor.flip
                          simplexTerminalDiagram.{s} X n.unop =
                      coendBifunctor.ι T.tensorBifunctor.flip
                          simplexTerminalDiagram.{s} X m.unop := by
                    have hc : (T.tensorBifunctor.flip.obj Δ[0]).map (X.map f) ≫
                          coendBifunctor.ι T.tensorBifunctor.flip
                            simplexTerminalDiagram.{s} X n.unop =
                        (T.tensorBifunctor.flip.map (simplexTerminalDiagram.{s}.map f.unop)).app
                            (X.obj m) ≫
                          coendBifunctor.ι T.tensorBifunctor.flip
                            simplexTerminalDiagram.{s} X m.unop := hcond
                    rw [hmid, Category.id_comp] at hc
                    exact hc
                  exact congrArg ((tensorTerminalIso T).inv.app (X.obj m) ≫ ·) hcond' } }
        hom_inv_id := by
          apply coendBifunctor.hom_ext
          intro n
          erw [coendBifunctor.ι_desc_assoc, Category.assoc, colimit.ι_desc, Category.comp_id]
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ coendBifunctor.ι T.tensorBifunctor.flip
                simplexTerminalDiagram.{s} X n)
              (Iso.hom_inv_id_app (tensorTerminalIso T) (X.obj (op n)))).trans
              (Category.id_comp _))
        inv_hom_id := by
          apply colimit.hom_ext
          intro n
          erw [colimit.ι_desc_assoc, Category.comp_id]
          dsimp only
          rw [Category.assoc, coendBifunctor.ι_desc, ← Category.assoc, Iso.inv_hom_id_app]
          exact Category.id_comp _ })
    (fun {X Y} f ↦ by
      dsimp only [simplicialCoendBifunctor, Functor.flip_obj_map, Functor.flip_map_app]
      refine coendBifunctor.hom_ext T.tensorBifunctor.flip simplexTerminalDiagram.{s} X fun n ↦ ?_
      rw [coend_ι_mapRight_assoc, coendBifunctor.ι_desc, coendBifunctor.ι_desc_assoc,
        Category.assoc, colimit.ι_map]
      dsimp only [simplexTerminalDiagram, Functor.const_obj_obj]
      have hnat := (tensorTerminalIso T).hom.naturality (f.app (op n))
      dsimp only [Functor.id_map] at hnat
      rw [← Category.assoc, hnat, Category.assoc])

omit [EnrichedOrdinaryCategory SSet.{s} A] in
/-- **HTT Example A.2.9.29 (Part 3b)**: For any projective model structure on
`SimplexCategoryᵒᵖ ⥤ A` (where fibrations and weak equivalences are objectwise),
`colim ⊣ Functor.const SimplexCategoryᵒᵖ` is a Quillen adjunction. -/
theorem isQuillenAdjunction_colim_projective [ModelCategory A] [HasColimitsOfSize.{0, 0} A]
    (M : ModelCategory (SimplexCategoryᵒᵖ ⥤ A))
    (hf : @fibrations _ _ M.categoryWithFibrations = projectiveFibrations SimplexCategoryᵒᵖ A)
    (hw : @weakEquivalences _ _ M.categoryWithWeakEquivalences =
      diagramWeakEquivalences SimplexCategoryᵒᵖ A) :
    letI := M
    IsQuillenAdjunction (colimConstAdj (J := SimplexCategoryᵒᵖ) (C := A)) := by
  let := M
  have hconst_fib : ∀ ⦃U V : A⦄ (p : U ⟶ V), fibrations A p →
      fibrations (SimplexCategoryᵒᵖ ⥤ A) ((Functor.const SimplexCategoryᵒᵖ).map p) := by
    intro U V p hp
    rw [hf]
    exact fun _ ↦ hp
  have hconst_tfib : ∀ ⦃U V : A⦄ (p : U ⟶ V), trivialFibrations A p →
      trivialFibrations (SimplexCategoryᵒᵖ ⥤ A) ((Functor.const SimplexCategoryᵒᵖ).map p) := by
    intro U V p hp
    refine ⟨hconst_fib p hp.1, ?_⟩
    rw [hw]
    exact fun _ ↦ hp.2
  refine ⟨fun X Y f hfc ↦ ?_, fun X Y f hft ↦ ?_⟩
  · rw [← trivialFibrations_llp]
    intro U V p hp
    exact ((colimConstAdj (J := SimplexCategoryᵒᵖ) (C := A)).hasLiftingProperty_iff f p).2
      (hasLiftingProperty_of_wfs f ((Functor.const SimplexCategoryᵒᵖ).map p) hfc (hconst_tfib p hp))
  · rw [← fibrations_llp]
    intro U V p hp
    exact ((colimConstAdj (J := SimplexCategoryᵒᵖ) (C := A)).hasLiftingProperty_iff f p).2
      (hasLiftingProperty_of_wfs f ((Functor.const SimplexCategoryᵒᵖ).map p) hft (hconst_fib p hp))

/-- Corollary of `isQuillenAdjunction_colim_projective`: `∫_{Δᵒᵖ}(-, 1)` is also left Quillen
for any projective model structure on `SimplexCategoryᵒᵖ ⥤ A`. -/
theorem isQuillenAdjunction_coendTerminal_projective [ModelCategory A] [HasColimitsOfSize.{0, 0} A]
    (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
    (M : ModelCategory (SimplexCategoryᵒᵖ ⥤ A))
    (hf : @fibrations _ _ M.categoryWithFibrations = projectiveFibrations SimplexCategoryᵒᵖ A)
    (hw : @weakEquivalences _ _ M.categoryWithWeakEquivalences =
      diagramWeakEquivalences SimplexCategoryᵒᵖ A) :
    letI := M
    IsQuillenAdjunction (simplicialCoendAdjunction T R simplexTerminalDiagram.{s}) := by
  let := M
  have hcolim := isQuillenAdjunction_colim_projective M hf hw
  let e := simplicialCoendTerminalIso T
  refine ⟨fun X Y f hfc ↦ ?_, fun X Y f hft ↦ ?_⟩
  · exact ((cofibrations A).arrow_mk_iso_iff (Arrow.isoMk (e.app X) (e.app Y)
      (e.hom.naturality f).symm)).2 (hcolim.map_cofibration f hfc)
  · exact ((trivialCofibrations A).arrow_mk_iso_iff (Arrow.isoMk (e.app X) (e.app Y)
      (e.hom.naturality f).symm)).2 (hcolim.map_trivialCofibration f hft)

/-! ### Explicit counterexample: `colim` is NOT left Quillen for the Reedy model structure -/

/-- Source of the counterexample map in `SimplexCategoryᵒᵖ ⥤ SSet.{s}`: the constant-column
bisimplicial set `∂Δ[1] ⋙ const`. -/
def reedyColimCounterexampleSource : SimplexCategoryᵒᵖ ⥤ SSet.{s} :=
  (SSet.boundary.{s} 1).toSSet ⋙ Functor.const SimplexCategoryᵒᵖ

/-- Target of the counterexample map in `SimplexCategoryᵒᵖ ⥤ SSet.{s}`: the constant-column
bisimplicial set `Δ[1] ⋙ const`. -/
def reedyColimCounterexampleTarget : SimplexCategoryᵒᵖ ⥤ SSet.{s} :=
  Δ[1] ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The bisimplicial map `∂Δ[1] ⋙ const ⟶ Δ[1] ⋙ const`, which is a Reedy cofibration whose
colimit collapses two distinct vertices to a single point (hence is not a monomorphism). -/
def reedyColimCounterexampleMap :
    reedyColimCounterexampleSource.{s} ⟶ reedyColimCounterexampleTarget.{s} :=
  Functor.whiskerRight (SSet.boundary.{s} 1).ι (Functor.const SimplexCategoryᵒᵖ)

/-- `reedyColimCounterexampleMap` is a Reedy cofibration in the mounted Reedy model structure on
`SimplexCategoryᵒᵖ ⥤ SSet.{s}`. -/
theorem reedyColimCounterexampleMap_reedyCofibration :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{s}
    letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithFibrations simplexReedyCategory.op SSet.{s}
    letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{s}
    letI : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyModelCategory simplexReedyCategory.op SSet.{s}
        simplexReedyCategory_hasTrivialEndomorphisms.op
    Cofibration reedyColimCounterexampleMap.{s} := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{s}
  let : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyCategoryWithFibrations simplexReedyCategory.op SSet.{s}
  let : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{s}
  let : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyModelCategory simplexReedyCategory.op SSet.{s}
      simplexReedyCategory_hasTrivialEndomorphisms.op
  have hmono : Mono reedyColimCounterexampleMap.{s} := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [NatTrans.mono_iff_mono_app]
    intro _
    exact (NatTrans.mono_iff_mono_app (SSet.boundary.{s} 1).ι).1 inferInstance m
  rw [cofibration_iff, bisimplicialReedyModelCategory_eq_injective.1,
    BisimplicialReedy.injectiveCofibrations_iff_mono]
  exact hmono

/-- The colimit of `reedyColimCounterexampleMap` is NOT a monomorphism in `SSet.{s}`, hence NOT
a Kan–Quillen cofibration. -/
theorem not_cofibration_colim_reedyColimCounterexampleMap :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    ¬ Cofibration (colim.map reedyColimCounterexampleMap.{s}) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  intro hc
  have hmono : Mono (colim.map reedyColimCounterexampleMap.{s}) :=
    (SSet.modelCategoryQuillen.cofibration_iff _).1 hc
  have hinj : Function.Injective ((colim.map reedyColimCounterexampleMap.{s}).app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hmono (op ⦋0⦌))
  have hnotSurj1 : ¬ Function.Surjective (SimplexCategory.δ (n := 0) (1 : Fin 2)).toOrderHom := by
    intro h
    obtain ⟨i, hi⟩ := h 1
    fin_cases i
    exact absurd hi (by decide)
  have hnotSurj0 : ¬ Function.Surjective (SimplexCategory.δ (n := 0) (0 : Fin 2)).toOrderHom := by
    intro h
    obtain ⟨i, hi⟩ := h 0
    fin_cases i
    exact absurd hi (by decide)
  let v₀ : (reedyColimCounterexampleSource.{s}.obj (op ⦋0⦌)).obj (op ⦋0⦌) :=
    ⟨stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (1 : Fin 2)), by
      change ¬ Function.Surjective (stdSimplex.objEquiv.{s}
        (stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (1 : Fin 2)))).toOrderHom
      rw [Equiv.apply_symm_apply]
      exact hnotSurj1⟩
  let v₁ : (reedyColimCounterexampleSource.{s}.obj (op ⦋0⦌)).obj (op ⦋0⦌) :=
    ⟨stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (0 : Fin 2)), by
      change ¬ Function.Surjective (stdSimplex.objEquiv.{s}
        (stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (0 : Fin 2)))).toOrderHom
      rw [Equiv.apply_symm_apply]
      exact hnotSurj0⟩
  have heq_target :
      (colim.map reedyColimCounterexampleMap.{s}).app (op ⦋0⦌)
          ((colimit.ι reedyColimCounterexampleSource.{s} (op ⦋0⦌)).app (op ⦋0⦌) v₀) =
      (colim.map reedyColimCounterexampleMap.{s}).app (op ⦋0⦌)
          ((colimit.ι reedyColimCounterexampleSource.{s} (op ⦋0⦌)).app (op ⦋0⦌) v₁) := by
    change ((colimit.ι reedyColimCounterexampleSource.{s} (op ⦋0⦌) ≫
        colim.map reedyColimCounterexampleMap.{s}).app (op ⦋0⦌)) v₀ =
      ((colimit.ι reedyColimCounterexampleSource.{s} (op ⦋0⦌) ≫
        colim.map reedyColimCounterexampleMap.{s}).app (op ⦋0⦌)) v₁
    rw [colimit.ι_map]
    let e1 : (reedyColimCounterexampleTarget.{s}.obj (op ⦋1⦌)).obj (op ⦋0⦌) :=
      stdSimplex.objEquiv.{s}.symm (𝟙 ⦋1⦌)
    have hw1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (colimit.w reedyColimCounterexampleTarget.{s}
        (SimplexCategory.δ (n := 0) (1 : Fin 2)).op) (op ⦋0⦌)) e1
    have hw0 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (colimit.w reedyColimCounterexampleTarget.{s}
        (SimplexCategory.δ (n := 0) (0 : Fin 2)).op) (op ⦋0⦌)) e1
    have hv0 : (reedyColimCounterexampleMap.{s}.app (op ⦋0⦌)).app (op ⦋0⦌) v₀ =
        (reedyColimCounterexampleTarget.{s}.map
          (SimplexCategory.δ (n := 0) (1 : Fin 2)).op).app (op ⦋0⦌) e1 := by
      change stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (1 : Fin 2)) =
        stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (1 : Fin 2) ≫ 𝟙 ⦋1⦌)
      rw [Category.comp_id]
    have hv1 : (reedyColimCounterexampleMap.{s}.app (op ⦋0⦌)).app (op ⦋0⦌) v₁ =
        (reedyColimCounterexampleTarget.{s}.map
          (SimplexCategory.δ (n := 0) (0 : Fin 2)).op).app (op ⦋0⦌) e1 := by
      change stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (0 : Fin 2)) =
        stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (0 : Fin 2) ≫ 𝟙 ⦋1⦌)
      rw [Category.comp_id]
    change (colimit.ι reedyColimCounterexampleTarget.{s} (op ⦋0⦌)).app (op ⦋0⦌)
        ((reedyColimCounterexampleMap.{s}.app (op ⦋0⦌)).app (op ⦋0⦌) v₀) =
      (colimit.ι reedyColimCounterexampleTarget.{s} (op ⦋0⦌)).app (op ⦋0⦌)
        ((reedyColimCounterexampleMap.{s}.app (op ⦋0⦌)).app (op ⦋0⦌) v₁)
    rw [hv0, hv1]
    exact hw1.trans hw0.symm
  have heq_source := hinj heq_target
  let twoPts : SSet.{s} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{s} Bool)
  let c : Cocone reedyColimCounterexampleSource.{s} :=
    { pt := twoPts
      ι :=
        { app m :=
            { app _ := ↾fun x ↦
                ULift.up (decide ((stdSimplex.objEquiv.{s} x.val).toOrderHom 0 = 0))
              naturality {_ _} _ := by ext; rfl }
          naturality {m₁ m₂} u := by
            ext _ x
            dsimp only [reedyColimCounterexampleSource, Functor.comp_obj, Functor.comp_map,
              Functor.const_obj_obj, Functor.const_obj_map, NatTrans.comp_app]
            change ULift.up (decide ((stdSimplex.objEquiv.{s}
                (((SSet.boundary.{s} 1).toSSet.map u) x).val).toOrderHom 0 = 0)) =
              ULift.up (decide ((stdSimplex.objEquiv.{s} x.val).toOrderHom 0 = 0))
            let α := (stdSimplex.objEquiv.{s} x.val).toOrderHom
            have hns : ¬ Function.Surjective α := x.property
            have hconst : ∀ i j : Fin (m₁.unop.len + 1), α i = α j := by
              intro i j
              by_contra hne
              apply hns
              intro b
              have hfin (y : Fin (⦋1⦌.len + 1)) : y = 0 ∨ y = 1 := by
                fin_cases y <;> simp
              rcases hfin (α i) with hi | hi <;> rcases hfin (α j) with hj | hj
              · exact False.elim (hne (hi.trans hj.symm))
              · rcases hfin b with rfl | rfl
                · exact ⟨i, hi⟩
                · exact ⟨j, hj⟩
              · rcases hfin b with rfl | rfl
                · exact ⟨j, hj⟩
                · exact ⟨i, hi⟩
              · exact False.elim (hne (hi.trans hj.symm))
            have hval : (stdSimplex.objEquiv.{s}
                (((SSet.boundary.{s} 1).toSSet.map u) x).val).toOrderHom 0 =
                (stdSimplex.objEquiv.{s} x.val).toOrderHom 0 := hconst (u.unop.toOrderHom 0) 0
            simp only [hval] } }
  have hsep := congrArg (fun z ↦ (colimit.desc reedyColimCounterexampleSource.{s} c).app (op ⦋0⦌) z)
    heq_source
  have hfac0 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (colimit.ι_desc c (op ⦋0⦌)) (op ⦋0⦌)) v₀
  have hfac1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (colimit.ι_desc c (op ⦋0⦌)) (op ⦋0⦌)) v₁
  have hbool : (c.ι.app (op ⦋0⦌)).app (op ⦋0⦌) v₀ = (c.ι.app (op ⦋0⦌)).app (op ⦋0⦌) v₁ := by
    exact hfac0.symm.trans (hsep.trans hfac1)
  have htrue : (c.ι.app (op ⦋0⦌)).app (op ⦋0⦌) v₀ = ULift.up true := by
    change ULift.up (decide ((stdSimplex.objEquiv.{s}
      (stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (1 : Fin 2)))).toOrderHom 0 = 0)) =
      ULift.up true
    rw [Equiv.apply_symm_apply]
    rfl
  have hfalse : (c.ι.app (op ⦋0⦌)).app (op ⦋0⦌) v₁ = ULift.up false := by
    change ULift.up (decide ((stdSimplex.objEquiv.{s}
      (stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (0 : Fin 2)))).toOrderHom 0 = 0)) =
      ULift.up false
    rw [Equiv.apply_symm_apply]
    rfl
  rw [htrue, hfalse] at hbool
  exact Bool.noConfusion (congrArg ULift.down hbool)

/-- **HTT Example A.2.9.29 (Part 3c)**: `colim : (SimplexCategoryᵒᵖ ⥤ SSet.{s}) ⥤ SSet.{s}` is
NOT a left Quillen functor for the mounted Reedy model structure. -/
theorem not_isQuillenAdjunction_colim_reedy :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{s}
    letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithFibrations simplexReedyCategory.op SSet.{s}
    letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{s}
    letI : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyModelCategory simplexReedyCategory.op SSet.{s}
        simplexReedyCategory_hasTrivialEndomorphisms.op
    ¬ IsQuillenAdjunction (colimConstAdj (J := SimplexCategoryᵒᵖ) (C := SSet.{s})) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{s}
  let : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyCategoryWithFibrations simplexReedyCategory.op SSet.{s}
  let : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{s}
  let : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyModelCategory simplexReedyCategory.op SSet.{s}
      simplexReedyCategory_hasTrivialEndomorphisms.op
  intro hq
  exact not_cofibration_colim_reedyColimCounterexampleMap.{s}
    ((cofibration_iff _).2 (hq.map_cofibration reedyColimCounterexampleMap.{s}
      ((cofibration_iff _).1 reedyColimCounterexampleMap_reedyCofibration.{s})))

/-- Equivalently, `X• ↦ ∫_{Δᵒᵖ}(X•, 1)` on `SSet.{s}` is NOT a left Quillen functor for the
mounted Reedy model structure. -/
theorem not_isQuillenAdjunction_coendTerminal_reedy
    (T : EnrichedTensors SSet.{s} SSet.{s}) (R : EnrichedCotensors SSet.{s} SSet.{s}) :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{s}
    letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithFibrations simplexReedyCategory.op SSet.{s}
    letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{s}
    letI : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyModelCategory simplexReedyCategory.op SSet.{s}
        simplexReedyCategory_hasTrivialEndomorphisms.op
    ¬ IsQuillenAdjunction (simplicialCoendAdjunction T R simplexTerminalDiagram.{s}) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{s}
  let : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyCategoryWithFibrations simplexReedyCategory.op SSet.{s}
  let : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{s}
  let : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyModelCategory simplexReedyCategory.op SSet.{s}
      simplexReedyCategory_hasTrivialEndomorphisms.op
  intro hq
  let e := simplicialCoendTerminalIso T
  have hc := hq.map_cofibration reedyColimCounterexampleMap.{s}
    ((cofibration_iff _).1 reedyColimCounterexampleMap_reedyCofibration.{s})
  have hc' : cofibrations SSet.{s} (colim.map reedyColimCounterexampleMap.{s}) :=
    ((cofibrations SSet.{s}).arrow_mk_iso_iff
      (Arrow.isoMk (e.app _) (e.app _) (e.hom.naturality _).symm)).1 hc
  exact not_cofibration_colim_reedyColimCounterexampleMap.{s} ((cofibration_iff _).2 hc')

/-- **HTT Example A.2.9.29 (Part 4)**: Geometric realization `|X•| = ∫_{Δᵒᵖ}(X•, Δ•)` is a left
Quillen functor for the mounted Reedy model structure on `SimplexCategoryᵒᵖ ⥤ A`. -/
theorem isQuillenAdjunction_geometricRealization_reedy [ModelCategory A]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    (hA : letI := kanQuillenModelCategory.{s}; haveI := kanQuillen_isMonoidalModelCategory.{s};
      IsEnrichedModelCategory SSet.{s} A)
    (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A) :
    letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ A) :=
      reedyCategoryWithCofibrations simplexReedyCategory.op A
    letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ A) :=
      reedyCategoryWithFibrations simplexReedyCategory.op A
    letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ A) :=
      reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ A
    letI : ModelCategory (SimplexCategoryᵒᵖ ⥤ A) :=
      reedyModelCategory simplexReedyCategory.op A simplexReedyCategory_hasTrivialEndomorphisms.op
    IsQuillenAdjunction (geometricRealizationAdjunction T R) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ A) :=
    reedyCategoryWithCofibrations simplexReedyCategory.op A
  let : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ A) :=
    reedyCategoryWithFibrations simplexReedyCategory.op A
  let : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ A) :=
    reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ A
  let : ModelCategory (SimplexCategoryᵒᵖ ⥤ A) :=
    reedyModelCategory simplexReedyCategory.op A simplexReedyCategory_hasTrivialEndomorphisms.op
  let : CategoryWithCofibrations (SimplexCategory ⥤ SSet.{s}) :=
    reedyCategoryWithCofibrations simplexReedyCategory SSet.{s}
  let : CategoryWithFibrations (SimplexCategory ⥤ SSet.{s}) :=
    reedyCategoryWithFibrations simplexReedyCategory SSet.{s}
  let : CategoryWithWeakEquivalences (SimplexCategory ⥤ SSet.{s}) :=
    reedyCategoryWithWeakEquivalences SimplexCategory SSet.{s}
  let : ModelCategory (SimplexCategory ⥤ SSet.{s}) :=
    reedyModelCategory simplexReedyCategory SSet.{s} simplexReedyCategory_hasTrivialEndomorphisms
  have : IsCofibrant SSet.stdSimplex.{s} := isCofibrant_stdSimplex_reedy.{s}
  have hB : IsLeftQuillenBifunctor (simplicialCoendBifunctor T).flip :=
    isLeftQuillenBifunctor_flip.2 (isLeftQuillenBifunctor_simplicialCoend hA T)
  refine ⟨fun X Y f hf ↦ ?_, fun X Y f hf ↦ ?_⟩
  · exact (cofibration_iff _).1
      (hB.map_cofibration SSet.stdSimplex.{s} f ((cofibration_iff f).2 hf)).1
  · obtain ⟨hfc, hfw⟩ := (mem_trivialCofibrations_iff f).1 hf
    exact (hB.map_cofibration SSet.stdSimplex.{s} f hfc).2 hfw

/-- Variant of `isQuillenAdjunction_geometricRealization_reedy` taking
`IsSimplicialModelCategory.{s} A` directly. -/
theorem isQuillenAdjunction_geometricRealization_reedy_of_isSimplicialModelCategory
    [ModelCategory A] [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    (hA : IsSimplicialModelCategory.{s} A)
    (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A) :
    letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ A) :=
      reedyCategoryWithCofibrations simplexReedyCategory.op A
    letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ A) :=
      reedyCategoryWithFibrations simplexReedyCategory.op A
    letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ A) :=
      reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ A
    letI : ModelCategory (SimplexCategoryᵒᵖ ⥤ A) :=
      reedyModelCategory simplexReedyCategory.op A simplexReedyCategory_hasTrivialEndomorphisms.op
    IsQuillenAdjunction (geometricRealizationAdjunction T R) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : IsMonoidalModelCategory SSet.{s} := kanQuillen_isMonoidalModelCategory.{s}
  exact isQuillenAdjunction_geometricRealization_reedy
    (isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hA) T R

/-- Compatibility with HTT Example A.2.9.31 (`BisimplicialDiagonal.realization`): for
`A = SSet.{s}` with its self-enrichment tensors, `geometricRealization` is canonically
isomorphic to `BisimplicialDiagonal.realization` (and hence to `BisimplicialDiagonal.diagonal`). -/
def geometricRealizationSelfIso (X : SimplexCategoryᵒᵖ ⥤ SSet.{s}) :
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    (geometricRealization (selfEnrichedTensors SSet.{s})).obj X ≅
      BisimplicialDiagonal.realization X := by
  haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let e := selfEnrichedTensorsIso SSet.{s}
  refine
    { hom := coendBifunctor.desc (selfEnrichedTensors SSet.{s}).tensorBifunctor.flip
        SSet.stdSimplex.{s} X
        (fun n ↦ ((e.hom.app (X.obj (op n))).app (SSet.stdSimplex.obj n)) ≫
          coend.ι (BisimplicialDiagonal.realizationWeight X) n)
        (fun m n f ↦ by
          have hnat1 := NatTrans.congr_app (e.hom.naturality (X.map f.op)) (SSet.stdSimplex.obj m)
          have hnat2 := (e.hom.app (X.obj (op n))).naturality (SSet.stdSimplex.map f)
          dsimp only [NatTrans.comp_app] at hnat1
          have hcond := coend.condition (BisimplicialDiagonal.realizationWeight X) f
          dsimp only [BisimplicialDiagonal.realizationWeight, Functor.comp_obj, Functor.comp_map,
            Functor.whiskeringLeft_obj_obj, Functor.whiskeringLeft_obj_map] at hcond
          calc ((selfEnrichedTensors SSet.{s}).tensorBifunctor.map (X.map f.op)).app
                  (SSet.stdSimplex.obj m) ≫
                ((e.hom.app (X.obj (op m))).app (SSet.stdSimplex.obj m) ≫
                  coend.ι (BisimplicialDiagonal.realizationWeight X) m)
              = (((selfEnrichedTensors SSet.{s}).tensorBifunctor.map (X.map f.op)).app
                  (SSet.stdSimplex.obj m) ≫
                  (e.hom.app (X.obj (op m))).app (SSet.stdSimplex.obj m)) ≫
                coend.ι (BisimplicialDiagonal.realizationWeight X) m := (Category.assoc _ _ _).symm
            _ = ((e.hom.app (X.obj (op n))).app (SSet.stdSimplex.obj m) ≫
                  ((curriedTensor SSet.{s}).map (X.map f.op)).app (SSet.stdSimplex.obj m)) ≫
                coend.ι (BisimplicialDiagonal.realizationWeight X) m := by rw [hnat1]
            _ = (e.hom.app (X.obj (op n))).app (SSet.stdSimplex.obj m) ≫
                  ((curriedTensor SSet.{s}).obj (X.obj (op n))).map (SSet.stdSimplex.map f) ≫
                  coend.ι (BisimplicialDiagonal.realizationWeight X) n :=
                (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hcond)
            _ = (((selfEnrichedTensors SSet.{s}).tensorBifunctor.obj (X.obj (op n))).map
                  (SSet.stdSimplex.map f) ≫
                  (e.hom.app (X.obj (op n))).app (SSet.stdSimplex.obj n)) ≫
                coend.ι (BisimplicialDiagonal.realizationWeight X) n :=
                (Category.assoc _ _ _).symm.trans
                  (congrArg (· ≫ coend.ι (BisimplicialDiagonal.realizationWeight X) n) hnat2.symm)
            _ = _ := Category.assoc _ _ _)
      inv := coend.desc (fun n ↦ ((e.inv.app (X.obj (op n))).app (SSet.stdSimplex.obj n)) ≫
        coendBifunctor.ι (selfEnrichedTensors SSet.{s}).tensorBifunctor.flip
          SSet.stdSimplex.{s} X n) (fun m n f ↦ by
        have hnat1 := NatTrans.congr_app (e.inv.naturality (X.map f.op)) (SSet.stdSimplex.obj m)
        have hnat2 := (e.inv.app (X.obj (op n))).naturality (SSet.stdSimplex.map f)
        dsimp only [NatTrans.comp_app] at hnat1
        have hcond := coend_condition (selfEnrichedTensors SSet.{s}).tensorBifunctor.flip
          SSet.stdSimplex.{s} X f
        calc ((curriedTensor SSet.{s}).map (X.map f.op)).app (SSet.stdSimplex.obj m) ≫
              ((e.inv.app (X.obj (op m))).app (SSet.stdSimplex.obj m) ≫
                coendBifunctor.ι (selfEnrichedTensors SSet.{s}).tensorBifunctor.flip
                  SSet.stdSimplex.{s} X m)
            = (((curriedTensor SSet.{s}).map (X.map f.op)).app (SSet.stdSimplex.obj m) ≫
                (e.inv.app (X.obj (op m))).app (SSet.stdSimplex.obj m)) ≫
              coendBifunctor.ι (selfEnrichedTensors SSet.{s}).tensorBifunctor.flip
                SSet.stdSimplex.{s} X m := (Category.assoc _ _ _).symm
          _ = ((e.inv.app (X.obj (op n))).app (SSet.stdSimplex.obj m) ≫
                ((selfEnrichedTensors SSet.{s}).tensorBifunctor.map (X.map f.op)).app
                  (SSet.stdSimplex.obj m)) ≫
              coendBifunctor.ι (selfEnrichedTensors SSet.{s}).tensorBifunctor.flip
                SSet.stdSimplex.{s} X m := by rw [hnat1]
          _ = (e.inv.app (X.obj (op n))).app (SSet.stdSimplex.obj m) ≫
                ((selfEnrichedTensors SSet.{s}).tensorBifunctor.obj (X.obj (op n))).map
                  (SSet.stdSimplex.map f) ≫
                coendBifunctor.ι (selfEnrichedTensors SSet.{s}).tensorBifunctor.flip
                  SSet.stdSimplex.{s} X n := by
              rw [Category.assoc]; exact congrArg (_ ≫ ·) hcond
          _ = (((curriedTensor SSet.{s}).obj (X.obj (op n))).map (SSet.stdSimplex.map f) ≫
                (e.inv.app (X.obj (op n))).app (SSet.stdSimplex.obj n)) ≫
              coendBifunctor.ι (selfEnrichedTensors SSet.{s}).tensorBifunctor.flip
                SSet.stdSimplex.{s} X n := by
              rw [← Category.assoc, ← hnat2]
          _ = _ := Category.assoc _ _ _)
      hom_inv_id := by
        apply coendBifunctor.hom_ext
        intro n
        erw [coendBifunctor.ι_desc_assoc, Category.assoc, coend.ι_desc, Category.comp_id,
          ← Category.assoc]
        have h := NatTrans.congr_app (NatTrans.congr_app e.hom_inv_id (X.obj (op n)))
          (SSet.stdSimplex.obj n)
        dsimp only [NatTrans.comp_app, NatTrans.id_app] at h
        rw [h]
        exact Category.id_comp _
      inv_hom_id := by
        refine coend.hom_ext (F := BisimplicialDiagonal.realizationWeight X) fun n ↦ ?_
        erw [coend.ι_desc_assoc, Category.assoc, coendBifunctor.ι_desc, Category.comp_id,
          ← Category.assoc]
        have h := NatTrans.congr_app (NatTrans.congr_app e.inv_hom_id (X.obj (op n)))
          (SSet.stdSimplex.obj n)
        dsimp only [NatTrans.comp_app, NatTrans.id_app] at h
        exact (congrArg (· ≫ coend.ι (BisimplicialDiagonal.realizationWeight X) n) h).trans
          (Category.id_comp _) }

/-- Cowedge-leg-preserving natural isomorphism identifying the mounted
`ReedyCategory.coendBifunctor (J := SimplexCategory) T.tensor.flip` with
`SimplicialHomotopyColimitRealization.weightedCoendFunctor T K` (HTT Corollary A.2.9.30). -/
def coendBifunctorIsoWeightedCoend [HasColimitsOfSize.{0, 0} A]
    (T : SimplicialTensorCotensor (C := A)) (K : SimplexCategory ⥤ SSet.{s}) :
    (ReedyCategory.coendBifunctor (J := SimplexCategory) T.tensor.flip).obj K ≅
      SimplicialHomotopyColimitRealization.weightedCoendFunctor T K :=
  NatIso.ofComponents
    (fun X ↦
      { hom := coendBifunctor.desc T.tensor.flip K X
          (fun m ↦ SimplicialHomotopyColimitRealization.weightedCoendι T X K m)
          (fun _ _ a ↦ SimplicialHomotopyColimitRealization.weightedCoendι_condition T X K a)
        inv := SimplicialHomotopyColimitRealization.weightedCoendDesc T X K
          (fun m ↦ coendBifunctor.ι T.tensor.flip K X m)
          (fun _ _ a ↦ coend_condition T.tensor.flip K X a)
        hom_inv_id := by
          apply coendBifunctor.hom_ext
          intro m
          rw [coendBifunctor.ι_desc_assoc, SimplicialHomotopyColimitRealization.weightedCoendι_desc,
            Category.comp_id]
        inv_hom_id := by
          apply SimplicialHomotopyColimitRealization.weightedCoend_hom_ext
          intro m
          rw [SimplicialHomotopyColimitRealization.weightedCoendι_desc_assoc,
            coendBifunctor.ι_desc, Category.comp_id] })
    (fun {X Y} f ↦ by
      apply coendBifunctor.hom_ext
      intro m
      rw [coend_ι_mapRight_assoc, coendBifunctor.ι_desc, coendBifunctor.ι_desc_assoc,
        SimplicialHomotopyColimitRealization.weightedCoendι_map]
      rfl)

/-- The leg comparison `coendBifunctorIsoWeightedCoend` sends each cowedge leg `coendBifunctor.ι`
strictly to `SimplicialHomotopyColimitRealization.weightedCoendι`. -/
@[reassoc (attr := simp)]
theorem ι_coendBifunctorIsoWeightedCoend_hom [HasColimitsOfSize.{0, 0} A]
    (T : SimplicialTensorCotensor (C := A)) (K : SimplexCategory ⥤ SSet.{s})
    (X : SimplexCategoryᵒᵖ ⥤ A) (m : SimplexCategory) :
    coendBifunctor.ι T.tensor.flip K X m ≫ (coendBifunctorIsoWeightedCoend T K).hom.app X =
      SimplicialHomotopyColimitRealization.weightedCoendι T X K m :=
  coendBifunctor.ι_desc T.tensor.flip K X _
    (fun _ _ a ↦ SimplicialHomotopyColimitRealization.weightedCoendι_condition T X K a) m

/-- Specialization of `coendBifunctorIsoWeightedCoend` at `K = Δ•`: identifies the mounted
Reedy coend realization with `SimplicialHomotopyColimitRealization.realizationFunctor T`. -/
def coendRealizationIsoWeightedRealization [HasColimitsOfSize.{0, 0} A]
    (T : SimplicialTensorCotensor (C := A)) :
    (ReedyCategory.coendBifunctor (J := SimplexCategory) T.tensor.flip).obj SSet.stdSimplex.{s} ≅
      SimplicialHomotopyColimitRealization.realizationFunctor T :=
  coendBifunctorIsoWeightedCoend T SSet.stdSimplex.{s}

end ExampleA2929

end

end HigherToposTheory.ReedyCoendExamples
