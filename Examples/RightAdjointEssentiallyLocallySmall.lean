module

import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Products.Basic
import HigherToposTheory.Chapter1.KanComplexes
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter5.RightAdjointEssentiallyLocallySmall
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
# Examples and regressions for HTT Remark 5.5.2.10

This module exercises `exists_rightAdjoint_iff_preservesSmallColimits_of_isLocallySmall` and
`exists_rightAdjoint_iff_preservesSmallColimits_of_isIndAccessible` (HTT Remark 5.5.2.10) on
moving, non-cocomplete, and strictly larger-ambient targets, together with negative controls:

1. **Strict larger-ambient Book witness (`SSet.{u + 2}`, `StrictAmbientBookWitness`)**:
   `C = nerve (ULift.{u + 2} Bool)` is presentable at smallness `u` in ambient `SSet.{u + 2}`;
   `D = nerve (ULift.{u + 2} Bool × StarObj (Type (u + 1)))` is locally `u`-small, non-cocomplete
   (no binary coproduct of two distinct leaves), and has non-`u + 1`-small vertex type.
   `F = nerveMap (fun b ↦ (b, StarObj.root))` is genuinely moving (`F(false) ≠ F(true)`) and
   invokes `exists_rightAdjoint_iff_preservesSmallColimits_of_isLocallySmall` in both directions.
2. **Literal `IsIndAccessible` Book witness and negative control (`SSet.{u + 1}`,
   `LiteralIndAccessibleBookWitness`)**:
   - Positive moving non-cocomplete witness invoking
     `exists_rightAdjoint_iff_preservesSmallColimits_of_isIndAccessible` on
     `nerve (ULift.{u + 1} (ULift.{u} Bool)) ⟶ nerve (ULift.{u + 1} (ULift.{u} Bool) × StarObj (ULift.{u + 1} Bool))`.
   - Negative control showing that the constant functor at `true` on
     `nerve (ULift.{u + 1} (ULift.{u} Bool))` fails to preserve the empty colimit and therefore
     admits no right adjoint by `exists_rightAdjoint_iff_preservesSmallColimits_of_isIndAccessible`.
3. **Essential local smallness without degreewise smallness (`LargeContractibleMapping`)**:
   Adapted from `@Yonoha`'s construction in
   [Hub #4080#issuecomment-8035969360](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4080#issuecomment-8035969360):
   the 1-coskeleton `K(L)` of the one-vertex reflexive graph with loop set `L = Type (u + 1)`
   in `SSet.{u + 2}` is a contractible Kan complex (hence `IsLocallySmallQuasicategory.{u, u + 2}`),
   while `(rightMappingSpace k k) _⦋0⦌` is not `Small.{u}`.
4. **Ordinary moving non-cocomplete and strict larger-ambient regressions
   (`NonCocompleteTarget`, `LargeAmbientTarget`)**:
   Adapted from `@Yonoha`'s witnesses in
   [Hub #4080#issuecomment-8029327081](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4080#issuecomment-8029327081)
   (`Type u × FintypeCat.{u}`, proving `no_countable_coproduct` and `moving_maps_distinct`) and
   [Hub #4080#issuecomment-8030837270](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4080#issuecomment-8030837270)
   (`Type u × StarObj (Type (u + 1))`, proving `no_binary_coproduct`, `no_lower_object_model`, and
   `target_vertices_not_small`).
-/

open CategoryTheory CategoryTheory.Limits Opposite SSet
open HigherToposTheory HigherToposTheory.PresheafAmbient
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.Examples.RightAdjointEssentiallyLocallySmall

noncomputable section

/-! ### Shared star category (adapted from `@Yonoha`, Hub #4080#issuecomment-8030837270) -/

inductive StarObj (A : Type v) : Type v where
  | root
  | leaf (a : A)

namespace StarObj

def Rel {A : Type v} (x y : StarObj A) : Prop :=
  match x with
  | .root => True
  | .leaf a => y = .leaf a

theorem rel_refl {A : Type v} (x : StarObj A) : Rel x x := by
  cases x <;> simp [Rel]

theorem rel_trans {A : Type v} {x y z : StarObj A} (h : Rel x y) (k : Rel y z) : Rel x z := by
  cases x with
  | root => trivial
  | leaf a =>
    change y = .leaf a at h
    subst y
    exact k

instance {A : Type v} : SmallCategory (StarObj A) where
  Hom x y := ULift.{v} (PLift (Rel x y))
  id x := ⟨⟨rel_refl x⟩⟩
  comp f g := ⟨⟨rel_trans f.down.down g.down.down⟩⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

instance {A : Type v} (x y : StarObj A) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (ULift.{v} (PLift (Rel x y))))

def fromRoot {A : Type v} (x : StarObj A) : (root : StarObj A) ⟶ x := ⟨⟨trivial⟩⟩

theorem leaf_hom_target {A : Type v} {a : A} {x : StarObj A} (f : leaf a ⟶ x) : x = leaf a :=
  f.down.down

end StarObj

/-! ### Helpers for thin nerves and binary coproduct obstructions -/

/-- A discrete two-object small category in `Type v`, so its nerve lives in `SSet.{v}`. -/
private inductive TwoObj : Type v where
  | zero
  | one

private instance : SmallCategory TwoObj.{v} where
  Hom x y := ULift.{v} (PLift (x = y))
  id _ := ⟨⟨rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

private instance (x y : TwoObj.{v}) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (ULift.{v} (PLift (x = y))))

private theorem small_nerve_twoObj :
    FunctorToTypes.Small.{u} (nerve TwoObj.{v}) := by
  rintro ⟨⟨n⟩⟩
  change Small.{u} (ComposableArrows TwoObj.{v} n)
  let toBool : TwoObj.{v} → ULift.{u} Bool := fun x ↦
    match x with
    | .zero => ULift.up false
    | .one => ULift.up true
  have hBoolInj : Function.Injective toBool := by
    intro a b hab
    cases a <;> cases b <;> simp [toBool] at hab ⊢
  refine small_of_injective.{u}
    (f := fun σ : ComposableArrows TwoObj.{v} n ↦ toBool (σ.obj 0)) ?_
  intro σ₁ σ₂ h
  have h0 : σ₁.obj 0 = σ₂.obj 0 := hBoolInj h
  refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ Subsingleton.elim _ _)
  have h1 : σ₁.obj 0 = σ₁.obj i := (σ₁.map (homOfLE (Nat.zero_le i))).down.down
  have h2 : σ₂.obj 0 = σ₂.obj i := (σ₂.map (homOfLE (Nat.zero_le i))).down.down
  exact h1.symm.trans (h0.trans h2)

private theorem subsingleton_rightMappingSpace_nerve {C : Type v} [SmallCategory C]
    (hThin : ∀ a b : C, Subsingleton (a ⟶ b))
    (x y : (nerve C) _⦋0⦌) (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((HigherToposTheory.rightMappingSpace x y).obj d) := by
  refine ⟨fun s₁ s₂ ↦ ?_⟩
  obtain ⟨⟨n⟩⟩ := d
  apply (SSet.yonedaEquiv (X := HigherToposTheory.rightMappingSpace x y)).symm.injective
  apply (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[n] : SSet.{v}) x y).injective
  apply Subtype.ext
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro α
  let f₁ := HigherToposTheory.rightMappingSpaceHomEquiv (Δ[n] : SSet.{v}) x y
    (SSet.yonedaEquiv.symm s₁)
  let f₂ := HigherToposTheory.rightMappingSpaceHomEquiv (Δ[n] : SSet.{v}) x y
    (SSet.yonedaEquiv.symm s₂)
  let σ₁ : ComposableArrows C m := f₁.val.app (op ⦋m⦌) α
  let σ₂ : ComposableArrows C m := f₂.val.app (op ⦋m⦌) α
  have hobj : ∀ i : Fin (m + 1), σ₁.obj i = σ₂.obj i := by
    intro i
    let v0 : (simplicialRightCone (Δ[n] : SSet.{v})) _⦋0⦌ :=
      (simplicialRightCone (Δ[n] : SSet.{v})).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op α
    have h₁ : σ₁.obj i = nerveEquiv (f₁.val.app (op ⦋0⦌) v0) := by
      have hnat := ConcreteCategory.congr_hom
        (f₁.val.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op) α
      exact congrArg nerveEquiv hnat.symm
    have h₂ : σ₂.obj i = nerveEquiv (f₂.val.app (op ⦋0⦌) v0) := by
      have hnat := ConcreteCategory.congr_hom
        (f₂.val.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op) α
      exact congrArg nerveEquiv hnat.symm
    rw [h₁, h₂]
    rcases simplicialJoin_vertex_mem_range (Δ[n] : SSet.{v}) (Δ[0] : SSet.{v}) v0 with
      ⟨k, hk⟩ | ⟨p, hp⟩
    · have hl₁ := ConcreteCategory.congr_hom (NatTrans.congr_app f₁.property.1 (op ⦋0⦌)) k
      have hl₂ := ConcreteCategory.congr_hom (NatTrans.congr_app f₂.property.1 (op ⦋0⦌)) k
      rw [← hk]
      exact congrArg nerveEquiv (hl₁.trans hl₂.symm)
    · have hr₁ := ConcreteCategory.congr_hom (NatTrans.congr_app f₁.property.2 (op ⦋0⦌)) p
      have hr₂ := ConcreteCategory.congr_hom (NatTrans.congr_app f₂.property.2 (op ⦋0⦌)) p
      rw [← hp]
      exact congrArg nerveEquiv (hr₁.trans hr₂.symm)
  exact ComposableArrows.ext hobj (fun i hi ↦ Subsingleton.elim _ _)

private theorem isLocallySmallQuasicategory_nerve_thin {C : Type v} [SmallCategory C]
    (hThin : ∀ a b : C, Subsingleton (a ⟶ b)) :
    IsLocallySmallQuasicategory.{u, v} (nerve C) := by
  intro x y
  have : ∀ d, Subsingleton ((HigherToposTheory.rightMappingSpace x y).obj d) :=
    subsingleton_rightMappingSpace_nerve hThin x y
  refine ⟨HigherToposTheory.rightMappingSpace x y, fun d ↦ inferInstance,
    rightMappingSpace_kanComplex x y, 𝟙 _, simplicialGeometricWeakEquivalences.id_mem _⟩

/-- Every right cone `c : K▷ ⟶ nerve C` produces an ordinary morphism from `c(k)` to the apex
for each vertex `k` of `K`. -/
private def coneLegHom {K : SSet.{v}} {C : Type v} [SmallCategory C]
    (c : simplicialRightCone K ⟶ nerve C) (k : K _⦋0⦌) :
    nerveEquiv ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) ⟶
      nerveEquiv (colimitConeApex c) := by
  let ck : (Δ[0] : SSet.{v}) ⟶ K := SSet.const k
  let jMap : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{v}) Δ[0] ⟶
      simplicialRightCone K :=
    simplicialJoinBifunctor.map (ck ×ₘ 𝟙 Δ[0])
  let leg : (Δ[1] : SSet.{v}) ⟶ nerve C :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0).inv ≫ jMap ≫ c
  let σ : ComposableArrows C 1 := SSet.yonedaEquiv leg
  have h0 : σ.obj 0 = nerveEquiv ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) := by
    have hδ : stdSimplex.δ (1 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] := by
      rw [Iso.comp_inv_eq]
      exact (congrArg stdSimplex.map (by ext j; fin_cases j; rfl)).trans
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).symm
    have hcomp : stdSimplex.δ (1 : Fin 2) ≫ leg =
        SSet.const ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) := by
      calc
        stdSimplex.δ (1 : Fin 2) ≫ leg
            = (stdSimplex.δ (1 : Fin 2) ≫
                (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0).inv) ≫
                jMap ≫ c := (Category.assoc _ _ _).symm
        _ = LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] ≫
              jMap ≫ c := by rw [hδ]
        _ = (ck ≫ simplicialRightConeDiagram.app K) ≫ c := by
              rw [← Category.assoc]
              exact congrArg (· ≫ c)
                (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality ck (𝟙 Δ[0]))
        _ = ck ≫ simplicialRightConeDiagram.app K ≫ c := Category.assoc _ _ _
        _ = SSet.const ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) :=
              SSet.const_comp k (simplicialRightConeDiagram.app K ≫ c)
    have hEq := congrArg SSet.yonedaEquiv hcomp
    rw [SSet.yonedaEquiv_const] at hEq
    have hObj : σ.obj 0 = nerveEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ leg)) := by
      have hNat : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ leg) =
          (nerve C).map (SimplexCategory.δ (1 : Fin 2)).op σ := by
        rw [SSet.yonedaEquiv_comp]
        exact ConcreteCategory.congr_hom
          (leg.naturality (SimplexCategory.δ (1 : Fin 2)).op)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      rw [hNat]
      rfl
    exact hObj.trans (congrArg nerveEquiv hEq)
  have h1 : σ.obj 1 = nerveEquiv (colimitConeApex c) := by
    have hδ : stdSimplex.δ (0 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] := by
      rw [Iso.comp_inv_eq]
      exact (congrArg stdSimplex.map (by ext j; fin_cases j; rfl)).trans
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).symm
    have hcomp : stdSimplex.δ (0 : Fin 2) ≫ leg = SSet.const (colimitConeApex c) := by
      calc
        stdSimplex.δ (0 : Fin 2) ≫ leg
            = (stdSimplex.δ (0 : Fin 2) ≫
                (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0).inv) ≫
                jMap ≫ c := (Category.assoc _ _ _).symm
        _ = LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] ≫
              jMap ≫ c := by rw [hδ]
        _ = (𝟙 Δ[0] ≫ simplicialRightConePoint.app K) ≫ c := by
              rw [← Category.assoc]
              exact congrArg (· ≫ c)
                (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality ck (𝟙 Δ[0]))
        _ = simplicialRightConePoint.app K ≫ c := by rw [Category.id_comp]
        _ = SSet.const (colimitConeApex c) := by
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_const]
              rfl
    have hEq := congrArg SSet.yonedaEquiv hcomp
    rw [SSet.yonedaEquiv_const] at hEq
    have hObj : σ.obj 1 = nerveEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ leg)) := by
      have hNat : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ leg) =
          (nerve C).map (SimplexCategory.δ (0 : Fin 2)).op σ := by
        rw [SSet.yonedaEquiv_comp]
        exact ConcreteCategory.congr_hom
          (leg.naturality (SimplexCategory.δ (0 : Fin 2)).op)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      rw [hNat]
      rfl
    exact hObj.trans (congrArg nerveEquiv hEq)
  exact eqToHom h0.symm ≫ σ.hom ≫ eqToHom h1

/-- A product category `B × StarObj A` with two distinct `a₁ ≠ a₂ : A` fails to admit binary
coproducts in its nerve, hence `¬ AdmitsSmallColimits`. -/
private theorem not_admitsSmallColimits_nerve_prod_star {B A : Type v} [SmallCategory B]
    (b₀ : B) {a₁ a₂ : A} (hne : a₁ ≠ a₂) :
    ¬ AdmitsSmallColimits.{u, v} (nerve (B × StarObj A)) := by
  intro hCol
  let K : SSet.{v} := nerve TwoObj.{v}
  let : FunctorToTypes.Small.{u} K := small_nerve_twoObj.{u, v}
  let Dfun : TwoObj.{v} ⥤ B × StarObj A :=
    { obj := fun x ↦ match x with
        | .zero => (b₀, StarObj.leaf a₁)
        | .one => (b₀, StarObj.leaf a₂)
      map := fun {x y} f ↦ by
        cases f.down.down
        exact 𝟙 _
      map_id := fun _ ↦ rfl
      map_comp := fun {x y z} f g ↦ by
        cases f.down.down
        cases g.down.down
        simp }
  obtain ⟨c, hcBase, -⟩ := hCol (K := K) (nerveMap Dfun)
  let k₁ : K _⦋0⦌ := ComposableArrows.mk₀ TwoObj.zero
  let k₂ : K _⦋0⦌ := ComposableArrows.mk₀ TwoObj.one
  let f₁ := coneLegHom c k₁
  let f₂ := coneLegHom c k₂
  have hv₁ : nerveEquiv ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k₁) =
      (b₀, StarObj.leaf a₁) := by
    rw [hcBase]; rfl
  have hv₂ : nerveEquiv ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k₂) =
      (b₀, StarObj.leaf a₂) := by
    rw [hcBase]; rfl
  have h₁ : (nerveEquiv (colimitConeApex c)).2 = StarObj.leaf a₁ :=
    StarObj.leaf_hom_target (eqToHom (congrArg Prod.snd hv₁.symm) ≫ f₁.2)
  have h₂ : (nerveEquiv (colimitConeApex c)).2 = StarObj.leaf a₂ :=
    StarObj.leaf_hom_target (eqToHom (congrArg Prod.snd hv₂.symm) ≫ f₂.2)
  exact hne (StarObj.leaf.inj (h₁.symm.trans h₂))

/-! ### Part 1: Strict larger-ambient Book witness (`SSet.{u + 2}`) -/

namespace StrictAmbientBookWitness

abbrev Ccat := ULift.{u + 2} Bool
abbrev Dcat := ULift.{u + 2} Bool × StarObj (Type (u + 1))

def Ffun : Ccat.{u} ⥤ Dcat.{u} where
  obj b := (b, StarObj.root)
  map f := (f, 𝟙 _)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev Gfun : Dcat.{u} ⥤ Ccat.{u} := CategoryTheory.Prod.fst _ _

def adjCat : Ffun.{u} ⊣ Gfun.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Y ↦
        { toFun := fun f ↦ f.1
          invFun := fun f ↦ (f, StarObj.fromRoot Y.2)
          left_inv := fun _ ↦ CategoryTheory.Prod.hom_ext rfl (Subsingleton.elim _ _)
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦
        CategoryTheory.Prod.hom_ext rfl (Subsingleton.elim _ _)
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- `nerve (ULift.{u + 2} Bool)` is presentable at smallness `u` in strict larger ambient
`SSet.{u + 2}`. -/
theorem isPresentable_source :
    IsPresentableQuasicategory.{u, u + 2} (nerve Ccat.{u}) := by
  have h1 : IsPresentableQuasicategory.{u, u + 1} (nerve (ULift.{u + 1} (ULift.{u} Bool))) :=
    isPresentableQuasicategory_nerve_ulift_iff_isLUB.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩
  have h2 : IsPresentableQuasicategory.{u, u + 2}
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj (nerve (ULift.{u + 1} (ULift.{u} Bool)))) :=
    (IsPresentableQuasicategory.ulift_iff.{u, u + 1} _).2 h1
  let eNerve : (SSet.uliftFunctor.{u + 2, u + 1}).obj (nerve (ULift.{u + 1} (ULift.{u} Bool))) ≅
      nerve Ccat.{u} :=
    NatIso.ofComponents (fun d ↦ Equiv.toIso
      { toFun := fun σ ↦
          { obj := fun i ↦ ULift.up (σ.down.obj i).down.down
            map := fun h ↦ ⟨⟨(σ.down.map h).down.down⟩⟩ }
        invFun := fun σ ↦ ULift.up
          { obj := fun i ↦ ULift.up (ULift.up (σ.obj i).down)
            map := fun h ↦ ⟨⟨(σ.map h).down.down⟩⟩ }
        left_inv := fun σ ↦ by
          apply ULift.ext
          exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
        right_inv := fun σ ↦
          ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _) })
      (by
        intro X Y f
        apply ConcreteCategory.hom_ext
        intro σ
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (nerve (ULift.{u + 1} (ULift.{u} Bool)))).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  exact (isPresentableQuasicategory_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso eNerve.hom)).1 h2

/-- `nerve Dcat` is locally `u`-small in `SSet.{u + 2}`. -/
theorem isLocallySmall_target :
    IsLocallySmallQuasicategory.{u, u + 2} (nerve Dcat.{u}) :=
  isLocallySmallQuasicategory_nerve_thin (C := Dcat.{u}) fun _ _ ↦
    ⟨fun f g ↦ CategoryTheory.Prod.hom_ext (Subsingleton.elim f.1 g.1)
      (Subsingleton.elim f.2 g.2)⟩

/-- `nerve Dcat` has non-`u + 1`-small vertex type (genuinely strict larger ambient). -/
theorem target_vertices_not_small :
    ¬ Small.{u + 1} ((nerve Dcat.{u}) _⦋0⦌) := by
  intro h
  let : Small.{u + 1} (ComposableArrows Dcat.{u} 0) := h
  have hInj : Function.Injective (fun A : Type (u + 1) ↦
      (nerveEquiv : ComposableArrows Dcat.{u} 0 ≃ Dcat.{u}).symm
        (ULift.up false, StarObj.leaf A)) := by
    intro A B hAB
    have hEq := (nerveEquiv : ComposableArrows Dcat.{u} 0 ≃ Dcat.{u}).symm.injective hAB
    exact StarObj.leaf.inj (congrArg Prod.snd hEq)
  exact not_small_type.{u + 1, 0} (small_of_injective hInj)

/-- `nerve Dcat` is NOT cocomplete: the two leaves `PEmpty` and `PUnit` have no binary coproduct. -/
theorem target_not_cocomplete :
    ¬ AdmitsSmallColimits.{u, u + 2} (nerve Dcat.{u}) := by
  have hne : (PEmpty.{u + 2} : Type (u + 1)) ≠ (PUnit.{u + 2} : Type (u + 1)) := by
    intro h
    exact PEmpty.elim (cast h.symm PUnit.unit)
  exact not_admitsSmallColimits_nerve_prod_star (B := Ccat.{u}) (ULift.up false) hne

/-- `nerveMap Ffun` is genuinely moving (not constant on vertices). -/
theorem moving_vertices_distinct :
    (nerveMap Ffun.{u}).app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up false)) ≠
      (nerveMap Ffun.{u}).app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up true)) := by
  intro h
  have hEq := congrArg (fun σ ↦ (nerveEquiv σ).1.down) h
  exact Bool.false_ne_true hEq

/-- Direct invocation of HTT Remark 5.5.2.10 in strict larger ambient `SSet.{u + 2}`:
`nerveMap Ffun` preserves all `u`-small colimits and admits a right adjoint. -/
theorem preservesSmallColimits_Ffun :
    PreservesSmallColimits.{u, u + 2} (nerveMap Ffun.{u}) :=
  (exists_rightAdjoint_iff_preservesSmallColimits_of_isLocallySmall.{u, u + 2}
    isPresentable_source isLocallySmall_target (nerveMap Ffun.{u})).1
    ⟨nerveMap Gfun.{u}, isQuasicategoryLeftAdjoint_nerveMap adjCat.{u}⟩

theorem exists_rightAdjoint_from_colimits :
    ∃ G : nerve Dcat.{u} ⟶ nerve Ccat.{u}, IsQuasicategoryLeftAdjoint (nerveMap Ffun.{u}) G :=
  (exists_rightAdjoint_iff_preservesSmallColimits_of_isLocallySmall.{u, u + 2}
    isPresentable_source isLocallySmall_target (nerveMap Ffun.{u})).2
    preservesSmallColimits_Ffun

end StrictAmbientBookWitness

/-! ### Part 2: Literal `IsIndAccessible` Book witness and negative control (`SSet.{u + 1}`) -/

namespace LiteralIndAccessibleBookWitness

abbrev Ccat := ULift.{u + 1} (ULift.{u} Bool)
abbrev Dcat := Ccat.{u} × StarObj (ULift.{u + 1} Bool)

def Ffun : Ccat.{u} ⥤ Dcat.{u} where
  obj b := (b, StarObj.root)
  map f := (f, 𝟙 _)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev Gfun : Dcat.{u} ⥤ Ccat.{u} := CategoryTheory.Prod.fst _ _

def adjCat : Ffun.{u} ⊣ Gfun.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Y ↦
        { toFun := fun f ↦ f.1
          invFun := fun f ↦ (f, StarObj.fromRoot Y.2)
          left_inv := fun _ ↦ CategoryTheory.Prod.hom_ext rfl (Subsingleton.elim _ _)
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦
        CategoryTheory.Prod.hom_ext rfl (Subsingleton.elim _ _)
      homEquiv_naturality_right := fun _ _ ↦ rfl }

theorem isIndAccessible_and_cocomplete_source :
    IsIndAccessible.{u} (nerve Ccat.{u}) ∧ AdmitsSmallColimits.{u, u + 1} (nerve Ccat.{u}) :=
  (isIndAccessible_and_admitsSmallColimits_nerve_iff_isLUB (ULift.{u} Bool)).2
    fun s ↦ ⟨sSup s, isLUB_sSup s⟩

theorem isLocallySmall_target :
    IsLocallySmallQuasicategory.{u, u + 1} (nerve Dcat.{u}) :=
  isLocallySmallQuasicategory_nerve_thin (C := Dcat.{u}) fun _ _ ↦
    ⟨fun f g ↦ CategoryTheory.Prod.hom_ext (Subsingleton.elim f.1 g.1)
      (Subsingleton.elim f.2 g.2)⟩

theorem target_not_cocomplete :
    ¬ AdmitsSmallColimits.{u, u + 1} (nerve Dcat.{u}) :=
  not_admitsSmallColimits_nerve_prod_star (B := Ccat.{u}) (ULift.up (ULift.up false))
    (fun h ↦ Bool.false_ne_true (congrArg ULift.down h))

/-- Positive witness invoking `exists_rightAdjoint_iff_preservesSmallColimits_of_isIndAccessible`
on a moving functor into a non-cocomplete locally `u`-small target. -/
theorem preservesSmallColimits_Ffun :
    PreservesSmallColimits.{u, u + 1} (nerveMap Ffun.{u}) :=
  (exists_rightAdjoint_iff_preservesSmallColimits_of_isIndAccessible
    isIndAccessible_and_cocomplete_source isLocallySmall_target (nerveMap Ffun.{u})).1
    ⟨nerveMap Gfun.{u}, isQuasicategoryLeftAdjoint_nerveMap adjCat.{u}⟩

theorem exists_rightAdjoint_Ffun :
    ∃ G : nerve Dcat.{u} ⟶ nerve Ccat.{u}, IsQuasicategoryLeftAdjoint (nerveMap Ffun.{u}) G :=
  (exists_rightAdjoint_iff_preservesSmallColimits_of_isIndAccessible
    isIndAccessible_and_cocomplete_source isLocallySmall_target (nerveMap Ffun.{u})).2
    preservesSmallColimits_Ffun

/-- Negative control: the constant functor `constTop` sending every vertex of `nerve Ccat` to
`true` does NOT preserve the empty colimit, hence admits NO right adjoint by
`exists_rightAdjoint_iff_preservesSmallColimits_of_isIndAccessible`. -/
def constTop : nerve Ccat.{u} ⟶ nerve Ccat.{u} :=
  SSet.const (ComposableArrows.mk₀ (ULift.up (ULift.up true)))

theorem not_preservesSmallColimits_constTop :
    ¬ PreservesSmallColimits.{u, u + 1} constTop.{u} := by
  intro hPres
  let K : SSet.{u + 1} := (⊥ : Subcomplex (Δ[0] : SSet.{u + 1})).toSSet
  let : FunctorToTypes.Small.{u} K := fun _ ↦
    ⟨PEmpty.{u + 1}, ⟨{ toFun := fun x ↦ False.elim x.property
                        invFun := PEmpty.elim
                        left_inv := fun x ↦ False.elim x.property
                        right_inv := fun x ↦ PEmpty.elim x }⟩⟩
  let emptyMap : K ⟶ nerve Ccat.{u} :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ False.elim x.property
      naturality := fun _ _ _ ↦ by ext x; exact False.elim x.property }
  obtain ⟨c, -, hc⟩ := isIndAccessible_and_cocomplete_source.{u}.2 (K := K) emptyMap
  have hcTop : IsColimitDiagram (c ≫ constTop.{u}) := hPres c hc
  have hLUB := (isColimitDiagram_nerve_iff (c ≫ constTop.{u})).1 hcTop
  have hle : rightConeApex (c ≫ constTop.{u}) ≤ ULift.up (ULift.up false) := by
    apply hLUB.2
    rintro _ ⟨k, rfl⟩
    exact False.elim k.property
  have htrue : rightConeApex (c ≫ constTop.{u}) = ULift.up (ULift.up true) := rfl
  rw [htrue] at hle
  have hb : (true : Bool) ≤ false := hle
  exact Bool.noConfusion (hb rfl)

theorem not_exists_rightAdjoint_constTop :
    ¬ ∃ G : nerve Ccat.{u} ⟶ nerve Ccat.{u}, IsQuasicategoryLeftAdjoint constTop.{u} G := by
  have hLoc : IsLocallySmallQuasicategory.{u, u + 1} (nerve Ccat.{u}) :=
    isLocallySmallQuasicategory_nerve_thin (C := Ccat.{u}) fun _ _ ↦ inferInstance
  rw [exists_rightAdjoint_iff_preservesSmallColimits_of_isIndAccessible
    isIndAccessible_and_cocomplete_source hLoc]
  exact not_preservesSmallColimits_constTop

end LiteralIndAccessibleBookWitness

/-! ### Part 3: Essential local smallness without degreewise smallness
    (adapted from `@Yonoha`, Hub #4080#issuecomment-8035969360) -/

namespace LargeContractibleMapping

/-- The 1-coskeleton `K(L)` of the reflexive graph with one vertex and loop set `L` (degenerate
edge `e : L`): an `n`-simplex assigns an element of `L` to each strictly increasing pair
`i < j` in `Fin (n + 1)`. -/
def K (L : Type v) (e : L) : SSet.{v} where
  obj n := ∀ i j : Fin (n.unop.len + 1), i < j → L
  map f := TypeCat.ofHom fun x i j hij ↦
    if h : f.unop.toOrderHom i < f.unop.toOrderHom j then
      x (f.unop.toOrderHom i) (f.unop.toOrderHom j) h
    else
      e
  map_id n := by
    ext x i j hij
    change (if h : i < j then x i j h else e) = x i j hij
    simp [hij]
  map_comp f g := by
    ext x i j hij
    change (if h : f.unop.toOrderHom (g.unop.toOrderHom i) <
          f.unop.toOrderHom (g.unop.toOrderHom j) then _ else e) =
      if h1 : g.unop.toOrderHom i < g.unop.toOrderHom j then
        if h2 : f.unop.toOrderHom (g.unop.toOrderHom i) <
            f.unop.toOrderHom (g.unop.toOrderHom j) then _ else e
      else e
    by_cases h1 : g.unop.toOrderHom i < g.unop.toOrderHom j
    · simp [h1]
    · have heq : g.unop.toOrderHom i = g.unop.toOrderHom j :=
        le_antisymm (g.unop.toOrderHom.monotone hij.le) (not_lt.mp h1)
      simp [heq]

/-- The unique vertex of `K L e`. -/
def vertex (L : Type v) (e : L) : (K L e) _⦋0⦌ :=
  fun i j hij ↦ absurd (by rw [Fin.eq_zero i, Fin.eq_zero j] at hij; exact hij) (lt_irrefl _)

private def edgeSimplex {n : ℕ} (p q : Fin (n + 1)) (hpq : p ≤ q) : ⦋1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun t ↦ if t = 0 then p else q, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

open Classical in
/-- `K L e ⟶ Δ[0]` has RLP against every monomorphism, hence is a trivial Kan fibration. -/
theorem trivialKanFibrations_K_to_point (L : Type v) (e : L) :
    trivialKanFibrations (stdSimplex.isTerminalObj₀.from (K L e)) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B i hi
  have hiInj : ∀ d, Function.Injective (i.app d) := fun d ↦
    (mono_iff_injective (i.app d)).1 inferInstance
  refine ⟨fun {f g} _ ↦ ?_⟩
  let l : B ⟶ K L e :=
    { app := fun n ↦ TypeCat.ofHom fun b p q hpq ↦
        if h : ∃ a : A _⦋1⦌, i.app (op ⦋1⦌) a = B.map (edgeSimplex p q hpq.le).op b then
          (f.app (op ⦋1⦌) h.choose) 0 1 (by decide)
        else
          e
      naturality := fun n m α ↦ by
        apply ConcreteCategory.hom_ext
        intro b
        funext p q hpq
        change (if h : ∃ a : A _⦋1⦌,
              i.app (op ⦋1⦌) a = B.map (edgeSimplex p q hpq.le).op (B.map α b) then
            (f.app (op ⦋1⦌) h.choose) 0 1 (by decide)
          else e) =
          if hlt : α.unop.toOrderHom p < α.unop.toOrderHom q then
            if h : ∃ a : A _⦋1⦌,
                i.app (op ⦋1⦌) a = B.map (edgeSimplex _ _ hlt.le).op b then
              (f.app (op ⦋1⦌) h.choose) 0 1 (by decide)
            else e
          else e
        by_cases hlt : α.unop.toOrderHom p < α.unop.toOrderHom q
        · have hEdge : B.map (edgeSimplex p q hpq.le).op (B.map α b) =
              B.map (edgeSimplex (α.unop.toOrderHom p) (α.unop.toOrderHom q) hlt.le).op b := by
            have hcomp : edgeSimplex p q hpq.le ≫ α.unop =
                edgeSimplex (α.unop.toOrderHom p) (α.unop.toOrderHom q) hlt.le := by
              ext t; fin_cases t <;> rfl
            have hop : α ≫ (edgeSimplex p q hpq.le).op =
                (edgeSimplex (α.unop.toOrderHom p) (α.unop.toOrderHom q) hlt.le).op := by
              change (edgeSimplex p q hpq.le ≫ α.unop).op = _
              exact congrArg Quiver.Hom.op hcomp
            rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hop]
          simp only [hlt, dite_true, hEdge]
        · have heq : α.unop.toOrderHom p = α.unop.toOrderHom q :=
            le_antisymm (α.unop.toOrderHom.monotone hpq.le) (not_lt.mp hlt)
          simp only [hlt, dite_false]
          split_ifs with h
          · let c0 : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
            let v0 : ⦋0⦌ ⟶ m.unop := SimplexCategory.const ⦋0⦌ m.unop p
            have hfac : edgeSimplex p q hpq.le ≫ α.unop = c0 ≫ (v0 ≫ α.unop) := by
              ext t; fin_cases t
              · rfl
              · exact congrArg Fin.val heq.symm
            have hDegB : B.map (edgeSimplex p q hpq.le).op (B.map α b) =
                B.map c0.op (B.map (v0 ≫ α.unop).op b) := by
              have hop : α ≫ (edgeSimplex p q hpq.le).op = (v0 ≫ α.unop).op ≫ c0.op := by
                change (edgeSimplex p q hpq.le ≫ α.unop).op = (c0 ≫ (v0 ≫ α.unop)).op
                exact congrArg Quiver.Hom.op hfac
              rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hop, Functor.map_comp,
                ConcreteCategory.comp_apply]
            have hVert : i.app (op ⦋0⦌) (A.map (SimplexCategory.δ (1 : Fin 2)).op h.choose) =
                B.map (v0 ≫ α.unop).op b := by
              have hnat : i.app (op ⦋0⦌) (A.map (SimplexCategory.δ (1 : Fin 2)).op h.choose) =
                  B.map (SimplexCategory.δ (1 : Fin 2)).op (i.app (op ⦋1⦌) h.choose) :=
                ConcreteCategory.congr_hom
                  (i.naturality (SimplexCategory.δ (1 : Fin 2)).op) h.choose
              rw [hnat, h.choose_spec, hDegB, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
              have hId : c0.op ≫ (SimplexCategory.δ (1 : Fin 2)).op = 𝟙 (op ⦋0⦌) := by
                change (SimplexCategory.δ (1 : Fin 2) ≫ c0).op = (𝟙 ⦋0⦌).op
                congr 1
                ext t; fin_cases t; rfl
              rw [hId, CategoryTheory.Functor.map_id]
              rfl
            have haDeg : h.choose = A.map c0.op
                (A.map (SimplexCategory.δ (1 : Fin 2)).op h.choose) := by
              apply hiInj (op ⦋1⦌)
              have hnat : i.app (op ⦋1⦌)
                  (A.map c0.op (A.map (SimplexCategory.δ (1 : Fin 2)).op h.choose)) =
                  B.map c0.op (i.app (op ⦋0⦌)
                    (A.map (SimplexCategory.δ (1 : Fin 2)).op h.choose)) :=
                ConcreteCategory.congr_hom (i.naturality c0.op)
                  (A.map (SimplexCategory.δ (1 : Fin 2)).op h.choose)
              rw [hnat, hVert, ← hDegB, h.choose_spec]
            have hfNat : f.app (op ⦋1⦌)
                (A.map c0.op (A.map (SimplexCategory.δ (1 : Fin 2)).op h.choose)) =
                (K L e).map c0.op (f.app (op ⦋0⦌)
                  (A.map (SimplexCategory.δ (1 : Fin 2)).op h.choose)) :=
              ConcreteCategory.congr_hom (f.naturality c0.op)
                (A.map (SimplexCategory.δ (1 : Fin 2)).op h.choose)
            rw [haDeg, hfNat]
            simp [K, c0]
            rfl
          · rfl }
  refine CommSq.HasLift.mk' ⟨l, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  funext p q hpq
  change (if h : ∃ a' : A _⦋1⦌,
        i.app (op ⦋1⦌) a' = B.map (edgeSimplex p q hpq.le).op (i.app n a) then
      (f.app (op ⦋1⦌) h.choose) 0 1 (by decide)
    else e) = (f.app n a) p q hpq
  have hiNat : i.app (op ⦋1⦌) (A.map (edgeSimplex p q hpq.le).op a) =
      B.map (edgeSimplex p q hpq.le).op (i.app n a) :=
    ConcreteCategory.congr_hom (i.naturality (edgeSimplex p q hpq.le).op) a
  have hex : ∃ a' : A _⦋1⦌,
      i.app (op ⦋1⦌) a' = B.map (edgeSimplex p q hpq.le).op (i.app n a) :=
    ⟨A.map (edgeSimplex p q hpq.le).op a, hiNat⟩
  simp only [hex, dite_true]
  have hEq : hex.choose = A.map (edgeSimplex p q hpq.le).op a :=
    hiInj (op ⦋1⦌) (hex.choose_spec.trans hiNat.symm)
  rw [hEq]
  have hfNat : f.app (op ⦋1⦌) (A.map (edgeSimplex p q hpq.le).op a) =
      (K L e).map (edgeSimplex p q hpq.le).op (f.app n a) :=
    ConcreteCategory.congr_hom (f.naturality (edgeSimplex p q hpq.le).op) a
  have hval := congrFun (congrFun (congrFun hfNat 0) 1) (by decide)
  change (f.app (op ⦋1⦌) (A.map (edgeSimplex p q hpq.le).op a)) 0 1 (by decide) =
    (if h : p < q then (f.app n a) p q h else e) at hval
  simpa [hpq] using hval

/-- `K L e` is a Kan complex (hence a quasicategory). -/
theorem kanComplex_K (L : Type v) (e : L) : (K L e).KanComplex := by
  rw [kanComplex_iff_hornFilling]
  intro n i f
  let : HasLiftingProperty (horn (n + 1) i).ι (stdSimplex.isTerminalObj₀.from (K L e)) :=
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations_K_to_point L e)
      (horn (n + 1) i).ι inferInstance
  have sq : CommSq f (horn (n + 1) i).ι (stdSimplex.isTerminalObj₀.from (K L e))
      (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- Every vertex of `K L e` is final, because `K L e ⟶ Δ[0]` is a trivial Kan fibration. -/
theorem isFinal_K (L : Type v) (e : L) (y : (K L e) _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsFinal (K L e) y := by
  intro n f _
  let : HasLiftingProperty (boundary (n + 1)).ι (stdSimplex.isTerminalObj₀.from (K L e)) :=
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations_K_to_point L e)
      (boundary (n + 1)).ι inferInstance
  have sq : CommSq f (boundary (n + 1)).ι (stdSimplex.isTerminalObj₀.from (K L e))
      (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- At `L = Type (u + 1)` in ambient `SSet.{u + 2}`, `K (Type (u + 1)) PUnit` is essentially
locally `u`-small (in fact contractible), yet its actual `rightMappingSpace` has non-`u`-small
vertex type. -/
theorem isLocallySmall_K_large :
    IsLocallySmallQuasicategory.{u, u + 2} (K (Type (u + 1)) PUnit.{u + 2}) := by
  let : (K (Type (u + 1)) PUnit.{u + 2}).KanComplex := kanComplex_K _ _
  let : (K (Type (u + 1)) PUnit.{u + 2}).Quasicategory := inferInstance
  intro x y
  have hFin : LeanFormalizations.Quasicategories.IsFinal (K (Type (u + 1)) PUnit.{u + 2}) y :=
    isFinal_K _ _ y
  have hTrivTerm : trivialKanFibrations (terminal.from (HigherToposTheory.rightMappingSpace x y)) :=
    (trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace y).1
      ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection y).1 hFin) x
  let eT := terminalIsTerminal.uniqueUpToIso (stdSimplex.isTerminalObj₀.{u + 2})
  have hTriv : trivialKanFibrations
      (stdSimplex.isTerminalObj₀.from (HigherToposTheory.rightMappingSpace x y)) := by
    let arr : Arrow.mk (terminal.from (HigherToposTheory.rightMappingSpace x y)) ≅
        Arrow.mk (stdSimplex.isTerminalObj₀.from (HigherToposTheory.rightMappingSpace x y)) :=
      Arrow.isoMk (Iso.refl _) eT (stdSimplex.isTerminalObj₀.hom_ext _ _)
    exact (trivialKanFibrations.arrow_mk_iso_iff arr).1 hTrivTerm
  obtain ⟨v⟩ : Nonempty ((HigherToposTheory.rightMappingSpace x y) _⦋0⦌) := by
    let i0 : (⊥_ SSet.{u + 2}) ⟶ (Δ[0] : SSet.{u + 2}) := initial.to _
    let : HasLiftingProperty i0
        (stdSimplex.isTerminalObj₀.from (HigherToposTheory.rightMappingSpace x y)) :=
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ hTriv) i0 inferInstance
    have sq : CommSq (initial.to _) i0
        (stdSimplex.isTerminalObj₀.from (HigherToposTheory.rightMappingSpace x y)) (𝟙 Δ[0]) :=
      ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact ⟨SSet.yonedaEquiv sq.lift⟩
  let hKanPt : (Δ[0] : SSet.{u + 2}).KanComplex := by
    rw [kanComplex_iff_hornFilling]
    intro n i _
    exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨Δ[0], fun _ ↦ inferInstance, hKanPt, SSet.const v, ?_⟩
  let fMap : (Δ[0] : SSet.{u + 2}) ⟶ HigherToposTheory.rightMappingSpace x y := SSet.const v
  let gMap : HigherToposTheory.rightMappingSpace x y ⟶ (Δ[0] : SSet.{u + 2}) :=
    stdSimplex.isTerminalObj₀.from _
  have hComp : fMap ≫ gMap = 𝟙 (Δ[0] : SSet.{u + 2}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hTrivGeo : simplicialGeometricWeakEquivalences gMap :=
    simplicialGeometricWeakEquivalences_of_trivialKanFibrations hTriv
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hTrivGeo ⊢
  let : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map gMap) := hTrivGeo
  let : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map fMap ≫
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.map gMap) := by
    rw [← CategoryTheory.Functor.map_comp, hComp, CategoryTheory.Functor.map_id]
    infer_instance
  exact IsIso.of_isIso_comp_right
    (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map fMap)
    (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map gMap)

/-- The raw degree-0 type of `rightMappingSpace k k` in `K (Type (u + 1)) PUnit` contains an
injective copy of `Type (u + 1)`, so it is NOT `Small.{u}` (nor `Small.{u + 1}`). -/
theorem rightMappingSpace_K_large_not_small :
    ¬ Small.{u}
      ((HigherToposTheory.rightMappingSpace
        (vertex (Type (u + 1)) PUnit.{u + 2})
        (vertex (Type (u + 1)) PUnit.{u + 2})) _⦋0⦌) := by
  intro hSmall
  let L := Type (u + 1)
  let e : L := PUnit.{u + 2}
  let k := vertex L e
  let mkEdge (A : L) : (Δ[1] : SSet.{u + 2}) ⟶ K L e :=
    SSet.yonedaEquiv.symm (show (K L e) _⦋1⦌ from fun _ _ _ ↦ A)
  have hSub0 : Subsingleton ((K L e) _⦋0⦌) := ⟨fun a b ↦ by
    funext i j hij
    rw [Fin.eq_zero i, Fin.eq_zero j] at hij
    exact absurd hij (lt_irrefl _)⟩
  let jIso := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 2} 0 0
  let mkPt (A : L) : (HigherToposTheory.rightMappingSpace k k) _⦋0⦌ :=
    SSet.yonedaEquiv
      ((HigherToposTheory.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u + 2}) k k).symm
        ⟨jIso.hom ≫ mkEdge A,
          SSet.yonedaEquiv.injective (Subsingleton.elim _ _),
          SSet.yonedaEquiv.injective (Subsingleton.elim _ _)⟩)
  have hInj : Function.Injective mkPt := by
    intro A B hAB
    have hSymm := congrArg SSet.yonedaEquiv.symm hAB
    simp only [mkPt, Equiv.symm_apply_apply] at hSymm
    have hVal := congrArg (fun u ↦
      (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u + 2}) k k u).val) hSymm
    simp only [Equiv.apply_symm_apply] at hVal
    have hEq : mkEdge A = mkEdge B := (cancel_epi jIso.hom).1 hVal
    have hEq2 : (show (K L e) _⦋1⦌ from fun _ _ _ ↦ A) = (show (K L e) _⦋1⦌ from fun _ _ _ ↦ B) :=
      SSet.yonedaEquiv.symm.injective hEq
    exact congrFun (congrFun (congrFun hEq2 0) 1) (by decide)
  have hSmallL : Small.{u} L := small_of_injective hInj
  obtain ⟨α, ⟨eα⟩⟩ := hSmallL
  exact not_small_type.{u + 1, 0} ⟨ULift.{u + 1} α, ⟨eα.trans Equiv.ulift.symm⟩⟩

end LargeContractibleMapping

/-! ### Part 4: Ordinary moving non-cocomplete and strict larger-ambient regressions
    (adapted from `@Yonoha`, Hub #4080#issuecomment-8029327081 and #4080#issuecomment-8030837270) -/

namespace NonCocompleteTarget

abbrev D := Type u × FintypeCat.{u}

theorem locallySmall_target : LocallySmall.{u} D.{u} := ⟨fun _ _ ↦ inferInstance⟩

theorem source_cocomplete : HasColimitsOfSize.{u, u} (Type u) := inferInstance

def F : Type u ⥤ D.{u} where
  obj X := (X, FintypeCat.of PEmpty.{u + 1})
  map f := (f, 𝟙 _)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev G : D.{u} ⥤ Type u := CategoryTheory.Prod.fst _ _

def homEquiv (X : Type u) (Y : D.{u}) : (F.obj X ⟶ Y) ≃ (X ⟶ G.obj Y) where
  toFun f := f.1
  invFun f := (f, FintypeCat.homMk PEmpty.elim)
  left_inv f := by
    apply CategoryTheory.Prod.hom_ext
    · rfl
    · apply FintypeCat.hom_ext
      intro x
      exact PEmpty.elim x
  right_inv _ := rfl

def adj : F.{u} ⊣ G.{u} := Adjunction.mkOfHomEquiv
  { homEquiv := homEquiv
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      apply CategoryTheory.Prod.hom_ext rfl
      apply FintypeCat.hom_ext
      intro x
      exact PEmpty.elim x
    homEquiv_naturality_right := fun _ _ ↦ rfl }

theorem adj_unit_literal (X : Type u) : adj.unit.app X = 𝟙 X := rfl

theorem adj_counit_literal (Y : D.{u}) :
    adj.counit.app Y = (𝟙 Y.1, FintypeCat.homMk PEmpty.elim) := rfl

theorem actual_colimit_preservation {J : Type w} [Category J] (K : J ⥤ Type u) :
    PreservesColimit K F.{u} := by
  let _ : F.{u}.IsLeftAdjoint := adj.isLeftAdjoint
  infer_instance

def A : D.{u} := (PEmpty.{u + 1}, FintypeCat.of PUnit.{u + 1})
def Q : D.{u} := (PEmpty.{u + 1}, FintypeCat.of (ULift.{u} Bool))
abbrev diagram : Discrete ℕ ⥤ D.{u} := Discrete.functor (fun _ : ℕ ↦ A)

def separate (j : ℕ) : Cofan (fun _ : ℕ ↦ A.{u}) :=
  Cofan.mk Q (fun i ↦ (↾PEmpty.elim,
    FintypeCat.homMk (fun _ ↦ ULift.up (decide (i = j)))))

theorem coproduct_labels_injective (c : Cofan (fun _ : ℕ ↦ A.{u})) (hc : IsColimit c) :
    Function.Injective (fun i : ℕ ↦ ((c.inj i).2 PUnit.unit : c.pt.2)) := by
  intro i j hij
  by_contra hne
  let s := separate i
  have hi := hc.fac s (Discrete.mk i)
  have hj := hc.fac s (Discrete.mk j)
  have h₁ := congrArg (fun f : A.{u} ⟶ Q.{u} ↦ f.2 PUnit.unit) hi
  have h₂ := congrArg (fun f : A.{u} ⟶ Q.{u} ↦ f.2 PUnit.unit) hj
  change (hc.desc s).2 (((c.inj i).2 PUnit.unit : c.pt.2)) =
    ULift.up (decide (i = i)) at h₁
  change (hc.desc s).2 (((c.inj j).2 PUnit.unit : c.pt.2)) =
    ULift.up (decide (j = i)) at h₂
  change ((c.inj i).2 PUnit.unit : c.pt.2) = ((c.inj j).2 PUnit.unit : c.pt.2) at hij
  have hh := congrArg (fun x : c.pt.2 ↦ (hc.desc s).2 x) hij
  have h := h₁.symm.trans (hh.trans h₂)
  have hbool : decide (i = i) = decide (j = i) := congrArg ULift.down h
  simp [Ne.symm hne] at hbool

theorem no_countable_coproduct : ¬ HasColimit (diagram.{u}) := by
  intro h
  let _ := h
  let c : Cofan (fun _ : ℕ ↦ A.{u}) := colimit.cocone (diagram.{u})
  have hc : IsColimit c := colimit.isColimit _
  exact (not_injective_infinite_finite (fun i : ℕ ↦
    ((c.inj i).2 PUnit.unit : c.pt.2))) (coproduct_labels_injective c hc)

def leftMap : PUnit.{u + 1} ⟶ ULift.{u} Bool := ↾fun _ ↦ ULift.up false
def rightMap : PUnit.{u + 1} ⟶ ULift.{u} Bool := ↾fun _ ↦ ULift.up true

theorem moving_maps_distinct : F.map leftMap.{u} ≠ F.map rightMap.{u} := by
  intro h
  have hh := congrArg (fun f : F.obj PUnit.{u + 1} ⟶ F.obj (ULift.{u} Bool) ↦
    (G.map f) PUnit.unit) h
  exact Bool.false_ne_true (congrArg ULift.down hh)

end NonCocompleteTarget

namespace LargeAmbientTarget

variable (A : Type v)
abbrev D := Type u × StarObj A

theorem locallySmall_target : LocallySmall.{u} (D.{u, v} A) := ⟨fun X Y ↦ by
  change Small.{u} ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2))
  infer_instance⟩

theorem source_cocomplete : HasColimitsOfSize.{u, u} (Type u) := inferInstance

def F : Type u ⥤ D.{u, v} A where
  obj X := (X, StarObj.root)
  map f := (f, 𝟙 _)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev G : D.{u, v} A ⥤ Type u := CategoryTheory.Prod.fst _ _

def homEquiv (X : Type u) (Y : D.{u, v} A) :
    ((F.{u, v} A).obj X ⟶ Y) ≃ (X ⟶ (G.{u, v} A).obj Y) where
  toFun f := f.1
  invFun f := (f, StarObj.fromRoot Y.2)
  left_inv _ := CategoryTheory.Prod.hom_ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl

def adj : F.{u, v} A ⊣ G.{u, v} A := Adjunction.mkOfHomEquiv
  { homEquiv := homEquiv.{u, v} A
    homEquiv_naturality_left_symm := fun _ _ ↦
      CategoryTheory.Prod.hom_ext rfl (Subsingleton.elim _ _)
    homEquiv_naturality_right := fun _ _ ↦ rfl }

def leaves (a : A) : D.{u, v} A := (PUnit, StarObj.leaf a)

theorem leaf_iso_eq {a b : A} (e : leaves.{u, v} A a ≅ leaves.{u, v} A b) : a = b := by
  have h : StarObj.leaf b = StarObj.leaf a := StarObj.leaf_hom_target e.hom.2
  exact (StarObj.leaf.inj h).symm

theorem no_binary_coproduct {a b : A} (h : a ≠ b) :
    ¬ HasColimit (pair (leaves.{u, v} A a) (leaves.{u, v} A b)) := by
  intro hc
  let _ := hc
  let c : Cocone (pair (leaves.{u, v} A a) (leaves.{u, v} A b)) := colimit.cocone _
  have hf : c.pt.2 = StarObj.leaf a :=
    StarObj.leaf_hom_target (c.ι.app (Discrete.mk WalkingPair.left)).2
  have hg : c.pt.2 = StarObj.leaf b :=
    StarObj.leaf_hom_target (c.ι.app (Discrete.mk WalkingPair.right)).2
  exact h (StarObj.leaf.inj (hf.symm.trans hg))

theorem small_labels_of_equiv {C : Type w} [Category C] (e : D.{u, v} A ≌ C) : Small.{w} A := by
  apply small_of_injective (f := fun a : A ↦ e.functor.obj (leaves.{u, v} A a))
  intro a b hab
  exact leaf_iso_eq.{u, v} A ((e.unitIso.app (leaves.{u, v} A a)) ≪≫
    e.inverse.mapIso (eqToIso hab) ≪≫ (e.unitIso.app (leaves.{u, v} A b)).symm)

theorem no_lower_object_model {C : Type (u + 1)} [Category.{w} C] :
    ¬ Nonempty (D.{u, u + 2} (Type (u + 1)) ≌ C) := by
  rintro ⟨e⟩
  exact not_small_type.{u + 1, 0} (small_labels_of_equiv (Type (u + 1)) e)

end LargeAmbientTarget

end

end HigherToposTheory.Examples.RightAdjointEssentiallyLocallySmall
