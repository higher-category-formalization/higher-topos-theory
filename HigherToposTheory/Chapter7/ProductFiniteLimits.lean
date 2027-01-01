module

public import HigherToposTheory.Chapter2.FinalVertexSubcategory
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter6.SquareShapeComparison

import HigherToposTheory.Chapter1.NerveJoin
import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter2.OvercategoryChange
import HigherToposTheory.Chapter2.SimplicialJoinPushouts
import HigherToposTheory.Chapter2.UndercategoryFibers
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter4.ConcreteJoin
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter4.RelativeColimitBaseChange
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter5.ProductJoinPushout
import HigherToposTheory.Chapter5.RelativeColimitProductCones
import all HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.SubcomplexRangePushout
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Characterization of Finite-Limit-Preserving Functors Out of a Product (HTT Lemma 7.3.3.4)

Formalization of **HTT Lemma 7.3.3.4** (April 9, 2017,
[PDF pp. 782–783](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=782), printed pp. 764–765):

Let `C`, `D`, and `E` be ∞-categories admitting finite limits, let `C₀ ⊆ C` and `D₀ ⊆ D` be the
full subcategories spanned by final objects, and let `F : C ⊗ D ⟶ E` be a functor. The following
three conditions are equivalent:

1. `F` preserves finite limits (`IsLeftExact F`, equivalently preserves all finite limit diagrams).
2. The restrictions `F | (C₀ ⊗ D)` and `F | (C ⊗ D₀)` preserve finite limits, and for every pair of
   edges `u : Δ[1] ⟶ C` and `v : Δ[1] ⟶ D` with final targets `u(1) ∈ C₀`, `v(1) ∈ D₀`, the
   associated span `F(u(1), v(0)) ← F(u(0), v(0)) → F(u(0), v(1))` exhibits `F(u(0), v(0))` as a
   binary product in `E`.
3. The restrictions `F | (C₀ ⊗ D)` and `F | (C ⊗ D₀)` preserve finite limits, and `F` is a pointwise
   right Kan extension of its restriction to `(C₀ ⊗ D) ⊔_{C₀ ⊗ D₀} (C ⊗ D₀) ⊆ C ⊗ D`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories
  (IsFinal IsLeftCofinal simplicialJoinAssociator simplicialJoinAssociator_naturality
    simplicialJoinInl_comp_associator simplicialJoinMapInl_comp_associator
    simplicialJoinMapInr_comp_associator)

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Binary Products and Pullback Squares with a Final Corner -/

section BinaryProducts

/-- The two-point discrete simplicial set `Δ[0] ⨿ Δ[0]`, indexing binary products. -/
abbrev twoDiscrete : SSet.{u} := (Δ[0] : SSet.{u}) ⨿ Δ[0]

/-- The canonical inclusion `Δ[0] ⨿ Δ[0] ⟶ Λ[2, 2]` picking vertices `0` and `1` of the cospan. -/
@[expose]
def twoDiscreteToHorn22 : twoDiscrete.{u} ⟶ (horn 2 (2 : Fin 3) : SSet.{u}) :=
  coprod.desc
    (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂)
    (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂)

/-- The binary product span `σ(1, 0) ← σ(0, 0) → σ(0, 1)` extracted from a square
`σ : Δ[1] ⊗ Δ[1] ⟶ E`. -/
@[expose]
def productSpanOfSquare {E : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E) :
    simplicialJoin (Δ[0] : SSet.{u}) twoDiscrete.{u} ⟶ E :=
  simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ twoDiscreteToHorn22) ≫
    horn22LeftConeIsoSquare.hom ≫ σ

theorem productSpanOfSquare_comp {E E' : SSet.{u}}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E) (F : E ⟶ E') :
    productSpanOfSquare (σ ≫ F) = productSpanOfSquare σ ≫ F := by
  simp only [productSpanOfSquare, Category.assoc]

private instance : Quiver.IsThin (Join (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1})) := by
  intro x y
  cases x with
  | left a =>
    cases y with
    | left b =>
      refine ⟨fun f g ↦ ?_⟩
      exact ULift.ext (Subsingleton.elim f.down g.down)
    | right b => exact ⟨fun f g ↦ Subsingleton.elim f g⟩
  | right a =>
    cases y with
    | left b => exact ⟨fun f ↦ PEmpty.elim f⟩
    | right b =>
      refine ⟨fun f g ↦ ?_⟩
      exact ULift.ext (Subsingleton.elim f.down g.down)

/-- Forward functor `Join (Discrete (ULift Bool)) (Discrete PUnit) ⥤ CospanPoset`. -/
private def joinBoolPUnitToCospanPoset :
    Join (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1}) ⥤ CospanPoset.{u} where
  obj x := match x with
    | Join.left ⟨⟨false⟩⟩ => ⟨⟨(1, 0), by decide⟩⟩
    | Join.left ⟨⟨true⟩⟩ => ⟨⟨(0, 1), by decide⟩⟩
    | Join.right _ => ⟨⟨(1, 1), by decide⟩⟩
  map {x y} f := by
    cases x with
    | left a =>
      cases y with
      | left b =>
        rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩
        have hab : a = b := by
          have := Discrete.eq_of_hom f.down
          simpa using congrArg ULift.down this
        subst hab
        exact 𝟙 _
      | right _ =>
        rcases a with ⟨⟨a⟩⟩
        cases a
        · exact homOfLE (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide)
        · exact homOfLE (show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide)
    | right _ =>
      cases y with
      | left _ => exact PEmpty.elim f
      | right _ => exact 𝟙 _
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Inverse functor `CospanPoset ⥤ Join (Discrete (ULift Bool)) (Discrete PUnit)`. -/
private def cospanPosetToJoinBoolPUnit :
    CospanPoset.{u} ⥤ Join (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1}) where
  obj x :=
    if x.down.1 = (1, 0) then Join.left ⟨⟨false⟩⟩
    else if x.down.1 = (0, 1) then Join.left ⟨⟨true⟩⟩
    else Join.right ⟨PUnit.unit⟩
  map {x y} f := by
    have hle : x.down.1 ≤ y.down.1 := f.down.down
    rcases x with ⟨⟨⟨a₁, a₂⟩, ha⟩⟩
    rcases y with ⟨⟨⟨b₁, b₂⟩, hb⟩⟩
    dsimp only at hle
    match a₁, a₂, b₁, b₂ with
    | ⟨0, _⟩, ⟨0, _⟩, _, _ => exact False.elim (ha rfl)
    | _, _, ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (hb rfl)
    | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact 𝟙 _
    | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (by simp [Prod.le_def] at hle)
    | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact Join.edge _ _
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (by simp [Prod.le_def] at hle)
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact 𝟙 _
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact Join.edge _ _
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (by simp [Prod.le_def] at hle)
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (by simp [Prod.le_def] at hle)
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact 𝟙 _
    | ⟨n + 2, hn⟩, _, _, _ => exact False.elim (by omega)
    | _, ⟨n + 2, hn⟩, _, _ => exact False.elim (by omega)
    | _, _, ⟨n + 2, hn⟩, _ => exact False.elim (by omega)
    | _, _, _, ⟨n + 2, hn⟩ => exact False.elim (by omega)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private instance : Quiver.IsThin CospanPoset.{u} := fun _ _ ↦
  ⟨fun f g ↦ ULift.ext (Subsingleton.elim f.down g.down)⟩

private theorem joinBoolPUnit_hom_subsingleton
    (x y : Join (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1})) (f g : x ⟶ y) :
    f = g := by
  cases f <;> cases g <;> exact Subsingleton.elim _ _

/-- Isomorphism of categories `Join (Discrete (ULift Bool)) (Discrete PUnit) ≅ CospanPoset` in `Cat`. -/
private def joinBoolPUnitIsoCospanPoset :
    Cat.of (Join (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1})) ≅
      Cat.of CospanPoset.{u} where
  hom := Cat.Hom.ofFunctor joinBoolPUnitToCospanPoset
  inv := Cat.Hom.ofFunctor cospanPosetToJoinBoolPUnit
  hom_inv_id := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ by
      exact joinBoolPUnit_hom_subsingleton _ _ _ _)
    cases x with
    | left a => rcases a with ⟨⟨_ | _⟩⟩ <;> rfl
    | right b => rcases b with ⟨⟨⟩⟩; rfl
  inv_hom_id := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ by
      exact ULift.ext (Subsingleton.elim _ _))
    rcases x with ⟨⟨⟨a₁, a₂⟩, ha⟩⟩
    fin_cases a₁ <;> fin_cases a₂
    · exact False.elim (ha rfl)
    · rfl
    · rfl
    · rfl

/-- The discrete two-point simplicial set `Δ[0] ⨿ Δ[0]` is isomorphic to `N(Discrete (ULift Bool))`. -/
private def twoDiscreteIsoNerveBool :
    twoDiscrete.{u} ≅ nerve (Discrete (ULift.{u} Bool)) where
  hom := coprod.desc
    (SSet.const (nerveVertex (Discrete.mk (ULift.up false))))
    (SSet.const (nerveVertex (Discrete.mk (ULift.up true))))
  inv :=
    { app := fun n ↦ TypeCat.ofHom fun x ↦
        match (x.obj 0).as.down with
        | false => (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete).app n
            ((stdSimplex.isTerminalObj₀.from _).app n x)
        | true => (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete).app n
            ((stdSimplex.isTerminalObj₀.from _).app n x)
      naturality := fun n m f ↦ by
        ext x
        have h0 : (x.obj (f.unop.toOrderHom 0)).as.down = (x.obj 0).as.down := by
          have hhom := x.map' 0 (f.unop.toOrderHom 0) (Fin.zero_le _)
          have heq := Discrete.eq_of_hom hhom
          exact (congrArg ULift.down heq).symm
        have hterm : ((stdSimplex.isTerminalObj₀.from (nerve (Discrete (ULift.{u} Bool)))).app m
            ((nerve (Discrete (ULift.{u} Bool))).map f x)) =
            (Δ[0] : SSet.{u}).map f
              ((stdSimplex.isTerminalObj₀.from (nerve (Discrete (ULift.{u} Bool)))).app n x) := by
          apply stdSimplex.ext
          intro i
          exact Subsingleton.elim (α := Fin 1) _ _
        change (match (x.obj (f.unop.toOrderHom 0)).as.down with
          | false => (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete).app m
              ((stdSimplex.isTerminalObj₀.from _).app m ((nerve _).map f x))
          | true => (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete).app m
              ((stdSimplex.isTerminalObj₀.from _).app m ((nerve _).map f x))) =
          twoDiscrete.map f (match (x.obj 0).as.down with
          | false => (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete).app n
              ((stdSimplex.isTerminalObj₀.from _).app n x)
          | true => (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete).app n
              ((stdSimplex.isTerminalObj₀.from _).app n x))
        rw [h0]
        cases (x.obj 0).as.down
        · dsimp only
          rw [hterm]
          exact ConcreteCategory.congr_hom
            ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete).naturality f)
            ((stdSimplex.isTerminalObj₀.from _).app n x)
        · dsimp only
          rw [hterm]
          exact ConcreteCategory.congr_hom
            ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete).naturality f)
            ((stdSimplex.isTerminalObj₀.from _).app n x) }
  hom_inv_id := by
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, Category.comp_id]
      ext n x
      change (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete).app n _ =
        (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete).app n x
      congr 1
      apply stdSimplex.ext
      intro i
      exact Subsingleton.elim (α := Fin 1) _ _
    · rw [← Category.assoc, coprod.inr_desc, Category.comp_id]
      ext n x
      change (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete).app n _ =
        (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete).app n x
      congr 1
      apply stdSimplex.ext
      intro i
      exact Subsingleton.elim (α := Fin 1) _ _
  inv_hom_id := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hi : (x.obj i).as.down = (x.obj 0).as.down := by
      have hhom := x.map (homOfLE (Fin.zero_le i))
      have heq := Discrete.eq_of_hom hhom
      exact (congrArg ULift.down heq).symm
    let desc : twoDiscrete.{u} ⟶ nerve (Discrete (ULift.{u} Bool)) :=
      coprod.desc
        (SSet.const (nerveVertex (Discrete.mk (ULift.up false))))
        (SSet.const (nerveVertex (Discrete.mk (ULift.up true))))
    change ((desc.app n
      (match (x.obj 0).as.down with
        | false => (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete).app n _
        | true => (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete).app n _)).obj i) = x.obj i
    cases h0 : (x.obj 0).as.down
    · have h1 : (coprod.inl ≫ desc).app n
          ((stdSimplex.isTerminalObj₀.from _).app n x) =
          (SSet.const (nerveVertex (Discrete.mk (ULift.up false)))).app n
            ((stdSimplex.isTerminalObj₀.from _).app n x) := by
        rw [show coprod.inl ≫ desc =
            SSet.const (nerveVertex (Discrete.mk (ULift.up false))) from
          coprod.inl_desc _ _]
      change (((coprod.inl ≫ desc).app n
        ((stdSimplex.isTerminalObj₀.from _).app n x)).obj i) = x.obj i
      rw [h1]
      rcases hxi : x.obj i with ⟨⟨b⟩⟩
      rw [hxi, h0] at hi
      subst hi
      rfl
    · have h1 : (coprod.inr ≫ desc).app n
          ((stdSimplex.isTerminalObj₀.from _).app n x) =
          (SSet.const (nerveVertex (Discrete.mk (ULift.up true)))).app n
            ((stdSimplex.isTerminalObj₀.from _).app n x) := by
        rw [show coprod.inr ≫ desc =
            SSet.const (nerveVertex (Discrete.mk (ULift.up true))) from
          coprod.inr_desc _ _]
      change (((coprod.inr ≫ desc).app n
        ((stdSimplex.isTerminalObj₀.from _).app n x)).obj i) = x.obj i
      rw [h1]
      rcases hxi : x.obj i with ⟨⟨b⟩⟩
      rw [hxi, h0] at hi
      subst hi
      rfl

private theorem twoDiscreteIsoNerveBool_inl :
    (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete) ≫ twoDiscreteIsoNerveBool.hom =
      SSet.const (nerveVertex (Discrete.mk (ULift.up false))) := by
  exact coprod.inl_desc _ _

private theorem twoDiscreteIsoNerveBool_inr :
    (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete) ≫ twoDiscreteIsoNerveBool.hom =
      SSet.const (nerveVertex (Discrete.mk (ULift.up true))) := by
  exact coprod.inr_desc _ _

instance : SSet.Finite twoDiscrete.{u} := by
  unfold twoDiscrete
  infer_instance

/-- `Δ[0] ≅ nerve (Discrete PUnit)`. -/
private def stdZeroIsoNervePUnit :
    (Δ[0] : SSet.{u}) ≅ nerve (Discrete PUnit.{u + 1}) where
  hom := SSet.const (nerveVertex (Discrete.mk PUnit.unit))
  inv := stdSimplex.isTerminalObj₀.from _
  hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    ext n x

/-- Explicit isomorphism `nerve CospanPoset ≅ Λ[2, 2]` sending `(1, 0) ↦ 0`, `(0, 1) ↦ 1`,
`(1, 1) ↦ 2`. -/
private def cospanNerveIsoHorn22 :
    nerve CospanPoset.{u} ≅ (horn 2 (2 : Fin 3) : SSet.{u}) := by
  let toFin3 : CospanPoset.{u} → Fin 3 := fun p ↦
    if p.down.1 = (1, 0) then 0 else if p.down.1 = (0, 1) then 1 else 2
  let ofFin3 : Fin 3 → CospanPoset.{u} := fun i ↦
    match i with
    | 0 => ⟨⟨(1, 0), by decide⟩⟩
    | 1 => ⟨⟨(0, 1), by decide⟩⟩
    | 2 => ⟨⟨(1, 1), by decide⟩⟩
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun F ↦
        let m : Fin (d.unop.len + 1) →o Fin 3 :=
          ⟨fun k ↦ toFin3 (F.obj k), fun i j hij ↦ by
            have hle : (F.obj i).down.1 ≤ (F.obj j).down.1 := (F.map' i j hij).down.down
            rcases h1 : F.obj i with ⟨⟨⟨a₁, a₂⟩, ha⟩⟩
            rcases h2 : F.obj j with ⟨⟨⟨b₁, b₂⟩, hb⟩⟩
            dsimp only
            rw [h1, h2] at hle ⊢
            fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂
            all_goals dsimp only [toFin3] at hle ⊢
            all_goals first
              | (simp only [Prod.mk.injEq]; decide)
              | exact False.elim (ha rfl)
              | exact False.elim (by simp [Prod.le_def] at hle)⟩
        ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk m), by
          rw [horn_obj]
          intro hUniv
          have has : stdSimplex.asOrderHom (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk m)) = m := by
            ext k
            rfl
          rw [has] at hUniv
          have h0 : (0 : Fin 3) ∈ Set.range m := by
            have hmem := (Set.ext_iff.1 hUniv 0).2 (Set.mem_univ 0)
            rcases hmem with hmem | hmem
            · exact hmem
            · exfalso; exact (by decide : (0 : Fin 3) ≠ 2) hmem
          have h1 : (1 : Fin 3) ∈ Set.range m := by
            have hmem := (Set.ext_iff.1 hUniv 1).2 (Set.mem_univ 1)
            rcases hmem with hmem | hmem
            · exact hmem
            · exfalso; exact (by decide : (1 : Fin 3) ≠ 2) hmem
          obtain ⟨i, hi⟩ := h0
          obtain ⟨j, hj⟩ := h1
          rcases le_total i j with hij | hji
          · have hle : (F.obj i).down.1 ≤ (F.obj j).down.1 := (F.map' i j hij).down.down
            rcases hFi : F.obj i with ⟨⟨⟨a₁, a₂⟩, ha⟩⟩
            rcases hFj : F.obj j with ⟨⟨⟨b₁, b₂⟩, hb⟩⟩
            rw [hFi, hFj] at hle
            change toFin3 (F.obj i) = 0 at hi
            change toFin3 (F.obj j) = 1 at hj
            rw [hFi] at hi; rw [hFj] at hj
            fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
              simp_all [toFin3, Prod.le_def]
          · have hle : (F.obj j).down.1 ≤ (F.obj i).down.1 := (F.map' j i hji).down.down
            rcases hFi : F.obj i with ⟨⟨⟨a₁, a₂⟩, ha⟩⟩
            rcases hFj : F.obj j with ⟨⟨⟨b₁, b₂⟩, hb⟩⟩
            rw [hFi, hFj] at hle
            change toFin3 (F.obj i) = 0 at hi
            change toFin3 (F.obj j) = 1 at hj
            rw [hFi] at hi; rw [hFj] at hj
            fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
              simp_all [toFin3, Prod.le_def]⟩
      invFun := fun ⟨x, hx⟩ ↦
        { obj := fun k ↦ ofFin3 (stdSimplex.asOrderHom x k)
          map := fun {i j} hij ↦ ULift.up (PLift.up (by
            have hle : stdSimplex.asOrderHom x i ≤ stdSimplex.asOrderHom x j :=
              (stdSimplex.asOrderHom x).monotone (leOfHom hij)
            have hne01 : ¬ (stdSimplex.asOrderHom x i = 0 ∧ stdSimplex.asOrderHom x j = 1) := by
              rintro ⟨h0, h1⟩
              rw [horn_obj] at hx
              apply hx
              ext a
              simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
              fin_cases a
              · exact Or.inl ⟨i, h0⟩
              · exact Or.inl ⟨j, h1⟩
              · exact Or.inr rfl
            generalize stdSimplex.asOrderHom x i = a at hle hne01 ⊢
            generalize stdSimplex.asOrderHom x j = b at hle hne01 ⊢
            fin_cases a <;> fin_cases b <;> simp_all [ofFin3, Prod.le_def]))
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ rfl }
      left_inv := fun F ↦ by
        refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        change ofFin3 (toFin3 (F.obj k)) = F.obj k
        rcases F.obj k with ⟨⟨⟨a₁, a₂⟩, ha⟩⟩
        fin_cases a₁ <;> fin_cases a₂
        · exact False.elim (ha rfl)
        · rfl
        · rfl
        · rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        apply stdSimplex.ext
        intro k
        have h2 : toFin3 (ofFin3 (stdSimplex.asOrderHom x k)) = stdSimplex.asOrderHom x k := by
          generalize stdSimplex.asOrderHom x k = a
          fin_cases a <;> rfl
        exact h2 }) (fun _ ↦ by
    ext F
    apply Subtype.ext
    apply stdSimplex.ext
    intro k
    rfl)

private def nerveJoinBoolIsoCospan :
    nerve (Join (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1})) ≅ nerve CospanPoset.{u} :=
  nerveFunctor.mapIso joinBoolPUnitIsoCospanPoset

/-- The right cone `(Δ[0] ⨿ Δ[0]) ⋆ Δ[0]` is isomorphic to the cospan horn `Λ[2, 2]`. -/
def twoDiscreteJoinZeroIsoHorn22 :
    simplicialJoin twoDiscrete.{u} (Δ[0] : SSet.{u}) ≅ (horn 2 (2 : Fin 3) : SSet.{u}) :=
  (simplicialJoinBifunctor.mapIso (twoDiscreteIsoNerveBool.prod stdZeroIsoNervePUnit)) ≪≫
    (nerveJoinIso (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1})).symm ≪≫
    nerveJoinBoolIsoCospan ≪≫
    cospanNerveIsoHorn22

private theorem twoDiscreteJoinZeroIsoHorn22_hom_comp :
    twoDiscreteJoinZeroIsoHorn22.{u}.hom ≫ cospanNerveIsoHorn22.inv =
      simplicialJoinBifunctor.map (twoDiscreteIsoNerveBool.hom ×ₘ stdZeroIsoNervePUnit.hom) ≫
        (nerveJoinIso (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1})).inv ≫
        nerveMap joinBoolPUnitToCospanPoset := by
  dsimp only [twoDiscreteJoinZeroIsoHorn22, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

private theorem twoDiscreteJoinZeroIsoHorn22_inl :
    simplicialJoinInl twoDiscrete.{u} (Δ[0] : SSet.{u}) ≫
      twoDiscreteJoinZeroIsoHorn22.hom = twoDiscreteToHorn22 := by
  apply (cancel_mono cospanNerveIsoHorn22.inv).1
  apply coprod.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₀
    have hinl : simplicialJoinInl (nerve (Discrete (ULift.{u} Bool)))
        (nerve (Discrete PUnit.{u + 1})) ≫ (nerveJoinIso _ _).inv =
        nerveMap (Join.inclLeft (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1})) :=
      LeanFormalizations.Quasicategories.nerveJoinIso_inl _ _
    have hStep : (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete) ≫
        (simplicialJoinInl twoDiscrete.{u} Δ[0] ≫ twoDiscreteJoinZeroIsoHorn22.hom) ≫
          cospanNerveIsoHorn22.inv =
        SSet.const (nerveVertex (Discrete.mk (ULift.up false))) ≫
          nerveMap (Join.inclLeft (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1})) ≫
          nerveMap joinBoolPUnitToCospanPoset := by
      rw [Category.assoc (simplicialJoinInl _ _), twoDiscreteJoinZeroIsoHorn22_hom_comp,
        ← Category.assoc (simplicialJoinInl _ _),
        simplicialJoinInl_naturality twoDiscreteIsoNerveBool.hom stdZeroIsoNervePUnit.hom,
        Category.assoc twoDiscreteIsoNerveBool.hom,
        ← Category.assoc (simplicialJoinInl (nerve _) (nerve _)),
        hinl, ← Category.assoc (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete)]
      congr 1
      exact twoDiscreteIsoNerveBool_inl
    have hL : (SSet.yonedaEquiv
        ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete) ≫
          (simplicialJoinInl twoDiscrete.{u} Δ[0] ≫ twoDiscreteJoinZeroIsoHorn22.hom) ≫
            cospanNerveIsoHorn22.inv)).obj 0 = ⟨⟨(1, 0), by decide⟩⟩ := by
      rw [hStep]
      rfl
    have hR : (SSet.yonedaEquiv
        ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete) ≫
          twoDiscreteToHorn22 ≫ cospanNerveIsoHorn22.inv)).obj 0 = ⟨⟨(1, 0), by decide⟩⟩ := by
      rw [← Category.assoc, twoDiscreteToHorn22, coprod.inl_desc]
      rfl
    exact hL.trans hR.symm
  · apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₀
    have hinl : simplicialJoinInl (nerve (Discrete (ULift.{u} Bool)))
        (nerve (Discrete PUnit.{u + 1})) ≫ (nerveJoinIso _ _).inv =
        nerveMap (Join.inclLeft (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1})) :=
      LeanFormalizations.Quasicategories.nerveJoinIso_inl _ _
    have hStep : (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete) ≫
        (simplicialJoinInl twoDiscrete.{u} Δ[0] ≫ twoDiscreteJoinZeroIsoHorn22.hom) ≫
          cospanNerveIsoHorn22.inv =
        SSet.const (nerveVertex (Discrete.mk (ULift.up true))) ≫
          nerveMap (Join.inclLeft (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1})) ≫
          nerveMap joinBoolPUnitToCospanPoset := by
      rw [Category.assoc (simplicialJoinInl _ _), twoDiscreteJoinZeroIsoHorn22_hom_comp,
        ← Category.assoc (simplicialJoinInl _ _),
        simplicialJoinInl_naturality twoDiscreteIsoNerveBool.hom stdZeroIsoNervePUnit.hom,
        Category.assoc twoDiscreteIsoNerveBool.hom,
        ← Category.assoc (simplicialJoinInl (nerve _) (nerve _)),
        hinl, ← Category.assoc (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete)]
      congr 1
      exact twoDiscreteIsoNerveBool_inr
    have hL : (SSet.yonedaEquiv
        ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete) ≫
          (simplicialJoinInl twoDiscrete.{u} Δ[0] ≫ twoDiscreteJoinZeroIsoHorn22.hom) ≫
            cospanNerveIsoHorn22.inv)).obj 0 = ⟨⟨(0, 1), by decide⟩⟩ := by
      rw [hStep]
      rfl
    have hR : (SSet.yonedaEquiv
        ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete) ≫
          twoDiscreteToHorn22 ≫ cospanNerveIsoHorn22.inv)).obj 0 = ⟨⟨(0, 1), by decide⟩⟩ := by
      rw [← Category.assoc, twoDiscreteToHorn22, coprod.inr_desc]
      rfl
    exact hL.trans hR.symm

private theorem twoDiscreteJoinZeroIsoHorn22_inr_app_zero :
    (simplicialJoinInr twoDiscrete.{u} (Δ[0] : SSet.{u}) ≫
      twoDiscreteJoinZeroIsoHorn22.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      ⟨stdSimplex.obj₀Equiv.symm (2 : Fin 3), by
        rw [horn_obj_zero]
        exact Set.mem_univ _⟩ := by
  have hinr : simplicialJoinInr (nerve (Discrete (ULift.{u} Bool)))
      (nerve (Discrete PUnit.{u + 1})) ≫ (nerveJoinIso _ _).inv =
      nerveMap (Join.inclRight (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1})) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inr _ _
  have hStep : simplicialJoinInr twoDiscrete.{u} (Δ[0] : SSet.{u}) ≫
      twoDiscreteJoinZeroIsoHorn22.hom ≫ cospanNerveIsoHorn22.inv =
      stdZeroIsoNervePUnit.hom ≫
        nerveMap (Join.inclRight (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1})) ≫
        nerveMap joinBoolPUnitToCospanPoset := by
    rw [twoDiscreteJoinZeroIsoHorn22_hom_comp, ← Category.assoc (simplicialJoinInr _ _),
      simplicialJoinInr_naturality twoDiscreteIsoNerveBool.hom stdZeroIsoNervePUnit.hom,
      Category.assoc stdZeroIsoNervePUnit.hom,
      ← Category.assoc (simplicialJoinInr (nerve _) (nerve _)), hinr]
  have hInv : cospanNerveIsoHorn22.inv.app (op ⦋0⦌)
      ((simplicialJoinInr twoDiscrete.{u} (Δ[0] : SSet.{u}) ≫
        twoDiscreteJoinZeroIsoHorn22.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      cospanNerveIsoHorn22.inv.app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm (2 : Fin 3), by rw [horn_obj_zero]; exact Set.mem_univ _⟩ := by
    change (simplicialJoinInr twoDiscrete.{u} (Δ[0] : SSet.{u}) ≫
      twoDiscreteJoinZeroIsoHorn22.hom ≫ cospanNerveIsoHorn22.inv).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = _
    rw [hStep]
    apply ComposableArrows.ext₀
    rfl
  have h4 := congrArg (cospanNerveIsoHorn22.{u}.hom.app (op ⦋0⦌)) hInv
  have h5 := ConcreteCategory.congr_hom (NatTrans.congr_app cospanNerveIsoHorn22.{u}.inv_hom_id (op ⦋0⦌))
  simpa [h5] using h4

private abbrev joinAssoc (A K Z : SSet.{u}) :
    simplicialJoin (simplicialJoin A K) Z ≅ simplicialJoin A (simplicialJoin K Z) :=
  simplicialJoinAssociator A K Z

private theorem joinAssoc_inl (A K Z : SSet.{u}) :
    simplicialJoinInl (simplicialJoin A K) Z ≫ (joinAssoc A K Z).hom =
      simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInl K Z) :=
  simplicialJoinInl_comp_associator A K Z

private theorem joinAssoc_mapInr (A K Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInr A K ×ₘ 𝟙 Z) ≫ (joinAssoc A K Z).hom =
      simplicialJoinInr A (simplicialJoin K Z) :=
  simplicialJoinMapInr_comp_associator A K Z

private theorem joinAssoc_naturality {X X' Y Y' Z Z' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (f ×ₘ g) ×ₘ h) ≫
        (joinAssoc X' Y' Z').hom =
      (joinAssoc X Y Z).hom ≫
        simplicialJoinBifunctor.map (f ×ₘ simplicialJoinBifunctor.map (g ×ₘ h)) :=
  simplicialJoinAssociator_naturality f g h

private theorem inr_comp_joinAssoc (A K Z : SSet.{u}) :
    simplicialJoinInr (simplicialJoin A K) Z ≫ (joinAssoc A K Z).hom =
      simplicialJoinInr K Z ≫ simplicialJoinInr A (simplicialJoin K Z) := by
  have h1 : simplicialJoinInr (simplicialJoin A K) Z =
      simplicialJoinInr K Z ≫ simplicialJoinBifunctor.map (simplicialJoinInr A K ×ₘ 𝟙 Z) := by
    rw [simplicialJoinInr_naturality (simplicialJoinInr A K) (𝟙 Z), Category.id_comp]
  rw [h1, Category.assoc, joinAssoc_mapInr]

/-- **Adding a final vertex at the right end of a diagram does not change limits.**
If `d : K ⋆ Δ[0] ⟶ E` sends the right-cone point `Δ[0]` to a final vertex of `E`, then the
restriction `E_{/d} ⟶ E_{/(inl ≫ d)}` is a trivial Kan fibration. -/
theorem trivialKanFibrations_overcategoryRestrict_joinFinal {K E : SSet.{u}}
    (d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ E)
    (hFin : IsFinal E (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ d))) :
    trivialKanFibrations
      (simplicialOvercategoryChange d (r := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ d)
        (simplicialJoinInl K (Δ[0] : SSet.{u})) (𝟙 E) (by rw [Category.comp_id])) := by
  let eFin : (Δ[0] : SSet.{u}) ⟶ E := simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ d
  have heFin : eFin = SSet.const (SSet.yonedaEquiv eFin) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hProj : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (simplicialOvercategoryProjection eFin) := by
    rw [SSet.rlp_monomorphisms, heFin]
    exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 hFin
  rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
  intro A B i hi
  let : Mono i := hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  let fJ := simplicialOvercategoryHomEquiv d A f
  let gJ := simplicialOvercategoryHomEquiv (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ d) B g
  let f' : simplicialJoin A K ⟶ simplicialOvercategory eFin :=
    (simplicialOvercategoryHomEquiv eFin (simplicialJoin A K)).symm
      ⟨(joinAssoc A K (Δ[0] : SSet.{u})).hom ≫ fJ.val, by
        rw [← Category.assoc, inr_comp_joinAssoc, Category.assoc, fJ.property]⟩
  have hCompat : f' ≫ simplicialOvercategoryProjection eFin =
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 K) ≫ gJ.val := by
    rw [simplicialOvercategoryProjection_homEquiv]
    dsimp only [f']
    rw [Equiv.apply_symm_apply, ← Category.assoc, joinAssoc_inl]
    have hsq := congrArg (fun k ↦ (simplicialOvercategoryHomEquiv _ A k).val) sq.w
    rw [simplicialOvercategoryHomEquiv_change, Category.comp_id,
      simplicialOvercategoryHomEquiv_naturality] at hsq
    exact hsq
  let j : simplicialJoin A K ⟶ simplicialJoin B K := simplicialJoinBifunctor.map (i ×ₘ 𝟙 K)
  let : Mono j := LeanFormalizations.Quasicategories.simplicialJoin_map_mono i (𝟙 K)
  have : HasLiftingProperty j (simplicialOvercategoryProjection eFin) := hProj j inferInstance
  let sq' : CommSq f' j (simplicialOvercategoryProjection eFin) gJ.val := ⟨hCompat⟩
  let l' := sq'.lift
  let lJ := simplicialOvercategoryHomEquiv eFin (simplicialJoin B K) l'
  let hJ : simplicialJoin B (simplicialJoin K (Δ[0] : SSet.{u})) ⟶ E :=
    (joinAssoc B K (Δ[0] : SSet.{u})).inv ≫ lJ.val
  have hlJ_j : simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ lJ.val =
      (joinAssoc A K (Δ[0] : SSet.{u})).hom ≫ fJ.val := by
    have h1 := simplicialOvercategoryHomEquiv_naturality eFin j l'
    rw [sq'.fac_left] at h1
    have h2 : (simplicialOvercategoryHomEquiv eFin (simplicialJoin A K) f').val =
        (joinAssoc A K (Δ[0] : SSet.{u})).hom ≫ fJ.val := by
      dsimp only [f']
      exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    exact h1.symm.trans h2
  have hAssocInrInv : ∀ X : SSet.{u},
      simplicialJoinInr X (simplicialJoin K (Δ[0] : SSet.{u})) ≫
        (joinAssoc X K (Δ[0] : SSet.{u})).inv =
      simplicialJoinBifunctor.map (simplicialJoinInr X K ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    intro X
    rw [Iso.comp_inv_eq]
    exact (joinAssoc_mapInr X K (Δ[0] : SSet.{u})).symm
  have hJ_inr : simplicialJoinInr B (simplicialJoin K (Δ[0] : SSet.{u})) ≫ hJ = d := by
    dsimp only [hJ]
    rw [← Category.assoc, hAssocInrInv B]
    have hInrJ : simplicialJoinInr A K ≫ j = simplicialJoinInr B K := by
      simpa only [j, Category.id_comp] using simplicialJoinInr_naturality i (𝟙 K)
    have hFactor : simplicialJoinBifunctor.map (simplicialJoinInr B K ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
        simplicialJoinBifunctor.map (simplicialJoinInr A K ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      rw [← CategoryTheory.Functor.map_comp, prod_comp, hInrJ, Category.id_comp]
    rw [hFactor, Category.assoc, hlJ_j, ← Category.assoc, joinAssoc_mapInr]
    exact fJ.property
  let l : B ⟶ simplicialOvercategory d :=
    (simplicialOvercategoryHomEquiv d B).symm ⟨hJ, hJ_inr⟩
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (simplicialOvercategoryHomEquiv d A).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality]
    dsimp only [l]
    rw [Equiv.apply_symm_apply]
    dsimp only [hJ]
    have hNat : simplicialJoinBifunctor.map (i ×ₘ 𝟙 (simplicialJoin K (Δ[0] : SSet.{u}))) ≫
        (joinAssoc B K (Δ[0] : SSet.{u})).inv =
        (joinAssoc A K (Δ[0] : SSet.{u})).inv ≫
          simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      have := joinAssoc_naturality i (𝟙 K) (𝟙 (Δ[0] : SSet.{u}))
      have hid : simplicialJoinBifunctor.map (𝟙 K ×ₘ 𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ := by
        rw [← prod_id]
        exact CategoryTheory.Functor.map_id simplicialJoinBifunctor (K, Δ[0])
      simpa only [j, hid] using this.symm
    rw [← Category.assoc, hNat, Category.assoc, hlJ_j, Iso.inv_hom_id_assoc]
  · apply (simplicialOvercategoryHomEquiv (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ d) B).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_change, Category.comp_id]
    dsimp only [l]
    rw [Equiv.apply_symm_apply]
    dsimp only [hJ]
    have hInlInv : simplicialJoinBifunctor.map (𝟙 B ×ₘ simplicialJoinInl K (Δ[0] : SSet.{u})) ≫
        (joinAssoc B K (Δ[0] : SSet.{u})).inv =
        simplicialJoinInl (simplicialJoin B K) (Δ[0] : SSet.{u}) := by
      rw [Iso.comp_inv_eq]
      exact (joinAssoc_inl B K (Δ[0] : SSet.{u})).symm
    rw [← Category.assoc, hInlInv, ← simplicialOvercategoryProjection_homEquiv eFin l']
    exact sq'.fac_right

/-- **Adding a final vertex at the right end of a diagram preserves and reflects limit diagrams.** -/
theorem isLimitDiagram_join_final_iff {K E : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin K (Δ[0] : SSet.{u})) ⟶ E)
    (hFin : IsFinal E (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫
      simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin K (Δ[0] : SSet.{u})) ≫ q))) :
    IsLimitDiagram q ↔
      IsLimitDiagram (simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl K (Δ[0] : SSet.{u})) ≫ q) := by
  let d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ E :=
    simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin K (Δ[0] : SSet.{u})) ≫ q
  let r := simplicialOvercategoryChange d (simplicialJoinInl K (Δ[0] : SSet.{u})) (𝟙 E)
    (by rw [Category.comp_id])
  have hr : trivialKanFibrations r := trivialKanFibrations_overcategoryRestrict_joinFinal d hFin
  let q' := simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl K (Δ[0] : SSet.{u})) ≫ q
  have hq'_inr : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q' =
      simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ d := by
    dsimp only [q', d]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
  let v := (simplicialOvercategoryVertexEquiv d).symm ⟨q, rfl⟩
  let v' := (simplicialOvercategoryVertexEquiv (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ d)).symm
    ⟨q', hq'_inr⟩
  have hrv : r.app (op ⦋0⦌) v = v' := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    have h1 := (simplicialOvercategoryHomEquiv_change d
      (simplicialJoinInl K (Δ[0] : SSet.{u})) (𝟙 E) (by rw [Category.comp_id])
      (SSet.yonedaEquiv.symm v)).trans (by rw [Category.comp_id])
    have hy : SSet.yonedaEquiv.symm (r.app (op ⦋0⦌) v) = SSet.yonedaEquiv.symm v ≫ r := by
      apply SSet.yonedaEquiv.injective
      simp
    have hv : (simplicialOvercategoryHomEquiv d Δ[0] (SSet.yonedaEquiv.symm v)).val = q := by
      rw [← simplicialOvercategoryVertexEquiv_apply_val]
      exact congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d) ⟨q, rfl⟩)
    have hv' : (simplicialOvercategoryVertexEquiv _ v').val = q' :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv _) ⟨q', hq'_inr⟩)
    calc (simplicialOvercategoryVertexEquiv _ (r.app (op ⦋0⦌) v)).val
        = (simplicialOvercategoryHomEquiv _ Δ[0] (SSet.yonedaEquiv.symm (r.app (op ⦋0⦌) v))).val :=
          simplicialOvercategoryVertexEquiv_apply_val _ _
      _ = (simplicialOvercategoryHomEquiv _ Δ[0] (SSet.yonedaEquiv.symm v ≫ r)).val := by rw [hy]
      _ = q' := by rw [h1, hv]
      _ = (simplicialOvercategoryVertexEquiv _ v').val := hv'.symm
  have hL : IsLimitDiagram q ↔ IsInfinityLimit d v := by
    have h := isInfinityLimit_iff_isLimitDiagram d v
    have hvq : (simplicialOvercategoryVertexEquiv d v).val = q :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d) ⟨q, rfl⟩)
    rw [hvq] at h
    exact h.symm
  have hR : IsLimitDiagram q' ↔ IsInfinityLimit (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ d) v' := by
    have h := isInfinityLimit_iff_isLimitDiagram (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ d) v'
    have hvq' : (simplicialOvercategoryVertexEquiv _ v').val = q' :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv _) ⟨q', hq'_inr⟩)
    rw [hvq'] at h
    exact h.symm
  rw [hL, hR]
  change IsFinal (simplicialOvercategory d) v ↔
    IsFinal (simplicialOvercategory (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ d)) v'
  rw [← hrv]
  exact Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations r hr v

/-- Precomposition with an isomorphism on the diagram shape preserves and reflects limit diagrams. -/
private theorem isLimitDiagram_precomp_iso_iff {K K' E : SSet.{u}} (e : K' ≅ K)
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ E) :
    IsLimitDiagram q ↔
      IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ q) := by
  let q' := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ q
  let d₁ := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q
  let d₂ := simplicialJoinInr (Δ[0] : SSet.{u}) K' ≫ q'
  have hd : e.hom ≫ d₁ = d₂ := by
    dsimp only [d₁, d₂, q']
    rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.assoc]
  let φ := simplicialOvercategoryChange d₁ e.hom (𝟙 E) (by rw [Category.comp_id, hd])
  let ψ := simplicialOvercategoryChange d₂ e.inv (𝟙 E)
    (by rw [Category.comp_id, ← hd, Iso.inv_hom_id_assoc])
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply (simplicialOvercategoryHomEquiv d₁ _).injective
    apply Subtype.ext
    have h1 := (simplicialOvercategoryHomEquiv_change d₂ e.inv (𝟙 E)
      (by rw [Category.comp_id, ← hd, Iso.inv_hom_id_assoc]) φ).trans (by rw [Category.comp_id])
    have h2 := (simplicialOvercategoryHomEquiv_change d₁ e.hom (𝟙 E)
      (by rw [Category.comp_id, hd]) (𝟙 _)).trans (by rw [Category.comp_id])
    rw [Category.id_comp] at h2
    rw [h1, h2, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Iso.inv_hom_id]
    have hid : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory d₁) ×ₘ 𝟙 K) = 𝟙 _ := by
      rw [← prod_id]
      exact CategoryTheory.Functor.map_id simplicialJoinBifunctor (simplicialOvercategory d₁, K)
    rw [hid, Category.id_comp]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply (simplicialOvercategoryHomEquiv d₂ _).injective
    apply Subtype.ext
    have h1 := (simplicialOvercategoryHomEquiv_change d₁ e.hom (𝟙 E)
      (by rw [Category.comp_id, hd]) ψ).trans (by rw [Category.comp_id])
    have h2 := (simplicialOvercategoryHomEquiv_change d₂ e.inv (𝟙 E)
      (by rw [Category.comp_id, ← hd, Iso.inv_hom_id_assoc]) (𝟙 _)).trans (by rw [Category.comp_id])
    rw [Category.id_comp] at h2
    rw [h1, h2, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Iso.hom_inv_id]
    have hid : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory d₂) ×ₘ 𝟙 K') = 𝟙 _ := by
      rw [← prod_id]
      exact CategoryTheory.Functor.map_id simplicialJoinBifunctor (simplicialOvercategory d₂, K')
    rw [hid, Category.id_comp]
  let iso : simplicialOvercategory d₁ ≅ simplicialOvercategory d₂ := ⟨φ, ψ, hφψ, hψφ⟩
  have hTriv : trivialKanFibrations iso.hom := fun _ _ _ _ ↦
    ⟨fun {f g} sq ↦ ⟨⟨{
      l := g ≫ iso.inv
      fac_left := by rw [← sq.w_assoc, iso.hom_inv_id, Category.comp_id]
      fac_right := by rw [Category.assoc, iso.inv_hom_id, Category.comp_id] }⟩⟩⟩
  let v₁ := (simplicialOvercategoryVertexEquiv d₁).symm ⟨q, rfl⟩
  let v₂ := (simplicialOvercategoryVertexEquiv d₂).symm ⟨q', rfl⟩
  have hv : iso.hom.app (op ⦋0⦌) v₁ = v₂ := by
    apply (simplicialOvercategoryVertexEquiv d₂).injective
    apply Subtype.ext
    have h1 := (simplicialOvercategoryHomEquiv_change d₁ e.hom (𝟙 E)
      (by rw [Category.comp_id, hd]) (SSet.yonedaEquiv.symm v₁)).trans (by rw [Category.comp_id])
    have hy : SSet.yonedaEquiv.symm (φ.app (op ⦋0⦌) v₁) = SSet.yonedaEquiv.symm v₁ ≫ φ := by
      apply SSet.yonedaEquiv.injective
      simp
    have hv₁ : (simplicialOvercategoryHomEquiv d₁ Δ[0] (SSet.yonedaEquiv.symm v₁)).val = q := by
      rw [← simplicialOvercategoryVertexEquiv_apply_val]
      exact congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d₁) _)
    have hv₂ : (simplicialOvercategoryVertexEquiv d₂ v₂).val = q' :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d₂) _)
    calc (simplicialOvercategoryVertexEquiv d₂ (iso.hom.app (op ⦋0⦌) v₁)).val
        = (simplicialOvercategoryHomEquiv d₂ Δ[0] (SSet.yonedaEquiv.symm (φ.app (op ⦋0⦌) v₁))).val :=
          simplicialOvercategoryVertexEquiv_apply_val _ _
      _ = (simplicialOvercategoryHomEquiv d₂ Δ[0] (SSet.yonedaEquiv.symm v₁ ≫ φ)).val := by rw [hy]
      _ = q' := by rw [h1, hv₁]
      _ = (simplicialOvercategoryVertexEquiv d₂ v₂).val := hv₂.symm
  have hL : IsLimitDiagram q ↔ IsInfinityLimit d₁ v₁ := by
    have h := isInfinityLimit_iff_isLimitDiagram d₁ v₁
    have hvq : (simplicialOvercategoryVertexEquiv d₁ v₁).val = q :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d₁) _)
    rw [hvq] at h
    exact h.symm
  have hR : IsLimitDiagram q' ↔ IsInfinityLimit d₂ v₂ := by
    have h := isInfinityLimit_iff_isLimitDiagram d₂ v₂
    have hvq : (simplicialOvercategoryVertexEquiv d₂ v₂).val = q' :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d₂) _)
    rw [hvq] at h
    exact h.symm
  rw [hL, hR]
  change IsFinal (simplicialOvercategory d₁) v₁ ↔ IsFinal (simplicialOvercategory d₂) v₂
  rw [← hv]
  exact Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations iso.hom hTriv v₁

/-- A square `σ : Δ[1] ⊗ Δ[1] ⟶ E` whose `(1, 1)`-vertex is final in `E` is a pullback square
if and only if its extracted span `productSpanOfSquare σ` exhibits `σ(0, 0)` as a binary product
of `σ(1, 0)` and `σ(0, 1)` in `E`. -/
theorem isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal {E : SSet.{u}}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E)
    (hFin : IsFinal E (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) :
    IsPullbackSquare σ ↔ IsLimitDiagram (productSpanOfSquare σ) := by
  let q : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin twoDiscrete.{u} (Δ[0] : SSet.{u})) ⟶ E :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ twoDiscreteJoinZeroIsoHorn22.hom) ≫
      horn22LeftConeIsoSquare.hom ≫ σ
  have hq : IsPullbackSquare σ ↔ IsLimitDiagram q :=
    isLimitDiagram_precomp_iso_iff twoDiscreteJoinZeroIsoHorn22 (horn22LeftConeIsoSquare.hom ≫ σ)
  have hFin_q : IsFinal E (SSet.yonedaEquiv (simplicialJoinInr twoDiscrete.{u} (Δ[0] : SSet.{u}) ≫
      simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin twoDiscrete.{u} (Δ[0] : SSet.{u})) ≫ q)) := by
    have hCorner : SSet.yonedaEquiv (simplicialJoinInr twoDiscrete.{u} (Δ[0] : SSet.{u}) ≫
        simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin twoDiscrete.{u} (Δ[0] : SSet.{u})) ≫ q) =
        σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
      dsimp only [q]
      have hAssoc1 : simplicialJoinInr twoDiscrete.{u} (Δ[0] : SSet.{u}) ≫
          simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin twoDiscrete.{u} (Δ[0] : SSet.{u})) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ twoDiscreteJoinZeroIsoHorn22.hom) ≫
              horn22LeftConeIsoSquare.hom ≫ σ =
          (simplicialJoinInr twoDiscrete.{u} (Δ[0] : SSet.{u}) ≫ twoDiscreteJoinZeroIsoHorn22.hom) ≫
            (simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫
              horn22LeftConeIsoSquare.hom) ≫ σ := by
        rw [← Category.assoc (simplicialJoinInr Δ[0] _), simplicialJoinInr_naturality,
          Category.assoc, Category.assoc, Category.assoc]
      rw [hAssoc1, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      have hId0 : (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{u}) _⦋0⦌) =
          stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.ext
        intro i
        exact Subsingleton.elim (α := Fin 1) _ _
      have hComp1 : ((simplicialJoinInr Δ[0] (horn 2 (2 : Fin 3)) ≫ horn22LeftConeIsoSquare.hom) ≫
          σ).app (op ⦋0⦌) (twoDiscreteJoinZeroIsoHorn22.hom.app (op ⦋0⦌)
            (SSet.yonedaEquiv (simplicialJoinInr twoDiscrete.{u} Δ[0]))) =
          σ.app (op ⦋0⦌) ((simplicialJoinInr Δ[0] (horn 2 (2 : Fin 3)) ≫
            horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)
            ((simplicialJoinInr twoDiscrete.{u} Δ[0] ≫ twoDiscreteJoinZeroIsoHorn22.hom).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0))) := by
        change σ.app (op ⦋0⦌) ((simplicialJoinInr Δ[0] (horn 2 (2 : Fin 3)) ≫
          horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)
          ((simplicialJoinInr twoDiscrete.{u} Δ[0] ≫ twoDiscreteJoinZeroIsoHorn22.hom).app (op ⦋0⦌)
            (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))) = _
        rw [hId0]
      rw [hComp1, twoDiscreteJoinZeroIsoHorn22_inr_app_zero]
      congr 1
      have hleg : (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) =
          ⟨stdSimplex.obj₀Equiv.symm (2 : Fin 3), by rw [horn_obj_zero]; exact Set.mem_univ _⟩ := by
        apply Subtype.ext
        apply stdSimplex.obj₀Equiv.injective
        rfl
      rw [← hleg]
      have hEval : (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) ≫
          simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫
          horn22LeftConeIsoSquare.hom = SSet.const (squareShapeVertex 1 1) := by
        rw [horn22LeftConeIsoSquare_hom_eq]
        change (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) ≫
          LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫
            cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom = _
        rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)))
            cospanConeProductIso.hom, productSquareCospan_eq]
        rw [Category.assoc (stdSimplex.δ (0 : Fin 2)),
          ← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first]
        apply SSet.yonedaEquiv.injective
        apply prodStdSimplex.objEquiv.injective
        apply DFunLike.ext
        intro i
        fin_cases i
        rfl
      exact congrArg (fun f ↦ f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hEval
    rw [hCorner]
    exact hFin
  rw [hq, isLimitDiagram_join_final_iff q hFin_q]
  have hEq : simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl twoDiscrete.{u} (Δ[0] : SSet.{u})) ≫ q =
      productSpanOfSquare σ := by
    dsimp only [q, productSpanOfSquare]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
      twoDiscreteJoinZeroIsoHorn22_inl]
  rw [hEq]

end BinaryProducts

/-! ### Section 2: Limits in Products, Final-Object Diagrams, and the Product Boundary -/

section ProductAndFinalLimits

/-- Overcategory of a diagram into a product `C ⊗ D` splits as the product of the coordinate
overcategories. -/
def simplicialOvercategoryProdIso {K C D : SSet.{u}} (d : K ⟶ C ⊗ D) :
    simplicialOvercategory d ≅
      simplicialOvercategory (d ≫ fst C D) ⊗ simplicialOvercategory (d ≫ snd C D) where
  hom := lift
    (simplicialOvercategoryChange d (𝟙 K) (fst C D) (Category.id_comp _))
    (simplicialOvercategoryChange d (𝟙 K) (snd C D) (Category.id_comp _))
  inv := (simplicialOvercategoryHomEquiv d _).symm
    ⟨lift
      (simplicialJoinBifunctor.map (fst _ _ ×ₘ 𝟙 K) ≫
        (simplicialOvercategoryHomEquiv (d ≫ fst C D) _ (𝟙 _)).val)
      (simplicialJoinBifunctor.map (snd _ _ ×ₘ 𝟙 K) ≫
        (simplicialOvercategoryHomEquiv (d ≫ snd C D) _ (𝟙 _)).val), by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ← Category.assoc, simplicialJoinInr_naturality,
          Category.id_comp, (simplicialOvercategoryHomEquiv (d ≫ fst C D) _ (𝟙 _)).property]
      · rw [Category.assoc, lift_snd, ← Category.assoc, simplicialJoinInr_naturality,
          Category.id_comp, (simplicialOvercategoryHomEquiv (d ≫ snd C D) _ (𝟙 _)).property]⟩
  hom_inv_id := by
    apply (simplicialOvercategoryHomEquiv d _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, ← Functor.map_comp, prod_comp,
        lift_fst, Category.comp_id, ← simplicialOvercategoryHomEquiv_naturality,
        Category.comp_id, ← Category.id_comp (simplicialOvercategoryChange d (𝟙 K) (fst C D) _),
        simplicialOvercategoryHomEquiv_change]
      simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
    · rw [Category.assoc, lift_snd, ← Category.assoc, ← Functor.map_comp, prod_comp,
        lift_snd, Category.comp_id, ← simplicialOvercategoryHomEquiv_naturality,
        Category.comp_id, ← Category.id_comp (simplicialOvercategoryChange d (𝟙 K) (snd C D) _),
        simplicialOvercategoryHomEquiv_change]
      simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
  inv_hom_id := by
    let invMap : simplicialOvercategory (d ≫ fst C D) ⊗ simplicialOvercategory (d ≫ snd C D) ⟶
        simplicialOvercategory d :=
      (simplicialOvercategoryHomEquiv d _).symm
        ⟨lift
          (simplicialJoinBifunctor.map (fst _ _ ×ₘ 𝟙 K) ≫
            (simplicialOvercategoryHomEquiv (d ≫ fst C D) _ (𝟙 _)).val)
          (simplicialJoinBifunctor.map (snd _ _ ×ₘ 𝟙 K) ≫
            (simplicialOvercategoryHomEquiv (d ≫ snd C D) _ (𝟙 _)).val), by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, lift_fst, ← Category.assoc, simplicialJoinInr_naturality,
              Category.id_comp, (simplicialOvercategoryHomEquiv (d ≫ fst C D) _ (𝟙 _)).property]
          · rw [Category.assoc, lift_snd, ← Category.assoc, simplicialJoinInr_naturality,
              Category.id_comp, (simplicialOvercategoryHomEquiv (d ≫ snd C D) _ (𝟙 _)).property]⟩
    change invMap ≫ lift _ _ = _
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc invMap, lift_fst, Category.id_comp]
      apply (simplicialOvercategoryHomEquiv (d ≫ fst C D) _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_change]
      dsimp only [invMap]
      rw [Equiv.apply_symm_apply]
      simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, lift_fst]
      rw [← simplicialOvercategoryHomEquiv_naturality, Category.comp_id]
    · rw [Category.assoc invMap, lift_snd, Category.id_comp]
      apply (simplicialOvercategoryHomEquiv (d ≫ snd C D) _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_change]
      dsimp only [invMap]
      rw [Equiv.apply_symm_apply]
      simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, lift_snd]
      rw [← simplicialOvercategoryHomEquiv_naturality, Category.comp_id]

/-- A vertex `(x, y)` of a product `X ⊗ Y` is final if and only if both coordinates are final. -/
theorem isFinal_prod_iff {X Y : SSet.{u}} (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    IsFinal (X ⊗ Y) (x, y) ↔ IsFinal X x ∧ IsFinal Y y := by
  constructor
  · intro h
    refine ⟨fun n f hf ↦ ?_, fun n f hf ↦ ?_⟩
    · have hpair : (lift f (SSet.const y : (∂Δ[n + 1] : SSet.{u}) ⟶ Y)).app (op ⦋0⦌)
          (LeanFormalizations.Quasicategories.boundaryLastVertex n) = (x, y) := by
        apply Prod.ext
        · exact hf
        · change Y.map (⦋0⦌.const ⦋0⦌ 0).op y = y
          rw [show (⦋0⦌.const ⦋0⦌ (0 : Fin 1)) = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id, Y.map_id]
          rfl
      obtain ⟨g, hg⟩ := h n (lift f (SSet.const y : (∂Δ[n + 1] : SSet.{u}) ⟶ Y)) hpair
      exact ⟨g ≫ fst X Y, by rw [← Category.assoc, hg, lift_fst]⟩
    · have hpair : (lift (SSet.const x : (∂Δ[n + 1] : SSet.{u}) ⟶ X) f).app (op ⦋0⦌)
          (LeanFormalizations.Quasicategories.boundaryLastVertex n) = (x, y) := by
        apply Prod.ext
        · change X.map (⦋0⦌.const ⦋0⦌ 0).op x = x
          rw [show (⦋0⦌.const ⦋0⦌ (0 : Fin 1)) = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id, X.map_id]
          rfl
        · exact hf
      obtain ⟨g, hg⟩ := h n (lift (SSet.const x : (∂Δ[n + 1] : SSet.{u}) ⟶ X) f) hpair
      exact ⟨g ≫ snd X Y, by rw [← Category.assoc, hg, lift_snd]⟩
  · rintro ⟨hx, hy⟩ n f hf
    obtain ⟨g₁, hg₁⟩ := hx n (f ≫ fst X Y) (congrArg Prod.fst hf)
    obtain ⟨g₂, hg₂⟩ := hy n (f ≫ snd X Y) (congrArg Prod.snd hf)
    refine ⟨lift g₁ g₂, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, hg₁]
    · rw [Category.assoc, lift_snd, hg₂]

/-- A cone `q : Δ[0] ⋆ K ⟶ C ⊗ D` is a limit diagram if and only if both coordinate projections
are limit diagrams. -/
theorem isLimitDiagram_prod_iff {K C D : SSet.{u}} (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C ⊗ D) :
    IsLimitDiagram q ↔ IsLimitDiagram (q ≫ fst C D) ∧ IsLimitDiagram (q ≫ snd C D) := by
  let d := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q
  let v := (simplicialOvercategoryVertexEquiv d).symm ⟨q, rfl⟩
  let v₁ := (simplicialOvercategoryVertexEquiv (d ≫ fst C D)).symm ⟨q ≫ fst C D, by
    simp only [d, Category.assoc]⟩
  let v₂ := (simplicialOvercategoryVertexEquiv (d ≫ snd C D)).symm ⟨q ≫ snd C D, by
    simp only [d, Category.assoc]⟩
  have hv : (simplicialOvercategoryProdIso d).hom.app (op ⦋0⦌) v = (v₁, v₂) := by
    apply Prod.ext
    · apply (simplicialOvercategoryVertexEquiv (d ≫ fst C D)).injective
      apply Subtype.ext
      rw [Equiv.apply_symm_apply, simplicialOvercategoryVertexEquiv_apply_val]
      have hfst : SSet.yonedaEquiv.symm ((simplicialOvercategoryProdIso d).hom.app (op ⦋0⦌) v).1 =
          SSet.yonedaEquiv.symm v ≫
            simplicialOvercategoryChange d (𝟙 K) (fst C D) (Category.id_comp _) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        change ((simplicialOvercategoryProdIso d).hom ≫ fst _ _).app (op ⦋0⦌) v = _
        simp [simplicialOvercategoryProdIso]
      rw [hfst, simplicialOvercategoryHomEquiv_change]
      simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
      rw [← simplicialOvercategoryVertexEquiv_apply_val]
      dsimp only [v]
      rw [Equiv.apply_symm_apply]
    · apply (simplicialOvercategoryVertexEquiv (d ≫ snd C D)).injective
      apply Subtype.ext
      rw [Equiv.apply_symm_apply, simplicialOvercategoryVertexEquiv_apply_val]
      have hsnd : SSet.yonedaEquiv.symm ((simplicialOvercategoryProdIso d).hom.app (op ⦋0⦌) v).2 =
          SSet.yonedaEquiv.symm v ≫
            simplicialOvercategoryChange d (𝟙 K) (snd C D) (Category.id_comp _) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        change ((simplicialOvercategoryProdIso d).hom ≫ snd _ _).app (op ⦋0⦌) v = _
        simp [simplicialOvercategoryProdIso]
      rw [hsnd, simplicialOvercategoryHomEquiv_change]
      simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
      rw [← simplicialOvercategoryVertexEquiv_apply_val]
      dsimp only [v]
      rw [Equiv.apply_symm_apply]
  have hL : IsLimitDiagram q ↔ IsFinal (simplicialOvercategory d) v := by
    have := (isInfinityLimit_iff_isLimitDiagram d v).symm
    have hvq : (simplicialOvercategoryVertexEquiv d v).val = q :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d) _)
    rw [hvq] at this
    exact this
  have hR₁ : IsLimitDiagram (q ≫ fst C D) ↔ IsFinal (simplicialOvercategory (d ≫ fst C D)) v₁ := by
    have := (isInfinityLimit_iff_isLimitDiagram (d ≫ fst C D) v₁).symm
    have hvq : (simplicialOvercategoryVertexEquiv (d ≫ fst C D) v₁).val = q ≫ fst C D :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv _) _)
    rw [hvq] at this
    exact this
  have hR₂ : IsLimitDiagram (q ≫ snd C D) ↔ IsFinal (simplicialOvercategory (d ≫ snd C D)) v₂ := by
    have := (isInfinityLimit_iff_isLimitDiagram (d ≫ snd C D) v₂).symm
    have hvq : (simplicialOvercategoryVertexEquiv (d ≫ snd C D) v₂).val = q ≫ snd C D :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv _) _)
    rw [hvq] at this
    exact this
  rw [hL, hR₁, hR₂, ← isFinal_prod_iff v₁ v₂, ← hv]
  constructor
  · exact fun h ↦ h.map_iso (simplicialOvercategoryProdIso d)
  · intro h
    have h' := h.map_iso (simplicialOvercategoryProdIso d).symm
    have heq : (simplicialOvercategoryProdIso d).symm.hom.app (op ⦋0⦌)
        ((simplicialOvercategoryProdIso d).hom.app (op ⦋0⦌) v) = v :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (simplicialOvercategoryProdIso d).hom_inv_id (op ⦋0⦌)) v
    rwa [heq] at h'

/-- Extending a map along a monomorphism `i : A ⟶ X` that is surjective on vertices whenever
every non-range simplex of positive dimension has its last vertex mapped to a final vertex of `C`. -/
private theorem extend_of_lastVertex_isFinal {A X C : SSet.{u}} (i : A ⟶ X) [Mono i] (φ : A ⟶ C)
    (h0 : ∀ v : X _⦋0⦌, v ∈ (SSet.Subcomplex.range i).obj (op ⦋0⦌))
    (hFin : ∀ (n : ℕ) (s : X _⦋n + 1⦌), s ∉ (SSet.Subcomplex.range i).obj (op ⦋n + 1⦌) →
      ∀ (a : A _⦋0⦌), i.app (op ⦋0⦌) a =
        X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op s →
        IsFinal C (φ.app (op ⦋0⦌) a)) :
    ∃ ψ : X ⟶ C, i ≫ ψ = φ := by
  let sk := SSet.skeletonOfMono i
  have hsk0 : sk 0 = SSet.Subcomplex.range i := by simp [sk]
  let ψ0 : (sk 0 : SSet.{u}) ⟶ C :=
    (SSet.Subcomplex.eqToIso hsk0 ≪≫ (asIso (SSet.Subcomplex.toRange i)).symm).hom ≫ φ
  have hstep : ∀ (d : ℕ) (ψd : (sk d : SSet.{u}) ⟶ C),
      (SSet.Subcomplex.homOfLE (sk.monotone (Nat.zero_le d)) ≫ ψd = ψ0) →
      ∃ ψd1 : (sk (d + 1) : SSet.{u}) ⟶ C,
        SSet.relativeCellComplexOfMono.r i d ≫ ψd1 = ψd := by
    intro d ψd hcompat0
    cases d with
    | zero =>
      have hempty : IsEmpty (SSet.relativeCellComplexOfMono.Cell i 0) :=
        ⟨fun c ↦ c.notMem (h0 c.simplex)⟩
      let g : SSet.relativeCellComplexOfMono.sigmaStdSimplex i 0 ⟶ C :=
        Sigma.desc (fun c ↦ hempty.elim c)
      refine ⟨(SSet.relativeCellComplexOfMono.isPushout i 0).desc ψd g ?_,
        (SSet.relativeCellComplexOfMono.isPushout i 0).inl_desc _ _ _⟩
      apply Limits.Sigma.hom_ext
      intro c
      exact hempty.elim c
    | succ n =>
      have hcell : ∀ c : SSet.relativeCellComplexOfMono.Cell i (n + 1),
          ∃ g : (Δ[n + 1] : SSet.{u}) ⟶ C,
            ∂Δ[n + 1].ι ≫ g = c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i (n + 1) ≫ ψd := by
        intro c
        let f : (∂Δ[n + 1] : SSet.{u}) ⟶ C :=
          c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i (n + 1) ≫ ψd
        have hlast_in : X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op c.simplex ∈
            (SSet.Subcomplex.range i).obj (op ⦋0⦌) := h0 _
        obtain ⟨a, ha⟩ := hlast_in
        have hfv : f.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n) =
            φ.app (op ⦋0⦌) a := by
          have hval : ((c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i (n + 1)).app (op ⦋0⦌)
              (LeanFormalizations.Quasicategories.boundaryLastVertex n)).val =
              X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op c.simplex := by
            have h1 := ConcreteCategory.congr_hom
              (NatTrans.congr_app c.ι_t_ι_eq_ι_l_b_ι (op ⦋0⦌))
              (LeanFormalizations.Quasicategories.boundaryLastVertex n)
            change ((c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i (n + 1)).app (op ⦋0⦌) _).val =
              ((∂Δ[n + 1].ι ≫ c.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b i (n + 1) ≫
                SSet.Subcomplex.ι _).app (op ⦋0⦌) _) at h1
            have h2 : ∂Δ[n + 1].ι ≫ c.ιSigmaStdSimplex ≫
                SSet.relativeCellComplexOfMono.b i (n + 1) ≫ SSet.Subcomplex.ι _ =
                ∂Δ[n + 1].ι ≫ c.map := by
              rw [c.ι_b_ι]
            rw [h1, h2]
            change c.map.app (op ⦋0⦌) (stdSimplex.objEquiv.symm
              (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1)))) = _
            exact SSet.yonedaEquiv_symm_app_objEquiv_symm c.simplex _
          have hpt : (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i (n + 1)).app (op ⦋0⦌)
              (LeanFormalizations.Quasicategories.boundaryLastVertex n) =
              (SSet.Subcomplex.homOfLE (sk.monotone (Nat.zero_le (n + 1)))).app (op ⦋0⦌)
                ((SSet.Subcomplex.eqToIso hsk0).inv.app (op ⦋0⦌)
                  ((SSet.Subcomplex.toRange i).app (op ⦋0⦌) a)) := by
            apply Subtype.ext
            rw [hval]
            exact ha.symm
          change ψd.app (op ⦋0⦌) ((c.ιSigmaBoundary ≫
            SSet.relativeCellComplexOfMono.t i (n + 1)).app (op ⦋0⦌) _) = _
          rw [hpt]
          have hc0 : ψd.app (op ⦋0⦌)
              ((SSet.Subcomplex.homOfLE (sk.monotone (Nat.zero_le (n + 1)))).app (op ⦋0⦌)
                ((SSet.Subcomplex.eqToIso hsk0).inv.app (op ⦋0⦌)
                  ((SSet.Subcomplex.toRange i).app (op ⦋0⦌) a))) =
              ψ0.app (op ⦋0⦌)
                ((SSet.Subcomplex.eqToIso hsk0).inv.app (op ⦋0⦌)
                  ((SSet.Subcomplex.toRange i).app (op ⦋0⦌) a)) :=
            ConcreteCategory.congr_hom (NatTrans.congr_app hcompat0 (op ⦋0⦌)) _
          rw [hc0]
          change ((SSet.Subcomplex.eqToIso hsk0).inv ≫
            (SSet.Subcomplex.eqToIso hsk0).hom ≫
            (asIso (SSet.Subcomplex.toRange i)).inv ≫ φ).app (op ⦋0⦌)
            ((SSet.Subcomplex.toRange i).app (op ⦋0⦌) a) = _
          rw [Iso.inv_hom_id_assoc]
          have hinv : (SSet.Subcomplex.toRange i ≫ (asIso (SSet.Subcomplex.toRange i)).inv).app
              (op ⦋0⦌) a = a := by
            change ((asIso (SSet.Subcomplex.toRange i)).hom ≫
              (asIso (SSet.Subcomplex.toRange i)).inv).app (op ⦋0⦌) a = a
            rw [Iso.hom_inv_id]
            rfl
          change φ.app (op ⦋0⦌) ((SSet.Subcomplex.toRange i ≫
            (asIso (SSet.Subcomplex.toRange i)).inv).app (op ⦋0⦌) a) = _
          rw [hinv]
        exact hFin n c.simplex c.notMem a ha n f hfv
      choose g hg using hcell
      refine ⟨(SSet.relativeCellComplexOfMono.isPushout i (n + 1)).desc ψd (Sigma.desc g) ?_,
        (SSet.relativeCellComplexOfMono.isPushout i (n + 1)).inl_desc _ _ _⟩
      apply Limits.Sigma.hom_ext
      intro c
      change (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i (n + 1)) ≫ ψd =
        c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.l i (n + 1) ≫ Sigma.desc g
      rw [Category.assoc c.ιSigmaBoundary (SSet.relativeCellComplexOfMono.t i (n + 1)),
        ← Category.assoc c.ιSigmaBoundary (SSet.relativeCellComplexOfMono.l i (n + 1)),
        c.ι_l, Category.assoc, Limits.colimit.ι_desc]
      exact (hg c).symm
  -- Build the compatible sequence of extensions on `sk d` by recursion on `d`.
  let build : (d : ℕ) → { ψd : (sk d : SSet.{u}) ⟶ C //
      SSet.Subcomplex.homOfLE (sk.monotone (Nat.zero_le d)) ≫ ψd = ψ0 } :=
    Nat.rec ⟨ψ0, Category.id_comp _⟩ fun d prev ↦
      ⟨Classical.choose (hstep d prev.1 prev.2), by
        have hcomp : SSet.Subcomplex.homOfLE (sk.monotone (Nat.zero_le (d + 1))) =
            SSet.Subcomplex.homOfLE (sk.monotone (Nat.zero_le d)) ≫
              SSet.relativeCellComplexOfMono.r i d := by
          ext k s
          rfl
        rw [hcomp, Category.assoc, Classical.choose_spec (hstep d prev.1 prev.2), prev.2]⟩
  have hbuild_step (d : ℕ) :
      SSet.relativeCellComplexOfMono.r i d ≫ (build (d + 1)).1 = (build d).1 :=
    Classical.choose_spec (hstep d (build d).1 (build d).2)
  have hbuild_le : ∀ {d₁ d₂ : ℕ} (h : d₁ ≤ d₂),
      SSet.Subcomplex.homOfLE (sk.monotone h) ≫ (build d₂).1 = (build d₁).1 := by
    intro d₁ d₂ h
    induction h with
    | refl => exact Category.id_comp _
    | @step m h ih =>
      have hfac : SSet.Subcomplex.homOfLE (sk.monotone (Nat.le_succ_of_le h)) =
          SSet.Subcomplex.homOfLE (sk.monotone h) ≫ SSet.relativeCellComplexOfMono.r i m := by
        ext k s
        rfl
      rw [hfac, Category.assoc, hbuild_step m, ih]
  let rc := SSet.relativeCellComplexOfMono i
  let cocone : Cocone rc.F :=
    { pt := C
      ι :=
        { app := fun d ↦ (build d).1
          naturality := fun d₁ d₂ f ↦ by
            change SSet.Subcomplex.homOfLE (sk.monotone (leOfHom f)) ≫ (build d₂).1 =
              (build d₁).1 ≫ 𝟙 C
            rw [Category.comp_id]
            exact hbuild_le (leOfHom f) } }
  let ψ : X ⟶ C := rc.isColimit.desc cocone
  refine ⟨ψ, ?_⟩
  have hfac0 : rc.incl.app 0 ≫ ψ = (build 0).1 := rc.isColimit.fac cocone 0
  have hi_eq : i = rc.isoBot.inv ≫ rc.incl.app 0 := by
    change i = (SSet.Subcomplex.toRange i ≫ (SSet.Subcomplex.eqToIso hsk0).inv) ≫ (sk 0).ι
    simp
  rw [hi_eq, Category.assoc, hfac0]
  change (SSet.Subcomplex.toRange i ≫ (SSet.Subcomplex.eqToIso hsk0).inv) ≫
    ((SSet.Subcomplex.eqToIso hsk0).hom ≫ (asIso (SSet.Subcomplex.toRange i)).inv) ≫ φ = φ
  rw [Category.assoc (SSet.Subcomplex.toRange i),
    Category.assoc (SSet.Subcomplex.eqToIso hsk0).hom,
    ← Category.assoc (SSet.Subcomplex.eqToIso hsk0).inv (SSet.Subcomplex.eqToIso hsk0).hom,
    Iso.inv_hom_id, Category.id_comp]
  change (asIso (SSet.Subcomplex.toRange i)).hom ≫
    (asIso (SSet.Subcomplex.toRange i)).inv ≫ φ = φ
  rw [Iso.hom_inv_id_assoc]

/-- Any left cone `q : Δ[0] ⋆ K ⟶ C` whose vertices are all final in `C` is a limit diagram in `C`. -/
theorem isLimitDiagram_of_all_isFinal {K C : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hq : ∀ v : (simplicialJoin (Δ[0] : SSet.{u}) K) _⦋0⦌, IsFinal C (q.app (op ⦋0⦌) v)) :
    IsLimitDiagram q := by
  let d := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q
  let qv := (simplicialOvercategoryVertexEquiv d).symm ⟨q, rfl⟩
  have hL : IsLimitDiagram q ↔ IsFinal (simplicialOvercategory d) qv := by
    have := (isInfinityLimit_iff_isLimitDiagram d qv).symm
    have hvq : (simplicialOvercategoryVertexEquiv d qv).val = q :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d) _)
    rw [hvq] at this
    exact this
  rw [hL]
  intro n f hf
  let f' : simplicialJoin (∂Δ[n + 1] : SSet.{u}) K ⟶ C :=
    (simplicialOvercategoryHomEquiv d (∂Δ[n + 1] : SSet.{u}) f).val
  let j : simplicialJoin (∂Δ[n + 1] : SSet.{u}) K ⟶ simplicialJoin (Δ[n + 1] : SSet.{u}) K :=
    simplicialJoinBifunctor.map (∂Δ[n + 1].ι ×ₘ 𝟙 K)
  have : Mono j := LeanFormalizations.Quasicategories.simplicialJoin_map_mono ∂Δ[n + 1].ι (𝟙 K)
  -- Transfer via the explicit simplex model `concreteJoin`.
  let eA : DiagramDecomposition.concreteJoin (∂Δ[n + 1] : SSet.{u}) K ≅
      simplicialJoin (∂Δ[n + 1] : SSet.{u}) K :=
    (asIso (DiagramDecomposition.concreteJoinComparison (∂Δ[n + 1] : SSet.{u}) K)).symm
  let eX : DiagramDecomposition.concreteJoin (Δ[n + 1] : SSet.{u}) K ≅
      simplicialJoin (Δ[n + 1] : SSet.{u}) K :=
    (asIso (DiagramDecomposition.concreteJoinComparison (Δ[n + 1] : SSet.{u}) K)).symm
  let j' : DiagramDecomposition.concreteJoin (∂Δ[n + 1] : SSet.{u}) K ⟶
      DiagramDecomposition.concreteJoin (Δ[n + 1] : SSet.{u}) K :=
    eA.hom ≫ j ≫ eX.inv
  have : Mono j' := mono_comp _ _
  have heA_inl : DiagramDecomposition.concreteJoinInl ≫ eA.hom =
      simplicialJoinInl (∂Δ[n + 1] : SSet.{u}) K :=
    DiagramDecomposition.concreteJoinInl_comp_inv
  have heA_inr : DiagramDecomposition.concreteJoinInr ≫ eA.hom =
      simplicialJoinInr (∂Δ[n + 1] : SSet.{u}) K :=
    DiagramDecomposition.concreteJoinInr_comp_inv
  have heX_inl : simplicialJoinInl (Δ[n + 1] : SSet.{u}) K ≫ eX.inv =
      DiagramDecomposition.concreteJoinInl :=
    DiagramDecomposition.simplicialJoinInl_concreteJoinComparison
  have heX_inr : simplicialJoinInr (Δ[n + 1] : SSet.{u}) K ≫ eX.inv =
      DiagramDecomposition.concreteJoinInr :=
    DiagramDecomposition.simplicialJoinInr_concreteJoinComparison
  -- Explicit simplex formula for `j'`: acts by `∂Δ[n+1].ι` on left simplices and `𝟙 K` on right.
  have hj'_inl : DiagramDecomposition.concreteJoinInl ≫ j' =
      ∂Δ[n + 1].ι ≫ DiagramDecomposition.concreteJoinInl := by
    dsimp only [j']
    rw [← Category.assoc, heA_inl, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      heX_inl]
  have hj'_inr : DiagramDecomposition.concreteJoinInr ≫ j' =
      DiagramDecomposition.concreteJoinInr := by
    dsimp only [j']
    rw [← Category.assoc, heA_inr, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      heX_inr]
  have h0 : ∀ v : (DiagramDecomposition.concreteJoin (Δ[n + 1] : SSet.{u}) K) _⦋0⦌,
      v ∈ (SSet.Subcomplex.range j').obj (op ⦋0⦌) := by
    rintro ⟨s, hs, x⟩
    cases s with
    | leftOnly k =>
      have hk : k = 0 := by simpa [DiagramDecompositionRetraction.Assembly.Shape.total] using hs
      subst hk
      have hx_mem : (x : (Δ[n + 1] : SSet.{u}) _⦋0⦌) ∈ (∂Δ[n + 1]).obj (op ⦋0⦌) := by
        rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
        trivial
      refine ⟨DiagramDecomposition.concreteJoinInl.app (op ⦋0⦌) ⟨x, hx_mem⟩, ?_⟩
      exact congrArg (fun m : (∂Δ[n + 1] : SSet.{u}) ⟶ _ ↦ m.app (op ⦋0⦌) ⟨x, hx_mem⟩) hj'_inl
    | rightOnly k =>
      have hk : k = 0 := by simpa [DiagramDecompositionRetraction.Assembly.Shape.total] using hs
      subst hk
      refine ⟨DiagramDecomposition.concreteJoinInr.app (op ⦋0⦌) x, ?_⟩
      exact congrArg (fun m : K ⟶ _ ↦ m.app (op ⦋0⦌) x) hj'_inr
    | mixed k l =>
      exfalso
      dsimp [DiagramDecompositionRetraction.Assembly.Shape.total,
        DiagramDecompositionRetraction.Assembly.Shape.frontCount,
        DiagramDecompositionRetraction.Assembly.Shape.backCount] at hs
      omega
  have hFin : ∀ (m : ℕ)
      (s : (DiagramDecomposition.concreteJoin (Δ[n + 1] : SSet.{u}) K) _⦋m + 1⦌),
      s ∉ (SSet.Subcomplex.range j').obj (op ⦋m + 1⦌) →
      ∀ (a : (DiagramDecomposition.concreteJoin (∂Δ[n + 1] : SSet.{u}) K) _⦋0⦌),
      j'.app (op ⦋0⦌) a = (DiagramDecomposition.concreteJoin (Δ[n + 1] : SSet.{u}) K).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op s →
      IsFinal C ((eA.hom ≫ f').app (op ⦋0⦌) a) := by
    intro m s hs a ha
    rcases s with ⟨sh, hsh, data⟩
    cases sh with
    | leftOnly k =>
      have hk : k = m + 1 := by simpa [DiagramDecompositionRetraction.Assembly.Shape.total] using hsh
      subst hk
      have hnot_bdry : (data : (Δ[n + 1] : SSet.{u}) _⦋m + 1⦌) ∉ (∂Δ[n + 1]).obj (op ⦋m + 1⦌) := by
        intro hmem
        apply hs
        refine ⟨DiagramDecomposition.concreteJoinInl.app (op ⦋m + 1⦌) ⟨data, hmem⟩, ?_⟩
        exact congrArg (fun g : (∂Δ[n + 1] : SSet.{u}) ⟶ _ ↦ g.app (op ⦋m + 1⦌) ⟨data, hmem⟩)
          hj'_inl
      have hsurj : Function.Surjective (stdSimplex.asOrderHom data) := by
        by_contra hns
        apply hnot_bdry
        rw [SSet.boundary]
        intro hU
        exact hns hU
      have hlast_eq : stdSimplex.asOrderHom data (Fin.last (m + 1)) = Fin.last (n + 1) := by
        obtain ⟨i, hi⟩ := hsurj (Fin.last (n + 1))
        exact le_antisymm (Fin.le_last _) (hi ▸ (stdSimplex.asOrderHom data).monotone (Fin.le_last i))
      have ha_eq : a = DiagramDecomposition.concreteJoinInl.app (op ⦋0⦌)
          (LeanFormalizations.Quasicategories.boundaryLastVertex n) := by
        apply (CategoryTheory.mono_iff_injective (j'.app (op ⦋0⦌))).1 inferInstance
        rw [ha]
        have h1 : j'.app (op ⦋0⦌) (DiagramDecomposition.concreteJoinInl.app (op ⦋0⦌)
            (LeanFormalizations.Quasicategories.boundaryLastVertex n)) =
            DiagramDecomposition.concreteJoinInl.app (op ⦋0⦌)
              (∂Δ[n + 1].ι.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n)) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hj'_inl (op ⦋0⦌)) _
        rw [h1]
        have hnat := ConcreteCategory.congr_hom
          ((DiagramDecomposition.concreteJoinInl (L := (Δ[n + 1] : SSet.{u})) (Y := K)).naturality
            (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op) data
        change DiagramDecomposition.concreteJoinInl.app (op ⦋0⦌)
          ((Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op data) =
          (DiagramDecomposition.concreteJoin (Δ[n + 1] : SSet.{u}) K).map
            (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op
            (⟨.leftOnly (m + 1), rfl, data⟩) at hnat
        rw [← hnat]
        congr 1
        apply stdSimplex.obj₀Equiv.injective
        exact hlast_eq
      rw [ha_eq]
      have heval : (eA.hom ≫ f').app (op ⦋0⦌)
          (DiagramDecomposition.concreteJoinInl.app (op ⦋0⦌)
            (LeanFormalizations.Quasicategories.boundaryLastVertex n)) =
          q.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K)) := by
        change (DiagramDecomposition.concreteJoinInl ≫ eA.hom ≫ f').app (op ⦋0⦌) _ = _
        rw [← Category.assoc, heA_inl,
          show simplicialJoinInl (∂Δ[n + 1] : SSet.{u}) K ≫ f' =
            f ≫ simplicialOvercategoryProjection d from
          (simplicialOvercategoryProjection_homEquiv d f).symm]
        change (simplicialOvercategoryProjection d).app (op ⦋0⦌)
          (f.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n)) = _
        rw [hf]
        have hproj := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ C ↦ SSet.yonedaEquiv g)
          (simplicialOvercategoryProjection_homEquiv d (SSet.yonedaEquiv.symm qv))
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hproj
        rw [hproj]
        have hvq : (simplicialOvercategoryHomEquiv d Δ[0] (SSet.yonedaEquiv.symm qv)).val = q := by
          rw [← simplicialOvercategoryVertexEquiv_apply_val]
          exact congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d) _)
        rw [hvq, SSet.yonedaEquiv_comp]
      rw [heval]
      exact hq _
    | rightOnly k =>
      have hk : k = m + 1 := by simpa [DiagramDecompositionRetraction.Assembly.Shape.total] using hsh
      subst hk
      exfalso
      apply hs
      refine ⟨DiagramDecomposition.concreteJoinInr.app (op ⦋m + 1⦌) data, ?_⟩
      exact congrArg (fun g : K ⟶ _ ↦ g.app (op ⦋m + 1⦌) data) hj'_inr
    | mixed p r =>
      have hpr : p + r = m := by
        dsimp [DiagramDecompositionRetraction.Assembly.Shape.total,
          DiagramDecompositionRetraction.Assembly.Shape.frontCount,
          DiagramDecompositionRetraction.Assembly.Shape.backCount] at hsh
        omega
      subst hpr
      let vK : K _⦋0⦌ := K.map (SimplexCategory.const ⦋0⦌ ⦋r⦌ (Fin.last r)).op data.2
      have hlast_mix : (DiagramDecomposition.concreteJoin (Δ[n + 1] : SSet.{u}) K).map
          (SimplexCategory.const ⦋0⦌ ⦋p + r + 1⦌ (Fin.last (p + r + 1))).op ⟨.mixed p r, hsh, data⟩ =
          DiagramDecomposition.concreteJoinInr.app (op ⦋0⦌) vK := by
        have hcomp : SimplexCategory.const ⦋0⦌ ⦋p + r + 1⦌ (Fin.last (p + r + 1)) =
            SimplexCategory.const ⦋0⦌ ⦋r⦌ (Fin.last r) ≫
              AugmentedSimplexCategory.inr' ⦋p⦌ ⦋r⦌ := by
          ext i
          fin_cases i
          change (Fin.last (p + r + 1)).val =
            ((AugmentedSimplexCategory.inr' ⦋p⦌ ⦋r⦌).toOrderHom (Fin.last r)).val
          rw [AugmentedSimplexCategory.inr'_eval]
          simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_last]
          omega
        have hmap : (DiagramDecomposition.concreteJoin (Δ[n + 1] : SSet.{u}) K).map
            (SimplexCategory.const ⦋0⦌ ⦋p + r + 1⦌ (Fin.last (p + r + 1))).op ⟨.mixed p r, hsh, data⟩ =
            (DiagramDecomposition.concreteJoin (Δ[n + 1] : SSet.{u}) K).map
              (SimplexCategory.const ⦋0⦌ ⦋r⦌ (Fin.last r)).op
              ((DiagramDecomposition.concreteJoin (Δ[n + 1] : SSet.{u}) K).map
                (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋r⦌).op ⟨.mixed p r, hsh, data⟩) := by
          rw [hcomp, op_comp, Functor.map_comp]
          rfl
        rw [hmap]
        have hrest : (DiagramDecomposition.concreteJoin (Δ[n + 1] : SSet.{u}) K).map
            (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋r⦌).op ⟨.mixed p r, hsh, data⟩ =
            DiagramDecomposition.concreteJoinInr.app (op ⦋r⦌) data.2 :=
          DiagramDecomposition.app_mixed_restrict_inr
            (𝟙 (DiagramDecomposition.concreteJoin (Δ[n + 1] : SSet.{u}) K))
            data.1 data.2 hsh
        rw [hrest]
        exact (ConcreteCategory.congr_hom
          ((DiagramDecomposition.concreteJoinInr (L := (Δ[n + 1] : SSet.{u})) (Y := K)).naturality
            (SimplexCategory.const ⦋0⦌ ⦋r⦌ (Fin.last r)).op) data.2).symm
      have ha_eq : a = DiagramDecomposition.concreteJoinInr.app (op ⦋0⦌) vK := by
        apply (CategoryTheory.mono_iff_injective (j'.app (op ⦋0⦌))).1 inferInstance
        rw [ha, hlast_mix]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hj'_inr (op ⦋0⦌)) vK).symm
      rw [ha_eq]
      have heval : (eA.hom ≫ f').app (op ⦋0⦌) (DiagramDecomposition.concreteJoinInr.app (op ⦋0⦌) vK) =
          q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) vK) := by
        change (DiagramDecomposition.concreteJoinInr ≫ eA.hom ≫ f').app (op ⦋0⦌) vK = _
        rw [← Category.assoc, heA_inr,
          (simplicialOvercategoryHomEquiv d (∂Δ[n + 1] : SSet.{u}) f).property]
        rfl
      rw [heval]
      exact hq _
  obtain ⟨ψ, hψ⟩ := extend_of_lastVertex_isFinal j' (eA.hom ≫ f') h0 hFin
  let g' : simplicialJoin (Δ[n + 1] : SSet.{u}) K ⟶ C := eX.inv ≫ ψ
  have hg'_j : j ≫ g' = f' := by
    apply (cancel_epi eA.hom).1
    simpa only [j', g', Category.assoc] using hψ
  have hg'_inr : simplicialJoinInr (Δ[n + 1] : SSet.{u}) K ≫ g' = d := by
    rw [← Category.id_comp (simplicialJoinInr (Δ[n + 1] : SSet.{u}) K),
      ← simplicialJoinInr_naturality ∂Δ[n + 1].ι (𝟙 K), Category.assoc, hg'_j]
    exact (simplicialOvercategoryHomEquiv d (∂Δ[n + 1] : SSet.{u}) f).property
  refine ⟨(simplicialOvercategoryHomEquiv d (Δ[n + 1] : SSet.{u})).symm ⟨g', hg'_inr⟩, ?_⟩
  apply (simplicialOvercategoryHomEquiv d (∂Δ[n + 1] : SSet.{u})).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
  exact hg'_j

/-- The full subcategory of `C` spanned by its strongly final (equivalently final) objects. -/
abbrev finalObjectsSubcategory (C : SSet.{u}) : C.Subcomplex :=
  fullSubcategory C (stronglyFinal C)

/-- A cone `q : Δ[0] ⋆ K ⟶ C₀` in the full subcategory of final objects becomes a limit diagram
in `C` after composing with `C₀.ι : C₀ ⟶ C`. -/
theorem isLimitDiagram_comp_finalObjectsSubcategory_ι {K C : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (finalObjectsSubcategory C : SSet.{u})) :
    IsLimitDiagram (q ≫ (finalObjectsSubcategory C).ι) := by
  apply isLimitDiagram_of_all_isFinal
  intro v
  have hmem := (q.app (op ⦋0⦌) v).property
  rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal] at hmem
  exact hmem

/-- A cone `q : Δ[0] ⋆ K ⟶ C₀ ⊗ D` is a limit diagram in `C₀ ⊗ D` iff its image in `C ⊗ D` is a
limit diagram (and iff its `D`-projection is a limit diagram in `D`). -/
theorem isLimitDiagram_finalLeft_comp_iff {K C D : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (finalObjectsSubcategory C : SSet.{u}) ⊗ D) :
    IsLimitDiagram (q ≫ ((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D)) ↔
      IsLimitDiagram (q ≫ snd _ D) := by
  rw [isLimitDiagram_prod_iff]
  have h1 : (q ≫ ((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D)) ≫ fst C D =
      (q ≫ fst _ D) ≫ (finalObjectsSubcategory C).ι := by
    rw [Category.assoc, tensorHom_fst, Category.assoc]
  have h2 : (q ≫ ((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D)) ≫ snd C D = q ≫ snd _ D := by
    rw [Category.assoc, tensorHom_snd, Category.comp_id]
  rw [h1, h2]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isLimitDiagram_comp_finalObjectsSubcategory_ι (q ≫ fst _ D), h⟩⟩

/-- Symmetric version for `C ⊗ D₀ ⟶ C ⊗ D`. -/
theorem isLimitDiagram_finalRight_comp_iff {K C D : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C ⊗ (finalObjectsSubcategory D : SSet.{u})) :
    IsLimitDiagram (q ≫ (𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι)) ↔
      IsLimitDiagram (q ≫ fst C _) := by
  rw [isLimitDiagram_prod_iff]
  have h1 : (q ≫ (𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι)) ≫ fst C D = q ≫ fst C _ := by
    rw [Category.assoc, tensorHom_fst, Category.comp_id]
  have h2 : (q ≫ (𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι)) ≫ snd C D =
      (q ≫ snd C _) ≫ (finalObjectsSubcategory D).ι := by
    rw [Category.assoc, tensorHom_snd, Category.assoc]
  rw [h1, h2]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, isLimitDiagram_comp_finalObjectsSubcategory_ι (q ≫ snd C _)⟩⟩

/-- A cone `q : Δ[0] ⋆ K ⟶ C₀ ⊗ D` is a limit diagram in `C₀ ⊗ D` iff its `D`-projection is a
limit diagram in `D` (since `C₀` is a contractible Kan complex when nonempty, so every cone in
`C₀` is automatically a limit diagram). -/
theorem isLimitDiagram_finalLeft_iff {K C D : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (finalObjectsSubcategory C : SSet.{u}) ⊗ D) :
    IsLimitDiagram q ↔ IsLimitDiagram (q ≫ snd _ D) := by
  rw [isLimitDiagram_prod_iff]
  have hC0 : IsLimitDiagram (q ≫ fst _ D) := by
    apply isLimitDiagram_of_all_isFinal
    intro v
    have hv0 : ∃ x : C _⦋0⦌, IsFinal C x := by
      have hmem := ((q ≫ fst _ D).app (op ⦋0⦌) v).property
      rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal] at hmem
      exact ⟨_, hmem⟩
    intro n f _
    obtain ⟨g, hg⟩ := LeanFormalizations.Quasicategories.finalVertices_boundaryFilling hv0 (n + 1)
      (f ≫ (SSet.Subcomplex.eqToIso (fullSubcategory_stronglyFinal C)).hom)
    refine ⟨g ≫ (SSet.Subcomplex.eqToIso (fullSubcategory_stronglyFinal C)).inv, ?_⟩
    rw [← Category.assoc, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hC0, h⟩⟩

/-- Symmetric version for `C ⊗ D₀`. -/
theorem isLimitDiagram_finalRight_iff {K C D : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C ⊗ (finalObjectsSubcategory D : SSet.{u})) :
    IsLimitDiagram q ↔ IsLimitDiagram (q ≫ fst C _) := by
  rw [isLimitDiagram_prod_iff]
  have hD0 : IsLimitDiagram (q ≫ snd C _) := by
    apply isLimitDiagram_of_all_isFinal
    intro v
    have hv0 : ∃ y : D _⦋0⦌, IsFinal D y := by
      have hmem := ((q ≫ snd C _).app (op ⦋0⦌) v).property
      rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal] at hmem
      exact ⟨_, hmem⟩
    intro n f _
    obtain ⟨g, hg⟩ := LeanFormalizations.Quasicategories.finalVertices_boundaryFilling hv0 (n + 1)
      (f ≫ (SSet.Subcomplex.eqToIso (fullSubcategory_stronglyFinal D)).hom)
    refine ⟨g ≫ (SSet.Subcomplex.eqToIso (fullSubcategory_stronglyFinal D)).inv, ?_⟩
    rw [← Category.assoc, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hD0⟩⟩

/-- The subcomplex `(C₀ ⊗ D) ⊔_{C₀ ⊗ D₀} (C ⊗ D₀) ⊆ C ⊗ D` appearing in HTT Lemma 7.3.3.4(3). -/
abbrev productFinalBoundary (C D : SSet.{u}) : (C ⊗ D).Subcomplex :=
  SSet.Subcomplex.range ((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D) ⊔
    SSet.Subcomplex.range (𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι)

private theorem mono_tensorHom {A A' B B' : SSet.{u}} (a : A ⟶ A') (b : B ⟶ B')
    [Mono a] [Mono b] : Mono (a ⊗ₘ b) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun d ↦ (CategoryTheory.mono_iff_injective _).2 ?_
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  exact Prod.ext
    ((CategoryTheory.mono_iff_injective (a.app d)).1 inferInstance (congrArg Prod.fst h))
    ((CategoryTheory.mono_iff_injective (b.app d)).1 inferInstance (congrArg Prod.snd h))

/-- The canonical pushout presentation
`(C₀ ⊗ D) ⊔_{C₀ ⊗ D₀} (C ⊗ D₀) ≅ productFinalBoundary C D`. -/
theorem isPushout_productFinalBoundary (C D : SSet.{u}) :
    IsPushout
      (𝟙 (finalObjectsSubcategory C : SSet.{u}) ⊗ₘ (finalObjectsSubcategory D).ι)
      ((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 (finalObjectsSubcategory D : SSet.{u}))
      ((productFinalBoundary C D).lift ((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D) le_sup_left)
      ((productFinalBoundary C D).lift (𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι) le_sup_right) := by
  have : Mono ((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D) := mono_tensorHom _ _
  have : Mono (𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι) := mono_tensorHom _ _
  have : Mono (𝟙 (finalObjectsSubcategory C : SSet.{u}) ⊗ₘ (finalObjectsSubcategory D).ι) :=
    mono_tensorHom _ _
  have : Mono ((𝟙 (finalObjectsSubcategory C : SSet.{u}) ⊗ₘ (finalObjectsSubcategory D).ι) ≫
      ((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D)) := mono_comp _ _
  refine SSet.Subcomplex.isPushout_of_range_sup_inf
    (a := (finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D)
    (b := 𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι)
    ⟨by
      apply CartesianMonoidalCategory.hom_ext
      · simp [Category.assoc]
      · simp [Category.assoc]⟩ rfl ?_
  ext d xy
  rcases xy with ⟨x, y⟩
  change (x, y) ∈ (SSet.Subcomplex.range ((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D)).obj d ∧
    (x, y) ∈ (SSet.Subcomplex.range (𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι)).obj d ↔
    (x, y) ∈ (SSet.Subcomplex.range
      ((𝟙 (finalObjectsSubcategory C : SSet.{u}) ⊗ₘ (finalObjectsSubcategory D).ι) ≫
        ((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D))).obj d
  simp only [Subfunctor.range_obj]
  constructor
  · rintro ⟨⟨⟨⟨x', hx'⟩, y'⟩, h1⟩, ⟨⟨x'', ⟨y'', hy''⟩⟩, h2⟩⟩
    have hx : x' = x := congrArg Prod.fst h1
    have hy : y'' = y := congrArg Prod.snd h2
    subst hx; subst hy
    exact ⟨(⟨x', hx'⟩, ⟨y'', hy''⟩), rfl⟩
  · rintro ⟨⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩, h⟩
    have hx : x' = x := congrArg Prod.fst h
    have hy : y' = y := congrArg Prod.snd h
    subst hx; subst hy
    exact ⟨⟨(⟨x', hx'⟩, y'), rfl⟩, ⟨(x', ⟨y', hy'⟩), rfl⟩⟩

end ProductAndFinalLimits

/-! ### Section 3: Implication `(1) ⇒ (2)` of HTT Lemma 7.3.3.4 -/

section DirectionOneToTwo

/-- A functor `F : X ⟶ Y` preserves finite limit diagrams if it carries every limit diagram
indexed by a finite simplicial set to a limit diagram. -/
@[expose]
def PreservesFiniteLimitDiagrams {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  ∀ (K : SSet.{u}) [K.Finite] (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X),
    IsLimitDiagram q → IsLimitDiagram (q ≫ F)

/-- For any simplicial set `X`, the join `X ⋆ (A ⨿ B)` is the pushout of `X ⋆ A ← X → X ⋆ B`. -/
private theorem isPushout_simplicialJoin_coprod (X A B : SSet.{u}) :
    IsPushout
      (simplicialJoinInl X A)
      (simplicialJoinInl X B)
      (simplicialJoinBifunctor.map (𝟙 X ×ₘ (coprod.inl : A ⟶ A ⨿ B)))
      (simplicialJoinBifunctor.map (𝟙 X ×ₘ (coprod.inr : B ⟶ A ⨿ B))) := by
  let eA := (asIso (DiagramDecomposition.concreteJoinComparison X A)).symm
  let eB := (asIso (DiagramDecomposition.concreteJoinComparison X B)).symm
  let eAB := (asIso (DiagramDecomposition.concreteJoinComparison X (A ⨿ B))).symm
  let fL : DiagramDecomposition.concreteJoin X A ⟶ DiagramDecomposition.concreteJoin X (A ⨿ B) :=
    DiagramDecomposition.concreteJoinMapRight (coprod.inl : A ⟶ A ⨿ B)
  let fR : DiagramDecomposition.concreteJoin X B ⟶ DiagramDecomposition.concreteJoin X (A ⨿ B) :=
    DiagramDecomposition.concreteJoinMapRight (coprod.inr : B ⟶ A ⨿ B)
  have hmono_inl : Mono (coprod.inl : A ⟶ A ⨿ B) := by
    refine (NatTrans.mono_iff_mono_app _).2 fun d ↦ (CategoryTheory.mono_iff_injective _).2 ?_
    intro a₁ a₂ h
    have hsplit : (coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (stdSimplex.isTerminalObj₀.from B ≫
        SSet.const (A.map (SimplexCategory.const ⦋0⦌ d.unop 0).op a₁)) = 𝟙 A :=
      coprod.inl_desc _ _
    have h1 : ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (stdSimplex.isTerminalObj₀.from B ≫
        SSet.const (A.map (SimplexCategory.const ⦋0⦌ d.unop 0).op a₁))).app d a₁ = a₁ := by
      rw [hsplit]; rfl
    have h2 : ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (stdSimplex.isTerminalObj₀.from B ≫
        SSet.const (A.map (SimplexCategory.const ⦋0⦌ d.unop 0).op a₁))).app d a₂ = a₂ := by
      rw [hsplit]; rfl
    have h3 : ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (stdSimplex.isTerminalObj₀.from B ≫
        SSet.const (A.map (SimplexCategory.const ⦋0⦌ d.unop 0).op a₁))).app d a₁ =
        ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (stdSimplex.isTerminalObj₀.from B ≫
        SSet.const (A.map (SimplexCategory.const ⦋0⦌ d.unop 0).op a₁))).app d a₂ :=
      congrArg ((coprod.desc (𝟙 A) (stdSimplex.isTerminalObj₀.from B ≫
        SSet.const (A.map (SimplexCategory.const ⦋0⦌ d.unop 0).op a₁))).app d) h
    exact h1.symm.trans (h3.trans h2)
  have hmono_inr : Mono (coprod.inr : B ⟶ A ⨿ B) := by
    refine (NatTrans.mono_iff_mono_app _).2 fun d ↦ (CategoryTheory.mono_iff_injective _).2 ?_
    intro b₁ b₂ h
    have hsplit : (coprod.inr : B ⟶ A ⨿ B) ≫ coprod.desc (stdSimplex.isTerminalObj₀.from A ≫
        SSet.const (B.map (SimplexCategory.const ⦋0⦌ d.unop 0).op b₁)) (𝟙 B) = 𝟙 B :=
      coprod.inr_desc _ _
    have h1 : ((coprod.inr : B ⟶ A ⨿ B) ≫ coprod.desc (stdSimplex.isTerminalObj₀.from A ≫
        SSet.const (B.map (SimplexCategory.const ⦋0⦌ d.unop 0).op b₁)) (𝟙 B)).app d b₁ = b₁ := by
      rw [hsplit]; rfl
    have h2 : ((coprod.inr : B ⟶ A ⨿ B) ≫ coprod.desc (stdSimplex.isTerminalObj₀.from A ≫
        SSet.const (B.map (SimplexCategory.const ⦋0⦌ d.unop 0).op b₁)) (𝟙 B)).app d b₂ = b₂ := by
      rw [hsplit]; rfl
    have h3 : ((coprod.inr : B ⟶ A ⨿ B) ≫ coprod.desc (stdSimplex.isTerminalObj₀.from A ≫
        SSet.const (B.map (SimplexCategory.const ⦋0⦌ d.unop 0).op b₁)) (𝟙 B)).app d b₁ =
        ((coprod.inr : B ⟶ A ⨿ B) ≫ coprod.desc (stdSimplex.isTerminalObj₀.from A ≫
        SSet.const (B.map (SimplexCategory.const ⦋0⦌ d.unop 0).op b₁)) (𝟙 B)).app d b₂ :=
      congrArg ((coprod.desc (stdSimplex.isTerminalObj₀.from A ≫
        SSet.const (B.map (SimplexCategory.const ⦋0⦌ d.unop 0).op b₁)) (𝟙 B)).app d) h
    exact h1.symm.trans (h3.trans h2)
  have : Mono fL := DiagramDecomposition.mono_concreteJoinMapRight (coprod.inl : A ⟶ A ⨿ B)
  have : Mono fR := DiagramDecomposition.mono_concreteJoinMapRight (coprod.inr : B ⟶ A ⨿ B)
  have : Mono (DiagramDecomposition.concreteJoinInl (L := X) (Y := A) ≫ fL) := mono_comp _ _
  have hL_comm : eA.hom ≫ simplicialJoinBifunctor.map (𝟙 X ×ₘ (coprod.inl : A ⟶ A ⨿ B)) =
      fL ≫ eAB.hom := by
    apply (cancel_mono eAB.inv).1
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hnat := DiagramDecomposition.concreteJoinComparison_naturality (L := X)
      (coprod.inl : A ⟶ A ⨿ B)
    change eA.hom ≫ simplicialJoinBifunctor.map (𝟙 X ×ₘ (coprod.inl : A ⟶ A ⨿ B)) ≫
      DiagramDecomposition.concreteJoinComparison X (A ⨿ B) = fL
    rw [hnat, ← Category.assoc]
    change (eA.hom ≫ eA.inv) ≫ fL = fL
    rw [Iso.hom_inv_id, Category.id_comp]
  have hR_comm : eB.hom ≫ simplicialJoinBifunctor.map (𝟙 X ×ₘ (coprod.inr : B ⟶ A ⨿ B)) =
      fR ≫ eAB.hom := by
    apply (cancel_mono eAB.inv).1
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hnat := DiagramDecomposition.concreteJoinComparison_naturality (L := X)
      (coprod.inr : B ⟶ A ⨿ B)
    change eB.hom ≫ simplicialJoinBifunctor.map (𝟙 X ×ₘ (coprod.inr : B ⟶ A ⨿ B)) ≫
      DiagramDecomposition.concreteJoinComparison X (A ⨿ B) = fR
    rw [hnat, ← Category.assoc]
    change (eB.hom ≫ eB.inv) ≫ fR = fR
    rw [Iso.hom_inv_id, Category.id_comp]
  have hdisj : ∀ (k : ℕ) (a : A _⦋k⦌) (b : B _⦋k⦌),
      (coprod.inl : A ⟶ A ⨿ B).app (op ⦋k⦌) a ≠ (coprod.inr : B ⟶ A ⨿ B).app (op ⦋k⦌) b := by
    intro k a b heq
    let det : A ⨿ B ⟶ twoDiscrete.{u} :=
      coprod.desc (stdSimplex.isTerminalObj₀.from A ≫ coprod.inl)
        (stdSimplex.isTerminalObj₀.from B ≫ coprod.inr)
    let detBool : A ⨿ B ⟶ nerve (Discrete (ULift.{u} Bool)) := det ≫ twoDiscreteIsoNerveBool.hom
    have h1 : (coprod.inl : A ⟶ A ⨿ B) ≫ detBool =
        stdSimplex.isTerminalObj₀.from A ≫
          SSet.const (nerveVertex (Discrete.mk (ULift.up false))) := by
      dsimp only [detBool, det]
      rw [← Category.assoc, coprod.inl_desc, Category.assoc]
      congr 1
      exact twoDiscreteIsoNerveBool_inl
    have h2 : (coprod.inr : B ⟶ A ⨿ B) ≫ detBool =
        stdSimplex.isTerminalObj₀.from B ≫
          SSet.const (nerveVertex (Discrete.mk (ULift.up true))) := by
      dsimp only [detBool, det]
      rw [← Category.assoc, coprod.inr_desc, Category.assoc]
      congr 1
      exact twoDiscreteIsoNerveBool_inr
    have hval := congrArg (fun z ↦ (detBool.app (op ⦋k⦌) z).obj 0) heq
    have hv1 : ((coprod.inl ≫ detBool).app (op ⦋k⦌) a).obj 0 = Discrete.mk (ULift.up false) := by
      rw [h1]; rfl
    have hv2 : ((coprod.inr ≫ detBool).app (op ⦋k⦌) b).obj 0 = Discrete.mk (ULift.up true) := by
      rw [h2]; rfl
    change ((coprod.inl ≫ detBool).app (op ⦋k⦌) a).obj 0 =
      ((coprod.inr ≫ detBool).app (op ⦋k⦌) b).obj 0 at hval
    rw [hv1, hv2] at hval
    exact Bool.false_ne_true (congrArg (fun z ↦ z.as.down) hval)
  have hjoint : ∀ (k : ℕ) (z : (A ⨿ B) _⦋k⦌),
      (∃ a : A _⦋k⦌, (coprod.inl : A ⟶ A ⨿ B).app (op ⦋k⦌) a = z) ∨
        (∃ b : B _⦋k⦌, (coprod.inr : B ⟶ A ⨿ B).app (op ⦋k⦌) b = z) := by
    intro k z
    have hcol : IsColimit (((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋k⦌)).mapCocone
        (BinaryCofan.mk (coprod.inl : A ⟶ A ⨿ B) coprod.inr)) :=
      isColimitOfPreserves _ (coprodIsCoprod A B)
    have hsurj := Limits.Types.jointly_surjective_of_isColimit hcol z
    rcases hsurj with ⟨⟨_ | _⟩, x, hx⟩
    · exact Or.inl ⟨x, hx⟩
    · exact Or.inr ⟨x, hx⟩
  have hpo_c : IsPushout
      (DiagramDecomposition.concreteJoinInl (L := X) (Y := A))
      (DiagramDecomposition.concreteJoinInl (L := X) (Y := B))
      ((⊤ : (DiagramDecomposition.concreteJoin X (A ⨿ B)).Subcomplex).lift fL le_top)
      ((⊤ : (DiagramDecomposition.concreteJoin X (A ⨿ B)).Subcomplex).lift fR le_top) := by
    refine SSet.Subcomplex.isPushout_of_range_sup_inf (a := fL) (b := fR) ⟨?_⟩ ?_ ?_
    · rfl
    · apply le_antisymm le_top
      rintro ⟨⟨n⟩⟩ ⟨sh, hsh, data⟩ _
      cases sh with
      | leftOnly k =>
        exact Or.inl ⟨⟨.leftOnly k, hsh, data⟩, rfl⟩
      | rightOnly k =>
        rcases hjoint k data with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact Or.inl ⟨⟨.rightOnly k, hsh, a⟩, rfl⟩
        · exact Or.inr ⟨⟨.rightOnly k, hsh, b⟩, rfl⟩
      | mixed k l =>
        rcases data with ⟨d₁, d₂⟩
        rcases hjoint l d₂ with ⟨a, ha⟩ | ⟨b, hb⟩
        · exact Or.inl ⟨⟨.mixed k l, hsh, (d₁, a)⟩, by
            change (⟨.mixed k l, hsh, (d₁, (coprod.inl : A ⟶ A ⨿ B).app (op ⦋l⦌) a)⟩ :
              (DiagramDecomposition.joinFamily X (A ⨿ B)).Simplex _) = _
            rw [ha]⟩
        · exact Or.inr ⟨⟨.mixed k l, hsh, (d₁, b)⟩, by
            change (⟨.mixed k l, hsh, (d₁, (coprod.inr : B ⟶ A ⨿ B).app (op ⦋l⦌) b)⟩ :
              (DiagramDecomposition.joinFamily X (A ⨿ B)).Simplex _) = _
            rw [hb]⟩
    · ext ⟨⟨n⟩⟩ s
      rcases s with ⟨sh, hsh, data⟩
      change (⟨sh, hsh, data⟩ : (DiagramDecomposition.joinFamily X (A ⨿ B)).Simplex n) ∈
          (SSet.Subcomplex.range fL).obj (op ⦋n⦌) ∧
        (⟨sh, hsh, data⟩ : (DiagramDecomposition.joinFamily X (A ⨿ B)).Simplex n) ∈
          (SSet.Subcomplex.range fR).obj (op ⦋n⦌) ↔
        (⟨sh, hsh, data⟩ : (DiagramDecomposition.joinFamily X (A ⨿ B)).Simplex n) ∈
          (SSet.Subcomplex.range
            (DiagramDecomposition.concreteJoinInl (L := X) (Y := A) ≫ fL)).obj (op ⦋n⦌)
      simp only [Subfunctor.range_obj]
      constructor
      · rintro ⟨⟨⟨sh₁, hsh₁, d₁⟩, h1⟩, ⟨⟨sh₂, hsh₂, d₂⟩, h2⟩⟩
        obtain ⟨hsh_eq1, hd1⟩ := DiagramDecomposition.CutFamily.Simplex.mk.inj h1
        obtain ⟨hsh_eq2, hd2⟩ := DiagramDecomposition.CutFamily.Simplex.mk.inj h2
        subst hsh_eq1; subst hsh_eq2
        cases sh₂ with
        | leftOnly k =>
          have hk : k = n := by simpa [DiagramDecompositionRetraction.Assembly.Shape.total] using hsh
          subst hk
          exact ⟨d₁, by
            have := eq_of_heq hd1
            subst this
            rfl⟩
        | rightOnly k =>
          exfalso
          have h1' : (coprod.inl : A ⟶ A ⨿ B).app (op ⦋k⦌) d₁ = data := eq_of_heq hd1
          have h2' : (coprod.inr : B ⟶ A ⨿ B).app (op ⦋k⦌) d₂ = data := eq_of_heq hd2
          exact hdisj k d₁ d₂ (h1'.trans h2'.symm)
        | mixed k l =>
          exfalso
          have h1' : (d₁.1, (coprod.inl : A ⟶ A ⨿ B).app (op ⦋l⦌) d₁.2) = data := eq_of_heq hd1
          have h2' : (d₂.1, (coprod.inr : B ⟶ A ⨿ B).app (op ⦋l⦌) d₂.2) = data := eq_of_heq hd2
          exact hdisj l d₁.2 d₂.2 ((congrArg Prod.snd h1').trans (congrArg Prod.snd h2').symm)
      · rintro ⟨x, hx⟩
        exact ⟨⟨⟨.leftOnly n, rfl, x⟩, hx⟩, ⟨⟨.leftOnly n, rfl, x⟩, hx⟩⟩
  let eTop : ((⊤ : (DiagramDecomposition.concreteJoin X (A ⨿ B)).Subcomplex) : SSet.{u}) ≅
      simplicialJoin X (A ⨿ B) :=
    SSet.Subcomplex.topIso _ ≪≫ eAB
  refine hpo_c.of_iso (Iso.refl X) eA eB eTop ?_ ?_ ?_ ?_
  · change DiagramDecomposition.concreteJoinInl ≫
      inv (DiagramDecomposition.concreteJoinComparison X A) = 𝟙 X ≫ simplicialJoinInl X A
    rw [Category.id_comp]; exact DiagramDecomposition.concreteJoinInl_comp_inv
  · change DiagramDecomposition.concreteJoinInl ≫
      inv (DiagramDecomposition.concreteJoinComparison X B) = 𝟙 X ≫ simplicialJoinInl X B
    rw [Category.id_comp]; exact DiagramDecomposition.concreteJoinInl_comp_inv
  · change fL ≫ eAB.hom = _
    exact hL_comm.symm
  · change fR ≫ eAB.hom = _
    exact hR_comm.symm

/-- Overcategory of a coproduct diagram `d : A ⨿ B ⟶ E` is the pullback of the two summand
overcategories over `E`. -/
private theorem isPullback_simplicialOvercategory_coprod {A B E : SSet.{u}} (d : A ⨿ B ⟶ E) :
    IsPullback
      (simplicialOvercategoryRestrict (coprod.inl : A ⟶ A ⨿ B) (p := d) rfl)
      (simplicialOvercategoryRestrict (coprod.inr : B ⟶ A ⨿ B) (p := d) rfl)
      (simplicialOvercategoryProjection ((coprod.inl : A ⟶ A ⨿ B) ≫ d))
      (simplicialOvercategoryProjection ((coprod.inr : B ⟶ A ⨿ B) ≫ d)) := by
  let iL : A ⟶ A ⨿ B := coprod.inl
  let iR : B ⟶ A ⨿ B := coprod.inr
  change IsPullback
    (simplicialOvercategoryRestrict iL (p := d) rfl)
    (simplicialOvercategoryRestrict iR (p := d) rfl)
    (simplicialOvercategoryProjection (iL ≫ d))
    (simplicialOvercategoryProjection (iR ≫ d))
  refine IsPullback.mk ⟨?_⟩ ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩
  · rw [simplicialOvercategoryRestrict_projection, simplicialOvercategoryRestrict_projection]
  · intro s
    let fA := (simplicialOvercategoryHomEquiv (iL ≫ d) s.pt s.fst).val
    let fB := (simplicialOvercategoryHomEquiv (iR ≫ d) s.pt s.snd).val
    have hcompat : simplicialJoinInl s.pt A ≫ fA = simplicialJoinInl s.pt B ≫ fB := by
      rw [← simplicialOvercategoryProjection_homEquiv, ← simplicialOvercategoryProjection_homEquiv,
        s.condition]
    let hpo := isPushout_simplicialJoin_coprod s.pt A B
    let fAB : simplicialJoin s.pt (A ⨿ B) ⟶ E := hpo.desc fA fB hcompat
    have hAB_inr : simplicialJoinInr s.pt (A ⨿ B) ≫ fAB = d := by
      apply coprod.hom_ext
      · rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 s.pt) (coprod.inl : A ⟶ A ⨿ B),
          Category.assoc, hpo.inl_desc]
        exact (simplicialOvercategoryHomEquiv (iL ≫ d) s.pt s.fst).property
      · rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 s.pt) (coprod.inr : B ⟶ A ⨿ B),
          Category.assoc, hpo.inr_desc]
        exact (simplicialOvercategoryHomEquiv (iR ≫ d) s.pt s.snd).property
    exact (simplicialOvercategoryHomEquiv d s.pt).symm ⟨fAB, hAB_inr⟩
  · intro s
    apply (simplicialOvercategoryHomEquiv (iL ≫ d) s.pt).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict, Equiv.apply_symm_apply]
    exact (isPushout_simplicialJoin_coprod s.pt A B).inl_desc _ _ _
  · intro s
    apply (simplicialOvercategoryHomEquiv (iR ≫ d) s.pt).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict, Equiv.apply_symm_apply]
    exact (isPushout_simplicialJoin_coprod s.pt A B).inr_desc _ _ _
  · intro s m hm1 hm2
    apply (simplicialOvercategoryHomEquiv d s.pt).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    apply (isPushout_simplicialJoin_coprod s.pt A B).hom_ext
    · rw [(isPushout_simplicialJoin_coprod s.pt A B).inl_desc, ← hm1,
        simplicialOvercategoryHomEquiv_restrict]
    · rw [(isPushout_simplicialJoin_coprod s.pt A B).inr_desc, ← hm2,
        simplicialOvercategoryHomEquiv_restrict]

/-- Dropping a final left summand from a binary product span `Δ[0] ⋆ (Δ[0] ⨿ Δ[0]) ⟶ E`
preserves and reflects being a limit diagram. -/
private theorem isLimitDiagram_twoDiscrete_dropLeft {E : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) twoDiscrete.{u} ⟶ E)
    (hFin : IsFinal E (SSet.yonedaEquiv
      ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫
        simplicialJoinInr (Δ[0] : SSet.{u}) twoDiscrete.{u} ≫ q))) :
    IsLimitDiagram q ↔
      IsLimitDiagram (simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u})) ≫ q) := by
  let d := simplicialJoinInr (Δ[0] : SSet.{u}) twoDiscrete.{u} ≫ q
  let r := simplicialOvercategoryRestrict (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u})
    (p := d) rfl
  have hProj : trivialKanFibrations (simplicialOvercategoryProjection
      ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫ d)) := by
    have hEq : (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫ d =
        SSet.const (SSet.yonedaEquiv
          ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫ d)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
    rw [hEq]
    exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 hFin
  have hr : trivialKanFibrations r := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hProj ⊢
    exact MorphismProperty.of_isPullback (isPullback_simplicialOvercategory_coprod d) hProj
  let v := (simplicialOvercategoryVertexEquiv d).symm ⟨q, rfl⟩
  let q' := simplicialJoinBifunctor.map
    (𝟙 (Δ[0] : SSet.{u}) ×ₘ (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u})) ≫ q
  have hq'_inr : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ q' =
      (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫ d := by
    dsimp only [q', d]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
  let v' := (simplicialOvercategoryVertexEquiv
    ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫ d)).symm ⟨q', hq'_inr⟩
  have hrv : r.app (op ⦋0⦌) v = v' := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, simplicialOvercategoryVertexEquiv_apply_val]
    have hmap : SSet.yonedaEquiv.symm (r.app (op ⦋0⦌) v) = SSet.yonedaEquiv.symm v ≫ r := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hmap, simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val]
    dsimp only [v]
    rw [Equiv.apply_symm_apply]
  have hL : IsLimitDiagram q ↔ IsFinal (simplicialOvercategory d) v := by
    have := (isInfinityLimit_iff_isLimitDiagram d v).symm
    have hvq : (simplicialOvercategoryVertexEquiv d v).val = q :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d) _)
    rw [hvq] at this
    exact this
  have hR : IsLimitDiagram q' ↔
      IsFinal (simplicialOvercategory ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫ d)) v' := by
    have := (isInfinityLimit_iff_isLimitDiagram _ v').symm
    have hvq : (simplicialOvercategoryVertexEquiv _ v').val = q' :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv _) _)
    rw [hvq] at this
    exact this
  rw [hL, hR, ← hrv]
  exact Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations r hr v

/-- Dropping a final right summand from a binary product span `Δ[0] ⋆ (Δ[0] ⨿ Δ[0]) ⟶ E`
preserves and reflects being a limit diagram. -/
private theorem isLimitDiagram_twoDiscrete_dropRight {E : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) twoDiscrete.{u} ⟶ E)
    (hFin : IsFinal E (SSet.yonedaEquiv
      ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫
        simplicialJoinInr (Δ[0] : SSet.{u}) twoDiscrete.{u} ≫ q))) :
    IsLimitDiagram q ↔
      IsLimitDiagram (simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u})) ≫ q) := by
  let d := simplicialJoinInr (Δ[0] : SSet.{u}) twoDiscrete.{u} ≫ q
  let r := simplicialOvercategoryRestrict (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u})
    (p := d) rfl
  have hProj : trivialKanFibrations (simplicialOvercategoryProjection
      ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫ d)) := by
    have hEq : (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫ d =
        SSet.const (SSet.yonedaEquiv
          ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫ d)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
    rw [hEq]
    exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 hFin
  have hr : trivialKanFibrations r := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hProj ⊢
    exact MorphismProperty.of_isPullback (isPullback_simplicialOvercategory_coprod d).flip hProj
  let v := (simplicialOvercategoryVertexEquiv d).symm ⟨q, rfl⟩
  let q' := simplicialJoinBifunctor.map
    (𝟙 (Δ[0] : SSet.{u}) ×ₘ (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u})) ≫ q
  have hq'_inr : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ q' =
      (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫ d := by
    dsimp only [q', d]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
  let v' := (simplicialOvercategoryVertexEquiv
    ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫ d)).symm ⟨q', hq'_inr⟩
  have hrv : r.app (op ⦋0⦌) v = v' := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, simplicialOvercategoryVertexEquiv_apply_val]
    have hmap : SSet.yonedaEquiv.symm (r.app (op ⦋0⦌) v) = SSet.yonedaEquiv.symm v ≫ r := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hmap, simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val]
    dsimp only [v]
    rw [Equiv.apply_symm_apply]
  have hL : IsLimitDiagram q ↔ IsFinal (simplicialOvercategory d) v := by
    have := (isInfinityLimit_iff_isLimitDiagram d v).symm
    have hvq : (simplicialOvercategoryVertexEquiv d v).val = q :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d) _)
    rw [hvq] at this
    exact this
  have hR : IsLimitDiagram q' ↔
      IsFinal (simplicialOvercategory ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫ d)) v' := by
    have := (isInfinityLimit_iff_isLimitDiagram _ v').symm
    have hvq : (simplicialOvercategoryVertexEquiv _ v').val = q' :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv _) _)
    rw [hvq] at this
    exact this
  rw [hL, hR, ← hrv]
  exact Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations r hr v

/-- A constant cone `Δ[0] ⋆ Δ[0] ⟶ X` at any vertex `x` of a quasicategory `X` is a limit
diagram (exhibiting `x` as the limit of the singleton diagram `x` via `id_x`). -/
private theorem isLimitDiagram_const_joinStdZero {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    IsLimitDiagram (SSet.const x : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ X) := by
  have : X.op.Quasicategory := quasicategory_op
  change IsLimitDiagram (SSet.const x : simplicialLeftCone (Δ[0] : SSet.{u}) ⟶ X)
  rw [isLimitDiagram_iff_isColimitDiagram_opposite]
  let y : X.op _⦋0⦌ := SSet.opObjEquiv.symm x
  have hInit := isInitial_simplicialUndercategoryIdVertex y
  have hColim : IsColimitDiagram
      (simplicialUndercategoryVertexEquiv (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X.op)
        (simplicialUndercategoryIdVertex y)).val :=
    (isInfinityColimit_iff_isColimitDiagram _ _).1 hInit
  have hConstY : (simplicialUndercategoryVertexEquiv (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X.op)
        (simplicialUndercategoryIdVertex y)).val = SSet.const y := by
    unfold simplicialUndercategoryIdVertex
    rw [Equiv.apply_symm_apply]
  rw [hConstY] at hColim
  have hCof : IsCofinal (stdSimplex.opIso.{u} ⦋0⦌).inv := isCofinal_of_isIso _
  have hEq : simplicialJoinBifunctor.map ((stdSimplex.opIso.{u} ⦋0⦌).inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      oppositeLimitConeDiagram (SSet.const x : simplicialLeftCone (Δ[0] : SSet.{u}) ⟶ X) =
      SSet.const y := by
    dsimp only [oppositeLimitConeDiagram]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    rfl
  exact (isColimitDiagram_restrict_iff hCof
    (oppositeLimitConeDiagram (SSet.const x : simplicialLeftCone (Δ[0] : SSet.{u}) ⟶ X))).2
    (hEq ▸ hColim)

/-- Any simplicial map `g : Δ[1] ⟶ Δ[1]` sending both vertices `0` and `1` to `0` is constant `0`. -/
private theorem stdSimplex1_eq_const_zero (g : (Δ[1] : SSet.{u}) ⟶ Δ[1])
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ g = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
    (h1 : stdSimplex.δ (0 : Fin 2) ≫ g = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) :
    g = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  have hnat : ∀ (j : Fin 2),
      stdSimplex.obj₀Equiv (SSet.yonedaEquiv (stdSimplex.δ j ≫ g)) =
        (stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom
          ((SimplexCategory.δ j).toOrderHom 0) := by
    intro j
    rw [SSet.yonedaEquiv_comp]
    have hgn := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ j).op)
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have hleft : (Δ[1] : SSet.{u}).map (SimplexCategory.δ j).op (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
        SSet.yonedaEquiv (stdSimplex.δ j) := by
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      ext i
      rfl
    change g.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).map (SimplexCategory.δ j).op
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      (Δ[1] : SSet.{u}).map (SimplexCategory.δ j).op (SSet.yonedaEquiv g) at hgn
    rw [← hleft, hgn]
    rfl
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  fin_cases i
  · have h := congrArg (fun m : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
        stdSimplex.obj₀Equiv (SSet.yonedaEquiv m)) h0
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply, hnat 1] at h
    exact h
  · have h := congrArg (fun m : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
        stdSimplex.obj₀Equiv (SSet.yonedaEquiv m)) h1
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply, hnat 0] at h
    exact h

/-- The left cone apex of `horn22LeftConeIsoSquare` is `(0, 0)`. -/
private theorem horn22LeftConeIsoSquare_inl :
    simplicialJoinInl (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫ horn22LeftConeIsoSquare.hom =
      SSet.const (squareShapeVertex 0 0) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  let v := SSet.yonedaEquiv
    (simplicialJoinInl (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫ horn22LeftConeIsoSquare.hom)
  change v = squareShapeVertex 0 0
  have hnot : v ∉ Set.range ((simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫
      horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)) := by
    rintro ⟨y, hy⟩
    have hinj := (CategoryTheory.mono_iff_injective
      (horn22LeftConeIsoSquare.{u}.hom.app (op ⦋0⦌))).1 inferInstance
    have hv0 : v = horn22LeftConeIsoSquare.hom.app (op ⦋0⦌)
        ((simplicialJoinInl (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3))).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) := by
      dsimp only [v]
      rw [SSet.yonedaEquiv_comp]
      congr 1
      change (simplicialJoinInl (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3))).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = _
      congr 1
      apply stdSimplex.obj₀Equiv.injective
      rfl
    have h1 : (simplicialJoinInl (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3))).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) =
        (simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3))).app (op ⦋0⦌) y := by
      apply hinj
      exact hv0.symm.trans hy.symm
    have h3 : (simplicialJoinInl (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫
        DiagramDecomposition.concreteJoinComparison _ _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫
        DiagramDecomposition.concreteJoinComparison _ _).app (op ⦋0⦌) y :=
      congrArg ((DiagramDecomposition.concreteJoinComparison _ _).app (op ⦋0⦌)) h1
    rw [DiagramDecomposition.simplicialJoinInl_concreteJoinComparison,
      DiagramDecomposition.simplicialJoinInr_concreteJoinComparison] at h3
    exact DiagramDecompositionRetraction.Assembly.Shape.noConfusion
      (DiagramDecomposition.CutFamily.Simplex.mk.inj h3).1
  have hhit : ∀ (a b : Fin 2), (a, b) ≠ (0, 0) →
      squareShapeVertex a b ∈ Set.range ((simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫
        horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)) := by
    intro a b hab
    have hEq : simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫
        horn22LeftConeIsoSquare.hom = productSquareCospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
      rw [horn22LeftConeIsoSquare_hom_eq]
      change LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫
        cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom = _
      rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)
        cospanConeProductIso.hom, productSquareCospan_eq]
    rw [hEq]
    fin_cases a <;> fin_cases b
    · exact False.elim (hab rfl)
    · refine ⟨(stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0), ?_⟩
      change ((stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂) ≫ productSquareCospan ≫
        (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
      rw [Category.assoc (stdSimplex.δ (1 : Fin 2)), ← Category.assoc SSet.horn₂₂.ι₁₂,
        productSquareCospan_second]
      rfl
    · refine ⟨(stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0), ?_⟩
      change ((stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) ≫ productSquareCospan ≫
        (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
      rw [Category.assoc (stdSimplex.δ (1 : Fin 2)), ← Category.assoc SSet.horn₂₂.ι₀₂,
        productSquareCospan_first]
      rfl
    · refine ⟨(stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0), ?_⟩
      change ((stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) ≫ productSquareCospan ≫
        (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
      rw [Category.assoc (stdSimplex.δ (0 : Fin 2)), ← Category.assoc SSet.horn₂₂.ι₀₂,
        productSquareCospan_first]
      rfl
  rcases h1 : stdSimplex.obj₀Equiv v.1 with a
  rcases h2 : stdSimplex.obj₀Equiv v.2 with b
  have hv_eq : v = squareShapeVertex a b := by
    apply Prod.ext
    · exact stdSimplex.obj₀Equiv.injective (h1.trans (Equiv.apply_symm_apply _ _).symm)
    · exact stdSimplex.obj₀Equiv.injective (h2.trans (Equiv.apply_symm_apply _ _).symm)
  fin_cases a <;> fin_cases b
  · exact hv_eq
  · exact False.elim (hnot (hv_eq ▸ hhit 0 1 (by decide)))
  · exact False.elim (hnot (hv_eq ▸ hhit 1 0 (by decide)))
  · exact False.elim (hnot (hv_eq ▸ hhit 1 1 (by decide)))

/-- A square `u ⊗ₘ v : Δ[1] ⊗ Δ[1] ⟶ C ⊗ D` whose targets `u(1)` and `v(1)` are final is
automatically a pullback square in `C ⊗ D`. -/
theorem isPullbackSquare_tensorHom_of_isFinal {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D)
    (hu : IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hv : IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsPullbackSquare (u ⊗ₘ v) := by
  have hsq : IsPullbackSquare (u ⊗ₘ v) ↔
      IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ (u ⊗ₘ v)) := Iff.rfl
  rw [hsq, isLimitDiagram_prod_iff]
  have h1 : (horn22LeftConeIsoSquare.hom ≫ (u ⊗ₘ v)) ≫ fst C D =
      horn22LeftConeIsoSquare.hom ≫ fst (Δ[1] : SSet.{u}) Δ[1] ≫ u := by
    rw [Category.assoc, tensorHom_fst]
  have h2 : (horn22LeftConeIsoSquare.hom ≫ (u ⊗ₘ v)) ≫ snd C D =
      horn22LeftConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] ≫ v := by
    rw [Category.assoc, tensorHom_snd]
  rw [h1, h2]
  have hFin1 : IsFinal C ((fst (Δ[1] : SSet.{u}) Δ[1] ≫ u).app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
    hu
  have hFin2 : IsFinal D ((snd (Δ[1] : SSet.{u}) Δ[1] ≫ v).app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
    hv
  change IsPullbackSquare (fst (Δ[1] : SSet.{u}) Δ[1] ≫ u) ∧
    IsPullbackSquare (snd (Δ[1] : SSet.{u}) Δ[1] ≫ v)
  rw [isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal _ hFin1,
    isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal _ hFin2]
  have hinl_cone : simplicialJoinInl (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫
      horn22LeftConeIsoSquare.hom = SSet.const (squareShapeVertex 0 0) :=
    horn22LeftConeIsoSquare_inl
  have hδ1_inl : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq]
    have hEq : stdSimplex.δ (1 : Fin 2) =
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
    rw [hEq]
    exact (simplicialJoinStdIso_inl 0 0).symm
  have hδ0_inr : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq]
    have hEq : stdSimplex.δ (0 : Fin 2) =
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
    rw [hEq]
    exact (simplicialJoinStdIso_inr 0 0).symm
  have hδ0_v : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm 1 := by
    apply stdSimplex.obj₀Equiv.injective
    rfl
  constructor
  · have hDropFin : IsFinal C (SSet.yonedaEquiv
        ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫
          simplicialJoinInr (Δ[0] : SSet.{u}) twoDiscrete.{u} ≫
          productSpanOfSquare (fst (Δ[1] : SSet.{u}) Δ[1] ≫ u))) := by
      have hEq : (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫
          simplicialJoinInr (Δ[0] : SSet.{u}) twoDiscrete.{u} ≫
          productSpanOfSquare (fst (Δ[1] : SSet.{u}) Δ[1] ≫ u) =
          stdSimplex.δ (0 : Fin 2) ≫ u := by
        dsimp only [productSpanOfSquare]
        rw [← Category.assoc (simplicialJoinInr Δ[0] _), simplicialJoinInr_naturality,
          ← Category.assoc (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}),
          ← Category.assoc (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}),
          twoDiscreteToHorn22, coprod.inl_desc,
          Category.assoc (stdSimplex.δ (1 : Fin 2)), Category.assoc,
          horn22LeftConeIsoSquare_hom_eq]
        change (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) ≫
          LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫
            cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
            fst (Δ[1] : SSet.{u}) Δ[1] ≫ u = _
        rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)
          cospanConeProductIso.hom, productSquareCospan_eq,
          Category.assoc (stdSimplex.δ (1 : Fin 2)), ← Category.assoc SSet.horn₂₂.ι₀₂,
          productSquareCospan_first]
        have hcomp : stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₁ ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
            fst (Δ[1] : SSet.{u}) Δ[1] = stdSimplex.δ (0 : Fin 2) := by
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.obj₀Equiv.injective
          rfl
        have hassoc : (stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₁ ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
            fst (Δ[1] : SSet.{u}) Δ[1]) ≫ u =
            stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₁ ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
            fst (Δ[1] : SSet.{u}) Δ[1] ≫ u := by
          simp only [Category.assoc]
        rw [← hassoc, hcomp]
      rw [hEq, SSet.yonedaEquiv_comp, hδ0_v]
      exact hu
    rw [isLimitDiagram_twoDiscrete_dropLeft _ hDropFin]
    have hConst : simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u})) ≫
        productSpanOfSquare (fst (Δ[1] : SSet.{u}) Δ[1] ≫ u) =
        SSet.const (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
      dsimp only [productSpanOfSquare]
      rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, twoDiscreteToHorn22,
        coprod.inr_desc]
      have hleg : simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂)) ≫
          horn22LeftConeIsoSquare.hom ≫ fst (Δ[1] : SSet.{u}) Δ[1] =
          SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
        rw [SSet.comp_const]
        apply stdSimplex1_eq_const_zero
        · rw [← Category.assoc, ← Category.assoc, hδ1_inl,
            simplicialJoinInl_naturality, Category.id_comp,
            ← Category.assoc (simplicialJoinInl _ _), hinl_cone, SSet.const_comp]
          rfl
        · rw [← Category.assoc, ← Category.assoc, hδ0_inr,
            simplicialJoinInr_naturality, Category.assoc, Category.assoc,
            horn22LeftConeIsoSquare_hom_eq]
          change (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂) ≫
            LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫
              cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
              fst (Δ[1] : SSet.{u}) Δ[1] = _
          rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)
            cospanConeProductIso.hom, productSquareCospan_eq,
            Category.assoc (stdSimplex.δ (1 : Fin 2)), ← Category.assoc SSet.horn₂₂.ι₁₂,
            productSquareCospan_second]
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.obj₀Equiv.injective
          rfl
      have hassoc : (simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂)) ≫
          horn22LeftConeIsoSquare.hom ≫ fst (Δ[1] : SSet.{u}) Δ[1]) ≫ u =
          simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂)) ≫
          horn22LeftConeIsoSquare.hom ≫ fst (Δ[1] : SSet.{u}) Δ[1] ≫ u := by
        simp only [Category.assoc]
      rw [← hassoc, hleg, SSet.const_comp]
    rw [hConst]
    exact isLimitDiagram_const_joinStdZero _
  · have hDropFin : IsFinal D (SSet.yonedaEquiv
        ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫
          simplicialJoinInr (Δ[0] : SSet.{u}) twoDiscrete.{u} ≫
          productSpanOfSquare (snd (Δ[1] : SSet.{u}) Δ[1] ≫ v))) := by
      have hEq : (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫
          simplicialJoinInr (Δ[0] : SSet.{u}) twoDiscrete.{u} ≫
          productSpanOfSquare (snd (Δ[1] : SSet.{u}) Δ[1] ≫ v) =
          stdSimplex.δ (0 : Fin 2) ≫ v := by
        dsimp only [productSpanOfSquare]
        rw [← Category.assoc (simplicialJoinInr Δ[0] _), simplicialJoinInr_naturality,
          ← Category.assoc (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}),
          ← Category.assoc (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}),
          twoDiscreteToHorn22, coprod.inr_desc,
          Category.assoc (stdSimplex.δ (1 : Fin 2)), Category.assoc,
          horn22LeftConeIsoSquare_hom_eq]
        change (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂) ≫
          LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫
            cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
            snd (Δ[1] : SSet.{u}) Δ[1] ≫ v = _
        rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)
          cospanConeProductIso.hom, productSquareCospan_eq,
          Category.assoc (stdSimplex.δ (1 : Fin 2)), ← Category.assoc SSet.horn₂₂.ι₁₂,
          productSquareCospan_second]
        have hcomp : stdSimplex.δ (1 : Fin 2) ≫
            lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
            (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] =
            stdSimplex.δ (0 : Fin 2) := by
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.obj₀Equiv.injective
          rfl
        have hassoc : (stdSimplex.δ (1 : Fin 2) ≫
            lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
            (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ snd (Δ[1] : SSet.{u}) Δ[1]) ≫ v =
            stdSimplex.δ (1 : Fin 2) ≫
            lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
            (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] ≫ v := by
          simp only [Category.assoc]
        rw [← hassoc, hcomp]
      rw [hEq, SSet.yonedaEquiv_comp, hδ0_v]
      exact hv
    rw [isLimitDiagram_twoDiscrete_dropRight _ hDropFin]
    have hConst : simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u})) ≫
        productSpanOfSquare (snd (Δ[1] : SSet.{u}) Δ[1] ≫ v) =
        SSet.const (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
      dsimp only [productSpanOfSquare]
      rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, twoDiscreteToHorn22,
        coprod.inl_desc]
      have hleg : simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂)) ≫
          horn22LeftConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] =
          SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
        rw [SSet.comp_const]
        apply stdSimplex1_eq_const_zero
        · rw [← Category.assoc, ← Category.assoc, hδ1_inl,
            simplicialJoinInl_naturality, Category.id_comp,
            ← Category.assoc (simplicialJoinInl _ _), hinl_cone, SSet.const_comp]
          rfl
        · rw [← Category.assoc, ← Category.assoc, hδ0_inr,
            simplicialJoinInr_naturality, Category.assoc, Category.assoc,
            horn22LeftConeIsoSquare_hom_eq]
          change (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) ≫
            LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫
              cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
              snd (Δ[1] : SSet.{u}) Δ[1] = _
          rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)
            cospanConeProductIso.hom, productSquareCospan_eq,
            Category.assoc (stdSimplex.δ (1 : Fin 2)), ← Category.assoc SSet.horn₂₂.ι₀₂,
            productSquareCospan_first]
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.obj₀Equiv.injective
          rfl
      have hassoc : (simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂)) ≫
          horn22LeftConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1]) ≫ v =
          simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂)) ≫
          horn22LeftConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] ≫ v := by
        simp only [Category.assoc]
      rw [← hassoc, hleg, SSet.const_comp]
    rw [hConst]
    exact isLimitDiagram_const_joinStdZero _

/-- A functor `F : C ⊗ D ⟶ E` preserving finite limit diagrams preserves final objects. -/
theorem isFinal_map_of_preservesFiniteLimitDiagrams {X Y : SSet.{u}} {F : X ⟶ Y}
    (hF : PreservesFiniteLimitDiagrams F) {x : X _⦋0⦌} (hx : IsFinal X x) :
    IsFinal Y (F.app (op ⦋0⦌) x) := by
  let emptySSet : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
  have hEmptyInit : IsInitial emptySSet :=
    IsInitial.ofUniqueHom
      (fun Z ↦ { app := fun _ ↦ ↾fun z ↦ False.elim z.2
                 naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ False.elim z.2 })
      (fun _ _ ↦ NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ False.elim z.2))
  have hJoinIso : ∀ (Z : SSet.{u}), IsIso (simplicialJoinInl Z emptySSet) := by
    intro Z
    let c := asIso (DiagramDecomposition.concreteJoinComparison Z emptySSet)
    have hInl : IsIso (DiagramDecomposition.concreteJoinInl (L := Z) (Y := emptySSet)) := by
      have : ∀ d, IsIso ((DiagramDecomposition.concreteJoinInl (L := Z) (Y := emptySSet)).app d) := by
        intro d
        refine (CategoryTheory.isIso_iff_bijective _).2 ⟨?_, ?_⟩
        · exact (CategoryTheory.mono_iff_injective _).1 inferInstance
        · rintro ⟨sh, hsh, data⟩
          cases sh with
          | leftOnly k =>
            have hk : k = d.unop.len := by
              simpa [DiagramDecompositionRetraction.Assembly.Shape.total] using hsh
            subst hk
            exact ⟨data, rfl⟩
          | rightOnly k => exact False.elim data.property
          | mixed k l => exact False.elim data.2.property
      exact NatIso.isIso_of_isIso_app _
    have hEq : simplicialJoinInl Z emptySSet =
        DiagramDecomposition.concreteJoinInl (L := Z) (Y := emptySSet) ≫ c.inv :=
      DiagramDecomposition.concreteJoinInl_comp_inv.symm
    rw [hEq]
    infer_instance
  let e : (Δ[0] : SSet.{u}) ≅ simplicialJoin (Δ[0] : SSet.{u}) emptySSet :=
    asIso (simplicialJoinInl (Δ[0] : SSet.{u}) emptySSet)
  let q : simplicialJoin (Δ[0] : SSet.{u}) emptySSet ⟶ X := e.inv ≫ SSet.const x
  have hq : IsLimitDiagram q := by
    apply isLimitDiagram_of_all_isFinal
    intro v
    have hval : q.app (op ⦋0⦌) v = x := by
      dsimp only [q]
      change (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X).app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) v) = x
      simp [SSet.const]
    rw [hval]
    exact hx
  have hqF := hF emptySSet q hq
  let d := simplicialJoinInr (Δ[0] : SSet.{u}) emptySSet ≫ q ≫ F
  have hproj : IsIso (simplicialOvercategoryProjection d) := by
    have : IsIso (simplicialJoinInl Y emptySSet) := hJoinIso Y
    have : IsIso (simplicialJoinInl (simplicialOvercategory d) emptySSet) :=
      hJoinIso (simplicialOvercategory d)
    let invM : Y ⟶ simplicialOvercategory d :=
      (simplicialOvercategoryHomEquiv d Y).symm
        ⟨(asIso (simplicialJoinInl Y emptySSet)).inv, hEmptyInit.hom_ext _ _⟩
    refine ⟨invM, ?_, ?_⟩
    · apply (simplicialOvercategoryHomEquiv d _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_naturality]
      dsimp only [invM]
      rw [Equiv.apply_symm_apply]
      apply (cancel_epi (simplicialJoinInl (simplicialOvercategory d) emptySSet)).1
      rw [← Category.assoc, simplicialJoinInl_naturality,
        ← simplicialOvercategoryProjection_homEquiv d (𝟙 _), Category.id_comp]
      change simplicialOvercategoryProjection d ≫
        (asIso (simplicialJoinInl Y emptySSet)).hom ≫
        (asIso (simplicialJoinInl Y emptySSet)).inv = _
      rw [Iso.hom_inv_id, Category.comp_id]
    · rw [simplicialOvercategoryProjection_homEquiv]
      dsimp only [invM]
      rw [Equiv.apply_symm_apply]
      change (asIso (simplicialJoinInl Y emptySSet)).hom ≫
        (asIso (simplicialJoinInl Y emptySSet)).inv = 𝟙 Y
      exact Iso.hom_inv_id _
  have hTriv : trivialKanFibrations (simplicialOvercategoryProjection d) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact MorphismProperty.of_isIso _ _
  let v := (simplicialOvercategoryVertexEquiv d).symm ⟨q ≫ F, rfl⟩
  have hv : IsFinal (simplicialOvercategory d) v := by
    have := (isInfinityLimit_iff_isLimitDiagram d v).2 (by
      have hvq : (simplicialOvercategoryVertexEquiv d v).val = q ≫ F :=
        congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d) _)
      rw [hvq]
      exact hqF)
    exact this
  have hv' := (Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations _ hTriv v).1 hv
  have hpt : (simplicialOvercategoryProjection d).app (op ⦋0⦌) v = F.app (op ⦋0⦌) x := by
    have hproj2 := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ Y ↦ SSet.yonedaEquiv g)
      (simplicialOvercategoryProjection_homEquiv d (SSet.yonedaEquiv.symm v))
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hproj2
    rw [hproj2]
    have hvq : (simplicialOvercategoryHomEquiv d Δ[0] (SSet.yonedaEquiv.symm v)).val = q ≫ F := by
      rw [← simplicialOvercategoryVertexEquiv_apply_val]
      exact congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d) _)
    rw [hvq]
    have hq_inl : simplicialJoinInl (Δ[0] : SSet.{u}) emptySSet ≫ q = SSet.const x := by
      change e.hom ≫ e.inv ≫ SSet.const x = SSet.const x
      rw [Iso.hom_inv_id_assoc]
    rw [← Category.assoc, hq_inl, SSet.const_comp, SSet.yonedaEquiv_const]
  rw [← hpt]
  exact hv'

/-- Implication `(1) ⇒ (2)` of **HTT Lemma 7.3.3.4**:
If `F : C ⊗ D ⟶ E` preserves finite limit diagrams, then its restrictions to `C₀ ⊗ D` and
`C ⊗ D₀` preserve finite limit diagrams, and for every pair of morphisms `u : Δ[1] ⟶ C`,
`v : Δ[1] ⟶ D` with final targets, `productSpanOfSquare ((u ⊗ₘ v) ≫ F)` is a binary product
limit diagram in `E`. -/
theorem productFiniteLimits_one_to_two {C D E : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    {F : C ⊗ D ⟶ E} (hF : PreservesFiniteLimitDiagrams F) :
    PreservesFiniteLimitDiagrams (((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D) ≫ F) ∧
      PreservesFiniteLimitDiagrams ((𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι) ≫ F) ∧
      ∀ (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D),
        IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) →
        IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) →
        IsLimitDiagram (productSpanOfSquare ((u ⊗ₘ v) ≫ F)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ q hq
    rw [← Category.assoc]
    exact hF K (q ≫ ((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D))
      ((isLimitDiagram_finalLeft_comp_iff q).2 ((isLimitDiagram_finalLeft_iff q).1 hq))
  · intro K _ q hq
    rw [← Category.assoc]
    exact hF K (q ≫ (𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι))
      ((isLimitDiagram_finalRight_comp_iff q).2 ((isLimitDiagram_finalRight_iff q).1 hq))
  · intro u v hu hv
    have hPb : IsPullbackSquare (u ⊗ₘ v) := isPullbackSquare_tensorHom_of_isFinal u v hu hv
    have hPbF : IsPullbackSquare ((u ⊗ₘ v) ≫ F) := by
      have : (horn 2 (2 : Fin 3) : SSet.{u}).Finite := inferInstance
      simpa only [IsPullbackSquare, Category.assoc] using
        hF (horn 2 (2 : Fin 3) : SSet.{u}) (horn22LeftConeIsoSquare.hom ≫ (u ⊗ₘ v)) hPb
    have hFinCorner : IsFinal E (((u ⊗ₘ v) ≫ F).app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
      have hFinProd : IsFinal (C ⊗ D) ((u ⊗ₘ v).app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
        (isFinal_prod_iff _ _).2 ⟨hu, hv⟩
      exact isFinal_map_of_preservesFiniteLimitDiagrams hF hFinProd
    exact (isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal ((u ⊗ₘ v) ≫ F) hFinCorner).1 hPbF

end DirectionOneToTwo

/-! ### Section 4: Implication `(2) ⇒ (1)` of HTT Lemma 7.3.3.4 -/

section DirectionTwoToOne

/-- Canonical product isomorphism `(A ⊗ B).op ≅ A.op ⊗ B.op` for simplicial sets. -/
private def opProdIso (A B : SSet.{u}) : (A ⊗ B).op ≅ A.op ⊗ B.op where
  hom := lift (opFunctor.map (fst A B)) (opFunctor.map (snd A B))
  inv :=
    { app := fun _ ↦ TypeCat.ofHom id
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  inv_hom_id := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl

/-- Given a final object `x₀` in a simplicial set `X`, construct a natural transformation
`α : X ⊗ Δ[1] ⟶ X` from `𝟙 X` (at vertex `0`) to `const x₀` (at vertex `1`). -/
private theorem exists_toFinalNaturalTrans {X : SSet.{u}} (x₀ : X _⦋0⦌) (hx₀ : IsFinal X x₀) :
    ∃ α : X ⊗ (Δ[1] : SSet.{u}) ⟶ X,
      (X ◁ stdSimplex.δ (1 : Fin 2)) ≫ α = fst X (Δ[0] : SSet.{u}) ∧
      (X ◁ stdSimplex.δ (0 : Fin 2)) ≫ α = SSet.const x₀ := by
  have hTriv : trivialKanFibrations (simplicialOvercategoryProjection
      (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ X)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection x₀).1 hx₀
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  let emptySSet : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
  let i₀ : emptySSet ⟶ X :=
    { app := fun _ ↦ ↾fun z ↦ False.elim z.2
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ False.elim z.2 }
  let f₀ : emptySSet ⟶ simplicialOvercategory (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ X) :=
    { app := fun _ ↦ ↾fun z ↦ False.elim z.2
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ False.elim z.2 }
  have hi₀ : Mono i₀ :=
    (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (CategoryTheory.mono_iff_injective _).2
      fun z _ _ ↦ False.elim z.2
  have hsq : CommSq f₀ i₀ (simplicialOvercategoryProjection (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ X))
      (𝟙 X) :=
    ⟨NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ False.elim z.2)⟩
  have hLift : HasLiftingProperty i₀
      (simplicialOvercategoryProjection (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ X)) :=
    hTriv i₀ hi₀
  obtain ⟨hl⟩ := (hLift.sq_hasLift hsq).exists_lift
  let sec : X ⟶ simplicialOvercategory (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ X) := hl.l
  have hsec : sec ≫ simplicialOvercategoryProjection (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ X) = 𝟙 X :=
    hl.fac_right
  let r : simplicialJoin X (Δ[0] : SSet.{u}) ⟶ X :=
    (simplicialOvercategoryHomEquiv (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ X) X sec).val
  have hr_inl : simplicialJoinInl X (Δ[0] : SSet.{u}) ≫ r = 𝟙 X := by
    rw [← simplicialOvercategoryProjection_homEquiv, hsec]
  have hr_inr : simplicialJoinInr X (Δ[0] : SSet.{u}) ≫ r = SSet.const x₀ :=
    (simplicialOvercategoryHomEquiv (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ X) X sec).property
  let α : X ⊗ (Δ[1] : SSet.{u}) ⟶ X :=
    (X ◁ (simplicialJoinStdIso 0 0).inv) ≫
      productJoinCollapse X (Δ[0] : SSet.{u}) Δ[0] ≫
      simplicialJoinBifunctor.map (fst X (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ r
  have hδ1_inl : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq]
    have hEq : stdSimplex.δ (1 : Fin 2) =
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
    rw [hEq]
    exact (simplicialJoinStdIso_inl 0 0).symm
  have hδ0_inr : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq]
    have hEq : stdSimplex.δ (0 : Fin 2) =
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
    rw [hEq]
    exact (simplicialJoinStdIso_inr 0 0).symm
  refine ⟨α, ?_, ?_⟩
  · dsimp only [α]
    rw [← Category.assoc, ← Category.assoc, ← whiskerLeft_comp, hδ1_inl,
      productJoinCollapse_inl, ← Category.assoc, simplicialJoinInl_naturality,
      Category.assoc, hr_inl, Category.comp_id]
  · dsimp only [α]
    rw [← Category.assoc, ← Category.assoc, ← whiskerLeft_comp, hδ0_inr,
      productJoinCollapse_inr, Category.assoc, ← Category.assoc (simplicialJoinInr _ _),
      simplicialJoinInr_naturality, Category.id_comp, hr_inr, SSet.comp_const]

private theorem opFunctor_map_const {X Y : SSet.{u}} (y : Y _⦋0⦌) :
    opFunctor.map (SSet.const y : X ⟶ Y) =
      (SSet.const (SSet.opObjEquiv.symm y) : X.op ⟶ Y.op) := by
  have h1 : (SSet.const y : X ⟶ Y) = stdSimplex.isTerminalObj₀.from X ≫ SSet.yonedaEquiv.symm y := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    change Y.map ((unop d).const ⦋0⦌ 0).op y =
      Y.map (stdSimplex.objEquiv ((stdSimplex.isTerminalObj₀.from X).app d x)).op y
    congr 2
  have h2 : (SSet.const (SSet.opObjEquiv.symm y) : X.op ⟶ Y.op) =
      stdSimplex.isTerminalObj₀.from X.op ≫ SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm y) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    change Y.op.map ((unop d).const ⦋0⦌ 0).op (SSet.opObjEquiv.symm y) =
      Y.op.map (stdSimplex.objEquiv ((stdSimplex.isTerminalObj₀.from X.op).app d x)).op
        (SSet.opObjEquiv.symm y)
    congr 2
  have hpt : (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (SSet.yonedaEquiv.symm y) =
      SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm y) := by
    apply SSet.yonedaEquiv.injective
    rw [LeanFormalizations.Quasicategories.yonedaEquiv_map_op, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  have hfrom : stdSimplex.isTerminalObj₀.from X.op ≫ (stdSimplex.opIso.{u} ⦋0⦌).inv =
      opFunctor.map (stdSimplex.isTerminalObj₀.from X) := by
    rw [Iso.comp_inv_eq]
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h1, h2, Functor.map_comp, ← hpt, ← Category.assoc, hfrom]

private theorem lift_const_opProdIso_inv {X Y : SSet.{u}} (x : X _⦋0⦌) :
    lift (SSet.const (SSet.opObjEquiv.symm x) : Y.op ⟶ X.op) (𝟙 Y.op) ≫ (opProdIso X Y).inv =
      opFunctor.map (lift (SSet.const x : Y ⟶ X) (𝟙 Y)) := by
  rw [Iso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · dsimp [opProdIso]
    rw [lift_fst, Category.assoc, lift_fst, ← Functor.map_comp, lift_fst, opFunctor_map_const]
  · dsimp [opProdIso]
    rw [lift_snd, Category.assoc, lift_snd, ← Functor.map_comp, lift_snd,
      CategoryTheory.Functor.map_id]

private theorem lift_id_const_opProdIso_inv {X Y : SSet.{u}} (y : Y _⦋0⦌) :
    lift (𝟙 X.op) (SSet.const (SSet.opObjEquiv.symm y) : X.op ⟶ Y.op) ≫ (opProdIso X Y).inv =
      opFunctor.map (lift (𝟙 X) (SSet.const y : X ⟶ Y)) := by
  rw [Iso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · dsimp [opProdIso]
    rw [lift_fst, Category.assoc, lift_fst, ← Functor.map_comp, lift_fst,
      CategoryTheory.Functor.map_id]
  · dsimp [opProdIso]
    rw [lift_snd, Category.assoc, lift_snd, ← Functor.map_comp, lift_snd, opFunctor_map_const]

/-- Implication `(2) ⇒ (1)` of **HTT Lemma 7.3.3.4**:
Assume `C` and `D` possess final objects `c₀`, `d₀` and `F : C ⊗ D ⟶ E` satisfies condition (2)
of HTT Lemma 7.3.3.4. Then `F` preserves all finite limit diagrams. -/
theorem productFiniteLimits_two_to_one {C D E : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀) {d₀ : D _⦋0⦌} (hd₀ : IsFinal D d₀)
    {F : C ⊗ D ⟶ E}
    (hFL : PreservesFiniteLimitDiagrams (((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D) ≫ F))
    (hFR : PreservesFiniteLimitDiagrams ((𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι) ≫ F))
    (hProd : ∀ (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D),
      IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) →
      IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) →
      IsLimitDiagram (productSpanOfSquare ((u ⊗ₘ v) ≫ F))) :
    PreservesFiniteLimitDiagrams F := by
  -- First, `F(c₀, d₀)` is final in `E` since `F | (C₀ ⊗ D)` preserves finite limits.
  have hc₀_mem : c₀ ∈ (finalObjectsSubcategory C).obj (op ⦋0⦌) := by
    rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal]
    exact hc₀
  have hFin_c₀_sub : IsFinal (finalObjectsSubcategory C : SSet.{u}) ⟨c₀, hc₀_mem⟩ := by
    intro n f _
    obtain ⟨g, hg⟩ := LeanFormalizations.Quasicategories.finalVertices_boundaryFilling ⟨c₀, hc₀⟩
      (n + 1) (f ≫ (SSet.Subcomplex.eqToIso (fullSubcategory_stronglyFinal C)).hom)
    refine ⟨g ≫ (SSet.Subcomplex.eqToIso (fullSubcategory_stronglyFinal C)).inv, ?_⟩
    rw [← Category.assoc, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hFinE : IsFinal E (F.app (op ⦋0⦌) (c₀, d₀)) := by
    have h0 := isFinal_map_of_preservesFiniteLimitDiagrams hFL
      ((isFinal_prod_iff (⟨c₀, hc₀_mem⟩ : (finalObjectsSubcategory C : SSet.{u}) _⦋0⦌) d₀).2
        ⟨hFin_c₀_sub, hd₀⟩)
    exact (show ((((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D) ≫ F).app (op ⦋0⦌))
      (⟨c₀, hc₀_mem⟩, d₀) = F.app (op ⦋0⦌) (c₀, d₀) from rfl) ▸ h0
  obtain ⟨α, hα0, hα1⟩ := exists_toFinalNaturalTrans c₀ hc₀
  obtain ⟨β, hβ0, hβ1⟩ := exists_toFinalNaturalTrans d₀ hd₀
  intro K _ q hq
  let : E.op.Quasicategory := quasicategory_op
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let Λ : SSet.{u} := (horn 2 (2 : Fin 3) : SSet.{u})
  let L : SSet.{u} := simplicialJoin (Δ[0] : SSet.{u}) K
  let M : SSet.{u} := simplicialJoin (Δ[0] : SSet.{u}) Λ
  let RK : SSet.{u} := simplicialJoin K.op (Δ[0] : SSet.{u})
  let RM : SSet.{u} := simplicialJoin Λ.op (Δ[0] : SSet.{u})
  let isoK : L.op ≅ RK := simplicialLeftConeOpIso K
  let isoM : M.op ≅ RM := simplicialLeftConeOpIso Λ
  let sq_q : L ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C ⊗ D :=
    lift
      (lift (fst L _ ≫ q ≫ fst C D) (snd L _ ≫ fst (Δ[1] : SSet.{u}) Δ[1]) ≫ α)
      (lift (fst L _ ≫ q ≫ snd C D) (snd L _ ≫ snd (Δ[1] : SSet.{u}) Δ[1]) ≫ β)
  let H : L ⊗ M ⟶ E := (L ◁ horn22LeftConeIsoSquare.hom) ≫ sq_q ≫ F
  let P : RK ⊗ RM ⟶ E.op := (isoK.inv ⊗ₘ isoM.inv) ≫ (opProdIso L M).inv ≫ opFunctor.map H
  have hCatFib : SimplicialMap.IsCategoricalFibration (terminal.from E.op) :=
    SimplicialMap.IsCategoricalFibration.of_categoricalFibrations
      ((quasicategory_iff_categoricalFibrations_terminal_from E.op).1 inferInstance)
  -- Helper identities for `α` and `β` evaluated at the endpoints `0` and `1` of `Δ[1]`.
  have hα_zero : lift (q ≫ fst C D) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ α =
      q ≫ fst C D := by
    have hfac : lift (q ≫ fst C D) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
        lift (q ≫ fst C D) (stdSimplex.isTerminalObj₀.from L) ≫ (C ◁ stdSimplex.δ (1 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i; rfl
    rw [hfac, Category.assoc, hα0, lift_fst]
  have hα_one : lift (q ≫ fst C D) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ α =
      SSet.const c₀ := by
    have hfac : lift (q ≫ fst C D) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
        lift (q ≫ fst C D) (stdSimplex.isTerminalObj₀.from L) ≫ (C ◁ stdSimplex.δ (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i; rfl
    rw [hfac, Category.assoc, hα1, SSet.comp_const]
  have hβ_zero : lift (q ≫ snd C D) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ β =
      q ≫ snd C D := by
    have hfac : lift (q ≫ snd C D) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
        lift (q ≫ snd C D) (stdSimplex.isTerminalObj₀.from L) ≫ (D ◁ stdSimplex.δ (1 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i; rfl
    rw [hfac, Category.assoc, hβ0, lift_fst]
  have hβ_one : lift (q ≫ snd C D) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ β =
      SSet.const d₀ := by
    have hfac : lift (q ≫ snd C D) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
        lift (q ≫ snd C D) (stdSimplex.isTerminalObj₀.from L) ≫ (D ◁ stdSimplex.δ (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i; rfl
    rw [hfac, Category.assoc, hβ1, SSet.comp_const]
  -- Condition (1) of HTT Lemma 5.5.2.3: slices at vertices `x : Δ[0] ⟶ RK`.
  have h₁ : ∀ x : (Δ[0] : SSet.{u}) ⟶ RK,
      IsRelativeColimitDiagram (terminal.from E.op)
        (lift (stdSimplex.isTerminalObj₀.from RM ≫ x) (𝟙 RM) ≫ P) := by
    intro x
    rw [isRelativeColimitDiagram_terminal_iff]
    let xL : L _⦋0⦌ := SSet.opObjEquiv (SSet.yonedaEquiv (x ≫ isoK.inv))
    let qx : (C ⊗ D) _⦋0⦌ := q.app (op ⦋0⦌) xL
    let u : (Δ[1] : SSet.{u}) ⟶ C := lift (SSet.const qx.1) (𝟙 (Δ[1] : SSet.{u})) ≫ α
    let v : (Δ[1] : SSet.{u}) ⟶ D := lift (SSet.const qx.2) (𝟙 (Δ[1] : SSet.{u})) ≫ β
    have hu1 : u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = c₀ := by
      have hδ0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
          stdSimplex.obj₀Equiv.symm 1 := by
        apply stdSimplex.obj₀Equiv.injective; rfl
      rw [← hδ0, ← SSet.yonedaEquiv_comp]
      have hcomp : stdSimplex.δ (0 : Fin 2) ≫ u = SSet.const c₀ := by
        dsimp only [u]
        have hl : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const qx.1) (𝟙 (Δ[1] : SSet.{u})) =
            lift (SSet.const qx.1) (𝟙 (Δ[0] : SSet.{u})) ≫ (C ◁ stdSimplex.δ (0 : Fin 2)) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, hl, Category.assoc, hα1, SSet.comp_const]
      rw [hcomp, SSet.yonedaEquiv_const]
    have hv1 : v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = d₀ := by
      have hδ0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
          stdSimplex.obj₀Equiv.symm 1 := by
        apply stdSimplex.obj₀Equiv.injective; rfl
      rw [← hδ0, ← SSet.yonedaEquiv_comp]
      have hcomp : stdSimplex.δ (0 : Fin 2) ≫ v = SSet.const d₀ := by
        dsimp only [v]
        have hl : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const qx.2) (𝟙 (Δ[1] : SSet.{u})) =
            lift (SSet.const qx.2) (𝟙 (Δ[0] : SSet.{u})) ≫ (D ◁ stdSimplex.δ (0 : Fin 2)) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, hl, Category.assoc, hβ1, SSet.comp_const]
      rw [hcomp, SSet.yonedaEquiv_const]
    have hCorner : ((u ⊗ₘ v) ≫ F).app (op ⦋0⦌) (squareShapeVertex 1 1) = F.app (op ⦋0⦌) (c₀, d₀) := by
      change F.app (op ⦋0⦌) (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1),
        v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = _
      rw [hu1, hv1]
    have hPb : IsPullbackSquare ((u ⊗ₘ v) ≫ F) :=
      (isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal ((u ⊗ₘ v) ≫ F)
        (hCorner.symm ▸ hFinE)).2
        (hProd u v (hu1.symm ▸ hc₀) (hv1.symm ▸ hd₀))
    have hLim : IsLimitDiagram (K := Λ) (horn22LeftConeIsoSquare.hom ≫ (u ⊗ₘ v) ≫ F) := by
      simpa only [IsPullbackSquare, Category.assoc] using hPb
    have hColim : IsColimitDiagram
        (oppositeLimitConeDiagram (K := Λ) (horn22LeftConeIsoSquare.hom ≫ (u ⊗ₘ v) ≫ F)) :=
      (isLimitDiagram_iff_isColimitDiagram_opposite (K := Λ)
        (horn22LeftConeIsoSquare.hom ≫ (u ⊗ₘ v) ≫ F)).1 hLim
    have hx_const : stdSimplex.isTerminalObj₀.from RM ≫ x ≫ isoK.inv =
        isoM.inv ≫ SSet.const (SSet.opObjEquiv.symm xL) := by
      have hxEq : x ≫ isoK.inv = SSet.const (SSet.opObjEquiv.symm xL) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        exact (Equiv.symm_apply_apply SSet.opObjEquiv _).symm
      rw [hxEq, SSet.comp_const, SSet.comp_const]
    have hSliceH : lift (SSet.const xL : M ⟶ L) (𝟙 M) ≫ H =
        horn22LeftConeIsoSquare.hom ≫ (u ⊗ₘ v) ≫ F := by
      dsimp only [H, sq_q, u, v]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc (horn22LeftConeIsoSquare.hom)]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, lift_fst, Category.assoc, tensorHom_fst]
        have hl : (lift (SSet.const xL : M ⟶ L) (𝟙 M) ≫ (L ◁ horn22LeftConeIsoSquare.hom)) ≫
            lift (fst L _ ≫ q ≫ fst C D) (snd L _ ≫ fst (Δ[1] : SSet.{u}) Δ[1]) =
            horn22LeftConeIsoSquare.hom ≫ fst (Δ[1] : SSet.{u}) Δ[1] ≫
              lift (SSet.const qx.1) (𝟙 (Δ[1] : SSet.{u})) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.const_comp, SSet.comp_const, qx]; rfl
          · simp
        rw [← Category.assoc, ← Category.assoc, hl]
        simp only [Category.assoc]
      · rw [Category.assoc, Category.assoc, lift_snd, Category.assoc, tensorHom_snd]
        have hl : (lift (SSet.const xL : M ⟶ L) (𝟙 M) ≫ (L ◁ horn22LeftConeIsoSquare.hom)) ≫
            lift (fst L _ ≫ q ≫ snd C D) (snd L _ ≫ snd (Δ[1] : SSet.{u}) Δ[1]) =
            horn22LeftConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] ≫
              lift (SSet.const qx.2) (𝟙 (Δ[1] : SSet.{u})) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.const_comp, SSet.comp_const, qx]; rfl
          · simp
        rw [← Category.assoc, ← Category.assoc, hl]
        simp only [Category.assoc]
    have hEq : lift (stdSimplex.isTerminalObj₀.from RM ≫ x) (𝟙 RM) ≫ P =
        oppositeLimitConeDiagram (K := Λ) (horn22LeftConeIsoSquare.hom ≫ (u ⊗ₘ v) ≫ F) := by
      dsimp only [P, oppositeLimitConeDiagram]
      have h1 : lift (stdSimplex.isTerminalObj₀.from RM ≫ x) (𝟙 RM) ≫ (isoK.inv ⊗ₘ isoM.inv) =
          isoM.inv ≫ lift (SSet.const (SSet.opObjEquiv.symm xL) : M.op ⟶ L.op) (𝟙 M.op) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.assoc (isoM.inv), lift_fst,
            Category.assoc, hx_const]
        · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, Category.id_comp,
            Category.assoc (isoM.inv), lift_snd, Category.comp_id]
      rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (lift _ _),
        lift_const_opProdIso_inv, ← Functor.map_comp, hSliceH]
      rfl
    rw [hEq]
    exact hColim
  -- Condition (2) of HTT Lemma 5.5.2.3: slices at vertices `y : Δ[0] ⟶ Λ.op`.
  have h₂ : ∀ y : (Δ[0] : SSet.{u}) ⟶ Λ.op,
      IsRelativeColimitDiagram (terminal.from E.op)
        (lift (𝟙 RK) (stdSimplex.isTerminalObj₀.from RK ≫ y ≫ simplicialJoinInl Λ.op (Δ[0] : SSet.{u})) ≫ P) := by
    intro y
    rw [isRelativeColimitDiagram_terminal_iff]
    let yM : M _⦋0⦌ := SSet.opObjEquiv
      (SSet.yonedaEquiv (y ≫ simplicialJoinInl Λ.op (Δ[0] : SSet.{u}) ≫ isoM.inv))
    let pt : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ := horn22LeftConeIsoSquare.hom.app (op ⦋0⦌) yM
    have hpt_ne : pt ≠ squareShapeVertex 0 0 := by
      have hyM_in : ∃ z : Λ _⦋0⦌,
          (simplicialJoinInr (Δ[0] : SSet.{u}) Λ).app (op ⦋0⦌) z = yM := by
        have hcomp := simplicialLeftConeOpIso_inv_diagram Λ
        have hyEq : y ≫ simplicialJoinInl Λ.op (Δ[0] : SSet.{u}) ≫ isoM.inv =
            y ≫ opFunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) Λ) := by
          exact congrArg (y ≫ ·) hcomp
        refine ⟨SSet.opObjEquiv (SSet.yonedaEquiv y), ?_⟩
        dsimp only [yM]
        rw [hyEq, SSet.yonedaEquiv_comp]
        rfl
      obtain ⟨z, hz⟩ := hyM_in
      intro h00
      have hinj := (CategoryTheory.mono_iff_injective
        (horn22LeftConeIsoSquare.{u}.hom.app (op ⦋0⦌))).1 inferInstance
      have h00' : horn22LeftConeIsoSquare.hom.app (op ⦋0⦌)
          ((simplicialJoinInl (Δ[0] : SSet.{u}) Λ).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) = squareShapeVertex 0 0 :=
        congrArg (fun m : (Δ[0] : SSet.{u}) ⟶ _ ↦
          m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) horn22LeftConeIsoSquare_inl
      have hsame : (simplicialJoinInl (Δ[0] : SSet.{u}) Λ).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0) =
          (simplicialJoinInr (Δ[0] : SSet.{u}) Λ).app (op ⦋0⦌) z := by
        apply hinj
        rw [h00', hz]
        exact h00.symm
      have h3 : (simplicialJoinInl (Δ[0] : SSet.{u}) Λ ≫
          DiagramDecomposition.concreteJoinComparison _ _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (simplicialJoinInr (Δ[0] : SSet.{u}) Λ ≫
          DiagramDecomposition.concreteJoinComparison _ _).app (op ⦋0⦌) z :=
        congrArg ((DiagramDecomposition.concreteJoinComparison _ _).app (op ⦋0⦌)) hsame
      rw [DiagramDecomposition.simplicialJoinInl_concreteJoinComparison,
        DiagramDecomposition.simplicialJoinInr_concreteJoinComparison] at h3
      exact DiagramDecompositionRetraction.Assembly.Shape.noConfusion
        (DiagramDecomposition.CutFamily.Simplex.mk.inj h3).1
    let sliceMap : L ⟶ E :=
      lift (lift (q ≫ fst C D) (SSet.const pt.1) ≫ α)
        (lift (q ≫ snd C D) (SSet.const pt.2) ≫ β) ≫ F
    have hy_const : stdSimplex.isTerminalObj₀.from RK ≫ y ≫ simplicialJoinInl Λ.op (Δ[0] : SSet.{u}) ≫ isoM.inv =
        isoK.inv ≫ SSet.const (SSet.opObjEquiv.symm yM) := by
      have hyEq : y ≫ simplicialJoinInl Λ.op (Δ[0] : SSet.{u}) ≫ isoM.inv =
          SSet.const (SSet.opObjEquiv.symm yM) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        exact (Equiv.symm_apply_apply SSet.opObjEquiv _).symm
      rw [hyEq, SSet.comp_const, SSet.comp_const]
    have hSliceH : lift (𝟙 L) (SSet.const yM : L ⟶ M) ≫ H = sliceMap := by
      dsimp only [H, sq_q, sliceMap]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, lift_fst, lift_fst, ← Category.assoc, ← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, lift_snd_assoc]
          rw [SSet.const_comp]
          rfl
      · rw [Category.assoc, Category.assoc, lift_snd, lift_snd, ← Category.assoc, ← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, lift_snd_assoc]
          rw [SSet.const_comp]
          rfl
    have hEq : lift (𝟙 RK) (stdSimplex.isTerminalObj₀.from RK ≫ y ≫ simplicialJoinInl Λ.op (Δ[0] : SSet.{u})) ≫ P =
        oppositeLimitConeDiagram sliceMap := by
      dsimp only [P, oppositeLimitConeDiagram]
      have h1 : lift (𝟙 RK) (stdSimplex.isTerminalObj₀.from RK ≫ y ≫ simplicialJoinInl Λ.op (Δ[0] : SSet.{u})) ≫
          (isoK.inv ⊗ₘ isoM.inv) =
          isoK.inv ≫ lift (𝟙 L.op) (SSet.const (SSet.opObjEquiv.symm yM) : L.op ⟶ M.op) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.id_comp,
            Category.assoc (isoK.inv), lift_fst, Category.comp_id]
        · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, Category.assoc (isoK.inv), lift_snd,
            Category.assoc, Category.assoc, hy_const]
      rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (lift _ _),
        lift_id_const_opProdIso_inv, ← Functor.map_comp, hSliceH]
      rfl
    rw [hEq]
    apply (isLimitDiagram_iff_isColimitDiagram_opposite sliceMap).1
    rcases ha : stdSimplex.obj₀Equiv pt.1 with a
    rcases hb : stdSimplex.obj₀Equiv pt.2 with b
    have hp1 : pt.1 = stdSimplex.obj₀Equiv.symm a :=
      stdSimplex.obj₀Equiv.injective (ha.trans (Equiv.apply_symm_apply _ _).symm)
    have hp2 : pt.2 = stdSimplex.obj₀Equiv.symm b :=
      stdSimplex.obj₀Equiv.injective (hb.trans (Equiv.apply_symm_apply _ _).symm)
    fin_cases a <;> fin_cases b
    · exfalso
      exact hpt_ne (Prod.ext hp1 hp2)
    · have hp1' : pt.1 = stdSimplex.obj₀Equiv.symm (0 : Fin 2) := hp1
      have hp2' : pt.2 = stdSimplex.obj₀Equiv.symm (1 : Fin 2) := hp2
      have hslice_eq : sliceMap =
          lift (q ≫ fst C D) (SSet.const (⟨d₀, by
            rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal]; exact hd₀⟩ :
            (finalObjectsSubcategory D : SSet.{u}) _⦋0⦌)) ≫
            ((𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι) ≫ F) := by
        dsimp only [sliceMap]
        rw [hp1', hp2', hα_zero, hβ_one, ← Category.assoc]
        congr 1
      rw [hslice_eq]
      refine hFR K _ ?_
      rw [isLimitDiagram_finalRight_iff, lift_fst]
      exact (isLimitDiagram_prod_iff q).1 hq |>.1
    · have hp1' : pt.1 = stdSimplex.obj₀Equiv.symm (1 : Fin 2) := hp1
      have hp2' : pt.2 = stdSimplex.obj₀Equiv.symm (0 : Fin 2) := hp2
      have hslice_eq : sliceMap =
          lift (SSet.const (⟨c₀, hc₀_mem⟩ : (finalObjectsSubcategory C : SSet.{u}) _⦋0⦌))
            (q ≫ snd C D) ≫
            (((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D) ≫ F) := by
        dsimp only [sliceMap]
        rw [hp1', hp2', hα_one, hβ_zero, ← Category.assoc]
        congr 1
      rw [hslice_eq]
      refine hFL K _ ?_
      rw [isLimitDiagram_finalLeft_iff, lift_snd]
      exact (isLimitDiagram_prod_iff q).1 hq |>.2
    · have hp1' : pt.1 = stdSimplex.obj₀Equiv.symm (1 : Fin 2) := hp1
      have hp2' : pt.2 = stdSimplex.obj₀Equiv.symm (1 : Fin 2) := hp2
      have hslice_eq : sliceMap = SSet.const (F.app (op ⦋0⦌) (c₀, d₀)) := by
        dsimp only [sliceMap]
        rw [hp1', hp2', hα_one, hβ_one]
        have hl : lift (SSet.const c₀ : L ⟶ C) (SSet.const d₀ : L ⟶ D) =
            SSet.const ((c₀, d₀) : (C ⊗ D) _⦋0⦌) := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
        rw [hl]
        exact SSet.const_comp ((c₀, d₀) : (C ⊗ D) _⦋0⦌) F
      rw [hslice_eq]
      apply isLimitDiagram_of_all_isFinal
      intro w
      have hw : (SSet.const (F.app (op ⦋0⦌) (c₀, d₀)) : L ⟶ E).app (op ⦋0⦌) w =
          F.app (op ⦋0⦌) (c₀, d₀) := by
        change E.map (⦋0⦌.const ⦋0⦌ 0).op (F.app (op ⦋0⦌) (c₀, d₀)) = _
        rw [show (⦋0⦌.const ⦋0⦌ (0 : Fin 1)) = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id, E.map_id]
        rfl
      rw [hw]
      exact hFinE
  -- Apply HTT Lemma 5.5.2.3 (`isRelativeColimitDiagram_productRightCones`).
  have hApex : IsColimitDiagram
      (lift (𝟙 RK) (stdSimplex.isTerminalObj₀.from RK ≫ simplicialJoinInr Λ.op (Δ[0] : SSet.{u})) ≫ P) := by
    have h := isRelativeColimitDiagram_productRightCones (X := K.op) (Y := Λ.op)
      (terminal.from E.op) hCatFib P h₁ h₂
    rw [isRelativeColimitDiagram_terminal_iff] at h
    exact h
  -- Identify the apex slice with `oppositeLimitConeDiagram (q ≫ F)`.
  let apexM : M _⦋0⦌ := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) Λ)
  have hapex_pt : simplicialJoinInr Λ.op (Δ[0] : SSet.{u}) ≫ isoM.inv =
      SSet.const (SSet.opObjEquiv.symm apexM) := by
    apply SSet.yonedaEquiv.injective
    have h1 : simplicialJoinInr Λ.op (Δ[0] : SSet.{u}) ≫ isoM.inv =
        (stdSimplex.opIso ⦋0⦌).inv ≫
          opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) Λ) := by
      let e1 : M.op ≅ simplicialJoin Λ.op (Δ[0] : SSet.{u}).op :=
        LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u}) Λ
      let e2 : simplicialJoin Λ.op (Δ[0] : SSet.{u}).op ≅ RM :=
        simplicialJoinBifunctor.mapIso ((Iso.refl Λ.op).prod (stdSimplex.opIso ⦋0⦌))
      have hinv : isoM.inv = e2.inv ≫ e1.inv := rfl
      have he2 : simplicialJoinInr Λ.op (Δ[0] : SSet.{u}) ≫ e2.inv =
          (stdSimplex.opIso ⦋0⦌).inv ≫ simplicialJoinInr Λ.op (Δ[0] : SSet.{u}).op := by
        simpa [e2] using simplicialJoinInr_naturality (𝟙 Λ.op) (stdSimplex.opIso ⦋0⦌).inv
      rw [hinv, ← Category.assoc, he2, Category.assoc]
      congr 1
      rw [Iso.comp_inv_eq]
      exact (LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl (Δ[0] : SSet.{u}) Λ).symm
    rw [h1, SSet.yonedaEquiv_const]
    exact LeanFormalizations.Quasicategories.yonedaEquiv_map_op _
  have h00_v : horn22LeftConeIsoSquare.hom.app (op ⦋0⦌) apexM = squareShapeVertex 0 0 := by
    have h := congrArg SSet.yonedaEquiv horn22LeftConeIsoSquare_inl
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    exact h
  have hApexH : lift (𝟙 L) (SSet.const apexM : L ⟶ M) ≫ H = q ≫ F := by
    dsimp only [H, sq_q]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, lift_fst, ← Category.assoc, ← Category.assoc]
      have hl : (lift (𝟙 L) (SSet.const apexM : L ⟶ M) ≫
          (L ◁ horn22LeftConeIsoSquare.hom)) ≫
          lift (fst L _ ≫ q ≫ fst C D) (snd L _ ≫ fst (Δ[1] : SSet.{u}) Δ[1]) =
          lift (q ≫ fst C D) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, lift_snd_assoc]
          rw [SSet.const_comp]
          congr 1
          exact congrArg Prod.fst h00_v
      rw [hl, hα_zero]
    · rw [Category.assoc, Category.assoc, lift_snd, ← Category.assoc, ← Category.assoc]
      have hl : (lift (𝟙 L) (SSet.const apexM : L ⟶ M) ≫
          (L ◁ horn22LeftConeIsoSquare.hom)) ≫
          lift (fst L _ ≫ q ≫ snd C D) (snd L _ ≫ snd (Δ[1] : SSet.{u}) Δ[1]) =
          lift (q ≫ snd C D) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, lift_snd_assoc]
          rw [SSet.const_comp]
          congr 1
          exact congrArg Prod.snd h00_v
      rw [hl, hβ_zero]
  have hApexEq : lift (𝟙 RK) (stdSimplex.isTerminalObj₀.from RK ≫ simplicialJoinInr Λ.op (Δ[0] : SSet.{u})) ≫ P =
      oppositeLimitConeDiagram (q ≫ F) := by
    dsimp only [P, oppositeLimitConeDiagram]
    have h1 : lift (𝟙 RK) (stdSimplex.isTerminalObj₀.from RK ≫ simplicialJoinInr Λ.op (Δ[0] : SSet.{u})) ≫
        (isoK.inv ⊗ₘ isoM.inv) =
        isoK.inv ≫ lift (𝟙 L.op) (SSet.const (SSet.opObjEquiv.symm apexM) : L.op ⟶ M.op) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.id_comp,
          Category.assoc (isoK.inv), lift_fst, Category.comp_id]
      · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, Category.assoc (isoK.inv), lift_snd,
          Category.assoc, hapex_pt, SSet.comp_const, SSet.comp_const]
    rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (lift _ _),
      lift_id_const_opProdIso_inv, ← Functor.map_comp, hApexH]
    rfl
  rw [hApexEq] at hApex
  exact (isLimitDiagram_iff_isColimitDiagram_opposite (q ≫ F)).2 hApex

end DirectionTwoToOne

/-! ### Section 5: Equivalence `(2) ⇔ (3)` and Main Statements of HTT Lemma 7.3.3.4 -/

section EquivalenceTwoThreeAndMain

/-- Condition that `F : C ⊗ D ⟶ E` is a pointwise right Kan extension of its restriction to
`productFinalBoundary C D = (C₀ ⊗ D) ⊔_{C₀ ⊗ D₀} (C ⊗ D₀)` (HTT Lemma 7.3.3.4(3)):
for every vertex `x : (C ⊗ D) _⦋0⦌`, the canonical left cone
`Δ[0] ⋆ ((productFinalBoundary C D)_{x/}) ⟶ E` induced by `F` is a limit diagram in `E`. -/
@[expose]
def IsPointwiseRightKanFromBoundary {C D E : SSet.{u}} (F : C ⊗ D ⟶ E) : Prop :=
  ∀ x : (C ⊗ D) _⦋0⦌,
    IsLimitDiagram
      (PointwiseKanExtension.coLinkEvaluation (productFinalBoundary C D).ι
        (SSet.yonedaEquiv.symm x) ≫ F)

private theorem yonedaEquiv_symm_eq_const {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv.symm x = (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]

/-- Initiality in a product of simplicial sets holds iff it holds in both factors. -/
private theorem isInitial_prod_iff {X Y : SSet.{u}} (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial (X ⊗ Y) (x, y) ↔
      LeanFormalizations.Quasicategories.IsInitial X x ∧
      LeanFormalizations.Quasicategories.IsInitial Y y := by
  change IsFinal (X ⊗ Y).op (SSet.opObjEquiv.symm (x, y)) ↔
    IsFinal X.op (SSet.opObjEquiv.symm x) ∧ IsFinal Y.op (SSet.opObjEquiv.symm y)
  rw [← isFinal_prod_iff (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm y)]
  let e := opProdIso X Y
  constructor
  · intro h n f hf
    have hf' : (f ≫ e.inv).app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n) =
        SSet.opObjEquiv.symm (x, y) := by
      change e.inv.app (op ⦋0⦌) (f.app (op ⦋0⦌) _) = _
      rw [hf]; rfl
    obtain ⟨g, hg⟩ := h n (f ≫ e.inv) hf'
    refine ⟨g ≫ e.hom, ?_⟩
    rw [← Category.assoc, hg, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro h n f hf
    have hf' : (f ≫ e.hom).app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n) =
        (SSet.opObjEquiv.symm x, SSet.opObjEquiv.symm y) := by
      change e.hom.app (op ⦋0⦌) (f.app (op ⦋0⦌) _) = _
      rw [hf]; rfl
    obtain ⟨g, hg⟩ := h n (f ≫ e.hom) hf'
    refine ⟨g ≫ e.inv, ?_⟩
    rw [← Category.assoc, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem mono_simplicialJoinInr (L Y : SSet.{u}) :
    Mono (simplicialJoinInr L Y) := by
  have hMonoC : Mono (DiagramDecomposition.concreteJoinInr (L := L) (Y := Y)) :=
    (NatTrans.mono_iff_mono_app _).2 fun ⟨⟨n⟩⟩ ↦ (CategoryTheory.mono_iff_injective _).2
      fun x y h ↦ eq_of_heq (DiagramDecomposition.CutFamily.Simplex.mk.inj h).2
  have hEq : simplicialJoinInr L Y =
      DiagramDecomposition.concreteJoinInr (L := L) (Y := Y) ≫
        (asIso (DiagramDecomposition.concreteJoinComparison L Y)).inv := by
    rw [Iso.eq_comp_inv]
    exact DiagramDecomposition.simplicialJoinInr_concreteJoinComparison
  rw [hEq]
  exact mono_comp _ _

/-- Every vertex of the relative comma `C₀_{c/}` is initial (in fact, `C₀_{c/}` fills all
positive-dimensional boundaries). -/
private theorem isInitial_relativeCoLink_finalObjects {C : SSet.{u}} (c : C _⦋0⦌)
    (u₀ : (PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory C).ι
      (SSet.yonedaEquiv.symm c)) _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial
      (PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory C).ι
        (SSet.yonedaEquiv.symm c)) u₀ := by
  rw [LeanFormalizations.Quasicategories.isInitial_iff_boundary]
  intro n f _
  -- Step 1: Extend the target projection `f ≫ coLinkProjection : ∂Δ[n + 1] ⟶ C₀` to `Δ[n + 1]`.
  let c₀Sub : (finalObjectsSubcategory C : SSet.{u}) _⦋0⦌ :=
    (PointwiseKanExtension.coLinkProjection (finalObjectsSubcategory C).ι
      (SSet.yonedaEquiv.symm c)).app (op ⦋0⦌) u₀
  have hc₀_fin : IsFinal C c₀Sub.1 := by
    have hmem := c₀Sub.2
    rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal] at hmem
    exact hmem
  obtain ⟨g₀', hg₀'⟩ := LeanFormalizations.Quasicategories.finalVertices_boundaryFilling
    ⟨c₀Sub.1, hc₀_fin⟩ (n + 1)
    (f ≫ PointwiseKanExtension.coLinkProjection (finalObjectsSubcategory C).ι
      (SSet.yonedaEquiv.symm c) ≫
      (SSet.Subcomplex.eqToIso (fullSubcategory_stronglyFinal C)).hom)
  let g₀ : (Δ[n + 1] : SSet.{u}) ⟶ (finalObjectsSubcategory C : SSet.{u}) :=
    g₀' ≫ (SSet.Subcomplex.eqToIso (fullSubcategory_stronglyFinal C)).inv
  have hg₀ : ∂Δ[n + 1].ι ≫ g₀ =
      f ≫ PointwiseKanExtension.coLinkProjection (finalObjectsSubcategory C).ι
        (SSet.yonedaEquiv.symm c) := by
    dsimp only [g₀]
    rw [← Category.assoc, hg₀', Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- Step 2: Glue `f' : Δ[0] ⋆ ∂Δ[n + 1] ⟶ C` and `g₀ ≫ C₀.ι : Δ[n + 1] ⟶ C` inside `Δ[0] ⋆ Δ[n + 1]`.
  let f' : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C :=
    (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm c) (∂Δ[n + 1] : SSet.{u})
      (f ≫ pullback.fst _ _)).val
  have hf'_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ≫ f' =
      SSet.yonedaEquiv.symm c :=
    (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm c) (∂Δ[n + 1] : SSet.{u})
      (f ≫ pullback.fst _ _)).property
  have hf'_inr : simplicialJoinInr (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ≫ f' =
      ∂Δ[n + 1].ι ≫ g₀ ≫ (finalObjectsSubcategory C).ι := by
    rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition,
      ← Category.assoc, ← hg₀, Category.assoc]
  -- Work inside `concreteJoin Δ[0] Δ[n + 1]` for clean simplexwise membership.
  let eA : DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ≅
      simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) :=
    (asIso (DiagramDecomposition.concreteJoinComparison (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}))).symm
  let eX : DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u}) ≅
      simplicialJoin (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u}) :=
    (asIso (DiagramDecomposition.concreteJoinComparison (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u}))).symm
  let aMap : DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶
      DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u}) :=
    eA.hom ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ∂Δ[n + 1].ι) ≫ eX.inv
  let bMap : (Δ[n + 1] : SSet.{u}) ⟶
      DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u}) :=
    DiagramDecomposition.concreteJoinInr
  have : Mono (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ∂Δ[n + 1].ι)) :=
    LeanFormalizations.Quasicategories.simplicialJoin_map_mono (𝟙 _) ∂Δ[n + 1].ι
  have : Mono aMap := by dsimp only [aMap]; infer_instance
  have : Mono (simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u})) :=
    mono_simplicialJoinInr _ _
  have hbMap_eq : bMap = simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u}) ≫ eX.inv := by
    dsimp only [bMap, eX]
    exact DiagramDecomposition.simplicialJoinInr_concreteJoinComparison.symm
  have : Mono bMap := by rw [hbMap_eq]; infer_instance
  have hcomm : DiagramDecomposition.concreteJoinInr ≫ aMap = ∂Δ[n + 1].ι ≫ bMap := by
    dsimp only [aMap]
    rw [hbMap_eq, ← Category.assoc,
      show DiagramDecomposition.concreteJoinInr ≫ eA.hom =
          simplicialJoinInr (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) from
        DiagramDecomposition.concreteJoinInr_comp_inv,
      ← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
  have hcomm_inl : DiagramDecomposition.concreteJoinInl ≫ aMap =
      DiagramDecomposition.concreteJoinInl := by
    dsimp only [aMap]
    rw [← Category.assoc,
      show DiagramDecomposition.concreteJoinInl ≫ eA.hom =
          simplicialJoinInl (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) from
        DiagramDecomposition.concreteJoinInl_comp_inv,
      ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    exact DiagramDecomposition.simplicialJoinInl_concreteJoinComparison
  have : Mono (DiagramDecomposition.concreteJoinInr ≫ aMap) := by
    rw [hcomm]; infer_instance
  let B : (DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u})).Subcomplex :=
    SSet.Subcomplex.range aMap ⊔ SSet.Subcomplex.range bMap
  have hinf : SSet.Subcomplex.range aMap ⊓ SSet.Subcomplex.range bMap =
      SSet.Subcomplex.range (DiagramDecomposition.concreteJoinInr ≫ aMap) := by
    ext ⟨⟨k⟩⟩ s
    change (s ∈ (SSet.Subcomplex.range aMap).obj (op ⦋k⦌) ∧
        s ∈ (SSet.Subcomplex.range bMap).obj (op ⦋k⦌)) ↔
      s ∈ (SSet.Subcomplex.range (DiagramDecomposition.concreteJoinInr ≫ aMap)).obj (op ⦋k⦌)
    simp only [Subfunctor.range_obj]
    constructor
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      rw [hcomm]
      have hx' : aMap.app (op ⦋k⦌) x = DiagramDecomposition.concreteJoinInr.app (op ⦋k⦌) y :=
        hx.trans hy.symm
      rcases x with ⟨sh, hsh, data⟩
      have hnat : aMap = DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u}))
          ∂Δ[n + 1].ι := by
        dsimp only [aMap, eA, eX]
        rw [Iso.symm_hom, Iso.symm_inv, asIso_hom, asIso_inv]
        have h := DiagramDecomposition.concreteJoinComparison_naturality (L := (Δ[0] : SSet.{u}))
          ∂Δ[n + 1].ι
        exact (IsIso.inv_comp_eq _).2 h
      have hsh_eq : aMap.app (op ⦋k⦌) ⟨sh, hsh, data⟩ =
          ⟨sh, hsh, ((DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u}))
            ∂Δ[n + 1].ι).app (op ⦋k⦌) ⟨sh, hsh, data⟩).data⟩ := by
        rw [hnat]
        rfl
      rw [hsh_eq] at hx'
      obtain ⟨hsh_r, hd⟩ := DiagramDecomposition.CutFamily.Simplex.mk.inj hx'
      subst hsh_r
      refine ⟨data, ?_⟩
      change bMap.app (op ⦋k⦌) (∂Δ[n + 1].ι.app (op ⦋k⦌) data) = s
      rw [← hy]
      have hd' := eq_of_heq hd
      subst hd'
      rfl
    · rintro ⟨z, hz⟩
      exact ⟨⟨DiagramDecomposition.concreteJoinInr.app (op ⦋k⦌) z, hz⟩,
        ⟨∂Δ[n + 1].ι.app (op ⦋k⦌) z, by
          have := congrArg (fun m ↦ m.app (op ⦋k⦌) z) hcomm
          exact this.symm.trans hz⟩⟩
  have hPush : IsPushout DiagramDecomposition.concreteJoinInr ∂Δ[n + 1].ι
      (B.lift aMap le_sup_left) (B.lift bMap le_sup_right) :=
    SSet.Subcomplex.isPushout_of_range_sup_inf ⟨hcomm⟩ rfl hinf
  have hdesc_comm : DiagramDecomposition.concreteJoinInr ≫ (eA.hom ≫ f') =
      ∂Δ[n + 1].ι ≫ (g₀ ≫ (finalObjectsSubcategory C).ι) := by
    rw [← Category.assoc,
      show DiagramDecomposition.concreteJoinInr ≫ eA.hom =
          simplicialJoinInr (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) from
        DiagramDecomposition.concreteJoinInr_comp_inv,
      hf'_inr, Category.assoc]
  let φ : (B : SSet.{u}) ⟶ C := hPush.desc (eA.hom ≫ f') (g₀ ≫ (finalObjectsSubcategory C).ι) hdesc_comm
  have hφ_left : B.lift aMap le_sup_left ≫ φ = eA.hom ≫ f' := hPush.inl_desc _ _ _
  have hφ_right : B.lift bMap le_sup_right ≫ φ = g₀ ≫ (finalObjectsSubcategory C).ι :=
    hPush.inr_desc _ _ _
  -- Step 3: Apply `extend_of_lastVertex_isFinal` to `B.ι` and `φ`.
  have h0 : ∀ v : (DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u})) _⦋0⦌,
      v ∈ (SSet.Subcomplex.range B.ι).obj (op ⦋0⦌) := by
    intro ⟨sh, hsh, data⟩
    have hvB : (⟨sh, hsh, data⟩ :
        (DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u})) _⦋0⦌) ∈
        B.obj (op ⦋0⦌) := by
      cases sh with
      | leftOnly k =>
        have hk : k = 0 := by simpa [DiagramDecompositionRetraction.Assembly.Shape.total] using hsh
        subst hk
        left
        refine ⟨DiagramDecomposition.concreteJoinInl.app (op ⦋0⦌) data, ?_⟩
        exact congrArg (fun m ↦ m.app (op ⦋0⦌) data) hcomm_inl
      | rightOnly k =>
        have hk : k = 0 := by simpa [DiagramDecompositionRetraction.Assembly.Shape.total] using hsh
        subst hk
        right
        exact ⟨data, rfl⟩
      | mixed p r =>
        change (p + 1) + (r + 1) = 1 at hsh
        omega
    exact ⟨⟨⟨sh, hsh, data⟩, hvB⟩, rfl⟩
  have hFin : ∀ (k : ℕ)
      (s : (DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u})) _⦋k + 1⦌),
      s ∉ (SSet.Subcomplex.range B.ι).obj (op ⦋k + 1⦌) →
      ∀ (a : (B : SSet.{u}) _⦋0⦌),
        B.ι.app (op ⦋0⦌) a =
          (DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u})).map
            (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1))).op s →
        IsFinal C (φ.app (op ⦋0⦌) a) := by
    intro k ⟨sh, hsh, data⟩ hs a ha
    have hsB : (⟨sh, hsh, data⟩ :
        (DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u})) _⦋k + 1⦌) ∉
        B.obj (op ⦋k + 1⦌) :=
      fun hmem ↦ hs ⟨⟨⟨sh, hsh, data⟩, hmem⟩, rfl⟩
    cases sh with
    | leftOnly m =>
      exfalso; apply hsB; left
      have hm : m = k + 1 := by simpa [DiagramDecompositionRetraction.Assembly.Shape.total] using hsh
      subst hm
      refine ⟨DiagramDecomposition.concreteJoinInl.app (op ⦋k + 1⦌) data, ?_⟩
      exact congrArg (fun m ↦ m.app (op ⦋k + 1⦌) data) hcomm_inl
    | rightOnly m =>
      exfalso; apply hsB; right
      have hm : m = k + 1 := by simpa [DiagramDecompositionRetraction.Assembly.Shape.total] using hsh
      subst hm
      exact ⟨data, rfl⟩
    | mixed p r =>
      have hpr : p + r = k := by
        change (p + 1) + (r + 1) = k + 1 + 1 at hsh
        omega
      subst hpr
      let vR : (Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
        (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋r⦌ (Fin.last r)).op data.2
      have hlast : (DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u})).map
          (SimplexCategory.const ⦋0⦌ ⦋p + r + 1⦌ (Fin.last (p + r + 1))).op ⟨.mixed p r, hsh, data⟩ =
          DiagramDecomposition.concreteJoinInr.app (op ⦋0⦌) vR := by
        have hcomp : SimplexCategory.const ⦋0⦌ ⦋p + r + 1⦌ (Fin.last (p + r + 1)) =
            SimplexCategory.const ⦋0⦌ ⦋r⦌ (Fin.last r) ≫
              AugmentedSimplexCategory.inr' ⦋p⦌ ⦋r⦌ := by
          ext i; fin_cases i
          change (Fin.last (p + r + 1)).val =
            ((AugmentedSimplexCategory.inr' ⦋p⦌ ⦋r⦌).toOrderHom (Fin.last r)).val
          rw [AugmentedSimplexCategory.inr'_eval]
          simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_last]; omega
        have hmap : (DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u})).map
            (SimplexCategory.const ⦋0⦌ ⦋p + r + 1⦌ (Fin.last (p + r + 1))).op ⟨.mixed p r, hsh, data⟩ =
            (DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u})).map
              (SimplexCategory.const ⦋0⦌ ⦋r⦌ (Fin.last r)).op
              ((DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u})).map
                (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋r⦌).op ⟨.mixed p r, hsh, data⟩) := by
          rw [hcomp, op_comp, Functor.map_comp]; rfl
        rw [hmap]
        have hrest : (DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u})).map
            (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋r⦌).op ⟨.mixed p r, hsh, data⟩ =
            DiagramDecomposition.concreteJoinInr.app (op ⦋r⦌) data.2 :=
          DiagramDecomposition.app_mixed_restrict_inr
            (𝟙 (DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u})))
            data.1 data.2 hsh
        rw [hrest]
        exact (congrArg (fun m ↦ m data.2)
          (DiagramDecomposition.concreteJoinInr.naturality
            (SimplexCategory.const ⦋0⦌ ⦋r⦌ (Fin.last r)).op)).symm
      have ha_eq : a = (B.lift bMap le_sup_right).app (op ⦋0⦌) vR := by
        apply Subtype.ext
        exact ha.trans hlast
      rw [ha_eq]
      have hφv : φ.app (op ⦋0⦌) ((B.lift bMap le_sup_right).app (op ⦋0⦌) vR) =
          (g₀ ≫ (finalObjectsSubcategory C).ι).app (op ⦋0⦌) vR :=
        congrArg (fun m ↦ m.app (op ⦋0⦌) vR) hφ_right
      rw [hφv]
      have hmem := (g₀.app (op ⦋0⦌) vR).2
      rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal] at hmem
      exact hmem
  obtain ⟨ψ, hψ⟩ := extend_of_lastVertex_isFinal B.ι φ h0 hFin
  -- Step 4: Uncurry `eX.inv ≫ ψ : Δ[0] ⋆ Δ[n + 1] ⟶ C` and lift into the pullback `U₀`.
  let G : simplicialJoin (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u}) ⟶ C := eX.inv ≫ ψ
  have hG_a : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ∂Δ[n + 1].ι) ≫ G = f' := by
    dsimp only [G]
    have h1 : aMap ≫ ψ = eA.hom ≫ f' := by
      have := congrArg (B.lift aMap le_sup_left ≫ ·) hψ
      rw [← Category.assoc, SSet.Subcomplex.lift_ι] at this
      exact this.trans hφ_left
    have h2 : eA.hom ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ∂Δ[n + 1].ι) ≫
        eX.inv ≫ ψ = eA.hom ≫ f' := by
      simpa only [aMap, Category.assoc] using h1
    exact (cancel_epi eA.hom).1 h2
  have hG_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u}) ≫ G =
      SSet.yonedaEquiv.symm c := by
    have h := congrArg (simplicialJoinInl (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ≫ ·) hG_a
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, hf'_inl] at h
    exact h
  have hG_inr : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u}) ≫ G =
      g₀ ≫ (finalObjectsSubcategory C).ι := by
    dsimp only [G]
    rw [← Category.assoc, ← hbMap_eq]
    have := congrArg (B.lift bMap le_sup_right ≫ ·) hψ
    rw [← Category.assoc, SSet.Subcomplex.lift_ι] at this
    exact this.trans hφ_right
  let gU : (Δ[n + 1] : SSet.{u}) ⟶ simplicialUndercategory (SSet.yonedaEquiv.symm c) :=
    (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm c) (Δ[n + 1] : SSet.{u})).symm ⟨G, hG_inl⟩
  have hgU_proj : gU ≫ simplicialUndercategoryProjection (SSet.yonedaEquiv.symm c) =
      g₀ ≫ (finalObjectsSubcategory C).ι := by
    rw [simplicialUndercategoryProjection_homEquiv]
    change simplicialJoinInr _ _ ≫
      ((simplicialUndercategoryHomEquiv _ _).toFun ((simplicialUndercategoryHomEquiv _ _).invFun ⟨G, hG_inl⟩)).val = _
    rw [Equiv.toFun_as_coe, Equiv.invFun_as_coe, Equiv.apply_symm_apply]
    exact hG_inr
  let g : (Δ[n + 1] : SSet.{u}) ⟶
      PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory C).ι (SSet.yonedaEquiv.symm c) :=
    pullback.lift gU g₀ hgU_proj
  refine ⟨g, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    apply (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm c) (∂Δ[n + 1] : SSet.{u})).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    change simplicialJoinBifunctor.map (𝟙 _ ×ₘ ∂Δ[n + 1].ι) ≫
      ((simplicialUndercategoryHomEquiv _ _) ((simplicialUndercategoryHomEquiv _ _).symm ⟨G, hG_inl⟩)).val = f'
    rw [Equiv.apply_symm_apply]
    exact hG_a
  · rw [Category.assoc, pullback.lift_snd]
    exact hg₀

/-- The point undercategory of a product decomposes as the product of the point undercategories:
`(C ⊗ D)_{x/} ≅ C_{(fst x)/} ⊗ D_{(snd x)/}`. -/
private def simplicialUndercategoryProdIso {C D : SSet.{u}} (x : (C ⊗ D) _⦋0⦌) :
    simplicialUndercategory (SSet.yonedaEquiv.symm x) ≅
      simplicialUndercategory (SSet.yonedaEquiv.symm ((fst C D).app (op ⦋0⦌) x)) ⊗
        simplicialUndercategory (SSet.yonedaEquiv.symm ((snd C D).app (op ⦋0⦌) x)) := by
  let c : C _⦋0⦌ := (fst C D).app (op ⦋0⦌) x
  let d : D _⦋0⦌ := (snd C D).app (op ⦋0⦌) x
  have hc : SSet.yonedaEquiv.symm x ≫ fst C D = SSet.yonedaEquiv.symm c := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hd : SSet.yonedaEquiv.symm x ≫ snd C D = SSet.yonedaEquiv.symm d := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let homL := simplicialUndercategoryChange (SSet.yonedaEquiv.symm x)
    (𝟙 (Δ[0] : SSet.{u})) (fst C D) (by rw [Category.id_comp, hc])
  let homR := simplicialUndercategoryChange (SSet.yonedaEquiv.symm x)
    (𝟙 (Δ[0] : SSet.{u})) (snd C D) (by rw [Category.id_comp, hd])
  let invMap : simplicialUndercategory (SSet.yonedaEquiv.symm c) ⊗
      simplicialUndercategory (SSet.yonedaEquiv.symm d) ⟶
      simplicialUndercategory (SSet.yonedaEquiv.symm x) :=
    (simplicialUndercategoryHomEquiv _ _).symm
      ⟨lift
        ((simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm c) _ (fst _ _)).val)
        ((simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm d) _ (snd _ _)).val), by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst,
            (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm c) _ (fst _ _)).property, hc]
        · rw [Category.assoc, lift_snd,
            (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm d) _ (snd _ _)).property, hd]⟩
  refine
    { hom := lift homL homR
      inv := invMap
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (simplicialUndercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    dsimp only [invMap]
    rw [Equiv.apply_symm_apply]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← simplicialUndercategoryHomEquiv_naturality, lift_fst]
      have h := simplicialUndercategoryHomEquiv_change
        (SSet.yonedaEquiv.symm x) (𝟙 (Δ[0] : SSet.{u})) (fst C D)
        (by rw [Category.id_comp, hc]) (𝟙 _)
      simpa only [homL, Category.id_comp, ← prod_id, CategoryTheory.Functor.map_id] using h
    · rw [Category.assoc, lift_snd, ← simplicialUndercategoryHomEquiv_naturality, lift_snd]
      have h := simplicialUndercategoryHomEquiv_change
        (SSet.yonedaEquiv.symm x) (𝟙 (Δ[0] : SSet.{u})) (snd C D)
        (by rw [Category.id_comp, hd]) (𝟙 _)
      simpa only [homR, Category.id_comp, ← prod_id, CategoryTheory.Functor.map_id] using h
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      apply (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm c) _).injective
      apply Subtype.ext
      have h := simplicialUndercategoryHomEquiv_change
        (SSet.yonedaEquiv.symm x) (𝟙 (Δ[0] : SSet.{u})) (fst C D)
        (by rw [Category.id_comp, hc]) invMap
      rw [show invMap ≫ homL = invMap ≫ simplicialUndercategoryChange _ _ _ _ from rfl, h]
      simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
      dsimp only [invMap]
      rw [Equiv.apply_symm_apply, lift_fst]
    · rw [Category.assoc, lift_snd, Category.id_comp]
      apply (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm d) _).injective
      apply Subtype.ext
      have h := simplicialUndercategoryHomEquiv_change
        (SSet.yonedaEquiv.symm x) (𝟙 (Δ[0] : SSet.{u})) (snd C D)
        (by rw [Category.id_comp, hd]) invMap
      rw [show invMap ≫ homR = invMap ≫ simplicialUndercategoryChange _ _ _ _ from rfl, h]
      simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
      dsimp only [invMap]
      rw [Equiv.apply_symm_apply, lift_snd]

private theorem simplicialUndercategoryProdIso_hom_proj {C D : SSet.{u}} (x : (C ⊗ D) _⦋0⦌) :
    (simplicialUndercategoryProdIso x).hom ≫
        (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm ((fst C D).app (op ⦋0⦌) x)) ⊗ₘ
          simplicialUndercategoryProjection (SSet.yonedaEquiv.symm ((snd C D).app (op ⦋0⦌) x))) =
      simplicialUndercategoryProjection (SSet.yonedaEquiv.symm x) := by
  have hc : SSet.yonedaEquiv.symm x ≫ fst C D =
      SSet.yonedaEquiv.symm ((fst C D).app (op ⦋0⦌) x) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hd : SSet.yonedaEquiv.symm x ≫ snd C D =
      SSet.yonedaEquiv.symm ((snd C D).app (op ⦋0⦌) x) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [simplicialUndercategoryProdIso]
    rw [Category.assoc, tensorHom_fst, lift_fst_assoc, simplicialUndercategoryProjection_homEquiv]
    have h := simplicialUndercategoryHomEquiv_change
      (SSet.yonedaEquiv.symm x) (𝟙 (Δ[0] : SSet.{u})) (fst C D)
      (by rw [Category.id_comp, hc]) (𝟙 _)
    rw [Category.id_comp] at h
    rw [h]
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← Category.assoc, ← simplicialUndercategoryProjection_homEquiv, Category.id_comp]
  · dsimp only [simplicialUndercategoryProdIso]
    rw [Category.assoc, tensorHom_snd, lift_snd_assoc, simplicialUndercategoryProjection_homEquiv]
    have h := simplicialUndercategoryHomEquiv_change
      (SSet.yonedaEquiv.symm x) (𝟙 (Δ[0] : SSet.{u})) (snd C D)
      (by rw [Category.id_comp, hd]) (𝟙 _)
    rw [Category.id_comp] at h
    rw [h]
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← Category.assoc, ← simplicialUndercategoryProjection_homEquiv, Category.id_comp]

private theorem simplicialUndercategoryProdIso_inv_homEquiv {C D T : SSet.{u}}
    (x : (C ⊗ D) _⦋0⦌)
    (g₁ : T ⟶ simplicialUndercategory (SSet.yonedaEquiv.symm ((fst C D).app (op ⦋0⦌) x)))
    (g₂ : T ⟶ simplicialUndercategory (SSet.yonedaEquiv.symm ((snd C D).app (op ⦋0⦌) x))) :
    (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm x) T
      (lift g₁ g₂ ≫ (simplicialUndercategoryProdIso x).inv)).val =
      lift
        (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm ((fst C D).app (op ⦋0⦌) x)) T g₁).val
        (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm ((snd C D).app (op ⦋0⦌) x)) T g₂).val := by
  rw [simplicialUndercategoryHomEquiv_naturality]
  dsimp only [simplicialUndercategoryProdIso]
  rw [Equiv.apply_symm_apply]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, lift_fst, ← simplicialUndercategoryHomEquiv_naturality, lift_fst]
  · rw [Category.assoc, lift_snd, lift_snd, ← simplicialUndercategoryHomEquiv_naturality, lift_snd]

/-- The pushout subcomplex `(C₀_{c/} ⊗ D_{d/}) ⊔_{C₀_{c/} ⊗ D₀_{d/}} (C_{c/} ⊗ D₀_{d/})` inside
`C_{c/} ⊗ D_{d/}`. -/
private abbrev boundaryCoLinkSubcomplex {C D : SSet.{u}} (c : C _⦋0⦌) (d : D _⦋0⦌) :
    (simplicialUndercategory (SSet.yonedaEquiv.symm c) ⊗
      simplicialUndercategory (SSet.yonedaEquiv.symm d)).Subcomplex :=
  SSet.Subcomplex.range
    ((pullback.fst (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm c))
        (finalObjectsSubcategory C).ι) ⊗ₘ
      𝟙 (simplicialUndercategory (SSet.yonedaEquiv.symm d))) ⊔
  SSet.Subcomplex.range
    (𝟙 (simplicialUndercategory (SSet.yonedaEquiv.symm c)) ⊗ₘ
      (pullback.fst (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm d))
        (finalObjectsSubcategory D).ι))

private theorem isPushout_boundaryCoLinkSubcomplex {C D : SSet.{u}} (c : C _⦋0⦌) (d : D _⦋0⦌) :
    let U := simplicialUndercategory (SSet.yonedaEquiv.symm c)
    let V := simplicialUndercategory (SSet.yonedaEquiv.symm d)
    let U₀ := PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory C).ι (SSet.yonedaEquiv.symm c)
    let V₀ := PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory D).ι (SSet.yonedaEquiv.symm d)
    let iU : U₀ ⟶ U := pullback.fst _ _
    let iV : V₀ ⟶ V := pullback.fst _ _
    let Q := boundaryCoLinkSubcomplex c d
    IsPushout (𝟙 U₀ ⊗ₘ iV) (iU ⊗ₘ 𝟙 V₀)
      (Q.lift (iU ⊗ₘ 𝟙 V) le_sup_left)
      (Q.lift (𝟙 U ⊗ₘ iV) le_sup_right) := by
  intro U V U₀ V₀ iU iV Q
  have : Mono iU := inferInstance
  have : Mono iV := inferInstance
  have : Mono (iU ⊗ₘ 𝟙 V) := mono_tensorHom iU (𝟙 V)
  have : Mono (𝟙 U ⊗ₘ iV) := mono_tensorHom (𝟙 U) iV
  have hcomp : (𝟙 U₀ ⊗ₘ iV) ≫ (iU ⊗ₘ 𝟙 V) = iU ⊗ₘ iV := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
  have hcomm : (𝟙 U₀ ⊗ₘ iV) ≫ (iU ⊗ₘ 𝟙 V) = (iU ⊗ₘ 𝟙 V₀) ≫ (𝟙 U ⊗ₘ iV) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
  have : Mono ((𝟙 U₀ ⊗ₘ iV) ≫ (iU ⊗ₘ 𝟙 V)) := by
    rw [hcomp]; exact mono_tensorHom iU iV
  have hinf : SSet.Subcomplex.range (iU ⊗ₘ 𝟙 V) ⊓ SSet.Subcomplex.range (𝟙 U ⊗ₘ iV) =
      SSet.Subcomplex.range ((𝟙 U₀ ⊗ₘ iV) ≫ (iU ⊗ₘ 𝟙 V)) := by
    rw [hcomp]
    ext d' ⟨uz, vz⟩
    change ((uz, vz) ∈ (SSet.Subcomplex.range (iU ⊗ₘ 𝟙 V)).obj d' ∧
        (uz, vz) ∈ (SSet.Subcomplex.range (𝟙 U ⊗ₘ iV)).obj d') ↔
      (uz, vz) ∈ (SSet.Subcomplex.range (iU ⊗ₘ iV)).obj d'
    simp only [Subfunctor.range_obj]
    constructor
    · rintro ⟨⟨⟨u₀, v₁⟩, h1⟩, ⟨⟨u₁, v₀⟩, h2⟩⟩
      change (iU.app d' u₀, v₁) = (uz, vz) at h1
      change (u₁, iV.app d' v₀) = (uz, vz) at h2
      have h1' : iU.app d' u₀ = uz := congrArg Prod.fst h1
      have h2' : iV.app d' v₀ = vz := congrArg Prod.snd h2
      refine ⟨(u₀, v₀), ?_⟩
      change (iU.app d' u₀, iV.app d' v₀) = (uz, vz)
      exact Prod.ext h1' h2'
    · rintro ⟨⟨u₀, v₀⟩, h⟩
      refine ⟨⟨(u₀, iV.app d' v₀), h⟩, ⟨(iU.app d' u₀, v₀), h⟩⟩
  exact SSet.Subcomplex.isPushout_of_range_sup_inf ⟨hcomm⟩ rfl hinf

/-- The pushout subcomplex `(C₀_{c/} ⊗ D_{d/}) ⊔_{C₀_{c/} ⊗ D₀_{d/}} (C_{c/} ⊗ D₀_{d/})`
is isomorphic to the relative comma `relativeCoLink (productFinalBoundary C D).ι x`. -/
private def boundaryCoLinkIso {C D : SSet.{u}} (x : (C ⊗ D) _⦋0⦌) :
    (boundaryCoLinkSubcomplex ((fst C D).app (op ⦋0⦌) x) ((snd C D).app (op ⦋0⦌) x) : SSet.{u}) ≅
      PointwiseKanExtension.relativeCoLink (productFinalBoundary C D).ι
        (SSet.yonedaEquiv.symm x) := by
  let c : C _⦋0⦌ := (fst C D).app (op ⦋0⦌) x
  let d : D _⦋0⦌ := (snd C D).app (op ⦋0⦌) x
  let U := simplicialUndercategory (SSet.yonedaEquiv.symm c)
  let V := simplicialUndercategory (SSet.yonedaEquiv.symm d)
  let pU : U ⟶ C := simplicialUndercategoryProjection (SSet.yonedaEquiv.symm c)
  let pV : V ⟶ D := simplicialUndercategoryProjection (SSet.yonedaEquiv.symm d)
  let pCD := simplicialUndercategoryProjection (SSet.yonedaEquiv.symm x)
  let U₀ := PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory C).ι (SSet.yonedaEquiv.symm c)
  let V₀ := PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory D).ι (SSet.yonedaEquiv.symm d)
  let iU : U₀ ⟶ U := pullback.fst _ _
  let iV : V₀ ⟶ V := pullback.fst _ _
  let Q := boundaryCoLinkSubcomplex c d
  let e := simplicialUndercategoryProdIso x
  have hQ_mem : ∀ (d' : SimplexCategoryᵒᵖ) (z : (U ⊗ V).obj d'),
      z ∈ Q.obj d' ↔ (pU ⊗ₘ pV).app d' z ∈ (productFinalBoundary C D).obj d' := by
    intro d' ⟨u, v⟩
    change (u, v) ∈ (SSet.Subcomplex.range (iU ⊗ₘ 𝟙 V)).obj d' ∨
        (u, v) ∈ (SSet.Subcomplex.range (𝟙 U ⊗ₘ iV)).obj d' ↔
      (pU.app d' u, pV.app d' v) ∈
        (SSet.Subcomplex.range ((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D)).obj d' ∨
      (pU.app d' u, pV.app d' v) ∈
        (SSet.Subcomplex.range (𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι)).obj d'
    simp only [Subfunctor.range_obj]
    constructor
    · rintro (⟨⟨u₀, v₁⟩, h⟩ | ⟨⟨u₁, v₀⟩, h⟩)
      · left
        have hu : iU.app d' u₀ = u := congrArg Prod.fst h
        refine ⟨((pullback.snd pU (finalObjectsSubcategory C).ι).app d' u₀, pV.app d' v),
          Prod.ext ?_ rfl⟩
        have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := pU) (g := (finalObjectsSubcategory C).ι)) d') u₀
        change (finalObjectsSubcategory C).ι.app d' _ = pU.app d' u
        rw [← hu]
        exact hcond.symm
      · right
        have hv : iV.app d' v₀ = v := congrArg Prod.snd h
        refine ⟨(pU.app d' u, (pullback.snd pV (finalObjectsSubcategory D).ι).app d' v₀),
          Prod.ext rfl ?_⟩
        have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := pV) (g := (finalObjectsSubcategory D).ι)) d') v₀
        change (finalObjectsSubcategory D).ι.app d' _ = pV.app d' v
        rw [← hv]
        exact hcond.symm
    · rintro (⟨⟨c₀, d₁⟩, h⟩ | ⟨⟨c₁, d₀⟩, h⟩)
      · left
        have hc : (finalObjectsSubcategory C).ι.app d' c₀ = pU.app d' u := congrArg Prod.fst h
        have hpu_mem : pU.app d' u ∈ (finalObjectsSubcategory C).obj d' := by
          rw [← hc]; exact c₀.2
        let uMap : (stdSimplex.obj (unop d') : SSet.{u}) ⟶ U := SSet.yonedaEquiv.symm u
        let cMap : (stdSimplex.obj (unop d') : SSet.{u}) ⟶ (finalObjectsSubcategory C : SSet.{u}) :=
          SSet.yonedaEquiv.symm ⟨pU.app d' u, hpu_mem⟩
        have huc : uMap ≫ pU = cMap ≫ (finalObjectsSubcategory C).ι := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
          rfl
        let u₀ : U₀.obj d' := SSet.yonedaEquiv (pullback.lift uMap cMap huc)
        refine ⟨(u₀, v), Prod.ext ?_ rfl⟩
        change iU.app d' u₀ = u
        have hi : iU.app d' u₀ = SSet.yonedaEquiv (pullback.lift uMap cMap huc ≫ iU) :=
          (SSet.yonedaEquiv_comp _ _).symm
        rw [hi, pullback.lift_fst, Equiv.apply_symm_apply]
      · right
        have hd : (finalObjectsSubcategory D).ι.app d' d₀ = pV.app d' v := congrArg Prod.snd h
        have hpv_mem : pV.app d' v ∈ (finalObjectsSubcategory D).obj d' := by
          rw [← hd]; exact d₀.2
        let vMap : (stdSimplex.obj (unop d') : SSet.{u}) ⟶ V := SSet.yonedaEquiv.symm v
        let dMap : (stdSimplex.obj (unop d') : SSet.{u}) ⟶ (finalObjectsSubcategory D : SSet.{u}) :=
          SSet.yonedaEquiv.symm ⟨pV.app d' v, hpv_mem⟩
        have hvd : vMap ≫ pV = dMap ≫ (finalObjectsSubcategory D).ι := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
          rfl
        let v₀ : V₀.obj d' := SSet.yonedaEquiv (pullback.lift vMap dMap hvd)
        refine ⟨(u, v₀), Prod.ext rfl ?_⟩
        change iV.app d' v₀ = v
        have hi : iV.app d' v₀ = SSet.yonedaEquiv (pullback.lift vMap dMap hvd ≫ iV) :=
          (SSet.yonedaEquiv_comp _ _).symm
        rw [hi, pullback.lift_fst, Equiv.apply_symm_apply]
  have he_proj_inv : e.inv ≫ pCD = pU ⊗ₘ pV := by
    rw [Iso.inv_comp_eq]
    exact (simplicialUndercategoryProdIso_hom_proj x).symm
  let toBdry : (Q : SSet.{u}) ⟶ (productFinalBoundary C D : SSet.{u}) :=
    (productFinalBoundary C D).lift (Q.ι ≫ (pU ⊗ₘ pV)) (by
      rintro d' _ ⟨z, rfl⟩
      exact (hQ_mem d' z.1).1 z.2)
  have hHomCond : (Q.ι ≫ e.inv) ≫ pCD = toBdry ≫ (productFinalBoundary C D).ι := by
    rw [Category.assoc, he_proj_inv]
    exact (SSet.Subcomplex.lift_ι _ _).symm
  let homMap : (Q : SSet.{u}) ⟶ PointwiseKanExtension.relativeCoLink (productFinalBoundary C D).ι
      (SSet.yonedaEquiv.symm x) :=
    pullback.lift (Q.ι ≫ e.inv) toBdry hHomCond
  let invMap : PointwiseKanExtension.relativeCoLink (productFinalBoundary C D).ι
      (SSet.yonedaEquiv.symm x) ⟶ (Q : SSet.{u}) :=
    Q.lift (pullback.fst pCD (productFinalBoundary C D).ι ≫ e.hom) (by
      rintro d' _ ⟨z, rfl⟩
      rw [hQ_mem d']
      have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := pCD) (g := (productFinalBoundary C D).ι)) d') z
      have hproj := ConcreteCategory.congr_hom (NatTrans.congr_app
        (simplicialUndercategoryProdIso_hom_proj x) d')
        ((pullback.fst pCD (productFinalBoundary C D).ι).app d' z)
      have h1 : (pU ⊗ₘ pV).app d' ((pullback.fst pCD (productFinalBoundary C D).ι ≫ e.hom).app d' z) =
          pCD.app d' ((pullback.fst pCD (productFinalBoundary C D).ι).app d' z) := hproj
      rw [h1]
      change (pCD.app d' ((pullback.fst pCD (productFinalBoundary C D).ι).app d' z)) ∈ _
      rw [show pCD.app d' ((pullback.fst pCD (productFinalBoundary C D).ι).app d' z) =
          (productFinalBoundary C D).ι.app d' ((pullback.snd pCD (productFinalBoundary C D).ι).app d' z)
          from hcond]
      exact ((pullback.snd pCD (productFinalBoundary C D).ι).app d' z).2)
  have hinv_ι : invMap ≫ Q.ι = pullback.fst pCD (productFinalBoundary C D).ι ≫ e.hom :=
    SSet.Subcomplex.lift_ι _ _
  have htoBdry_ι : toBdry ≫ (productFinalBoundary C D).ι = Q.ι ≫ (pU ⊗ₘ pV) :=
    SSet.Subcomplex.lift_ι _ _
  refine
    { hom := homMap
      inv := invMap
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_mono Q.ι).1
    rw [Category.assoc, hinv_ι, ← Category.assoc]
    dsimp only [homMap]
    rw [pullback.lift_fst, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  · apply pullback.hom_ext
    · rw [Category.assoc]
      dsimp only [homMap]
      rw [pullback.lift_fst, ← Category.assoc, hinv_ι,
        Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · apply (cancel_mono (productFinalBoundary C D).ι).1
      rw [Category.assoc, Category.assoc]
      dsimp only [homMap]
      rw [pullback.lift_snd_assoc, htoBdry_ι, ← Category.assoc, hinv_ι, Category.assoc,
        simplicialUndercategoryProdIso_hom_proj x, pullback.condition, Category.id_comp]

private theorem isLeftCofinal_of_isInitial {W : SSet.{u}} {w : W _⦋0⦌}
    (hw : LeanFormalizations.Quasicategories.IsInitial W w) :
    IsLeftCofinal (SSet.const w : (Δ[0] : SSet.{u}) ⟶ W) := by
  rw [← yonedaEquiv_symm_eq_const w, isLeftCofinal_iff_isCofinal_opFunctor]
  have h1 : IsLeftAnodyne (SSet.yonedaEquiv.symm w) :=
    (isLeftAnodyne_iff_leftAnodyneExtensions (SSet.yonedaEquiv.symm w)).2
      (by simpa [yonedaEquiv_symm_eq_const w] using hw.leftAnodyneExtensions_point)
  exact isCofinal_of_isRightAnodyne ((isLeftAnodyne_iff_op_isRightAnodyne _).1 h1)

private theorem isLeftCofinal_δ1 :
    IsLeftCofinal (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rw [isLeftCofinal_iff_isCofinal_opFunctor]
  have h0 : (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2)) ≫
      (stdSimplex.opIso.{u} ⦋1⦌).hom =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) := by
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    apply SSet.yonedaEquiv.injective
    rw [LeanFormalizations.Quasicategories.yonedaEquiv_map_op, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]
    apply SSet.opObjEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply stdSimplex.ext
    intro i
    rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
    fin_cases i
    decide
  have hRA : IsRightAnodyne ((stdSimplex.opIso.{u} ⦋0⦌).inv ≫
      opFunctor.map (stdSimplex.δ (1 : Fin 2)) ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom) := by
    rw [h0]
    exact isRightAnodyne_const_stdSimplex_last 1
  have hCof := isCofinal_of_isRightAnodyne hRA
  have h2 : IsCofinal (((stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2))) ≫
      (stdSimplex.opIso.{u} ⦋1⦌).hom) := by
    simpa only [Category.assoc] using hCof
  have h3 := IsCofinal.comp h2 (isCofinal_of_isIso (stdSimplex.opIso.{u} ⦋1⦌).inv)
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h3
  exact (isCofinal_comp_iff (isCofinal_of_isIso (stdSimplex.opIso.{u} ⦋0⦌).inv) _).1 h3

private theorem isLeftCofinal_comp_iff {K K' K'' : SSet.{u}} {f : K ⟶ K'} (hf : IsLeftCofinal f)
    (g : K' ⟶ K'') : IsLeftCofinal (f ≫ g) ↔ IsLeftCofinal g := by
  rw [isLeftCofinal_iff_isCofinal_opFunctor, isLeftCofinal_iff_isCofinal_opFunctor,
    Functor.map_comp]
  exact isCofinal_comp_iff ((isLeftCofinal_iff_isCofinal_opFunctor f).1 hf) (opFunctor.map g)

private theorem isLeftCofinal_of_isPushout_of_isLeftCofinal
    {A A' A'' PA B B' B'' PB : SSet.{u}}
    {u : A ⟶ A'} {a : A ⟶ A''} {lA : A' ⟶ PA} {rA : A'' ⟶ PA} (hA : IsPushout u a lA rA) [Mono u]
    {v : B ⟶ B'} {b : B ⟶ B''} {lB : B' ⟶ PB} {rB : B'' ⟶ PB} (hB : IsPushout v b lB rB) [Mono v]
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (φ : PA ⟶ PB)
    (hu : u ≫ f' = f ≫ v) (ha : a ≫ f'' = f ≫ b)
    (hl : lA ≫ φ = f' ≫ lB) (hr : rA ≫ φ = f'' ≫ rB)
    (hf : IsLeftCofinal f) (hf' : IsLeftCofinal f') (hf'' : IsLeftCofinal f'') :
    IsLeftCofinal φ := by
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  rw [isLeftCofinal_iff_isCofinal_opFunctor] at hf hf' hf'' ⊢
  have : Mono (opFunctor.map u) := inferInstance
  have : Mono (opFunctor.map v) := inferInstance
  exact isCofinal_of_isPushout_of_isCofinal (hA.map opFunctor) (hB.map opFunctor)
    (opFunctor.map φ)
    (by rw [← Functor.map_comp, ← Functor.map_comp, hu])
    (by rw [← Functor.map_comp, ← Functor.map_comp, ha])
    (by rw [← Functor.map_comp, ← Functor.map_comp, hl])
    (by rw [← Functor.map_comp, ← Functor.map_comp, hr])
    hf hf' hf''

private theorem isInitial_eqToHom_idVertex {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial
      (simplicialUndercategory (SSet.yonedaEquiv.symm x))
      (eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
        (yonedaEquiv_symm_eq_const x).symm) (simplicialUndercategoryIdVertex x)) := by
  have h : ∀ (p q : (Δ[0] : SSet.{u}) ⟶ X) (hpq : p = q)
      (v : (simplicialUndercategory p) _⦋0⦌),
      LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory p) v →
      LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory q)
        (eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌) hpq) v) := by
    rintro p _ rfl v hv; exact hv
  exact h _ _ (yonedaEquiv_symm_eq_const x).symm _ (isInitial_simplicialUndercategoryIdVertex x)

/-- Given `u : Δ[1] ⟶ C` with `u(0) = c`, `u(1) ∈ C₀` and `v : Δ[1] ⟶ D` with `v(0) = d`,
`v(1) ∈ D₀`, constructs the canonical left-cofinal map
`w : Λ[2, 2] ⟶ relativeCoLink (productFinalBoundary C D).ι (c, d)` whose induced left cone
recovers `horn22LeftConeIsoSquare.hom ≫ (u ⊗ₘ v)`. -/
private theorem exists_leftCofinal_horn22_to_boundaryCoLink {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D)
    (hu : IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hv : IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    let x : (C ⊗ D) _⦋0⦌ := (u ⊗ₘ v).app (op ⦋0⦌) (squareShapeVertex 0 0)
    ∃ w : (horn 2 (2 : Fin 3) : SSet.{u}) ⟶
        PointwiseKanExtension.relativeCoLink (productFinalBoundary C D).ι
          (SSet.yonedaEquiv.symm x),
      IsLeftCofinal w ∧
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ w) ≫
          PointwiseKanExtension.coLinkEvaluation (productFinalBoundary C D).ι
            (SSet.yonedaEquiv.symm x) =
        horn22LeftConeIsoSquare.hom ≫ (u ⊗ₘ v) := by
  intro x
  let c : C _⦋0⦌ := (fst C D).app (op ⦋0⦌) x
  let d : D _⦋0⦌ := (snd C D).app (op ⦋0⦌) x
  let U := simplicialUndercategory (SSet.yonedaEquiv.symm c)
  let V := simplicialUndercategory (SSet.yonedaEquiv.symm d)
  let U₀ := PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory C).ι (SSet.yonedaEquiv.symm c)
  let V₀ := PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory D).ι (SSet.yonedaEquiv.symm d)
  let iU : U₀ ⟶ U := pullback.fst _ _
  let iV : V₀ ⟶ V := pullback.fst _ _
  let Q := boundaryCoLinkSubcomplex c d
  let eBdry := boundaryCoLinkIso x
  have hδ1_00 : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
    rw [simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
  have hδ0_00 : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := by
    rw [simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
  have hδ0_app : ∀ {X : SSet.{u}} (r : (Δ[1] : SSet.{u}) ⟶ X),
      stdSimplex.δ (0 : Fin 2) ≫ r = SSet.yonedaEquiv.symm (r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    intro X r; apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    congr 1; apply stdSimplex.obj₀Equiv.injective; rfl
  have hδ1_app : ∀ {X : SSet.{u}} (r : (Δ[1] : SSet.{u}) ⟶ X),
      stdSimplex.δ (1 : Fin 2) ≫ r = SSet.yonedaEquiv.symm (r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    intro X r; apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    congr 1; apply stdSimplex.obj₀Equiv.injective; rfl
  -- Vertices `u₀_pt : Δ[0] ⟶ U₀`, `v₀_pt : Δ[0] ⟶ V₀`.
  have hc_eq : u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = c := rfl
  have hd_eq : v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = d := rfl
  have hu_inl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ ((simplicialJoinStdIso 0 0).hom ≫ u) =
      SSet.yonedaEquiv.symm c := by
    rw [← Category.assoc, hδ1_00, hδ1_app, hc_eq]
  let uU_pt : (Δ[0] : SSet.{u}) ⟶ U :=
    (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm c) Δ[0]).symm
      ⟨(simplicialJoinStdIso 0 0).hom ≫ u, hu_inl⟩
  have hu1_mem : u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) ∈
      (finalObjectsSubcategory C).obj (op ⦋0⦌) := by
    rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal]; exact hu
  have huU_proj : uU_pt ≫ simplicialUndercategoryProjection (SSet.yonedaEquiv.symm c) =
      SSet.yonedaEquiv.symm (⟨u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1), hu1_mem⟩ :
        (finalObjectsSubcategory C : SSet.{u}) _⦋0⦌) ≫ (finalObjectsSubcategory C).ι := by
    rw [simplicialUndercategoryProjection_homEquiv]
    dsimp only [uU_pt]
    rw [Equiv.apply_symm_apply, ← Category.assoc, hδ0_00, hδ0_app]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  let u₀_pt : (Δ[0] : SSet.{u}) ⟶ U₀ := pullback.lift uU_pt (SSet.yonedaEquiv.symm ⟨_, hu1_mem⟩) huU_proj
  let u₀ : U₀ _⦋0⦌ := SSet.yonedaEquiv u₀_pt
  have hu₀_pt_eq : u₀_pt = SSet.const u₀ := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  have hv_inl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ ((simplicialJoinStdIso 0 0).hom ≫ v) =
      SSet.yonedaEquiv.symm d := by
    rw [← Category.assoc, hδ1_00, hδ1_app, hd_eq]
  let vV_pt : (Δ[0] : SSet.{u}) ⟶ V :=
    (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm d) Δ[0]).symm
      ⟨(simplicialJoinStdIso 0 0).hom ≫ v, hv_inl⟩
  have hv1_mem : v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) ∈
      (finalObjectsSubcategory D).obj (op ⦋0⦌) := by
    rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal]; exact hv
  have hvV_proj : vV_pt ≫ simplicialUndercategoryProjection (SSet.yonedaEquiv.symm d) =
      SSet.yonedaEquiv.symm (⟨v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1), hv1_mem⟩ :
        (finalObjectsSubcategory D : SSet.{u}) _⦋0⦌) ≫ (finalObjectsSubcategory D).ι := by
    rw [simplicialUndercategoryProjection_homEquiv]
    dsimp only [vV_pt]
    rw [Equiv.apply_symm_apply, ← Category.assoc, hδ0_00, hδ0_app]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  let v₀_pt : (Δ[0] : SSet.{u}) ⟶ V₀ := pullback.lift vV_pt (SSet.yonedaEquiv.symm ⟨_, hv1_mem⟩) hvV_proj
  let v₀ : V₀ _⦋0⦌ := SSet.yonedaEquiv v₀_pt
  have hv₀_pt_eq : v₀_pt = SSet.const v₀ := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  -- Edges `e_u : Δ[1] ⟶ U` and `e_v : Δ[1] ⟶ V` from `id` to `uU_pt` / `vV_pt`.
  have hσ0_inl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫
      ((simplicialJoinStdIso 0 1).hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) =
      stdSimplex.δ (1 : Fin 2) := by
    rw [← Category.assoc, simplicialJoinStdIso_inl, ← Functor.map_comp]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
  have hσ0_δ0 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
      ((simplicialJoinStdIso 0 1).hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) =
      (simplicialJoinStdIso 0 0).hom := by
    apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
    have h1 : (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom = stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) := by
      have hnat := simplicialJoinStdIso_naturality.{u}
        (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
      rw [CategoryTheory.Functor.map_id] at hnat
      have hnat' : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
          (simplicialJoinStdIso 0 1).hom =
          (simplicialJoinStdIso 0 0).hom ≫
            stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))) :=
        hnat
      rw [Iso.inv_comp_eq, hnat']
      apply congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·)
      apply congrArg stdSimplex.map
      decide
    rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinStdIso 0 0).inv, h1,
      ← Functor.map_comp]
    have h2 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
      ext i; fin_cases i <;> rfl
    rw [h2, CategoryTheory.Functor.map_id, Iso.inv_hom_id]
  have hσ0_δ1 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
      ((simplicialJoinStdIso 0 1).hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
    have h1 : (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom = stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) := by
      have hnat := simplicialJoinStdIso_naturality.{u}
        (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
      rw [CategoryTheory.Functor.map_id] at hnat
      have hnat' : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
          (simplicialJoinStdIso 0 1).hom =
          (simplicialJoinStdIso 0 0).hom ≫
            stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))) :=
        hnat
      rw [Iso.inv_comp_eq, hnat']
      apply congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·)
      apply congrArg stdSimplex.map
      decide
    rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinStdIso 0 0).inv, h1,
      ← Functor.map_comp, SSet.comp_const]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
  have heu_inl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫
      (((simplicialJoinStdIso 0 1).hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) ≫ u) =
      SSet.yonedaEquiv.symm c := by
    rw [← Category.assoc, hσ0_inl, hδ1_app, hc_eq]
  let e_u : (Δ[1] : SSet.{u}) ⟶ U :=
    (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm c) Δ[1]).symm ⟨_, heu_inl⟩
  have heu_δ0 : stdSimplex.δ (0 : Fin 2) ≫ e_u = u₀_pt ≫ iU := by
    rw [pullback.lift_fst]
    apply (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm c) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    dsimp only [e_u, uU_pt]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Category.assoc, hσ0_δ0]
  have heu_δ1 : stdSimplex.δ (1 : Fin 2) ≫ e_u =
      SSet.const (eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
        (yonedaEquiv_symm_eq_const c).symm) (simplicialUndercategoryIdVertex c)) := by
    apply (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm c) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    have h1 : (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm c) Δ[0]
        (SSet.const (eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
          (yonedaEquiv_symm_eq_const c).symm) (simplicialUndercategoryIdVertex c)))).val =
        SSet.const c := by
      have hcast : ∀ (p q : (Δ[0] : SSet.{u}) ⟶ C) (h : p = q)
          (x : (simplicialUndercategory p) _⦋0⦌),
          (simplicialUndercategoryHomEquiv q Δ[0]
            (SSet.const (eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌) h) x))).val =
            (simplicialUndercategoryHomEquiv p Δ[0] (SSet.const x)).val := by
        rintro p _ rfl x; rfl
      rw [hcast _ _ (yonedaEquiv_symm_eq_const c).symm (simplicialUndercategoryIdVertex c)]
      rw [simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv]
      unfold simplicialUndercategoryIdVertex
      rw [Equiv.apply_symm_apply]
    rw [h1]
    dsimp only [e_u]
    rw [Equiv.apply_symm_apply, ← Category.assoc, hσ0_δ1, SSet.const_comp, hc_eq]
  have hev_inl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫
      (((simplicialJoinStdIso 0 1).hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) ≫ v) =
      SSet.yonedaEquiv.symm d := by
    rw [← Category.assoc, hσ0_inl, hδ1_app, hd_eq]
  let e_v : (Δ[1] : SSet.{u}) ⟶ V :=
    (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm d) Δ[1]).symm ⟨_, hev_inl⟩
  have hev_δ0 : stdSimplex.δ (0 : Fin 2) ≫ e_v = v₀_pt ≫ iV := by
    rw [pullback.lift_fst]
    apply (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm d) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    dsimp only [e_v, vV_pt]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Category.assoc, hσ0_δ0]
  have hev_δ1 : stdSimplex.δ (1 : Fin 2) ≫ e_v =
      SSet.const (eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
        (yonedaEquiv_symm_eq_const d).symm) (simplicialUndercategoryIdVertex d)) := by
    apply (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm d) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    have h1 : (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm d) Δ[0]
        (SSet.const (eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
          (yonedaEquiv_symm_eq_const d).symm) (simplicialUndercategoryIdVertex d)))).val =
        SSet.const d := by
      have hcast : ∀ (p q : (Δ[0] : SSet.{u}) ⟶ D) (h : p = q)
          (x : (simplicialUndercategory p) _⦋0⦌),
          (simplicialUndercategoryHomEquiv q Δ[0]
            (SSet.const (eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌) h) x))).val =
            (simplicialUndercategoryHomEquiv p Δ[0] (SSet.const x)).val := by
        rintro p _ rfl x; rfl
      rw [hcast _ _ (yonedaEquiv_symm_eq_const d).symm (simplicialUndercategoryIdVertex d)]
      rw [simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv]
      unfold simplicialUndercategoryIdVertex
      rw [Equiv.apply_symm_apply]
    rw [h1]
    dsimp only [e_v]
    rw [Equiv.apply_symm_apply, ← Category.assoc, hσ0_δ1, SSet.const_comp, hd_eq]
  -- Step 2: Assemble `wQ : Λ[2, 2] ⟶ Q` from the pushout `SSet.horn₂₂.isPushout`
  -- and prove `IsLeftCofinal wQ` via `isLeftCofinal_of_isPushout_of_isLeftCofinal`.
  let w₀ : (Δ[0] : SSet.{u}) ⟶ U₀ ⊗ V₀ := lift u₀_pt v₀_pt
  let w₁ : (Δ[1] : SSet.{u}) ⟶ U₀ ⊗ V := lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ u₀_pt) e_v
  let w₂ : (Δ[1] : SSet.{u}) ⟶ U ⊗ V₀ := lift e_u (stdSimplex.isTerminalObj₀.from Δ[1] ≫ v₀_pt)
  have hw₁_compat : stdSimplex.δ (0 : Fin 2) ≫ w₁ = w₀ ≫ (𝟙 U₀ ⊗ₘ iV) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, tensorHom_fst, Category.comp_id, lift_fst,
        ← Category.assoc, show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ from
          stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
    · rw [Category.assoc, lift_snd, Category.assoc, tensorHom_snd, lift_snd_assoc, hev_δ0]
  have hw₂_compat : stdSimplex.δ (0 : Fin 2) ≫ w₂ = w₀ ≫ (iU ⊗ₘ 𝟙 V₀) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, tensorHom_fst, lift_fst_assoc, heu_δ0]
    · rw [Category.assoc, lift_snd, Category.assoc, tensorHom_snd, Category.comp_id, lift_snd,
        ← Category.assoc, show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ from
          stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
  have hQPush := isPushout_boundaryCoLinkSubcomplex c d
  let inlQ : U₀ ⊗ V ⟶ (Q : SSet.{u}) := Q.lift (iU ⊗ₘ 𝟙 V) le_sup_left
  let inrQ : U ⊗ V₀ ⟶ (Q : SSet.{u}) := Q.lift (𝟙 U ⊗ₘ iV) le_sup_right
  have hdesc_eq : stdSimplex.δ (0 : Fin 2) ≫ (w₁ ≫ inlQ) =
      stdSimplex.δ (0 : Fin 2) ≫ (w₂ ≫ inrQ) := by
    rw [← Category.assoc, hw₁_compat, Category.assoc, hQPush.w, ← Category.assoc, ← hw₂_compat,
      Category.assoc]
  let wQ : (horn 2 (2 : Fin 3) : SSet.{u}) ⟶ (Q : SSet.{u}) :=
    SSet.horn₂₂.isPushout.desc (w₁ ≫ inlQ) (w₂ ≫ inrQ) hdesc_eq
  have hwQ_inl : SSet.horn₂₂.ι₀₂ ≫ wQ = w₁ ≫ inlQ := SSet.horn₂₂.isPushout.inl_desc _ _ _
  have hwQ_inr : SSet.horn₂₂.ι₁₂ ≫ wQ = w₂ ≫ inrQ := SSet.horn₂₂.isPushout.inr_desc _ _ _
  -- Verify left cofinality on the three pushout components `w₀`, `w₁`, `w₂`.
  have hInit_u₀ : LeanFormalizations.Quasicategories.IsInitial U₀ u₀ :=
    isInitial_relativeCoLink_finalObjects c u₀
  have hInit_v₀ : LeanFormalizations.Quasicategories.IsInitial V₀ v₀ :=
    isInitial_relativeCoLink_finalObjects d v₀
  have hInit_idC : LeanFormalizations.Quasicategories.IsInitial U
      (eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
        (yonedaEquiv_symm_eq_const c).symm) (simplicialUndercategoryIdVertex c)) :=
    isInitial_eqToHom_idVertex c
  have hInit_idD : LeanFormalizations.Quasicategories.IsInitial V
      (eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
        (yonedaEquiv_symm_eq_const d).symm) (simplicialUndercategoryIdVertex d)) :=
    isInitial_eqToHom_idVertex d
  have hw₀_lc : IsLeftCofinal w₀ := by
    have heq : w₀ = SSet.const ((u₀, v₀) : (U₀ ⊗ V₀) _⦋0⦌) := by
      dsimp only [w₀]; rw [hu₀_pt_eq, hv₀_pt_eq]
      apply SSet.hom_ext; intro d'; apply ConcreteCategory.hom_ext; intro s; rfl
    rw [heq]
    exact isLeftCofinal_of_isInitial ((isInitial_prod_iff u₀ v₀).2 ⟨hInit_u₀, hInit_v₀⟩)
  have hw₁_lc : IsLeftCofinal w₁ := by
    rw [← isLeftCofinal_comp_iff isLeftCofinal_δ1 w₁]
    have heq : stdSimplex.δ (1 : Fin 2) ≫ w₁ =
        SSet.const ((u₀, eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
          (yonedaEquiv_symm_eq_const d).symm) (simplicialUndercategoryIdVertex d)) :
          (U₀ ⊗ V) _⦋0⦌) := by
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ w₁ =
          lift (SSet.const u₀) (SSet.const (eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
            (yonedaEquiv_symm_eq_const d).symm) (simplicialUndercategoryIdVertex d))) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, lift_fst, ← Category.assoc,
            show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ from
              stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp, hu₀_pt_eq]
        · rw [Category.assoc, lift_snd, lift_snd, hev_δ1]
      rw [h1]
      apply SSet.hom_ext; intro d'; apply ConcreteCategory.hom_ext; intro s; rfl
    rw [heq]
    exact isLeftCofinal_of_isInitial ((isInitial_prod_iff _ _).2 ⟨hInit_u₀, hInit_idD⟩)
  have hw₂_lc : IsLeftCofinal w₂ := by
    rw [← isLeftCofinal_comp_iff isLeftCofinal_δ1 w₂]
    have heq : stdSimplex.δ (1 : Fin 2) ≫ w₂ =
        SSet.const ((eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
          (yonedaEquiv_symm_eq_const c).symm) (simplicialUndercategoryIdVertex c), v₀) :
          (U ⊗ V₀) _⦋0⦌) := by
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ w₂ =
          lift (SSet.const (eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
            (yonedaEquiv_symm_eq_const c).symm) (simplicialUndercategoryIdVertex c))) (SSet.const v₀) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, lift_fst, heu_δ1]
        · rw [Category.assoc, lift_snd, lift_snd, ← Category.assoc,
            show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ from
              stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp, hv₀_pt_eq]
      rw [h1]
      apply SSet.hom_ext; intro d'; apply ConcreteCategory.hom_ext; intro s; rfl
    rw [heq]
    exact isLeftCofinal_of_isInitial ((isInitial_prod_iff _ _).2 ⟨hInit_idC, hInit_v₀⟩)
  have : Mono (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := inferInstance
  have : Mono (𝟙 U₀ ⊗ₘ iV) := mono_tensorHom (𝟙 U₀) iV
  have hwQ_lc : IsLeftCofinal wQ :=
    isLeftCofinal_of_isPushout_of_isLeftCofinal SSet.horn₂₂.isPushout hQPush wQ
      hw₁_compat hw₂_compat hwQ_inl hwQ_inr hw₀_lc hw₁_lc hw₂_lc
  -- Step 3: Transport along `eBdry.hom` and check the join evaluation equals `horn22LeftConeIsoSquare.hom ≫ (u ⊗ₘ v)`.
  let w := wQ ≫ eBdry.hom
  have hw_lc : IsLeftCofinal w := by
    rw [isLeftCofinal_comp_iff hwQ_lc]
    rw [isLeftCofinal_iff_isCofinal_opFunctor]
    exact isCofinal_of_isIso (opFunctor.map eBdry.hom)
  refine ⟨w, hw_lc, ?_⟩
  -- Compare both maps `Δ[0] ⋆ Λ[2, 2] ⟶ C ⊗ D` by checking on the two 2-simplices `Δ[0] ⋆ ι₀₂` and `Δ[0] ⋆ ι₁₂`.
  have hJointEpi : ∀ (g₁ g₂ : simplicialJoin (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ⟶ C ⊗ D),
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫ g₁ =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫ g₂ →
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫ g₁ =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫ g₂ →
      g₁ = g₂ := by
    intro g₁ g₂ h02 h12
    let eH := asIso (DiagramDecomposition.concreteJoinComparison (Δ[0] : SSet.{u})
      (horn 2 (2 : Fin 3) : SSet.{u}))
    apply (cancel_epi eH.inv).1
    apply SSet.hom_ext
    intro ⟨⟨k⟩⟩
    apply ConcreteCategory.hom_ext
    intro ⟨sh, hsh, data⟩
    have hHornCover : ∀ {r : ℕ} (y : (horn 2 (2 : Fin 3) : SSet.{u}) _⦋r⦌),
        (∃ z : (Δ[1] : SSet.{u}) _⦋r⦌, SSet.horn₂₂.ι₀₂.app (op ⦋r⦌) z = y) ∨
        (∃ z : (Δ[1] : SSet.{u}) _⦋r⦌, SSet.horn₂₂.ι₁₂.app (op ⦋r⦌) z = y) := by
      intro r ⟨y, hy⟩
      have hmem : y ∈ (stdSimplex.face ({0, 2} : Finset (Fin 3)) ⊔
          stdSimplex.face ({1, 2} : Finset (Fin 3))).obj (op ⦋r⦌) := by
        rw [SSet.horn₂₂.sq.sup_eq]
        exact hy
      rcases hmem with h02' | h12'
      · left
        let e02 := stdSimplex.facePairIso (0 : Fin 3) (2 : Fin 3) (by decide)
        refine ⟨e02.inv.app (op ⦋r⦌) ⟨y, h02'⟩, Subtype.ext ?_⟩
        have hEq : SSet.horn₂₂.ι₀₂ ≫ (horn 2 (2 : Fin 3)).ι =
            e02.hom ≫ (stdSimplex.face ({0, 2} : Finset (Fin 3))).ι := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app hEq (op ⦋r⦌))
          (e02.inv.app (op ⦋r⦌) ⟨y, h02'⟩)
        have hinv := ConcreteCategory.congr_hom (NatTrans.congr_app e02.inv_hom_id (op ⦋r⦌))
          ⟨y, h02'⟩
        change (SSet.horn₂₂.ι₀₂.app (op ⦋r⦌) (e02.inv.app (op ⦋r⦌) ⟨y, h02'⟩)).1 = y
        exact h.trans (congrArg Subtype.val hinv)
      · right
        let e12 := stdSimplex.facePairIso (1 : Fin 3) (2 : Fin 3) (by decide)
        refine ⟨e12.inv.app (op ⦋r⦌) ⟨y, h12'⟩, Subtype.ext ?_⟩
        have hEq : SSet.horn₂₂.ι₁₂ ≫ (horn 2 (2 : Fin 3)).ι =
            e12.hom ≫ (stdSimplex.face ({1, 2} : Finset (Fin 3))).ι := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app hEq (op ⦋r⦌))
          (e12.inv.app (op ⦋r⦌) ⟨y, h12'⟩)
        have hinv := ConcreteCategory.congr_hom (NatTrans.congr_app e12.inv_hom_id (op ⦋r⦌))
          ⟨y, h12'⟩
        change (SSet.horn₂₂.ι₁₂.app (op ⦋r⦌) (e12.inv.app (op ⦋r⦌) ⟨y, h12'⟩)).1 = y
        exact h.trans (congrArg Subtype.val hinv)
    have hnat02 : (DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₀₂) ≫ eH.inv =
        (asIso (DiagramDecomposition.concreteJoinComparison (Δ[0] : SSet.{u}) Δ[1])).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (DiagramDecomposition.concreteJoinComparison_naturality (L := (Δ[0] : SSet.{u}))
        SSet.horn₂₂.ι₀₂).symm
    have hnat12 : (DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₁₂) ≫ eH.inv =
        (asIso (DiagramDecomposition.concreteJoinComparison (Δ[0] : SSet.{u}) Δ[1])).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (DiagramDecomposition.concreteJoinComparison_naturality (L := (Δ[0] : SSet.{u}))
        SSet.horn₂₂.ι₁₂).symm
    have hlift02 : ∀ z : (DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) Δ[1]) _⦋k⦌,
        (eH.inv ≫ g₁).app (op ⦋k⦌)
          ((DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₀₂).app (op ⦋k⦌) z) =
        (eH.inv ≫ g₂).app (op ⦋k⦌)
          ((DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₀₂).app (op ⦋k⦌) z) := by
      intro z
      have hcompEq : DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₀₂ ≫
          (eH.inv ≫ g₁) =
          DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₀₂ ≫
            (eH.inv ≫ g₂) := by
        rw [← Category.assoc, hnat02, Category.assoc, h02, ← Category.assoc, ← hnat02, Category.assoc]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hcompEq (op ⦋k⦌)) z
    have hlift12 : ∀ z : (DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) Δ[1]) _⦋k⦌,
        (eH.inv ≫ g₁).app (op ⦋k⦌)
          ((DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₁₂).app (op ⦋k⦌) z) =
        (eH.inv ≫ g₂).app (op ⦋k⦌)
          ((DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₁₂).app (op ⦋k⦌) z) := by
      intro z
      have hcompEq : DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₁₂ ≫
          (eH.inv ≫ g₁) =
          DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₁₂ ≫
            (eH.inv ≫ g₂) := by
        rw [← Category.assoc, hnat12, Category.assoc, h12, ← Category.assoc, ← hnat12, Category.assoc]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hcompEq (op ⦋k⦌)) z
    cases sh with
    | leftOnly m =>
      exact hlift02 ⟨.leftOnly m, hsh, data⟩
    | rightOnly m =>
      rcases hHornCover data with ⟨z, hz⟩ | ⟨z, hz⟩
      · have h := hlift02 ⟨.rightOnly m, hsh, z⟩
        have hEq : (DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u}))
            SSet.horn₂₂.ι₀₂).app (op ⦋k⦌) ⟨.rightOnly m, hsh, z⟩ = ⟨.rightOnly m, hsh, data⟩ := by
          subst hz; rfl
        rwa [hEq] at h
      · have h := hlift12 ⟨.rightOnly m, hsh, z⟩
        have hEq : (DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u}))
            SSet.horn₂₂.ι₁₂).app (op ⦋k⦌) ⟨.rightOnly m, hsh, z⟩ = ⟨.rightOnly m, hsh, data⟩ := by
          subst hz; rfl
        rwa [hEq] at h
    | mixed p r =>
      rcases hHornCover data.2 with ⟨z, hz⟩ | ⟨z, hz⟩
      · have h := hlift02 ⟨.mixed p r, hsh, (data.1, z)⟩
        have hEq : (DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u}))
            SSet.horn₂₂.ι₀₂).app (op ⦋k⦌) ⟨.mixed p r, hsh, (data.1, z)⟩ =
            ⟨.mixed p r, hsh, data⟩ := by
          rcases data with ⟨d1, d2⟩; dsimp only at hz; subst hz; rfl
        rwa [hEq] at h
      · have h := hlift12 ⟨.mixed p r, hsh, (data.1, z)⟩
        have hEq : (DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u}))
            SSet.horn₂₂.ι₁₂).app (op ⦋k⦌) ⟨.mixed p r, hsh, (data.1, z)⟩ =
            ⟨.mixed p r, hsh, data⟩ := by
          rcases data with ⟨d1, d2⟩; dsimp only at hz; subst hz; rfl
        rwa [hEq] at h
  -- Helper: evaluate `coLinkEvaluation` composed with `wQ ≫ eBdry.hom`.
  have hEval_w : ∀ {T : SSet.{u}} (k : T ⟶ (horn 2 (2 : Fin 3) : SSet.{u})),
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ w) ≫
          PointwiseKanExtension.coLinkEvaluation (productFinalBoundary C D).ι
            (SSet.yonedaEquiv.symm x) =
        (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm x) T
          (k ≫ wQ ≫ Q.ι ≫ (simplicialUndercategoryProdIso x).inv)).val := by
    intro T k
    rw [← Category.assoc, ← Functor.map_comp]
    have hpair : (𝟙 (Δ[0] : SSet.{u}) ×ₘ k) ≫ (𝟙 (Δ[0] : SSet.{u}) ×ₘ w) =
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ (k ≫ w)) :=
      Prod.ext (Category.id_comp _) rfl
    rw [hpair]
    unfold PointwiseKanExtension.coLinkEvaluation
    dsimp only [w]
    rw [← simplicialUndercategoryHomEquiv_naturality]
    congr 1
    rw [Category.assoc, Category.assoc]
    congr 1
    congr 1
    congr 1
    dsimp only [eBdry, boundaryCoLinkIso]
    exact pullback.lift_fst _ _ _
  -- Helper: compute `horn22LeftConeIsoSquare.hom` on the two 2-simplices `Δ[0] ⋆ ι₀₂` and `Δ[0] ⋆ ι₁₂`.
  let f_cospan : simplicialJoinBifunctor.obj ((Δ[0] : SSet.{u}), (horn 2 (2 : Fin 3) : SSet.{u})) ⟶
      (Δ[1] : SSet.{u}) ⊗ Δ[1] := cospanConeProductIso.hom
  have htri0_raw :
      ((simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂)) ≫
        f_cospan = squareTriangle 0 :=
    cospanConeProductIso_triangleZero
  have htri1_raw :
      ((simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂)) ≫
        f_cospan = squareTriangle 1 :=
    cospanConeProductIso_triangleOne
  have hSq02_fst : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
      horn22LeftConeIsoSquare.hom ≫ fst (Δ[1] : SSet.{u}) Δ[1] =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        (simplicialJoinStdIso 0 0).hom := by
    apply (cancel_epi (simplicialJoinStdIso 0 1).inv).1
    have htri : (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
        horn22LeftConeIsoSquare.hom =
        squareTriangle 0 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
      have hh : horn22LeftConeIsoSquare.hom = f_cospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom :=
        horn22LeftConeIsoSquare_hom_eq
      rw [hh]
      calc (simplicialJoinStdIso 0 1).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
            f_cospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom
          = (((simplicialJoinStdIso 0 1).inv ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂)) ≫
              f_cospan) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
            simp only [Category.assoc]
        _ = squareTriangle 0 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom :=
            congrArg (· ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) htri0_raw
    rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinStdIso 0 1).inv, htri,
      Category.assoc]
    have hnat : (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        (simplicialJoinStdIso 0 0).hom = stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) := by
      have h := simplicialJoinStdIso_naturality.{u}
        (𝟙 ⦋0⦌) (⦋1⦌.const ⦋0⦌ 0)
      rw [CategoryTheory.Functor.map_id] at h
      have hfrom : stdSimplex.map (⦋1⦌.const ⦋0⦌ 0) = stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      have h' : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          (simplicialJoinStdIso 0 0).hom =
          (simplicialJoinStdIso 0 1).hom ≫
            stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (⦋1⦌.const ⦋0⦌ 0)) := by
        rw [← hfrom]; exact h
      rw [Iso.inv_comp_eq, h']
      apply congrArg ((simplicialJoinStdIso 0 1).hom ≫ ·)
      apply congrArg stdSimplex.map
      decide
    rw [hnat]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
  have hSq02_snd : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
      horn22LeftConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] =
      (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) := by
    apply (cancel_epi (simplicialJoinStdIso 0 1).inv).1
    have htri : (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
        horn22LeftConeIsoSquare.hom =
        squareTriangle 0 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
      have hh : horn22LeftConeIsoSquare.hom = f_cospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom :=
        horn22LeftConeIsoSquare_hom_eq
      rw [hh]
      calc (simplicialJoinStdIso 0 1).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
            f_cospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom
          = (((simplicialJoinStdIso 0 1).inv ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂)) ≫
              f_cospan) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
            simp only [Category.assoc]
        _ = squareTriangle 0 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom :=
            congrArg (· ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) htri0_raw
    rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinStdIso 0 1).inv, htri,
      Category.assoc, Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
  have hSq12_fst : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫
      horn22LeftConeIsoSquare.hom ≫ fst (Δ[1] : SSet.{u}) Δ[1] =
      (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) := by
    apply (cancel_epi (simplicialJoinStdIso 0 1).inv).1
    have htri : (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫
        horn22LeftConeIsoSquare.hom =
        squareTriangle 1 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
      have hh : horn22LeftConeIsoSquare.hom = f_cospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom :=
        horn22LeftConeIsoSquare_hom_eq
      rw [hh]
      calc (simplicialJoinStdIso 0 1).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫
            f_cospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom
          = (((simplicialJoinStdIso 0 1).inv ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂)) ≫
              f_cospan) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
            simp only [Category.assoc]
        _ = squareTriangle 1 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom :=
            congrArg (· ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) htri1_raw
    rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinStdIso 0 1).inv, htri,
      Category.assoc, Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
  have hSq12_snd : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫
      horn22LeftConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        (simplicialJoinStdIso 0 0).hom := by
    apply (cancel_epi (simplicialJoinStdIso 0 1).inv).1
    have htri : (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫
        horn22LeftConeIsoSquare.hom =
        squareTriangle 1 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
      have hh : horn22LeftConeIsoSquare.hom = f_cospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom :=
        horn22LeftConeIsoSquare_hom_eq
      rw [hh]
      calc (simplicialJoinStdIso 0 1).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫
            f_cospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom
          = (((simplicialJoinStdIso 0 1).inv ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂)) ≫
              f_cospan) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
            simp only [Category.assoc]
        _ = squareTriangle 1 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom :=
            congrArg (· ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) htri1_raw
    rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinStdIso 0 1).inv, htri,
      Category.assoc]
    have hnat : (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        (simplicialJoinStdIso 0 0).hom = stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) := by
      have h := simplicialJoinStdIso_naturality.{u}
        (𝟙 ⦋0⦌) (⦋1⦌.const ⦋0⦌ 0)
      rw [CategoryTheory.Functor.map_id] at h
      have hfrom : stdSimplex.map (⦋1⦌.const ⦋0⦌ 0) = stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      have h' : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          (simplicialJoinStdIso 0 0).hom =
          (simplicialJoinStdIso 0 1).hom ≫
            stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (⦋1⦌.const ⦋0⦌ 0)) := by
        rw [← hfrom]; exact h
      rw [Iso.inv_comp_eq, h']
      apply congrArg ((simplicialJoinStdIso 0 1).hom ≫ ·)
      apply congrArg stdSimplex.map
      decide
    rw [hnat]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
  -- Now verify equality on `ι₀₂` and `ι₁₂`!
  apply hJointEpi
  · rw [hEval_w SSet.horn₂₂.ι₀₂, ← Category.assoc (SSet.horn₂₂.ι₀₂), hwQ_inl, Category.assoc]
    dsimp only [inlQ]
    rw [← Category.assoc (Q.lift _ _), SSet.Subcomplex.lift_ι]
    have hlift : w₁ ≫ (iU ⊗ₘ 𝟙 V) = lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ uU_pt) e_v := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.assoc, pullback.lift_fst, lift_fst]
      · rw [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd, lift_snd]
    rw [← Category.assoc w₁, hlift, simplicialUndercategoryProdIso_inv_homEquiv]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, simplicialUndercategoryHomEquiv_naturality]
      dsimp only [uU_pt]
      rw [Equiv.apply_symm_apply]
      dsimp only
      rw [Category.assoc, Category.assoc, tensorHom_fst,
        ← Category.assoc horn22LeftConeIsoSquare.hom,
        ← Category.assoc _ (horn22LeftConeIsoSquare.hom ≫ fst (Δ[1] : SSet.{u}) Δ[1]) u,
        hSq02_fst, Category.assoc]
    · rw [lift_snd]
      dsimp only [e_v]
      rw [Equiv.apply_symm_apply]
      dsimp only
      rw [Category.assoc (simplicialJoinBifunctor.map _), Category.assoc horn22LeftConeIsoSquare.hom,
        tensorHom_snd, ← Category.assoc horn22LeftConeIsoSquare.hom,
        ← Category.assoc _ (horn22LeftConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1]) v,
        hSq02_snd]
  · rw [hEval_w SSet.horn₂₂.ι₁₂, ← Category.assoc (SSet.horn₂₂.ι₁₂), hwQ_inr, Category.assoc]
    dsimp only [inrQ]
    rw [← Category.assoc (Q.lift _ _), SSet.Subcomplex.lift_ι]
    have hlift : w₂ ≫ (𝟙 U ⊗ₘ iV) = lift e_u (stdSimplex.isTerminalObj₀.from Δ[1] ≫ vV_pt) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, Category.comp_id, lift_fst, lift_fst]
      · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, Category.assoc, pullback.lift_fst, lift_snd]
    rw [← Category.assoc w₂, hlift, simplicialUndercategoryProdIso_inv_homEquiv]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      dsimp only [e_u]
      rw [Equiv.apply_symm_apply]
      dsimp only
      rw [Category.assoc (simplicialJoinBifunctor.map _), Category.assoc horn22LeftConeIsoSquare.hom,
        tensorHom_fst, ← Category.assoc horn22LeftConeIsoSquare.hom,
        ← Category.assoc _ (horn22LeftConeIsoSquare.hom ≫ fst (Δ[1] : SSet.{u}) Δ[1]) u,
        hSq12_fst]
    · rw [lift_snd, simplicialUndercategoryHomEquiv_naturality]
      dsimp only [vV_pt]
      rw [Equiv.apply_symm_apply]
      dsimp only
      rw [Category.assoc, Category.assoc, tensorHom_snd,
        ← Category.assoc horn22LeftConeIsoSquare.hom,
        ← Category.assoc _ (horn22LeftConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1]) v,
        hSq12_snd, Category.assoc]

/-- Pointwise equivalence between conditions (2) and (3) of **HTT Lemma 7.3.3.4** at a pair of
morphisms `u : c → 1_C`, `v : d → 1_D` to final objects, assuming `F(1_C, 1_D)` is final in `E`. -/
theorem isLimitDiagram_productSpan_iff_isLimitDiagram_boundaryCoLink {C D E : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (F : C ⊗ D ⟶ E)
    (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D)
    (hu : IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hv : IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hFinE : IsFinal E (((u ⊗ₘ v) ≫ F).app (op ⦋0⦌) (squareShapeVertex 1 1))) :
    IsLimitDiagram (productSpanOfSquare ((u ⊗ₘ v) ≫ F)) ↔
      IsLimitDiagram
        (PointwiseKanExtension.coLinkEvaluation (productFinalBoundary C D).ι
          (SSet.yonedaEquiv.symm ((u ⊗ₘ v).app (op ⦋0⦌) (squareShapeVertex 0 0))) ≫ F) := by
  let x : (C ⊗ D) _⦋0⦌ := (u ⊗ₘ v).app (op ⦋0⦌) (squareShapeVertex 0 0)
  obtain ⟨w, hw_lc, hw_eval⟩ := exists_leftCofinal_horn22_to_boundaryCoLink u v hu hv
  rw [← isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal ((u ⊗ₘ v) ≫ F) hFinE]
  let K₁ : SSet.{u} := (horn 2 (2 : Fin 3) : SSet.{u})
  let K₂ : SSet.{u} := PointwiseKanExtension.relativeCoLink (productFinalBoundary C D).ι
    (SSet.yonedaEquiv.symm x)
  let q : simplicialJoin (Δ[0] : SSet.{u}) K₂ ⟶ E :=
    PointwiseKanExtension.coLinkEvaluation (productFinalBoundary C D).ι
      (SSet.yonedaEquiv.symm x) ≫ F
  have hFactor : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ w) ≫ q =
      horn22LeftConeIsoSquare.hom ≫ (u ⊗ₘ v) ≫ F := by
    dsimp only [q, K₂, x]
    rw [← Category.assoc, hw_eval, Category.assoc]
  change IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ (u ⊗ₘ v) ≫ F) ↔ IsLimitDiagram q
  rw [← hFactor]
  let q' : simplicialJoin (Δ[0] : SSet.{u}) K₁ ⟶ E :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ w) ≫ q
  change IsLimitDiagram q' ↔ IsLimitDiagram q
  have : E.op.Quasicategory := quasicategory_op
  have hw_cof : IsCofinal (opFunctor.map w) := (isLeftCofinal_iff_isCofinal_opFunctor w).1 hw_lc
  rw [isLimitDiagram_iff_isColimitDiagram_opposite q', isLimitDiagram_iff_isColimitDiagram_opposite q]
  have hOp : oppositeLimitConeDiagram q' =
      simplicialJoinBifunctor.map (opFunctor.map w ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        oppositeLimitConeDiagram q := by
    let jw : simplicialLeftCone K₁ ⟶ simplicialLeftCone K₂ :=
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ w)
    let jwOp : simplicialRightCone K₁.op ⟶ simplicialRightCone K₂.op :=
      simplicialJoinBifunctor.map (opFunctor.map w ×ₘ 𝟙 (Δ[0] : SSet.{u}))
    let qL : simplicialLeftCone K₂ ⟶ E := q
    let qL' : simplicialLeftCone K₁ ⟶ E := jw ≫ qL
    have hmap : opFunctor.map qL' = opFunctor.map jw ≫ opFunctor.map qL :=
      opFunctor.map_comp jw qL
    change (simplicialLeftConeOpIso K₁).inv ≫ opFunctor.map qL' =
      jwOp ≫ (simplicialLeftConeOpIso K₂).inv ≫ opFunctor.map qL
    rw [hmap, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    let e1₁ := LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u}) K₁
    let e1₂ := LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u}) K₂
    let e2₁ : LeanFormalizations.Quasicategories.simplicialJoin K₁.op (Δ[0] : SSet.{u}).op ≅
        LeanFormalizations.Quasicategories.simplicialJoin K₁.op (Δ[0] : SSet.{u}) :=
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
        ((Iso.refl K₁.op).prod (stdSimplex.opIso.{u} ⦋0⦌))
    let e2₂ : LeanFormalizations.Quasicategories.simplicialJoin K₂.op (Δ[0] : SSet.{u}).op ≅
        LeanFormalizations.Quasicategories.simplicialJoin K₂.op (Δ[0] : SSet.{u}) :=
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
        ((Iso.refl K₂.op).prod (stdSimplex.opIso.{u} ⦋0⦌))
    let jwL : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K₁ ⟶
        LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K₂ :=
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ w)
    let jwR : LeanFormalizations.Quasicategories.simplicialJoin K₁.op (Δ[0] : SSet.{u}) ⟶
        LeanFormalizations.Quasicategories.simplicialJoin K₂.op (Δ[0] : SSet.{u}) :=
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (opFunctor.map w ×ₘ 𝟙 (Δ[0] : SSet.{u}))
    change opFunctor.map jwL ≫ e1₂.hom ≫ e2₂.hom = (e1₁.hom ≫ e2₁.hom) ≫ jwR
    rw [← Category.assoc]
    have hnat1 : opFunctor.map jwL ≫ e1₂.hom =
        e1₁.hom ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (opFunctor.map w ×ₘ opFunctor.map (𝟙 (Δ[0] : SSet.{u}))) :=
      LeanFormalizations.Quasicategories.simplicialJoinOpIso_naturality (𝟙 (Δ[0] : SSet.{u})) w
    rw [hnat1, Category.assoc, Category.assoc]
    congr 1
    dsimp only [e2₁, e2₂, jwR]
    rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]
    congr 1
  rw [hOp]
  exact (isColimitDiagram_restrict_iff hw_cof (oppositeLimitConeDiagram q)).symm

/-- Equivalence `(2) ⇔ (3)` of **HTT Lemma 7.3.3.4** (diagram-level form). -/
theorem productFiniteLimits_two_iff_three {C D E : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀) {d₀ : D _⦋0⦌} (hd₀ : IsFinal D d₀)
    {F : C ⊗ D ⟶ E}
    (hFL : PreservesFiniteLimitDiagrams (((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D) ≫ F)) :
    (∀ (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D),
        IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) →
        IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) →
        IsLimitDiagram (productSpanOfSquare ((u ⊗ₘ v) ≫ F))) ↔
      IsPointwiseRightKanFromBoundary F := by
  have hFin_of_final : ∀ (c₁ : C _⦋0⦌) (d₁ : D _⦋0⦌),
      IsFinal C c₁ → IsFinal D d₁ → IsFinal E (F.app (op ⦋0⦌) (c₁, d₁)) := by
    intro c₁ d₁ hc₁ hd₁
    have hc₁_mem : c₁ ∈ (finalObjectsSubcategory C).obj (op ⦋0⦌) := by
      rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal]; exact hc₁
    have hFin_c₁_sub : IsFinal (finalObjectsSubcategory C : SSet.{u}) ⟨c₁, hc₁_mem⟩ := by
      intro n f _
      obtain ⟨g, hg⟩ := LeanFormalizations.Quasicategories.finalVertices_boundaryFilling ⟨c₁, hc₁⟩
        (n + 1) (f ≫ (SSet.Subcomplex.eqToIso (fullSubcategory_stronglyFinal C)).hom)
      refine ⟨g ≫ (SSet.Subcomplex.eqToIso (fullSubcategory_stronglyFinal C)).inv, ?_⟩
      rw [← Category.assoc, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h0 := isFinal_map_of_preservesFiniteLimitDiagrams hFL
      ((isFinal_prod_iff (⟨c₁, hc₁_mem⟩ : (finalObjectsSubcategory C : SSet.{u}) _⦋0⦌) d₁).2
        ⟨hFin_c₁_sub, hd₁⟩)
    exact (show ((((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D) ≫ F).app (op ⦋0⦌))
      (⟨c₁, hc₁_mem⟩, d₁) = F.app (op ⦋0⦌) (c₁, d₁) from rfl) ▸ h0
  constructor
  · intro hProd ⟨c, d⟩
    obtain ⟨α, hα0, hα1⟩ := exists_toFinalNaturalTrans c₀ hc₀
    obtain ⟨β, hβ0, hβ1⟩ := exists_toFinalNaturalTrans d₀ hd₀
    let u : (Δ[1] : SSet.{u}) ⟶ C := lift (SSet.const c) (𝟙 (Δ[1] : SSet.{u})) ≫ α
    let v : (Δ[1] : SSet.{u}) ⟶ D := lift (SSet.const d) (𝟙 (Δ[1] : SSet.{u})) ≫ β
    have hu0 : u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = c := by
      have hδ1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
          stdSimplex.obj₀Equiv.symm 0 := by apply stdSimplex.obj₀Equiv.injective; rfl
      rw [← hδ1, ← SSet.yonedaEquiv_comp]
      have hcomp : stdSimplex.δ (1 : Fin 2) ≫ u = SSet.const c := by
        dsimp only [u]
        have hl : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const c) (𝟙 (Δ[1] : SSet.{u})) =
            lift (SSet.const c) (𝟙 (Δ[0] : SSet.{u})) ≫ (C ◁ stdSimplex.δ (1 : Fin 2)) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, hl, Category.assoc, hα0, lift_fst]
      rw [hcomp, SSet.yonedaEquiv_const]
    have hu1 : u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = c₀ := by
      have hδ0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
          stdSimplex.obj₀Equiv.symm 1 := by apply stdSimplex.obj₀Equiv.injective; rfl
      rw [← hδ0, ← SSet.yonedaEquiv_comp]
      have hcomp : stdSimplex.δ (0 : Fin 2) ≫ u = SSet.const c₀ := by
        dsimp only [u]
        have hl : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const c) (𝟙 (Δ[1] : SSet.{u})) =
            lift (SSet.const c) (𝟙 (Δ[0] : SSet.{u})) ≫ (C ◁ stdSimplex.δ (0 : Fin 2)) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, hl, Category.assoc, hα1, SSet.comp_const]
      rw [hcomp, SSet.yonedaEquiv_const]
    have hv0 : v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = d := by
      have hδ1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
          stdSimplex.obj₀Equiv.symm 0 := by apply stdSimplex.obj₀Equiv.injective; rfl
      rw [← hδ1, ← SSet.yonedaEquiv_comp]
      have hcomp : stdSimplex.δ (1 : Fin 2) ≫ v = SSet.const d := by
        dsimp only [v]
        have hl : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const d) (𝟙 (Δ[1] : SSet.{u})) =
            lift (SSet.const d) (𝟙 (Δ[0] : SSet.{u})) ≫ (D ◁ stdSimplex.δ (1 : Fin 2)) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, hl, Category.assoc, hβ0, lift_fst]
      rw [hcomp, SSet.yonedaEquiv_const]
    have hv1 : v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = d₀ := by
      have hδ0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
          stdSimplex.obj₀Equiv.symm 1 := by apply stdSimplex.obj₀Equiv.injective; rfl
      rw [← hδ0, ← SSet.yonedaEquiv_comp]
      have hcomp : stdSimplex.δ (0 : Fin 2) ≫ v = SSet.const d₀ := by
        dsimp only [v]
        have hl : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const d) (𝟙 (Δ[1] : SSet.{u})) =
            lift (SSet.const d) (𝟙 (Δ[0] : SSet.{u})) ≫ (D ◁ stdSimplex.δ (0 : Fin 2)) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, hl, Category.assoc, hβ1, SSet.comp_const]
      rw [hcomp, SSet.yonedaEquiv_const]
    have hFinCorner : IsFinal E (((u ⊗ₘ v) ≫ F).app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
      change IsFinal E (F.app (op ⦋0⦌) (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1),
        v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
      rw [hu1, hv1]
      exact hFin_of_final c₀ d₀ hc₀ hd₀
    have h := (isLimitDiagram_productSpan_iff_isLimitDiagram_boundaryCoLink F u v
      (hu1.symm ▸ hc₀) (hv1.symm ▸ hd₀) hFinCorner).1
      (hProd u v (hu1.symm ▸ hc₀) (hv1.symm ▸ hd₀))
    have hpt : (u ⊗ₘ v).app (op ⦋0⦌) (squareShapeVertex 0 0) = ((c, d) : (C ⊗ D) _⦋0⦌) :=
      Prod.ext hu0 hv0
    rwa [hpt] at h
  · intro hKan u v hu hv
    have hFinCorner : IsFinal E (((u ⊗ₘ v) ≫ F).app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
      change IsFinal E (F.app (op ⦋0⦌) (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1),
        v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
      exact hFin_of_final _ _ hu hv
    exact (isLimitDiagram_productSpan_iff_isLimitDiagram_boundaryCoLink F u v hu hv hFinCorner).2
      (hKan _)

/-- **HTT Lemma 7.3.3.4** (April 9, 2017, PDF pp. 782–783, printed pp. 764–765),
diagram-level form for quasicategories possessing final objects:
a functor `F : C ⊗ D ⟶ E` preserves finite limit diagrams if and only if
(2) `F | (C₀ ⊗ D)` and `F | (C ⊗ D₀)` preserve finite limit diagrams and every pair of morphisms
`u : c → 1_C`, `v : d → 1_D` into final objects yields a binary product diagram
`F(1_C, d) ← F(c, d) → F(c, 1_D)` in `E`, if and only if
(3) `F | (C₀ ⊗ D)` and `F | (C ⊗ D₀)` preserve finite limit diagrams and `F` is a pointwise
right Kan extension of its restriction to `(C₀ ⊗ D) ⊔_{C₀ ⊗ D₀} (C ⊗ D₀)`. -/
theorem productFiniteLimits_tfae {C D E : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (hC : ∃ c₀ : C _⦋0⦌, IsFinal C c₀) (hD : ∃ d₀ : D _⦋0⦌, IsFinal D d₀)
    (F : C ⊗ D ⟶ E) :
    List.TFAE
      [ PreservesFiniteLimitDiagrams F,
        PreservesFiniteLimitDiagrams (((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D) ≫ F) ∧
          PreservesFiniteLimitDiagrams ((𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι) ≫ F) ∧
          (∀ (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D),
            IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) →
            IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) →
            IsLimitDiagram (productSpanOfSquare ((u ⊗ₘ v) ≫ F))),
        PreservesFiniteLimitDiagrams (((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D) ≫ F) ∧
          PreservesFiniteLimitDiagrams ((𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι) ≫ F) ∧
          IsPointwiseRightKanFromBoundary F ] := by
  obtain ⟨c₀, hc₀⟩ := hC
  obtain ⟨d₀, hd₀⟩ := hD
  tfae_have 1 → 2 := productFiniteLimits_one_to_two
  tfae_have 2 → 1 := fun ⟨hFL, hFR, hProd⟩ ↦ productFiniteLimits_two_to_one hc₀ hd₀ hFL hFR hProd
  tfae_have 2 ↔ 3 := by
    constructor
    · rintro ⟨hFL, hFR, hProd⟩
      exact ⟨hFL, hFR, (productFiniteLimits_two_iff_three hc₀ hd₀ hFL).1 hProd⟩
    · rintro ⟨hFL, hFR, hKan⟩
      exact ⟨hFL, hFR, (productFiniteLimits_two_iff_three hc₀ hd₀ hFL).2 hKan⟩
  tfae_finish

/-- An ∞-category admitting finite limits has a final object. -/
theorem exists_isFinal_of_admitsFiniteColimits_op {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) :
    ∃ c₀ : C _⦋0⦌, IsFinal C c₀ := by
  have : C.op.Quasicategory := quasicategory_op
  obtain ⟨x, hx⟩ := ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts C.op).1 hC).1
  refine ⟨SSet.opObjEquiv x, ?_⟩
  change IsFinal C.op.op (SSet.opObjEquiv.symm x) at hx
  let e := (SSet.opFunctorCompOpFunctorIso.app C).symm
  intro n f hf
  have hf' : (f ≫ e.hom).app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n) =
      SSet.opObjEquiv.symm x := by
    change e.hom.app (op ⦋0⦌) (f.app (op ⦋0⦌) _) = _
    rw [hf]
    exact (Equiv.symm_apply_apply SSet.opObjEquiv x).symm |> fun h ↦ by
      change SSet.opObjEquiv.symm (SSet.opObjEquiv.symm (SSet.opObjEquiv x)) = _
      rw [Equiv.symm_apply_apply]
  obtain ⟨g, hg⟩ := hx n (f ≫ e.hom) hf'
  refine ⟨g ≫ e.inv, ?_⟩
  rw [← Category.assoc, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The product of two ∞-categories admitting finite limits admits finite limits. -/
theorem admitsFiniteColimits_op_prod {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op) :
    AdmitsFiniteColimits (C ⊗ D).op := by
  rw [admitsFiniteColimits_op_iff_exists_isInfinityLimit] at hC hD ⊢
  intro K _ p
  obtain ⟨c₁, hc₁⟩ := hC K (p ≫ fst C D)
  obtain ⟨c₂, hc₂⟩ := hD K (p ≫ snd C D)
  let q₁ := (simplicialOvercategoryVertexEquiv (p ≫ fst C D) c₁).val
  let q₂ := (simplicialOvercategoryVertexEquiv (p ≫ snd C D) c₂).val
  have hq₁ : IsLimitDiagram q₁ := (isInfinityLimit_iff_isLimitDiagram _ _).1 hc₁
  have hq₂ : IsLimitDiagram q₂ := (isInfinityLimit_iff_isLimitDiagram _ _).1 hc₂
  have hbase : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ lift q₁ q₂ = p := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst]
      exact (simplicialOvercategoryVertexEquiv (p ≫ fst C D) c₁).property
    · rw [Category.assoc, lift_snd]
      exact (simplicialOvercategoryVertexEquiv (p ≫ snd C D) c₂).property
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨lift q₁ q₂, hbase⟩, ?_⟩
  rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply, isLimitDiagram_prod_iff,
    lift_fst, lift_snd]
  exact ⟨hq₁, hq₂⟩

/-- The contractible subcategory `C₀` of final objects admits finite limits whenever `C` has a
final object. -/
private theorem admitsFiniteColimits_op_finalObjectsSubcategory {C : SSet.{u}}
    (hC : ∃ c₀ : C _⦋0⦌, IsFinal C c₀) :
    AdmitsFiniteColimits (finalObjectsSubcategory C : SSet.{u}).op := by
  obtain ⟨c₀, hc₀⟩ := hC
  have hTriv := (fullSubcategory_stronglyFinal_contractibleKan
    ⟨SSet.HomotopyCategory.mk c₀, (stronglyFinal_iff_isFinal _).2 hc₀⟩).2
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  rw [admitsFiniteColimits_op_iff_exists_isInfinityLimit]
  intro K _ p
  have hsq : CommSq p (simplicialJoinInr (Δ[0] : SSet.{u}) K)
      (terminal.from (finalObjectsSubcategory C : SSet.{u}))
      (terminal.from (simplicialJoin (Δ[0] : SSet.{u}) K)) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have : Mono (simplicialJoinInr (Δ[0] : SSet.{u}) K) := mono_simplicialJoinInr _ _
  have hLift := hTriv (simplicialJoinInr (Δ[0] : SSet.{u}) K)
    (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨hl⟩ := (hLift.sq_hasLift hsq).exists_lift
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨hl.l, hl.fac_left⟩, ?_⟩
  rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  apply isLimitDiagram_of_all_isFinal
  intro v
  have hv_mem := (hl.l.app (op ⦋0⦌) v).2
  have hv_fin : IsFinal C (hl.l.app (op ⦋0⦌) v).1 := by
    rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal] at hv_mem
    exact hv_mem
  intro n f _
  obtain ⟨g, hg⟩ := LeanFormalizations.Quasicategories.finalVertices_boundaryFilling
    ⟨(hl.l.app (op ⦋0⦌) v).1, hv_fin⟩ (n + 1)
    (f ≫ (SSet.Subcomplex.eqToIso (fullSubcategory_stronglyFinal C)).hom)
  refine ⟨g ≫ (SSet.Subcomplex.eqToIso (fullSubcategory_stronglyFinal C)).inv, ?_⟩
  rw [← Category.assoc, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem quasicategory_tensor (A B : SSet.{u}) [A.Quasicategory] [B.Quasicategory] :
    (A ⊗ B).Quasicategory :=
  quasicategory_of_innerFibration (snd A B)

/-- **HTT Lemma 7.3.3.4** (April 9, 2017, PDF pp. 782–783, printed pp. 764–765):
Let `C`, `D`, and `E` be ∞-categories admitting finite limits (`AdmitsFiniteColimits C.op`,
`AdmitsFiniteColimits D.op`, `AdmitsFiniteColimits E.op`), let `C₀ ⊆ C` and `D₀ ⊆ D` be the
full subcategories spanned by final objects (`finalObjectsSubcategory`), and let `F : C ⊗ D ⟶ E`
be a functor. The following three conditions are equivalent:
1. `F` preserves finite limits (`IsLeftExact F`).
2. The restrictions `F | (C₀ ⊗ D)` and `F | (C ⊗ D₀)` preserve finite limits (`IsLeftExact`), and
   for every pair of morphisms `u : Δ[1] ⟶ C`, `v : Δ[1] ⟶ D` with final targets `u(1)`, `v(1)`,
   the associated span `F(u(1), v(0)) ← F(u(0), v(0)) → F(u(0), v(1))` is a binary product limit
   diagram in `E`.
3. The restrictions `F | (C₀ ⊗ D)` and `F | (C ⊗ D₀)` preserve finite limits (`IsLeftExact`), and
   `F` is a pointwise right Kan extension of its restriction to
   `(C₀ ⊗ D) ⊔_{C₀ ⊗ D₀} (C ⊗ D₀)` (`IsPointwiseRightKanFromBoundary F`). -/
theorem productFiniteLimits_isLeftExact_tfae {C D E : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op)
    (_hE : AdmitsFiniteColimits E.op) (F : C ⊗ D ⟶ E) :
    List.TFAE
      [ IsLeftExact F,
        IsLeftExact (((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D) ≫ F) ∧
          IsLeftExact ((𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι) ≫ F) ∧
          (∀ (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D),
            IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) →
            IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) →
            IsLimitDiagram (productSpanOfSquare ((u ⊗ₘ v) ≫ F))),
        IsLeftExact (((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D) ≫ F) ∧
          IsLeftExact ((𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι) ≫ F) ∧
          IsPointwiseRightKanFromBoundary F ] := by
  have hFinC := exists_isFinal_of_admitsFiniteColimits_op hC
  have hFinD := exists_isFinal_of_admitsFiniteColimits_op hD
  obtain ⟨c₀, hc₀⟩ := hFinC
  obtain ⟨d₀, hd₀⟩ := hFinD
  let : SSet.KanComplex (finalObjectsSubcategory C : SSet.{u}) :=
    (fullSubcategory_stronglyFinal_contractibleKan
      ⟨SSet.HomotopyCategory.mk c₀, (stronglyFinal_iff_isFinal _).2 hc₀⟩).1
  let : SSet.KanComplex (finalObjectsSubcategory D : SSet.{u}) :=
    (fullSubcategory_stronglyFinal_contractibleKan
      ⟨SSet.HomotopyCategory.mk d₀, (stronglyFinal_iff_isFinal _).2 hd₀⟩).1
  let : (C ⊗ D).Quasicategory := quasicategory_tensor C D
  let : ((finalObjectsSubcategory C : SSet.{u}) ⊗ D).Quasicategory := quasicategory_tensor _ D
  let : (C ⊗ (finalObjectsSubcategory D : SSet.{u})).Quasicategory := quasicategory_tensor C _
  have hC₀ : AdmitsFiniteColimits (finalObjectsSubcategory C : SSet.{u}).op :=
    admitsFiniteColimits_op_finalObjectsSubcategory ⟨c₀, hc₀⟩
  have hD₀ : AdmitsFiniteColimits (finalObjectsSubcategory D : SSet.{u}).op :=
    admitsFiniteColimits_op_finalObjectsSubcategory ⟨d₀, hd₀⟩
  have hCD : AdmitsFiniteColimits (C ⊗ D).op := admitsFiniteColimits_op_prod hC hD
  have hC₀D : AdmitsFiniteColimits ((finalObjectsSubcategory C : SSet.{u}) ⊗ D).op :=
    admitsFiniteColimits_op_prod hC₀ hD
  have hCD₀ : AdmitsFiniteColimits (C ⊗ (finalObjectsSubcategory D : SSet.{u})).op :=
    admitsFiniteColimits_op_prod hC hD₀
  have hLE_F : IsLeftExact F ↔ PreservesFiniteLimitDiagrams F :=
    isLeftExact_iff_preservesFiniteLimitDiagrams hCD F
  have hLE_L : IsLeftExact (((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D) ≫ F) ↔
      PreservesFiniteLimitDiagrams (((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D) ≫ F) :=
    isLeftExact_iff_preservesFiniteLimitDiagrams hC₀D _
  have hLE_R : IsLeftExact ((𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι) ≫ F) ↔
      PreservesFiniteLimitDiagrams ((𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι) ≫ F) :=
    isLeftExact_iff_preservesFiniteLimitDiagrams hCD₀ _
  have hTFAE := productFiniteLimits_tfae ⟨c₀, hc₀⟩ ⟨d₀, hd₀⟩ F
  tfae_have 1 ↔ 2 := by
    rw [hLE_F, hLE_L, hLE_R]
    exact hTFAE.out 1 2
  tfae_have 2 ↔ 3 := by
    rw [hLE_L, hLE_R]
    exact hTFAE.out 2 3
  tfae_finish

end EquivalenceTwoThreeAndMain

end

end HigherToposTheory
