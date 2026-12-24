module

public import HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
public import HigherToposTheory.Chapter1.BisimplicialReedyInjective
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.CosimplicialSimplexReedy
public import HigherToposTheory.Chapter1.EnrichedModelCategories
public import HigherToposTheory.Chapter1.EnrichedQuillenAdjunctions
public import HigherToposTheory.Chapter1.HomotopyLeftKanExtension
public import HigherToposTheory.Chapter1.ReedyMatchingOpposite
public import HigherToposTheory.Chapter1.ReedyQuillenEquivalences
public import HigherToposTheory.Chapter1.SimplicialReedyModelStructure
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.End

import all HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.AlgebraicTopology.ModelCategory.Opposite
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Homotopy colimits and geometric realization of simplicial objects

[HTT Corollary A.2.9.30](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=867)
(April 9, 2017, printed pp. 849–850).

Let `A` be a combinatorial simplicial model category and `X : SimplexCategoryᵒᵖ ⥤ A` a
simplicial object of `A`.

1. Using the weighted coend `|X| = ∫_{Δᵒᵖ} (X_n ⊗ Δ[n])` and a projectively cofibrant
   replacement `R : ProjectiveCofibrantReplacement X`, the augmentation
   `α : |R.diagram| ⟶ colimit R.diagram` is a weak equivalence in `A`.
   In any localization `L : A ⥤ H` of `A` at its weak equivalences, this produces a canonical
   comparison morphism `γ : hocolim X ⟶ L.obj |X|`, independent of the choice of projective
   cofibrant replacement up to canonical isomorphism.
2. On simplicial objects `SimplexCategoryᵒᵖ ⥤ A`, the Reedy model structure exists and the
   geometric realization adjunction `|-| ⊣ (-)^Δ[•]` is a Quillen adjunction with respect to
   this Reedy model structure. In particular, `|-|` preserves weak equivalences between Reedy
   cofibrant simplicial objects, so `β : |R.diagram| ⟶ |X|` is a weak equivalence and `γ` is
   an isomorphism in `H` whenever `X` is Reedy cofibrant.
3. Specializing to `A = SSet` with the Kan–Quillen model structure recovers the weighted-coend
   comparison of HTT Example A.2.9.31 (`BisimplicialDiagonal.weightedGamma`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open HomotopicalAlgebra MorphismProperty
open HigherToposTheory.ReedyCategory
open scoped Simplicial

universe w v u

namespace HigherToposTheory.SimplicialHomotopyColimitRealization

noncomputable section

/-! ## Section 1: Weighted coend, geometric realization, and the augmentation `α` -/

section Realization

variable {A : Type u} [Category.{v} A] [EnrichedOrdinaryCategory SSet.{w} A]

/-- The bifunctor `(mᵒᵖ, n) ↦ X_m ⊗ K_n` used to form a weighted coend of a simplicial object `X`
against a cosimplicial simplicial set `K`. -/
abbrev coendWeight (T : SimplicialTensorCotensor (C := A))
    (X : SimplexCategoryᵒᵖ ⥤ A) (K : SimplexCategory ⥤ SSet.{w}) :
    SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ A where
  obj m :=
    { obj n := (T.tensor.obj (X.obj m)).obj (K.obj n)
      map a := (T.tensor.obj (X.obj m)).map (K.map a)
      map_id n := by simp
      map_comp a b := by simp }
  map f :=
    { app n := (T.tensor.map (X.map f)).app (K.obj n)
      naturality n n' a := (T.tensor.map (X.map f)).naturality (K.map a) }
  map_id m := by ext n; simp
  map_comp f g := by ext n; simp

/-- The right adjoint to weighted coend, sending `Y` to `mᵒᵖ ↦ Y^{K_m}`. -/
abbrev cotensorWeightFunctor (T : SimplicialTensorCotensor (C := A))
    (K : SimplexCategory ⥤ SSet.{w}) : A ⥤ (SimplexCategoryᵒᵖ ⥤ A) where
  obj Y :=
    { obj m := (T.cotensor.obj (op (K.obj m.unop))).obj Y
      map a := (T.cotensor.map (K.map a.unop).op).app Y
      map_id m := by simp
      map_comp a b := by simp }
  map g :=
    { app m := (T.cotensor.obj (op (K.obj m.unop))).map g
      naturality m m' a := ((T.cotensor.map (K.map a.unop).op).naturality g).symm }
  map_id Y := by ext m; simp
  map_comp f g := by ext m; simp

/-- The right adjoint to geometric realization, sending `Y` to `mᵒᵖ ↦ Y^{Δ[m]}`. -/
abbrev cotensorSimplexFunctor (T : SimplicialTensorCotensor (C := A)) :
    A ⥤ (SimplexCategoryᵒᵖ ⥤ A) :=
  cotensorWeightFunctor T SSet.stdSimplex.{w}

/-- The tensor–cotensor bijection `(X ⊗ K ⟶ Y) ≃ (X ⟶ Y^K)`, stated for `(T.tensor.obj X).obj K`. -/
@[expose] def tensorCotensorEquiv (T : SimplicialTensorCotensor (C := A)) {X Y : A}
    {K : SSet.{w}} :
    ((T.tensor.obj X).obj K ⟶ Y) ≃ (X ⟶ (T.cotensor.obj (op K)).obj Y) :=
  T.tensorCotensor.homEquiv

theorem tensorCotensorEquiv_naturality_left (T : SimplicialTensorCotensor (C := A))
    {X X' Y : A} {K : SSet.{w}} (f : X' ⟶ X) (g : (T.tensor.obj X).obj K ⟶ Y) :
    tensorCotensorEquiv T ((T.tensor.map f).app K ≫ g) = f ≫ tensorCotensorEquiv T g :=
  T.tensorCotensor.homEquiv_naturality_two (X₁ := K) f g

theorem tensorCotensorEquiv_naturality_weight (T : SimplicialTensorCotensor (C := A))
    {X Y : A} {K K' : SSet.{w}} (k : K ⟶ K') (g : (T.tensor.obj X).obj K' ⟶ Y) :
    tensorCotensorEquiv T ((T.tensor.obj X).map k ≫ g) =
      tensorCotensorEquiv T g ≫ (T.cotensor.map k.op).app Y :=
  T.tensorCotensor.homEquiv_naturality_one (X₂ := X) k g

theorem tensorCotensorEquiv_naturality_right (T : SimplicialTensorCotensor (C := A))
    {X Y Y' : A} {K : SSet.{w}} (g : (T.tensor.obj X).obj K ⟶ Y) (h : Y ⟶ Y') :
    tensorCotensorEquiv T (g ≫ h) = tensorCotensorEquiv T g ≫ (T.cotensor.obj (op K)).map h :=
  T.tensorCotensor.homEquiv_naturality_three (X₁ := K) (X₂ := X) h g

theorem tensorCotensorEquiv_symm_naturality_left (T : SimplicialTensorCotensor (C := A))
    {X X' Y : A} {K : SSet.{w}} (f : X' ⟶ X) (g : X ⟶ (T.cotensor.obj (op K)).obj Y) :
    (tensorCotensorEquiv T).symm (f ≫ g) =
      (T.tensor.map f).app K ≫ (tensorCotensorEquiv T).symm g := by
  apply (tensorCotensorEquiv T).injective
  rw [tensorCotensorEquiv_naturality_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem tensorCotensorEquiv_symm_naturality_weight (T : SimplicialTensorCotensor (C := A))
    {X Y : A} {K K' : SSet.{w}} (k : K ⟶ K') (g : X ⟶ (T.cotensor.obj (op K')).obj Y) :
    (tensorCotensorEquiv T).symm (g ≫ (T.cotensor.map k.op).app Y) =
      (T.tensor.obj X).map k ≫ (tensorCotensorEquiv T).symm g := by
  apply (tensorCotensorEquiv T).injective
  rw [tensorCotensorEquiv_naturality_weight, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem tensorCotensorEquiv_symm_naturality_right (T : SimplicialTensorCotensor (C := A))
    {X Y Y' : A} {K : SSet.{w}} (g : X ⟶ (T.cotensor.obj (op K)).obj Y) (h : Y ⟶ Y') :
    (tensorCotensorEquiv T).symm (g ≫ (T.cotensor.obj (op K)).map h) =
      (tensorCotensorEquiv T).symm g ≫ h := by
  apply (tensorCotensorEquiv T).injective
  rw [tensorCotensorEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

@[reassoc]
theorem tensorPointIso_hom_naturality (T : SimplicialTensorCotensor (C := A))
    {X Y : A} (g : X ⟶ Y) :
    (T.tensor.map g).app Δ[0] ≫ (T.tensorPointIso Y).hom =
      (T.tensorPointIso X).hom ≫ g := by
  rw [← cancel_epi (T.tensorPointIso X).inv, T.tensorPointIso_inv_naturality_assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- The right-adjoint mate of `realizationToColimit`: the constant-to-cotensor transformation
`const Y ⟶ (mᵒᵖ ↦ Y^{Δ[m]})`. -/
@[expose] def constToCotensorSimplex (T : SimplicialTensorCotensor (C := A)) (Y : A) :
    (Functor.const SimplexCategoryᵒᵖ).obj Y ⟶ (cotensorSimplexFunctor T).obj Y where
  app m := tensorCotensorEquiv T
    ((T.tensor.obj Y).map (SSet.stdSimplex.isTerminalObj₀.from _) ≫ (T.tensorPointIso Y).hom)
  naturality {m n} a := by
    refine (Category.id_comp _).trans ?_
    apply (tensorCotensorEquiv T).symm.injective
    rw [tensorCotensorEquiv_symm_naturality_weight, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    dsimp only [Functor.const_obj_obj]
    rw [← CategoryTheory.Functor.map_comp_assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.map a.unop ≫ _)
        (SSet.stdSimplex.isTerminalObj₀.from _)]

theorem constToCotensorSimplex_app (T : SimplicialTensorCotensor (C := A)) (Y : A)
    (m : SimplexCategoryᵒᵖ) :
    (constToCotensorSimplex T Y).app m = tensorCotensorEquiv T
      ((T.tensor.obj Y).map (SSet.stdSimplex.isTerminalObj₀.from _) ≫ (T.tensorPointIso Y).hom) :=
  rfl

theorem tensorProjection_naturality (T : SimplicialTensorCotensor (C := A)) {X Y : A}
    (h : X ⟶ Y) (K : SSet.{w}) :
    (T.tensor.map h).app K ≫ (T.tensor.obj Y).map (SSet.stdSimplex.isTerminalObj₀.from K) ≫
        (T.tensorPointIso Y).hom =
      (T.tensor.obj X).map (SSet.stdSimplex.isTerminalObj₀.from K) ≫
        (T.tensorPointIso X).hom ≫ h := by
  rw [← NatTrans.naturality_assoc, tensorPointIso_hom_naturality]

section Coend

variable [HasColimitsOfSize.{0, 0} A]

/-- The weighted coend `∫_{Δᵒᵖ} (X_• ⊗ K^•)` of a simplicial object `X` against a cosimplicial
simplicial set `K`. -/
abbrev weightedCoend (T : SimplicialTensorCotensor (C := A))
    (X : SimplexCategoryᵒᵖ ⥤ A) (K : SimplexCategory ⥤ SSet.{w}) : A :=
  coend (coendWeight T X K)

/-- The simplicial geometric realization `|X| = ∫_{Δᵒᵖ} (X_• ⊗ Δ^•)`. -/
abbrev realization (T : SimplicialTensorCotensor (C := A)) (X : SimplexCategoryᵒᵖ ⥤ A) : A :=
  weightedCoend T X SSet.stdSimplex.{w}

/-- The coprojection `X_m ⊗ K_m ⟶ ∫_{Δᵒᵖ} (X_• ⊗ K^•)`. -/
@[expose] def weightedCoendι (T : SimplicialTensorCotensor (C := A))
    (X : SimplexCategoryᵒᵖ ⥤ A) (K : SimplexCategory ⥤ SSet.{w}) (m : SimplexCategory) :
    (T.tensor.obj (X.obj (op m))).obj (K.obj m) ⟶ weightedCoend T X K :=
  coend.ι (coendWeight T X K) m

/-- The coend relation for `weightedCoendι`. -/
@[reassoc]
theorem weightedCoendι_condition (T : SimplicialTensorCotensor (C := A))
    (X : SimplexCategoryᵒᵖ ⥤ A) (K : SimplexCategory ⥤ SSet.{w}) {m n : SimplexCategory}
    (a : m ⟶ n) :
    (T.tensor.map (X.map a.op)).app (K.obj m) ≫ weightedCoendι T X K m =
      (T.tensor.obj (X.obj (op n))).map (K.map a) ≫ weightedCoendι T X K n :=
  coend.condition (coendWeight T X K) a

theorem weightedCoend_hom_ext {T : SimplicialTensorCotensor (C := A)}
    {X : SimplexCategoryᵒᵖ ⥤ A} {K : SimplexCategory ⥤ SSet.{w}} {Y : A}
    {f g : weightedCoend T X K ⟶ Y}
    (h : ∀ m, weightedCoendι T X K m ≫ f = weightedCoendι T X K m ≫ g) : f = g :=
  coend.hom_ext h

/-- The morphism out of a weighted coend determined by a compatible family. -/
@[expose] def weightedCoendDesc (T : SimplicialTensorCotensor (C := A))
    (X : SimplexCategoryᵒᵖ ⥤ A) (K : SimplexCategory ⥤ SSet.{w}) {Y : A}
    (f : ∀ m : SimplexCategory, (T.tensor.obj (X.obj (op m))).obj (K.obj m) ⟶ Y)
    (hf : ∀ ⦃m n : SimplexCategory⦄ (a : m ⟶ n),
      (T.tensor.map (X.map a.op)).app (K.obj m) ≫ f m =
        (T.tensor.obj (X.obj (op n))).map (K.map a) ≫ f n) :
    weightedCoend T X K ⟶ Y :=
  coend.desc f hf

@[reassoc (attr := simp)]
theorem weightedCoendι_desc (T : SimplicialTensorCotensor (C := A))
    (X : SimplexCategoryᵒᵖ ⥤ A) (K : SimplexCategory ⥤ SSet.{w}) {Y : A}
    (f : ∀ m : SimplexCategory, (T.tensor.obj (X.obj (op m))).obj (K.obj m) ⟶ Y)
    (hf : ∀ ⦃m n : SimplexCategory⦄ (a : m ⟶ n),
      (T.tensor.map (X.map a.op)).app (K.obj m) ≫ f m =
        (T.tensor.obj (X.obj (op n))).map (K.map a) ≫ f n) (m : SimplexCategory) :
    weightedCoendι T X K m ≫ weightedCoendDesc T X K f hf = f m :=
  coend.ι_desc (F := coendWeight T X K) f hf m

/-- The functorial map on weighted coends induced by a map of simplicial objects. -/
@[expose] def weightedCoendMap (T : SimplicialTensorCotensor (C := A))
    (K : SimplexCategory ⥤ SSet.{w}) {X Y : SimplexCategoryᵒᵖ ⥤ A} (f : X ⟶ Y) :
    weightedCoend T X K ⟶ weightedCoend T Y K :=
  weightedCoendDesc T X K
    (fun m ↦ (T.tensor.map (f.app (op m))).app (K.obj m) ≫ weightedCoendι T Y K m)
    (fun m n a ↦ by
      rw [← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp, f.naturality, CategoryTheory.Functor.map_comp,
        NatTrans.comp_app_assoc, weightedCoendι_condition, ← NatTrans.naturality_assoc])

@[reassoc (attr := simp)]
theorem weightedCoendι_map (T : SimplicialTensorCotensor (C := A))
    (K : SimplexCategory ⥤ SSet.{w}) {X Y : SimplexCategoryᵒᵖ ⥤ A} (f : X ⟶ Y)
    (m : SimplexCategory) :
    weightedCoendι T X K m ≫ weightedCoendMap T K f =
      (T.tensor.map (f.app (op m))).app (K.obj m) ≫ weightedCoendι T Y K m :=
  weightedCoendι_desc _ _ _ _ _ m

/-- The functorial map on geometric realization `|f| : |X| ⟶ |Y|`. -/
abbrev realizationMap (T : SimplicialTensorCotensor (C := A))
    {X Y : SimplexCategoryᵒᵖ ⥤ A} (f : X ⟶ Y) :
    realization T X ⟶ realization T Y :=
  weightedCoendMap T SSet.stdSimplex.{w} f

/-- The weighted coend as a functor `(SimplexCategoryᵒᵖ ⥤ A) ⥤ A`. -/
abbrev weightedCoendFunctor (T : SimplicialTensorCotensor (C := A))
    (K : SimplexCategory ⥤ SSet.{w}) : (SimplexCategoryᵒᵖ ⥤ A) ⥤ A where
  obj X := weightedCoend T X K
  map f := weightedCoendMap T K f
  map_id X := by
    apply weightedCoend_hom_ext
    intro m
    rw [weightedCoendι_map, NatTrans.id_app, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      Category.comp_id]
  map_comp f g := by
    apply weightedCoend_hom_ext
    intro m
    rw [weightedCoendι_map, weightedCoendι_map_assoc, weightedCoendι_map, NatTrans.comp_app,
      CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc]

/-- The geometric realization functor `|-| : (SimplexCategoryᵒᵖ ⥤ A) ⥤ A`. -/
abbrev realizationFunctor (T : SimplicialTensorCotensor (C := A)) :
    (SimplexCategoryᵒᵖ ⥤ A) ⥤ A :=
  weightedCoendFunctor T SSet.stdSimplex.{w}

omit [HasColimitsOfSize.{0, 0} A] in
theorem weightedCoendHomEquiv_compat (T : SimplicialTensorCotensor (C := A))
    (K : SimplexCategory ⥤ SSet.{w}) (X : SimplexCategoryᵒᵖ ⥤ A) (Y : A)
    (g : X ⟶ (cotensorWeightFunctor T K).obj Y) ⦃m n : SimplexCategory⦄ (a : m ⟶ n) :
    (T.tensor.map (X.map a.op)).app (K.obj m) ≫ (tensorCotensorEquiv T).symm (g.app (op m)) =
      (T.tensor.obj (X.obj (op n))).map (K.map a) ≫ (tensorCotensorEquiv T).symm (g.app (op n)) := by
  rw [← tensorCotensorEquiv_symm_naturality_left, ← tensorCotensorEquiv_symm_naturality_weight]
  exact congrArg (tensorCotensorEquiv T).symm (g.naturality a.op)

/-- The hom-set bijection exhibiting `weightedCoendFunctor T K ⊣ cotensorWeightFunctor T K`. -/
@[expose] def weightedCoendHomEquiv (T : SimplicialTensorCotensor (C := A))
    (K : SimplexCategory ⥤ SSet.{w}) (X : SimplexCategoryᵒᵖ ⥤ A) (Y : A) :
    (weightedCoend T X K ⟶ Y) ≃ (X ⟶ (cotensorWeightFunctor T K).obj Y) where
  toFun f :=
    { app m := tensorCotensorEquiv T (weightedCoendι T X K m.unop ≫ f)
      naturality {m n} a := by
        apply (tensorCotensorEquiv T).symm.injective
        rw [tensorCotensorEquiv_symm_naturality_left, tensorCotensorEquiv_symm_naturality_weight,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ f) (weightedCoendι_condition T X K a.unop) }
  invFun g :=
    weightedCoendDesc T X K (fun m ↦ (tensorCotensorEquiv T).symm (g.app (op m)))
      (weightedCoendHomEquiv_compat T K X Y g)
  left_inv f := by
    apply weightedCoend_hom_ext
    intro m
    exact (weightedCoendι_desc T X K _ _ m).trans ((tensorCotensorEquiv T).symm_apply_apply _)
  right_inv g := by
    ext m
    exact (congrArg (tensorCotensorEquiv T) (weightedCoendι_desc T X K _ _ m.unop)).trans
      ((tensorCotensorEquiv T).apply_symm_apply _)

theorem weightedCoendHomEquiv_apply_app (T : SimplicialTensorCotensor (C := A))
    (K : SimplexCategory ⥤ SSet.{w}) (X : SimplexCategoryᵒᵖ ⥤ A) (Y : A)
    (f : weightedCoend T X K ⟶ Y) (m : SimplexCategoryᵒᵖ) :
    ((weightedCoendHomEquiv T K X Y) f).app m =
      tensorCotensorEquiv T (weightedCoendι T X K m.unop ≫ f) :=
  rfl

@[reassoc]
theorem ι_weightedCoendHomEquiv_symm (T : SimplicialTensorCotensor (C := A))
    (K : SimplexCategory ⥤ SSet.{w}) (X : SimplexCategoryᵒᵖ ⥤ A) (Y : A)
    (g : X ⟶ (cotensorWeightFunctor T K).obj Y) (m : SimplexCategory) :
    weightedCoendι T X K m ≫ (weightedCoendHomEquiv T K X Y).symm g =
      (tensorCotensorEquiv T).symm (g.app (op m)) :=
  weightedCoendι_desc T X K (fun m ↦ (tensorCotensorEquiv T).symm (g.app (op m)))
    (weightedCoendHomEquiv_compat T K X Y g) m

/-- The weighted coend functor `∫_{Δᵒᵖ} (- ⊗ K^•)` is left adjoint to the cotensor diagram
functor `Y ↦ (mᵒᵖ ↦ Y^{K_m})`. -/
@[expose] def weightedCoendAdjunction (T : SimplicialTensorCotensor (C := A))
    (K : SimplexCategory ⥤ SSet.{w}) :
    weightedCoendFunctor T K ⊣ cotensorWeightFunctor T K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := weightedCoendHomEquiv T K
      homEquiv_naturality_left_symm := fun {X X' Y} f g ↦ by
        apply weightedCoend_hom_ext
        intro m
        rw [ι_weightedCoendHomEquiv_symm, weightedCoendι_map_assoc,
          ι_weightedCoendHomEquiv_symm, NatTrans.comp_app, tensorCotensorEquiv_symm_naturality_left]
      homEquiv_naturality_right := fun {X Y Z} f g ↦ by
        ext m
        rw [NatTrans.comp_app, weightedCoendHomEquiv_apply_app, weightedCoendHomEquiv_apply_app,
          ← Category.assoc, tensorCotensorEquiv_naturality_right] }

theorem weightedCoendAdjunction_homEquiv (T : SimplicialTensorCotensor (C := A))
    (K : SimplexCategory ⥤ SSet.{w}) (X : SimplexCategoryᵒᵖ ⥤ A) (Y : A) :
    (weightedCoendAdjunction T K).homEquiv X Y = weightedCoendHomEquiv T K X Y :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) X) Y

/-- Geometric realization is left adjoint to `cotensorSimplexFunctor`. -/
abbrev realizationAdjunction (T : SimplicialTensorCotensor (C := A)) :
    realizationFunctor T ⊣ cotensorSimplexFunctor T :=
  weightedCoendAdjunction T SSet.stdSimplex.{w}

/-- The component `X_m ⊗ Δ[m] ⟶ X_m ⊗ Δ[0] ≅ X_m ⟶ colimit X` of the augmentation. -/
@[expose] def realizationToColimitComponent (T : SimplicialTensorCotensor (C := A))
    (X : SimplexCategoryᵒᵖ ⥤ A) (m : SimplexCategory) :
    (T.tensor.obj (X.obj (op m))).obj (SSet.stdSimplex.{w}.obj m) ⟶ colimit X :=
  (T.tensor.obj (X.obj (op m))).map (SSet.stdSimplex.isTerminalObj₀.from _) ≫
    (T.tensorPointIso (X.obj (op m))).hom ≫ colimit.ι X (op m)

/-- The canonical augmentation `α : |X| ⟶ colimit X` of HTT Corollary A.2.9.30. It is the
composite of the map `∫_{Δᵒᵖ} (X_• ⊗ Δ^•) ⟶ ∫_{Δᵒᵖ} (X_• ⊗ *)` induced by `Δ^• ⟶ *` with the
canonical identification `∫_{Δᵒᵖ} (X_• ⊗ *) ≅ colimit X`; on the summand of degree `m` it is
`X_m ⊗ Δ[m] ⟶ X_m ⊗ Δ[0] ≅ X_m ⟶ colimit X`. -/
@[expose] def realizationToColimit (T : SimplicialTensorCotensor (C := A))
    (X : SimplexCategoryᵒᵖ ⥤ A) :
    realization T X ⟶ colimit X :=
  weightedCoendDesc T X SSet.stdSimplex.{w} (realizationToColimitComponent T X) (by
    intro m n a
    simp only [realizationToColimitComponent]
    rw [← NatTrans.naturality_assoc, tensorPointIso_hom_naturality_assoc, colimit.w,
      ← CategoryTheory.Functor.map_comp_assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.map a ≫ _)
        (SSet.stdSimplex.isTerminalObj₀.from _)])

@[reassoc (attr := simp)]
theorem ι_realizationToColimit (T : SimplicialTensorCotensor (C := A))
    (X : SimplexCategoryᵒᵖ ⥤ A) (m : SimplexCategory) :
    weightedCoendι T X SSet.stdSimplex.{w} m ≫ realizationToColimit T X =
      (T.tensor.obj (X.obj (op m))).map (SSet.stdSimplex.isTerminalObj₀.from _) ≫
        (T.tensorPointIso (X.obj (op m))).hom ≫ colimit.ι X (op m) :=
  weightedCoendι_desc _ _ _ _ _ m

/-- The augmentation `α : |X| ⟶ colimit X` is natural in `X`. -/
@[reassoc]
theorem realizationToColimit_natural (T : SimplicialTensorCotensor (C := A))
    {X Y : SimplexCategoryᵒᵖ ⥤ A} (f : X ⟶ Y) :
    realizationMap T f ≫ realizationToColimit T Y =
      realizationToColimit T X ≫ colimMap f := by
  apply weightedCoend_hom_ext
  intro m
  rw [weightedCoendι_map_assoc, ι_realizationToColimit, ι_realizationToColimit_assoc,
    ι_colimMap, ← NatTrans.naturality_assoc, tensorPointIso_hom_naturality_assoc]

omit [EnrichedOrdinaryCategory SSet.{w} A] [HasColimitsOfSize.{0, 0} A] in
private theorem colimConstAdj_homEquiv_app {J : Type*} [Category* J] [HasColimitsOfShape J A]
    {X : J ⥤ A} {Y : A} (g : colimit X ⟶ Y) (m : J) :
    ((colimConstAdj.homEquiv X Y) g).app m = colimit.ι X m ≫ g := by
  rw [Adjunction.homEquiv_unit]
  rfl

/-- Under `realizationAdjunction` and `colimConstAdj`, precomposing by `realizationToColimit`
corresponds to postcomposing by `constToCotensorSimplex`. -/
theorem realizationToColimit_mates (T : SimplicialTensorCotensor (C := A))
    {X : SimplexCategoryᵒᵖ ⥤ A} {Y : A} (g : colimit X ⟶ Y) :
    (realizationAdjunction T).homEquiv X Y (realizationToColimit T X ≫ g) =
      colimConstAdj.homEquiv X Y g ≫ constToCotensorSimplex T Y := by
  ext ⟨m⟩
  rw [weightedCoendAdjunction_homEquiv, weightedCoendHomEquiv_apply_app, NatTrans.comp_app,
    colimConstAdj_homEquiv_app, constToCotensorSimplex_app,
    ← tensorCotensorEquiv_naturality_left, ι_realizationToColimit_assoc]
  congr 1
  simp only [Opposite.unop_op]
  exact (tensorProjection_naturality T _ _).symm

end Coend

end Realization

/-! ## Section 2: Projective Quillen adjunctions and weak equivalence of `α` -/

section ProjectiveAugmentation

variable {A : Type u} [Category.{v} A] [EnrichedOrdinaryCategory SSet.{w} A] [ModelCategory A]

/-- The universe-lifted copy of `SimplexCategoryᵒᵖ` matching the local presentability universe `w`. -/
abbrev SmallSimplexOp := AsSmall.{w} SimplexCategoryᵒᵖ

/-- Reindexing equivalence between ordinary simplicial objects and `w`-small-indexed ones. -/
@[expose] def reindex : (SimplexCategoryᵒᵖ ⥤ A) ≌ (SmallSimplexOp.{w} ⥤ A) :=
  (AsSmall.equiv : SimplexCategoryᵒᵖ ≌ SmallSimplexOp.{w}).congrLeft

/-- Cotensoring with any simplicial set preserves fibrations and trivial fibrations. -/
private theorem cotensor_preserves_fibrations (T : SimplicialTensorCotensor (C := A))
    (hT : T.IsModelCompatible) (K : SSet.{w}) {X Y : A} (p : X ⟶ Y) :
    (fibrations A p → fibrations A ((T.cotensor.obj (op K)).map p)) ∧
    (trivialFibrations A p → trivialFibrations A ((T.cotensor.obj (op K)).map p)) := by
  let := kanQuillenModelCategory.{w}
  have hax : PushoutProductModelAxiom T.tensor :=
    T.isModelCompatible_iff_pushoutProductModelAxiom.1 hT
  have hK : Cofibration (initial.to K) :=
    (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
  have hL (U V : A) (i : U ⟶ V) (hi : Cofibration i) :
      Cofibration ((T.tensor.flip.obj K).map i) ∧
        (WeakEquivalence i → trivialCofibrations A ((T.tensor.flip.obj K).map i)) := by
    let P := Functor.PushoutObjObj.ofIsInitialRight T.tensor i (initial.to K) initialIsInitial
    obtain ⟨hc, ht⟩ := hax i (initial.to K) P hi hK
    exact ⟨hc, fun hw ↦ ht (Or.inl hw)⟩
  constructor
  · intro hp
    rw [← trivialCofibrations_rlp] at hp ⊢
    intro U V i hi
    have hhi := (mem_trivialCofibrations_iff i).1 hi
    exact ((T.tensorCotensor.adj K).hasLiftingProperty_iff i p).1
      (hp _ ((hL U V i hhi.1).2 hhi.2))
  · intro hp
    rw [← cofibrations_rlp] at hp ⊢
    intro U V i hi
    exact ((T.tensorCotensor.adj K).hasLiftingProperty_iff i p).1
      (hp _ ((cofibration_iff _).1 (hL U V i ((cofibration_iff i).2 hi)).1))

/-- Precomposing the cotensor of a fibrant object by a simplicial anodyne map is a trivial
fibration in `A`. -/
private theorem cotensor_map_trivialFibration_of_anodyne (T : SimplicialTensorCotensor (C := A))
    (hT : T.IsModelCompatible) {K L : SSet.{w}} (j : K ⟶ L) (hj : SSet.anodyneExtensions j)
    (Y : A) [IsFibrant Y] :
    trivialFibrations A ((T.cotensor.map j.op).app Y) := by
  have hjMono : Mono j :=
    (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).1 hj |>.1
  rw [← cofibrations_rlp]
  intro U V i hi
  have hi' : Cofibration i := (cofibration_iff i).2 hi
  have hP : trivialCofibrations A (T.pushoutProduct i j) :=
    hT.2 i j hi' hjMono (Or.inr hj)
  have hterm : fibrations A (terminal.from Y) := mem_fibrations _
  rw [← trivialCofibrations_rlp] at hterm
  have hlift : HasLiftingProperty (T.pushoutProduct i j) (terminal.from Y) := hterm _ hP
  have hcot : HasLiftingProperty i (T.cotensorComparison j (terminal.from Y)) :=
    (T.hasLiftingProperty_cotensorComparison i j (terminal.from Y)).1 hlift
  have (M : SSet.{w}) : (T.cotensor.obj (op M)).IsRightAdjoint :=
    (T.tensorCotensor.adj M).isRightAdjoint
  let Q := Functor.PullbackObjObj.ofIsTerminal T.cotensor j (terminal.from Y) terminalIsTerminal
  let Q₀ := Functor.PullbackObjObj.ofHasPullback T.cotensor j (terminal.from Y)
  have hIso : Arrow.mk Q₀.π ≅ Arrow.mk Q.π :=
    Functor.PullbackObjObj.π_iso_of_iso_right (f₁ := Arrow.mk j)
      (f₃ := Arrow.mk (terminal.from Y)) (f₃' := Arrow.mk (terminal.from Y)) Q₀ Q (Iso.refl _)
  exact HasLiftingProperty.of_arrow_iso_right i hIso

omit [ModelCategory A] in
private theorem isIso_tensorCotensorEquiv_tensorPointIso (T : SimplicialTensorCotensor (C := A))
    (Y : A) :
    IsIso (tensorCotensorEquiv T (T.tensorPointIso Y).hom) := by
  refine ⟨(T.tensorPointIso _).inv ≫ (tensorCotensorEquiv T).symm (𝟙 _), ?_, ?_⟩
  · rw [← T.tensorPointIso_inv_naturality_assoc, ← tensorCotensorEquiv_symm_naturality_left,
      Category.comp_id, Equiv.symm_apply_apply, Iso.inv_hom_id]
  · rw [← tensorCotensorEquiv_naturality_left, tensorPointIso_hom_naturality,
      Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]

omit [ModelCategory A] in
/-- For any `Y : A`, `Y ⟶ Y^{Δ[0]}` is an isomorphism. -/
private theorem isIso_constToCotensorSimplex_zero (T : SimplicialTensorCotensor (C := A))
    (Y : A) :
    IsIso ((constToCotensorSimplex T Y).app (op ⦋0⦌)) := by
  have h0 : (SSet.stdSimplex.isTerminalObj₀.from Δ[0] : (Δ[0] : SSet.{w}) ⟶ Δ[0]) = 𝟙 _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [constToCotensorSimplex_app]
  erw [h0]
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact isIso_tensorCotensorEquiv_tensorPointIso T Y

/-- For any fibrant `Y : A`, `constToCotensorSimplex T Y` is a pointwise weak equivalence. -/
theorem diagramWeakEquivalences_constToCotensorSimplex (T : SimplicialTensorCotensor (C := A))
    (hT : T.IsModelCompatible) (Y : A) [IsFibrant Y] :
    diagramWeakEquivalences SimplexCategoryᵒᵖ A (constToCotensorSimplex T Y) := by
  intro m
  let v : (Δ[0] : SSet.{w}) ⟶ SSet.stdSimplex.obj m.unop :=
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ m.unop 0)
  have hv_anod : SSet.anodyneExtensions v :=
    (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences v).2
      ⟨SSet.stdSimplex.isTerminalObj₀.mono_from _, simplicialGeometricWeakEquivalences_stdSimplex v⟩
  have hv : weakEquivalences A ((T.cotensor.map v.op).app Y) :=
    (weakEquivalence_iff _).1 ((mem_trivialFibrations_iff _).1
      (cotensor_map_trivialFibration_of_anodyne T hT v hv_anod Y)).2
  have hfac : (constToCotensorSimplex T Y).app m ≫ (T.cotensor.map v.op).app Y =
      (constToCotensorSimplex T Y).app (op ⦋0⦌) := by
    have h := (constToCotensorSimplex T Y).naturality (SimplexCategory.const ⦋0⦌ m.unop 0).op
    change 𝟙 Y ≫ (constToCotensorSimplex T Y).app (op ⦋0⦌) =
      (constToCotensorSimplex T Y).app m ≫ (T.cotensor.map v.op).app Y at h
    rw [Category.id_comp] at h
    exact h.symm
  have : IsIso ((constToCotensorSimplex T Y).app (op ⦋0⦌)) :=
    isIso_constToCotensorSimplex_zero T Y
  have h0 : weakEquivalences A ((constToCotensorSimplex T Y).app (op ⦋0⦌)) :=
    (weakEquivalences A).of_isIso _
  exact (weakEquivalences A).of_postcomp _ _ hv (hfac ▸ h0)

section WithProjectiveModel

variable [HasColimitsOfSize.{0, 0} A]

omit [EnrichedOrdinaryCategory SSet.{w} A] [HasColimitsOfSize.{0, 0} A] in
private theorem isQuillen_of_right_projective
    [ModelCategory (SmallSimplexOp.{w} ⥤ A)]
    (hFib : fibrations (SmallSimplexOp.{w} ⥤ A) = projectiveFibrations SmallSimplexOp.{w} A)
    (hWeak : weakEquivalences (SmallSimplexOp.{w} ⥤ A) =
      diagramWeakEquivalences SmallSimplexOp.{w} A)
    {L : (SmallSimplexOp.{w} ⥤ A) ⥤ A} {R : A ⥤ (SmallSimplexOp.{w} ⥤ A)} (adj : L ⊣ R)
    (hf : ∀ ⦃X Y : A⦄ (p : X ⟶ Y),
      fibrations A p → ∀ m, fibrations A ((R.map p).app m))
    (ht : ∀ ⦃X Y : A⦄ (p : X ⟶ Y),
      trivialFibrations A p → ∀ m, trivialFibrations A ((R.map p).app m)) :
    IsQuillenAdjunction adj where
  map_cofibration := by
    intro U V i hi
    rw [← trivialFibrations_llp] at hi ⊢
    intro X Y p hp
    apply (adj.hasLiftingProperty_iff i p).2
    refine hi _ ⟨?_, ?_⟩
    · rw [hFib]; exact fun m ↦ (ht p hp m).1
    · rw [hWeak]; exact fun m ↦ (ht p hp m).2
  map_trivialCofibration := by
    intro U V i hi
    rw [← fibrations_llp] at hi ⊢
    intro X Y p hp
    apply (adj.hasLiftingProperty_iff i p).2
    refine hi _ ?_
    rw [hFib]; exact hf p hp

omit [EnrichedOrdinaryCategory SSet.{w} A] [HasColimitsOfSize.{0, 0} A] in
private def quillenMates {C D : Type*} [Category* C] [Category* D]
    [ModelCategory C] [ModelCategory D] {L : C ⥤ D} {R : D ⥤ C}
    {adj : L ⊣ R} (h : IsQuillenAdjunction adj) (F : C) (Y : D)
    [IsCofibrant F] [IsFibrant Y] :
    ((weakEquivalences D).Q.obj (L.obj F) ⟶ (weakEquivalences D).Q.obj Y) ≃
      ((weakEquivalences C).Q.obj F ⟶ (weakEquivalences C).Q.obj (R.obj Y)) :=
  ((asIso (h.leftComparison.app F)).symm.homCongr (Iso.refl _)).trans
    ((h.derivedAdjunction.homEquiv ((weakEquivalences C).Q.obj F)
      ((weakEquivalences D).Q.obj Y)).trans
        ((Iso.refl _).homCongr (asIso (h.rightComparison.app Y)).symm))

omit [EnrichedOrdinaryCategory SSet.{w} A] [HasColimitsOfSize.{0, 0} A] in
private theorem quillenMates_map {C D : Type*} [Category* C] [Category* D]
    [ModelCategory C] [ModelCategory D] {L : C ⥤ D} {R : D ⥤ C}
    {adj : L ⊣ R} (h : IsQuillenAdjunction adj)
    {F : C} {Y : D} [IsCofibrant F] [IsFibrant Y] (g : L.obj F ⟶ Y) :
    quillenMates h F Y ((weakEquivalences D).Q.map g) =
      (weakEquivalences C).Q.map (adj.homEquiv F Y g) := by
  simp only [quillenMates, Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv,
    Iso.refl_hom, Iso.refl_inv, asIso_hom, Category.id_comp, Category.comp_id]
  rw [h.derived_homEquiv, Category.assoc, Iso.symm_hom]
  simp

private def smallRealization (T : SimplicialTensorCotensor (C := A)) :
    (SmallSimplexOp.{w} ⥤ A) ⥤ A :=
  reindex.inverse ⋙ realizationFunctor T

private def smallCotensorSimplex (T : SimplicialTensorCotensor (C := A)) :
    A ⥤ (SmallSimplexOp.{w} ⥤ A) :=
  cotensorSimplexFunctor T ⋙ reindex.functor

private def smallRealizationAdjunction (T : SimplicialTensorCotensor (C := A)) :
    smallRealization T ⊣ smallCotensorSimplex T :=
  reindex.symm.toAdjunction.comp (realizationAdjunction T)

set_option backward.isDefEq.respectTransparency false in
/-- If the universe-lifted simplicial diagram category carries the projective model structure,
then for every projectively cofibrant simplicial object `X' : SimplexCategoryᵒᵖ ⥤ A`, the
augmentation `α : |X'| ⟶ colimit X'` is a weak equivalence in `A`. -/
theorem weakEquivalence_realizationToColimit_of_projectiveModel
    (T : SimplicialTensorCotensor (C := A)) (hT : T.IsModelCompatible)
    (P : ModelCategory (SmallSimplexOp.{w} ⥤ A))
    (hFib : (letI := P; fibrations (SmallSimplexOp.{w} ⥤ A)) =
      projectiveFibrations SmallSimplexOp.{w} A)
    (hWeak : (letI := P; weakEquivalences (SmallSimplexOp.{w} ⥤ A)) =
      diagramWeakEquivalences SmallSimplexOp.{w} A)
    (hCof : (letI := P; cofibrations (SmallSimplexOp.{w} ⥤ A)) =
      projectiveCofibrations SmallSimplexOp.{w} A)
    (X : SimplexCategoryᵒᵖ ⥤ A) (hX : IsProjectivelyCofibrant X) :
    WeakEquivalence (realizationToColimit T X) := by
  let : ModelCategory (SmallSimplexOp.{w} ⥤ A) := P
  have : HasColimitsOfShape SmallSimplexOp.{w} A :=
    hasColimitsOfShape_of_equivalence (AsSmall.equiv : SimplexCategoryᵒᵖ ≌ SmallSimplexOp.{w})
  have hRealQ : IsQuillenAdjunction (smallRealizationAdjunction T) :=
    isQuillen_of_right_projective hFib hWeak (smallRealizationAdjunction T)
      (fun _ _ p hp m ↦ (cotensor_preserves_fibrations T hT _ p).1 hp)
      (fun _ _ p hp m ↦ (cotensor_preserves_fibrations T hT _ p).2 hp)
  have hColimQ : IsQuillenAdjunction (colimConstAdj (J := SmallSimplexOp.{w}) (C := A)) :=
    isQuillen_of_right_projective hFib hWeak colimConstAdj
      (fun _ _ _ hp _ ↦ hp) (fun _ _ _ hp _ ↦ hp)
  let F : SmallSimplexOp.{w} ⥤ A := reindex.functor.obj X
  have hF_proj : IsProjectivelyCofibrant F := by
    let i := (Functor.isInitialConst SimplexCategoryᵒᵖ (initialIsInitial (C := A))).to X
    let i' := (Functor.isInitialConst SmallSimplexOp.{w} (initialIsInitial (C := A))).to F
    have hi : projectiveCofibrations SimplexCategoryᵒᵖ A i := hX
    rw [IsProjectivelyCofibrant, projectiveCofibrations_iff]
    intro U V p hp hw
    let p₀ : reindex.inverse.obj U ⟶ reindex.inverse.obj V := reindex.inverse.map p
    have hp₀ : projectiveFibrations SimplexCategoryᵒᵖ A p₀ := fun m ↦ hp (AsSmall.up.obj m)
    have hw₀ : diagramWeakEquivalences SimplexCategoryᵒᵖ A p₀ := fun m ↦ hw (AsSmall.up.obj m)
    have hlift : HasLiftingProperty i p₀ := hi p₀ ⟨hp₀, hw₀⟩
    have hlift' : HasLiftingProperty (reindex.functor.map i) p :=
      (reindex.toAdjunction.hasLiftingProperty_iff i p).2 hlift
    have heq : Arrow.mk (reindex.functor.map i) ≅ Arrow.mk i' :=
      Arrow.isoMk
        ((Functor.isInitialConst SmallSimplexOp.{w} initialIsInitial).uniqueUpToIso
          ((Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).isInitialObj
            reindex.functor)).symm
        (Iso.refl F)
        (((Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).isInitialObj
          reindex.functor).hom_ext _ _)
    exact HasLiftingProperty.of_arrow_iso_left heq p
  have : IsCofibrant F := (isProjectivelyCofibrant_iff_isCofibrant hCof F).1 hF_proj
  have : IsCofibrant (colim.obj F) := by
    rw [isCofibrant_iff]
    have hc : cofibrations A (colim.map (initial.to F)) :=
      hColimQ.map_cofibration (initial.to F) (mem_cofibrations _)
    have he : Arrow.mk (colim.map (initial.to F)) ≅ Arrow.mk (initial.to (colim.obj F)) :=
      Arrow.isoMk (initialIsInitial.uniqueUpToIso (initialIsInitial.isInitialObj colim)).symm
        (Iso.refl _) ((initialIsInitial.isInitialObj colim).hom_ext _ _)
    exact (cofibration_iff _).2 (((cofibrations A).arrow_mk_iso_iff he).1 hc)
  let : (AsSmall.up : SimplexCategoryᵒᵖ ⥤ SmallSimplexOp.{w}).IsEquivalence :=
    (AsSmall.equiv : SimplexCategoryᵒᵖ ≌ SmallSimplexOp.{w}).isEquivalence_functor
  let eColim : colimit (reindex.inverse.obj F) ≅ colim.obj F :=
    Functor.Final.colimitIso (AsSmall.up : SimplexCategoryᵒᵖ ⥤ SmallSimplexOp.{w}) F
  let smallAug : (smallRealization T).obj F ⟶ colim.obj F :=
    realizationToColimit T (reindex.inverse.obj F) ≫ eColim.hom
  have hSmallAug : WeakEquivalence smallAug := by
    apply (weakEquivalence_iff_localization_isIso _).2
    apply isIso_of_coyoneda_map_bijective
    intro Z
    let Y₀ := (weakEquivalences A).Q.objPreimage Z
    let Y := FibrantObject.HoCat.resolutionObj Y₀
    let e₀ : (weakEquivalences A).Q.obj Y₀ ≅ Z := (weakEquivalences A).Q.objObjPreimageIso Z
    have : IsIso ((weakEquivalences A).Q.map (FibrantObject.HoCat.iResolutionObj Y₀)) :=
      (weakEquivalence_iff_localization_isIso _).1 inferInstance
    let e : Z ≅ (weakEquivalences A).Q.obj Y :=
      e₀.symm ≪≫ asIso ((weakEquivalences A).Q.map (FibrantObject.HoCat.iResolutionObj Y₀))
    let τ : (Functor.const SmallSimplexOp.{w}).obj Y ⟶ (smallCotensorSimplex T).obj Y :=
      { app m := (constToCotensorSimplex T Y).app (AsSmall.down.obj m)
        naturality {m n} a := (constToCotensorSimplex T Y).naturality (AsSmall.down.map a) }
    have hτ : WeakEquivalence τ := (weakEquivalence_iff _).2 <| by
      rw [hWeak]
      intro m
      exact diagramWeakEquivalences_constToCotensorSimplex T hT Y (AsSmall.down.obj m)
    have : IsIso ((weakEquivalences (SmallSimplexOp.{w} ⥤ A)).Q.map τ) :=
      (weakEquivalence_iff_localization_isIso _).1 hτ
    have hmates (f : colim.obj F ⟶ Y) :
        (smallRealizationAdjunction T).homEquiv F Y (smallAug ≫ f) =
          colimConstAdj.homEquiv F Y f ≫ τ := by
      ext ⟨m⟩
      rw [NatTrans.comp_app, colimConstAdj_homEquiv_app, smallRealizationAdjunction,
        Adjunction.comp_homEquiv]
      change (reindex.symm.toAdjunction.homEquiv F _
        ((realizationAdjunction T).homEquiv (reindex.inverse.obj F) Y (smallAug ≫ f))).app _ = _
      rw [Adjunction.homEquiv_unit, NatTrans.comp_app]
      have hunit : (reindex.{w} (A := A)).symm.toAdjunction.unit.app F = 𝟙 F := by
        ext ⟨k⟩
        simp [reindex, Equivalence.congrLeft, AsSmall.equiv]
        exact F.map_id _
      rw [hunit, NatTrans.id_app, Category.id_comp]
      change ((realizationAdjunction T).homEquiv (reindex.inverse.obj F) Y (smallAug ≫ f)).app m = _
      rw [Category.assoc, realizationToColimit_mates, NatTrans.comp_app, colimConstAdj_homEquiv_app]
      change (colimit.ι (reindex.inverse.obj F) m ≫ eColim.hom ≫ f) ≫
          (constToCotensorSimplex T Y).app m =
        (colimit.ι F (AsSmall.up.obj m) ≫ f) ≫ (constToCotensorSimplex T Y).app m
      rw [← Category.assoc (colimit.ι _ m)]
      congr 2
      exact Functor.Final.ι_colimitIso_hom AsSmall.up F m
    have hbij : Function.Bijective
        (fun g : (weakEquivalences A).Q.obj (colim.obj F) ⟶ (weakEquivalences A).Q.obj Y ↦
          (weakEquivalences A).Q.map smallAug ≫ g) := by
      let eqv := (quillenMates hColimQ F Y).trans
        (((Iso.refl _).homCongr (asIso ((weakEquivalences (SmallSimplexOp.{w} ⥤ A)).Q.map τ))).trans
          (quillenMates hRealQ F Y).symm)
      convert eqv.bijective using 1
      funext g
      obtain ⟨f, rfl⟩ := map_surjective_of_isLocalization (X := colim.obj F) (Y := Y)
        (weakEquivalences A).Q g
      apply (quillenMates hRealQ F Y).injective
      rw [← CategoryTheory.Functor.map_comp, quillenMates_map, hmates,
        CategoryTheory.Functor.map_comp]
      change _ = quillenMates hRealQ F Y ((quillenMates hRealQ F Y).symm
        (𝟙 _ ≫ quillenMates hColimQ F Y ((weakEquivalences A).Q.map f) ≫
          (weakEquivalences (SmallSimplexOp.{w} ⥤ A)).Q.map τ))
      rw [Equiv.apply_symm_apply, Category.id_comp, quillenMates_map]
    let d₁ := (Iso.refl ((weakEquivalences A).Q.obj (colim.obj F))).homCongr e
    let d₂ := (Iso.refl ((weakEquivalences A).Q.obj ((smallRealization T).obj F))).homCongr e.symm
    have hcomp_bij : (fun g : (weakEquivalences A).Q.obj (colim.obj F) ⟶ Z ↦
          (weakEquivalences A).Q.map smallAug ≫ g) =
        d₂ ∘ (fun g : (weakEquivalences A).Q.obj (colim.obj F) ⟶ (weakEquivalences A).Q.obj Y ↦
          (weakEquivalences A).Q.map smallAug ≫ g) ∘ d₁ := by
      funext f
      simp [d₁, d₂, Category.assoc]
    rw [hcomp_bij]
    exact d₂.bijective.comp (hbij.comp d₁.bijective)
  have : WeakEquivalence eColim.hom := (weakEquivalence_iff _).2 ((weakEquivalences A).of_isIso _)
  exact (weakEquivalence_postcomp_iff (realizationToColimit T X) eColim.hom).1 hSmallAug

omit [EnrichedOrdinaryCategory SSet.{w} A] [HasColimitsOfSize.{0, 0} A] in
/-- For a combinatorial simplicial model category `A`, every simplicial object admits a
projectively cofibrant replacement. -/
theorem exists_simplicialProjectiveReplacement (hComb : IsCombinatorialModelCategory.{w} A)
    (X : SimplexCategoryᵒᵖ ⥤ A) :
    Nonempty (ProjectiveCofibrantReplacement X) := by
  have : IsLocallyPresentable.{w} A := hComb.isLocallyPresentable
  obtain ⟨I, J, _, _, -, -, hI, hJ⟩ := hComb.exists_generators
  obtain ⟨R⟩ := exists_projectiveCofibrantReplacement hI hJ ((reindex.{w} (A := A)).functor.obj X)
  refine ⟨⟨(reindex.{w} (A := A)).inverse.obj R.diagram,
    (reindex.{w} (A := A)).inverse.map R.hom ≫ (reindex.{w} (A := A)).unitIso.inv.app X,
    fun m ↦ ?_, ?_⟩⟩
  · have hIso : IsIso (((reindex.{w} (A := A)).unitIso.inv.app X).app m) :=
      (((evaluation SimplexCategoryᵒᵖ A).obj m).mapIso
        ((reindex.{w} (A := A)).unitIso.app X).symm).isIso_hom
    exact (weakEquivalences A).comp_mem _ _ (R.weakEquivalence (AsSmall.up.obj m))
      ((weakEquivalences A).of_isIso _)
  · rw [IsProjectivelyCofibrant, projectiveCofibrations_iff]
    intro U V p hp hw
    have hp' : projectiveFibrations SmallSimplexOp.{w} A ((reindex.{w} (A := A)).functor.map p) :=
      fun m ↦ hp (AsSmall.down.obj m)
    have hw' : diagramWeakEquivalences SmallSimplexOp.{w} A
        ((reindex.{w} (A := A)).functor.map p) :=
      fun m ↦ hw (AsSmall.down.obj m)
    let i := (Functor.isInitialConst SmallSimplexOp.{w} (initialIsInitial (C := A))).to R.diagram
    let i₀ := (Functor.isInitialConst SimplexCategoryᵒᵖ (initialIsInitial (C := A))).to
      ((reindex.{w} (A := A)).inverse.obj R.diagram)
    have hlift : HasLiftingProperty i ((reindex.{w} (A := A)).functor.map p) :=
      R.cofibrant _ ⟨hp', hw'⟩
    have hlift' : HasLiftingProperty ((reindex.{w} (A := A)).inverse.map i) p :=
      ((reindex.{w} (A := A)).symm.toAdjunction.hasLiftingProperty_iff i p).2 hlift
    have heq : Arrow.mk ((reindex.{w} (A := A)).inverse.map i) ≅ Arrow.mk i₀ :=
      Arrow.isoMk
        ((Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).uniqueUpToIso
          ((Functor.isInitialConst SmallSimplexOp.{w} initialIsInitial).isInitialObj
            (reindex.{w} (A := A)).inverse)).symm
        (Iso.refl _)
        (((Functor.isInitialConst SmallSimplexOp.{w} initialIsInitial).isInitialObj
          (reindex.{w} (A := A)).inverse).hom_ext _ _)
    exact HasLiftingProperty.of_arrow_iso_left heq p

/-- For a combinatorial simplicial model category `A` and any projectively cofibrant simplicial
object `X' : SimplexCategoryᵒᵖ ⥤ A`, the augmentation `α : |X'| ⟶ colimit X'` is a weak
equivalence in `A`. -/
theorem weakEquivalence_realizationToColimit (T : SimplicialTensorCotensor (C := A))
    (hT : T.IsModelCompatible) (hComb : IsCombinatorialModelCategory.{w} A)
    (X : SimplexCategoryᵒᵖ ⥤ A) (hX : IsProjectivelyCofibrant X) :
    WeakEquivalence (realizationToColimit T X) := by
  have : IsLocallyPresentable.{w} A := hComb.isLocallyPresentable
  obtain ⟨I, J, _, _, -, -, hI, hJ⟩ := hComb.exists_generators
  obtain ⟨hFib, hWeak, hCof⟩ :=
    projectiveDiagramModelCategory_classes (J := SmallSimplexOp.{w}) I J hI hJ
  exact weakEquivalence_realizationToColimit_of_projectiveModel T hT _ hFib hWeak hCof X hX

end WithProjectiveModel

end ProjectiveAugmentation


/-! ## Section 3: Quillen realization with respect to the Reedy model structure -/

section SimplicialReedyRealization

variable {A : Type u} [Category.{v} A]
variable [ModelCategory A] [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} A]

section QuillenRealization

variable [EnrichedOrdinaryCategory SSet.{w} A]

/-- Direct equivalence `simplexOpReedy.MatchingIndex (op ⦋n⦌) ≌ (simplexLatchingIndex n)ᵒᵖ`. -/
private def simplexMatchingToOpLatching (n : ℕ) :
    simplexOpReedy.MatchingIndex (op ⦋n⦌) ≌ (simplexLatchingIndex n)ᵒᵖ where
  functor :=
    { obj a :=
        haveI : Mono a.obj.hom.unop :=
          SimplexCategory.mono_iff_injective.2
            ((simplexReedyCategory_right_iff a.obj.hom.unop).1 a.property.1)
        op (simplexLatchingFace a.obj.hom.unop fun h ↦ a.property.2 (congrArg op h))
      map {a b} f := by
        have hb : Mono b.obj.hom.unop :=
          SimplexCategory.mono_iff_injective.2
            ((simplexReedyCategory_right_iff b.obj.hom.unop).1 b.property.1)
        have hw : f.hom.right.unop ≫ a.obj.hom.unop = b.obj.hom.unop :=
          Quiver.Hom.op_inj f.hom.w
        have hf : simplexReedyCategory.right f.hom.right.unop :=
          (simplexReedyCategory_right_iff f.hom.right.unop).2
            (SimplexCategory.mono_iff_injective.1 (mono_of_mono_fac hw))
        haveI : Mono a.obj.hom.unop :=
          SimplexCategory.mono_iff_injective.2
            ((simplexReedyCategory_right_iff a.obj.hom.unop).1 a.property.1)
        exact (ObjectProperty.homMk
          (Over.homMk
            (⟨f.hom.right.unop, hf⟩ :
              (WideSubcategory.mk b.obj.right.unop : WideSubcategory simplexReedyCategory.right) ⟶
                WideSubcategory.mk a.obj.right.unop)
            (by apply WideSubcategory.hom_ext; exact hw))).op }
  inverse :=
    { obj a :=
        ⟨Under.mk a.unop.obj.hom.hom.op, a.unop.obj.hom.property,
          fun h ↦ a.unop.property (congrArg Opposite.unop h)⟩
      map {a b} f :=
        ObjectProperty.homMk
          (Under.homMk f.unop.hom.left.hom.op (by
            have hw : f.unop.hom.left.hom ≫ a.unop.obj.hom.hom = b.unop.obj.hom.hom :=
              congrArg (fun h ↦ h.hom) f.unop.hom.w
            exact congrArg Quiver.Hom.op hw)) }
  unitIso := NatIso.ofComponents (fun a ↦ Iso.refl a) (by intro a b f; rfl)
  counitIso := NatIso.ofComponents (fun a ↦ Iso.refl a) (by intro a b f; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- For any object `Y : A` and `n : ℕ`, the matching object `M_n(Y^{Δ[•]})` is canonically
isomorphic to `Y^{∂Δ[n]}`, identifying the matching map with `(T.cotensor.map (boundary n).ι.op).app Y`. -/
private def cotensorSimplex_matchingIsoBoundary (T : SimplicialTensorCotensor (C := A))
    (Y : A) (n : ℕ) :
    simplexOpReedy.matchingObject ((cotensorSimplexFunctor T).obj Y) (op ⦋n⦌) ≅
      (T.cotensor.obj (op (SSet.boundary.{w} n).toSSet)).obj Y := by
  let eIdx : simplexOpReedy.MatchingIndex (op ⦋n⦌) ≌ (simplexLatchingIndex n)ᵒᵖ :=
    simplexMatchingToOpLatching n
  let c : Cone (simplexOpReedy.matchingDiagram ((cotensorSimplexFunctor T).obj Y) (op ⦋n⦌)) :=
    { pt := (T.cotensor.obj (op (SSet.boundary.{w} n).toSSet)).obj Y
      π :=
        { app a :=
            (T.cotensor.map (colimit.ι (simplexLatchingDiagram.{w} n)
              (eIdx.functor.obj a).unop ≫
                (simplexLatchingIsoBoundary.{w} n).hom).op).app Y
          naturality {a b} f := by
            change 𝟙 _ ≫ (T.cotensor.map _).app Y =
              (T.cotensor.map _).app Y ≫
                (T.cotensor.map (SSet.stdSimplex.map f.hom.right.unop).op).app Y
            rw [Category.id_comp, ← NatTrans.comp_app, ← T.cotensor.map_comp, ← op_comp]
            congr 2
            have hw := colimit.w (simplexLatchingDiagram.{w} n) (eIdx.functor.map f).unop
            have hw' : SSet.stdSimplex.map f.hom.right.unop ≫
                colimit.ι (simplexLatchingDiagram.{w} n) (eIdx.functor.obj a).unop =
              colimit.ι (simplexLatchingDiagram.{w} n) (eIdx.functor.obj b).unop := hw
            rw [← Category.assoc, hw'] } }
  have hc : IsLimit c := by
    refine IsLimit.mk (fun s ↦ ?_) (fun s a ↦ ?_) (fun s m hm ↦ ?_)
    · let coc : Cocone (simplexLatchingDiagram.{w} n ⋙ T.tensor.obj s.pt) :=
        { pt := Y
          ι :=
            { app a := (tensorCotensorEquiv T).symm (s.π.app (eIdx.inverse.obj (op a)))
              naturality {a b} f := by
                change (T.tensor.obj s.pt).map (SSet.stdSimplex.map f.hom.left.hom) ≫
                    (tensorCotensorEquiv T).symm (s.π.app (eIdx.inverse.obj (op b))) =
                  (tensorCotensorEquiv T).symm (s.π.app (eIdx.inverse.obj (op a))) ≫ 𝟙 Y
                rw [Category.comp_id, ← tensorCotensorEquiv_symm_naturality_weight]
                congr 1
                have hw := s.π.naturality (eIdx.inverse.map f.op)
                change 𝟙 s.pt ≫ s.π.app (eIdx.inverse.obj (op a)) =
                  s.π.app (eIdx.inverse.obj (op b)) ≫
                    (T.cotensor.map (SSet.stdSimplex.map f.hom.left.hom).op).app Y at hw
                rw [Category.id_comp] at hw
                exact hw.symm } }
      have hIsColim : IsColimit
          ((T.tensor.obj s.pt).mapCocone (colimit.cocone (simplexLatchingDiagram.{w} n))) :=
        isColimitOfPreserves (T.tensor.obj s.pt) (colimit.isColimit (simplexLatchingDiagram.{w} n))
      let u : (T.tensor.obj s.pt).obj (SSet.boundary.{w} n).toSSet ⟶ Y :=
        (T.tensor.obj s.pt).map (simplexLatchingIsoBoundary.{w} n).inv ≫ hIsColim.desc coc
      exact tensorCotensorEquiv T u
    · apply (tensorCotensorEquiv T).symm.injective
      rw [tensorCotensorEquiv_symm_naturality_weight, Equiv.symm_apply_apply,
        ← CategoryTheory.Functor.map_comp_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      exact (isColimitOfPreserves (T.tensor.obj s.pt)
        (colimit.isColimit (simplexLatchingDiagram.{w} n))).fac _ _
    · apply (tensorCotensorEquiv T).symm.injective
      rw [Equiv.symm_apply_apply]
      apply (cancel_epi ((T.tensor.obj s.pt).map (simplexLatchingIsoBoundary.{w} n).hom)).1
      rw [← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
      apply (isColimitOfPreserves (T.tensor.obj s.pt)
        (colimit.isColimit (simplexLatchingDiagram.{w} n))).hom_ext
      intro a
      rw [(isColimitOfPreserves (T.tensor.obj s.pt)
        (colimit.isColimit (simplexLatchingDiagram.{w} n))).fac]
      change (T.tensor.obj s.pt).map (colimit.ι (simplexLatchingDiagram.{w} n) a) ≫
          (T.tensor.obj s.pt).map (simplexLatchingIsoBoundary.{w} n).hom ≫
            (tensorCotensorEquiv T).symm m = _
      rw [← CategoryTheory.Functor.map_comp_assoc, ← tensorCotensorEquiv_symm_naturality_weight]
      have hma : m ≫ (T.cotensor.map (colimit.ι (simplexLatchingDiagram.{w} n) a ≫
          (simplexLatchingIsoBoundary.{w} n).hom).op).app Y =
          s.π.app (eIdx.inverse.obj (op a)) := hm (eIdx.inverse.obj (op a))
      exact congrArg (tensorCotensorEquiv T).symm hma
  exact limit.isoLimitCone ⟨c, hc⟩

omit [ModelCategory A] [HasColimitsOfSize.{0, 0} A] in
set_option backward.isDefEq.respectTransparency false in
private theorem cotensorSimplex_matchingIsoBoundary_comp (T : SimplicialTensorCotensor (C := A))
    (Y : A) (n : ℕ) :
    simplexOpReedy.matchingMap ((cotensorSimplexFunctor T).obj Y) (op ⦋n⦌) ≫
        (cotensorSimplex_matchingIsoBoundary T Y n).hom =
      (T.cotensor.map (SSet.boundary.{w} n).ι.op).app Y := by
  apply (cancel_mono (cotensorSimplex_matchingIsoBoundary T Y n).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply limit.hom_ext
  intro a
  rw [Category.assoc]
  have hπ : (cotensorSimplex_matchingIsoBoundary T Y n).inv ≫
      limit.π (simplexOpReedy.matchingDiagram ((cotensorSimplexFunctor T).obj Y) (op ⦋n⦌)) a =
      (T.cotensor.map (colimit.ι (simplexLatchingDiagram.{w} n)
        ((simplexMatchingToOpLatching n).functor.obj a).unop ≫
          (simplexLatchingIsoBoundary.{w} n).hom).op).app Y :=
    limit.isoLimitCone_inv_π _ a
  rw [hπ, ← NatTrans.comp_app, ← T.cotensor.map_comp, ← op_comp, Category.assoc,
    simplexLatchingIsoBoundary_leg_ι]
  exact matchingMap_π simplexOpReedy ((cotensorSimplexFunctor T).obj Y) (op ⦋n⦌) a

omit [ModelCategory A] [HasColimitsOfSize.{0, 0} A] in
set_option backward.isDefEq.respectTransparency false in
private theorem cotensorSimplex_matchingIsoBoundary_natural (T : SimplicialTensorCotensor (C := A))
    {Y Z : A} (p : Y ⟶ Z) (n : ℕ) :
    matchingLimitMap ((cotensorSimplexFunctor T).map p) (op ⦋n⦌) ≫
        (cotensorSimplex_matchingIsoBoundary T Z n).hom =
      (cotensorSimplex_matchingIsoBoundary T Y n).hom ≫
        (T.cotensor.obj (op (SSet.boundary.{w} n).toSSet)).map p := by
  apply (cancel_mono (cotensorSimplex_matchingIsoBoundary T Z n).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply limit.hom_ext
  intro a
  rw [Category.assoc, Category.assoc]
  have hZ : (cotensorSimplex_matchingIsoBoundary T Z n).inv ≫
      limit.π (simplexOpReedy.matchingDiagram ((cotensorSimplexFunctor T).obj Z) (op ⦋n⦌)) a =
      (T.cotensor.map (colimit.ι (simplexLatchingDiagram.{w} n)
        ((simplexMatchingToOpLatching n).functor.obj a).unop ≫
          (simplexLatchingIsoBoundary.{w} n).hom).op).app Z :=
    limit.isoLimitCone_inv_π _ a
  have hY : (cotensorSimplex_matchingIsoBoundary T Y n).inv ≫
      limit.π (simplexOpReedy.matchingDiagram ((cotensorSimplexFunctor T).obj Y) (op ⦋n⦌)) a =
      (T.cotensor.map (colimit.ι (simplexLatchingDiagram.{w} n)
        ((simplexMatchingToOpLatching n).functor.obj a).unop ≫
          (simplexLatchingIsoBoundary.{w} n).hom).op).app Y :=
    limit.isoLimitCone_inv_π _ a
  rw [hZ, (T.cotensor.map (colimit.ι (simplexLatchingDiagram.{w} n)
      ((simplexMatchingToOpLatching n).functor.obj a).unop ≫
        (simplexLatchingIsoBoundary.{w} n).hom).op).naturality p, ← hY, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact matchingLimitMap_π ((cotensorSimplexFunctor T).map p) (op ⦋n⦌) a

set_option backward.isDefEq.respectTransparency false in
/-- The relative matching map of `(cotensorSimplexFunctor T).map p` at `op ⦋n⦌` is isomorphic in
`Arrow A` to the cotensor pullback-comparison map `T.cotensorComparison (SSet.boundary n).ι p`. -/
private def relativeMatchingMap_cotensorSimplex_arrowIso (T : SimplicialTensorCotensor (C := A))
    {Y Z : A} (p : Y ⟶ Z) (n : ℕ) :
    Arrow.mk (relativeMatchingMap ((cotensorSimplexFunctor T).map p) (op ⦋n⦌)) ≅
      Arrow.mk (T.cotensorComparison (SSet.boundary.{w} n).ι p) := by
  let eMap : pullback (matchingLimitMap ((cotensorSimplexFunctor T).map p) (op ⦋n⦌))
        (simplexOpReedy.matchingMap ((cotensorSimplexFunctor T).obj Z) (op ⦋n⦌)) ≅
      pullback ((T.cotensor.obj (op (SSet.boundary.{w} n).toSSet)).map p)
        ((T.cotensor.map (SSet.boundary.{w} n).ι.op).app Z) :=
    asIso (pullback.map
      (matchingLimitMap ((cotensorSimplexFunctor T).map p) (op ⦋n⦌))
      (simplexOpReedy.matchingMap ((cotensorSimplexFunctor T).obj Z) (op ⦋n⦌))
      ((T.cotensor.obj (op (SSet.boundary.{w} n).toSSet)).map p)
      ((T.cotensor.map (SSet.boundary.{w} n).ι.op).app Z)
      (cotensorSimplex_matchingIsoBoundary T Y n).hom
      (𝟙 _)
      (cotensorSimplex_matchingIsoBoundary T Z n).hom
      (cotensorSimplex_matchingIsoBoundary_natural T p n)
      ((cotensorSimplex_matchingIsoBoundary_comp T Z n).trans (Category.id_comp _).symm))
  let pb : pullback (simplexOpReedy.matchingMap ((cotensorSimplexFunctor T).obj Z) (op ⦋n⦌))
        (matchingLimitMap ((cotensorSimplexFunctor T).map p) (op ⦋n⦌)) ≅
      pullback ((T.cotensor.obj (op (SSet.boundary.{w} n).toSSet)).map p)
        ((T.cotensor.map (SSet.boundary.{w} n).ι.op).app Z) :=
    pullbackSymmetry _ _ ≪≫ eMap
  refine Arrow.isoMk (Iso.refl _) pb ?_
  dsimp only [SimplicialTensorCotensor.cotensorComparison, Functor.PullbackObjObj.ofHasPullback]
  apply pullback.hom_ext
  · simp only [Iso.refl_hom, Category.id_comp, Category.assoc, Arrow.mk_hom, pb, Iso.trans_hom,
      eMap, asIso_hom, pullback.map, pullback.lift_fst, pullbackSymmetry_hom_comp_fst_assoc,
      relativeMatchingMap_snd_assoc]
    exact (cotensorSimplex_matchingIsoBoundary_comp T Y n).symm
  · simp only [Iso.refl_hom, Category.id_comp, Category.assoc, Arrow.mk_hom, pb, Iso.trans_hom,
      eMap, asIso_hom, pullback.map, pullback.lift_snd, Category.comp_id,
      pullbackSymmetry_hom_comp_snd, relativeMatchingMap_fst]

/-- **HTT Example A.2.9.29 (realization clause)**: Geometric realization `|-| ⊣ (-)^{Δ[•]}` is a
Quillen adjunction with respect to the Reedy model structure on `SimplexCategoryᵒᵖ ⥤ A`. -/
theorem isQuillenAdjunction_realizationAdjunction (T : SimplicialTensorCotensor (C := A))
    (hT : T.IsModelCompatible) :
    @IsQuillenAdjunction _ _ _ _ (simplicialReedyModelCategory (A := A)) _ _ _
      (realizationAdjunction T) := by
  let : ModelCategory (SimplexCategoryᵒᵖ ⥤ A) := simplicialReedyModelCategory
  obtain ⟨hFibR, hWeakR, _⟩ := simplicialReedyModelCategory_classes (A := A)
  have hRightFib : ∀ ⦃Y Z : A⦄ (p : Y ⟶ Z), fibrations A p →
      fibrations (SimplexCategoryᵒᵖ ⥤ A) ((cotensorSimplexFunctor T).map p) := by
    intro Y Z p hp
    rw [hFibR]
    intro ⟨⟨n⟩⟩
    apply ((fibrations A).arrow_mk_iso_iff
      (relativeMatchingMap_cotensorSimplex_arrowIso T p n)).2
    rw [← trivialCofibrations_rlp] at hp ⊢
    intro U V i hi
    have hhi := (mem_trivialCofibrations_iff i).1 hi
    apply (T.hasLiftingProperty_cotensorComparison i (SSet.boundary.{w} n).ι p).1
    exact hp _ (hT.2 i (SSet.boundary.{w} n).ι hhi.1 inferInstance (Or.inl hhi.2))
  have hRightTrivFib : ∀ ⦃Y Z : A⦄ (p : Y ⟶ Z), trivialFibrations A p →
      trivialFibrations (SimplexCategoryᵒᵖ ⥤ A) ((cotensorSimplexFunctor T).map p) := by
    intro Y Z p hp
    have hTF : trivialFibrations (SimplexCategoryᵒᵖ ⥤ A) = reedyTrivialFibrations := by
      change fibrations (SimplexCategoryᵒᵖ ⥤ A) ⊓ weakEquivalences (SimplexCategoryᵒᵖ ⥤ A) = _
      rw [hFibR, hWeakR]
      exact reedyTrivialFibrations_eq_inf.symm
    rw [hTF]
    intro ⟨⟨n⟩⟩
    apply ((trivialFibrations A).arrow_mk_iso_iff
      (relativeMatchingMap_cotensorSimplex_arrowIso T p n)).2
    rw [← cofibrations_rlp] at hp ⊢
    intro U V i hi
    apply (T.hasLiftingProperty_cotensorComparison i (SSet.boundary.{w} n).ι p).1
    exact hp _ ((cofibration_iff _).1
      (hT.1 i (SSet.boundary.{w} n).ι ((cofibration_iff i).2 hi) inferInstance))
  exact
    { map_cofibration := fun U V i hi ↦ by
        rw [← trivialFibrations_llp] at hi ⊢
        intro Y Z p hp
        exact ((realizationAdjunction T).hasLiftingProperty_iff i p).2
          (hi _ (hRightTrivFib p hp))
      map_trivialCofibration := fun U V i hi ↦ by
        rw [← fibrations_llp] at hi ⊢
        intro Y Z p hp
        exact ((realizationAdjunction T).hasLiftingProperty_iff i p).2
          (hi _ (hRightFib p hp)) }

/-- **Ken Brown's lemma for geometric realization** (consequence of HTT Proposition A.2.9.26 /
Example A.2.9.29): geometric realization preserves weak equivalences between Reedy cofibrant
simplicial objects of `A`. -/
theorem weakEquivalence_realizationMap (T : SimplicialTensorCotensor (C := A))
    (hT : T.IsModelCompatible) {X Y : SimplexCategoryᵒᵖ ⥤ A}
    (hX : IsReedyCofibrant X) (hY : IsReedyCofibrant Y)
    (f : X ⟶ Y) (hf : diagramWeakEquivalences SimplexCategoryᵒᵖ A f) :
    WeakEquivalence (realizationMap T f) := by
  let : ModelCategory (SimplexCategoryᵒᵖ ⥤ A) := simplicialReedyModelCategory
  obtain ⟨_, hWeakR, _⟩ := simplicialReedyModelCategory_classes (A := A)
  have hQ := isQuillenAdjunction_realizationAdjunction T hT
  have : IsCofibrant X := (isReedyCofibrant_iff_isCofibrant X).1 hX
  have : IsCofibrant Y := (isReedyCofibrant_iff_isCofibrant Y).1 hY
  have : WeakEquivalence f := (weakEquivalence_iff f).2 (by rw [hWeakR]; exact hf)
  let fac := Classical.choice (inferInstance : Nonempty (CofibrantBrownFactorization f))
  have hi : trivialCofibrations (SimplexCategoryᵒᵖ ⥤ A) fac.i :=
    (mem_trivialCofibrations_iff _).2 ⟨(cofibration_iff _).2 fac.hi, inferInstance⟩
  have hs : trivialCofibrations (SimplexCategoryᵒᵖ ⥤ A) fac.s :=
    (mem_trivialCofibrations_iff _).2 ⟨inferInstance, inferInstance⟩
  have : WeakEquivalence (realizationMap T fac.i) :=
    ((mem_trivialCofibrations_iff _).1 (hQ.map_trivialCofibration _ hi)).2
  have : WeakEquivalence (realizationMap T fac.s) :=
    ((mem_trivialCofibrations_iff _).1 (hQ.map_trivialCofibration _ hs)).2
  have hsp : realizationMap T fac.s ≫ realizationMap T fac.p = 𝟙 (realization T Y) := by
    change (realizationFunctor T).map fac.s ≫ (realizationFunctor T).map fac.p = 𝟙 _
    rw [← (realizationFunctor T).map_comp, fac.s_p, (realizationFunctor T).map_id]
  have : WeakEquivalence (realizationMap T fac.p) := weakEquivalence_of_precomp_of_fac hsp
  have hfac : realizationMap T fac.i ≫ realizationMap T fac.p = realizationMap T f := by
    change (realizationFunctor T).map fac.i ≫ (realizationFunctor T).map fac.p =
      (realizationFunctor T).map f
    rw [← (realizationFunctor T).map_comp, fac.fac]
  rw [← hfac]
  infer_instance

end QuillenRealization

end SimplicialReedyRealization

/-! ## Section 4: HTT Corollary A.2.9.30 — Canonical comparison `γ : hocolim X ⟶ |X|` -/

section CorollaryA2930

variable {A : Type u} [Category.{v} A] [EnrichedOrdinaryCategory SSet.{w} A] [ModelCategory A]
variable {H : Type*} [Category* H] (L : A ⥤ H) [L.IsLocalization (weakEquivalences A)]

section GeneralReplacement

variable [HasColimitsOfSize.{0, 0} A]

/-- Given a projectively cofibrant replacement `R` of `X` whose augmentation `α` is a weak
equivalence in `A`, the canonical comparison morphism `γ : L(colimit R.diagram) ⟶ L(|X|)`
in the homotopy category `H`. -/
@[expose] def gammaOfReplacement (T : SimplicialTensorCotensor (C := A))
    {X : SimplexCategoryᵒᵖ ⥤ A} (R : ProjectiveCofibrantReplacement X)
    (hα : WeakEquivalence (realizationToColimit T R.diagram)) :
    L.obj (colimit R.diagram) ⟶ L.obj (realization T X) :=
  letI : IsIso (L.map (realizationToColimit T R.diagram)) :=
    Localization.inverts L (weakEquivalences A) _ (mem_weakEquivalences _)
  inv (L.map (realizationToColimit T R.diagram)) ≫ L.map (realizationMap T R.hom)

/-- The comparison `γ` composes with the localized augmentation `L(α)` to yield the localized
replacement map `L(β)`. -/
@[reassoc]
theorem gammaOfReplacement_fac (T : SimplicialTensorCotensor (C := A))
    {X : SimplexCategoryᵒᵖ ⥤ A} (R : ProjectiveCofibrantReplacement X)
    (hα : WeakEquivalence (realizationToColimit T R.diagram)) :
    L.map (realizationToColimit T R.diagram) ≫ gammaOfReplacement L T R hα =
      L.map (realizationMap T R.hom) := by
  unfold gammaOfReplacement
  let : IsIso (L.map (realizationToColimit T R.diagram)) :=
    Localization.inverts L (weakEquivalences A) _ (mem_weakEquivalences _)
  rw [IsIso.hom_inv_id_assoc]

/-- Any morphism `u : R₁.diagram ⟶ R₂.diagram` between projectively cofibrant replacements over
`X` intertwines their comparison morphisms `gammaOfReplacement`. -/
theorem gammaOfReplacement_comp_of_hom (T : SimplicialTensorCotensor (C := A))
    {X : SimplexCategoryᵒᵖ ⥤ A} {R₁ R₂ : ProjectiveCofibrantReplacement X}
    (hα₁ : WeakEquivalence (realizationToColimit T R₁.diagram))
    (hα₂ : WeakEquivalence (realizationToColimit T R₂.diagram))
    (u : R₁.diagram ⟶ R₂.diagram) (hu : u ≫ R₂.hom = R₁.hom) :
    L.map (colimMap u) ≫ gammaOfReplacement L T R₂ hα₂ =
      gammaOfReplacement L T R₁ hα₁ := by
  have : IsIso (L.map (realizationToColimit T R₁.diagram)) :=
    Localization.inverts L (weakEquivalences A) _ (mem_weakEquivalences _)
  have : IsIso (L.map (realizationToColimit T R₂.diagram)) :=
    Localization.inverts L (weakEquivalences A) _ (mem_weakEquivalences _)
  rw [← cancel_epi (L.map (realizationToColimit T R₁.diagram))]
  calc
    L.map (realizationToColimit T R₁.diagram) ≫
        L.map (colimMap u) ≫ gammaOfReplacement L T R₂ hα₂
      = (L.map (realizationToColimit T R₁.diagram) ≫ L.map (colimMap u)) ≫
          gammaOfReplacement L T R₂ hα₂ := by rw [Category.assoc]
    _ = L.map (realizationToColimit T R₁.diagram ≫ colimMap u) ≫
          gammaOfReplacement L T R₂ hα₂ := by rw [L.map_comp]
    _ = L.map (realizationMap T u ≫ realizationToColimit T R₂.diagram) ≫
          gammaOfReplacement L T R₂ hα₂ := by rw [realizationToColimit_natural]
    _ = L.map (realizationMap T u) ≫ L.map (realizationToColimit T R₂.diagram) ≫
          gammaOfReplacement L T R₂ hα₂ := by rw [L.map_comp, Category.assoc]
    _ = L.map (realizationMap T u) ≫ L.map (realizationMap T R₂.hom) := by
          rw [gammaOfReplacement_fac]
    _ = L.map (realizationMap T (u ≫ R₂.hom)) := by
          rw [← L.map_comp, ← (realizationFunctor T).map_comp]
    _ = L.map (realizationMap T R₁.hom) := by rw [hu]
    _ = L.map (realizationToColimit T R₁.diagram) ≫ gammaOfReplacement L T R₁ hα₁ :=
          (gammaOfReplacement_fac L T R₁ hα₁).symm

/-- **HTT Corollary A.2.9.30 (replacement form)**: if `X` is Reedy cofibrant, then `β = |R.hom|`
is a weak equivalence and `gammaOfReplacement L T R hα` is an isomorphism in `H`. -/
theorem isIso_gammaOfReplacement [HasLimitsOfSize.{0, 0} A]
    (T : SimplicialTensorCotensor (C := A)) (hT : T.IsModelCompatible)
    {X : SimplexCategoryᵒᵖ ⥤ A} (hX : IsReedyCofibrant X)
    (R : ProjectiveCofibrantReplacement X)
    (hα : WeakEquivalence (realizationToColimit T R.diagram)) :
    IsIso (gammaOfReplacement L T R hα) := by
  have : HasProducts.{0} A := fun _ ↦ inferInstance
  have hR : IsReedyCofibrant R.diagram := isReedyCofibrant_of_isProjectivelyCofibrant R.cofibrant
  have hβ : WeakEquivalence (realizationMap T R.hom) :=
    weakEquivalence_realizationMap T hT hR hX R.hom R.weakEquivalence
  have : IsIso (L.map (realizationToColimit T R.diagram)) :=
    Localization.inverts L (weakEquivalences A) _ (mem_weakEquivalences _)
  have : IsIso (L.map (realizationMap T R.hom)) :=
    Localization.inverts L (weakEquivalences A) _ (mem_weakEquivalences _)
  unfold gammaOfReplacement
  infer_instance

end GeneralReplacement

section CombinatorialSimplicial

variable (hComb : IsCombinatorialModelCategory.{w} A)

omit [EnrichedOrdinaryCategory SSet.{w} A] in
/-- The chosen projectively cofibrant replacement of a simplicial object `X` in a combinatorial
model category `A`. -/
@[expose] def projectiveReplacement (X : SimplexCategoryᵒᵖ ⥤ A) :
    ProjectiveCofibrantReplacement X :=
  (exists_simplicialProjectiveReplacement hComb X).some

/-- The homotopy colimit `hocolim X` in a localization `L : A ⥤ H`, represented by
`L(colimit (projectiveReplacement hComb X).diagram)`. -/
abbrev homotopyColimit (X : SimplexCategoryᵒᵖ ⥤ A) : H :=
  letI : IsLocallyPresentable.{w} A := hComb.isLocallyPresentable
  letI : HasColimitsOfSize.{0, 0} A := hasColimitsOfSizeShrink.{0, 0, w, w} A
  L.obj (colimit (projectiveReplacement hComb X).diagram)

/-- **HTT Corollary A.2.9.30 (canonical map `γ`)**: for a combinatorial simplicial model category
`A` and any simplicial object `X : SimplexCategoryᵒᵖ ⥤ A`, the canonical comparison morphism
`γ : hocolim X ⟶ L(|X|)` in the homotopy category `H`. -/
@[expose] def gamma (T : SimplicialTensorCotensor (C := A)) (hT : T.IsModelCompatible)
    (X : SimplexCategoryᵒᵖ ⥤ A) :
    letI : IsLocallyPresentable.{w} A := hComb.isLocallyPresentable
    letI : HasColimitsOfSize.{0, 0} A := hasColimitsOfSizeShrink.{0, 0, w, w} A
    homotopyColimit L hComb X ⟶ L.obj (realization T X) :=
  letI : IsLocallyPresentable.{w} A := hComb.isLocallyPresentable
  letI : HasColimitsOfSize.{0, 0} A := hasColimitsOfSizeShrink.{0, 0, w, w} A
  gammaOfReplacement L T (projectiveReplacement hComb X)
    (weakEquivalence_realizationToColimit T hT hComb _ (projectiveReplacement hComb X).cofibrant)

/-- The canonical comparison `γ` satisfies `L(α) ≫ γ = L(β)`. -/
@[reassoc]
theorem gamma_fac (T : SimplicialTensorCotensor (C := A)) (hT : T.IsModelCompatible)
    (X : SimplexCategoryᵒᵖ ⥤ A) :
    letI : IsLocallyPresentable.{w} A := hComb.isLocallyPresentable
    letI : HasColimitsOfSize.{0, 0} A := hasColimitsOfSizeShrink.{0, 0, w, w} A
    L.map (realizationToColimit T (projectiveReplacement hComb X).diagram) ≫
        gamma L hComb T hT X =
      L.map (realizationMap T (projectiveReplacement hComb X).hom) := by
  have := hComb.isLocallyPresentable
  let : HasColimitsOfSize.{0, 0} A := hasColimitsOfSizeShrink.{0, 0, w, w} A
  exact gammaOfReplacement_fac L T (projectiveReplacement hComb X) _

/-- Independence of `γ` from the choice of projectively cofibrant replacement: any two
projectively cofibrant replacements `R₁, R₂` of `X` are related by a canonical isomorphism
`L(colimit R₁.diagram) ≅ L(colimit R₂.diagram)` intertwining their comparison maps `γ`. -/
theorem exists_iso_gammaOfReplacement (T : SimplicialTensorCotensor (C := A))
    (hT : T.IsModelCompatible) {X : SimplexCategoryᵒᵖ ⥤ A}
    (R₁ R₂ : ProjectiveCofibrantReplacement X) :
    letI : IsLocallyPresentable.{w} A := hComb.isLocallyPresentable
    letI : HasColimitsOfSize.{0, 0} A := hasColimitsOfSizeShrink.{0, 0, w, w} A
    ∃ e : L.obj (colimit R₁.diagram) ≅ L.obj (colimit R₂.diagram),
      e.hom ≫ gammaOfReplacement L T R₂
          (weakEquivalence_realizationToColimit T hT hComb _ R₂.cofibrant) =
        gammaOfReplacement L T R₁
          (weakEquivalence_realizationToColimit T hT hComb _ R₁.cofibrant) := by
  have := hComb.isLocallyPresentable
  let : HasColimitsOfSize.{0, 0} A := hasColimitsOfSizeShrink.{0, 0, w, w} A
  let : HasLimitsOfSize.{w, w} A := hasLimitsOfSize_of_isLocallyPresentable (C := A)
  let : HasLimitsOfSize.{0, 0} A := hasLimitsOfSizeShrink.{0, 0, w, w} A
  obtain ⟨I, J, _, _, -, -, hI, hJ⟩ := hComb.exists_generators
  let : ModelCategory (SmallSimplexOp.{w} ⥤ A) :=
    projectiveDiagramModelCategory SmallSimplexOp.{w} A I J hI hJ
  obtain ⟨hFib, hWeak, hCof⟩ :=
    projectiveDiagramModelCategory_classes (J := SmallSimplexOp.{w}) I J hI hJ
  let i := (Functor.isInitialConst SmallSimplexOp.{w} (initialIsInitial (C := A))).to
    ((reindex.{w} (A := A)).functor.obj X)
  let d := factorizationData (cofibrations (SmallSimplexOp.{w} ⥤ A))
    (trivialFibrations (SmallSimplexOp.{w} ⥤ A)) i
  have hd_hi : projectiveCofibrations SmallSimplexOp.{w} A d.i := by rw [← hCof]; exact d.hi
  have hd_hp1 : projectiveFibrations SmallSimplexOp.{w} A d.p := by rw [← hFib]; exact d.hp.1
  have hd_hp2 : diagramWeakEquivalences SmallSimplexOp.{w} A d.p := by rw [← hWeak]; exact d.hp.2
  let R₃ : ProjectiveCofibrantReplacement X :=
    ⟨(reindex.{w} (A := A)).inverse.obj d.Z,
      (reindex.{w} (A := A)).inverse.map d.p ≫ (reindex.{w} (A := A)).unitIso.inv.app X,
      fun m ↦ (weakEquivalences A).comp_mem _ _ (hd_hp2 (AsSmall.up.obj m))
        ((weakEquivalences A).of_isIso
          (((evaluation SimplexCategoryᵒᵖ A).obj m).mapIso
            ((reindex.{w} (A := A)).unitIso.app X).symm).hom),
      by
        rw [IsProjectivelyCofibrant, projectiveCofibrations_iff]
        intro U V p hp hw
        have hlift : HasLiftingProperty d.i ((reindex.{w} (A := A)).functor.map p) :=
          hd_hi ((reindex.{w} (A := A)).functor.map p) ⟨fun m ↦ hp (AsSmall.down.obj m),
            fun m ↦ hw (AsSmall.down.obj m)⟩
        have hlift' : HasLiftingProperty ((reindex.{w} (A := A)).inverse.map d.i) p :=
          ((reindex.{w} (A := A)).symm.toAdjunction.hasLiftingProperty_iff d.i p).2 hlift
        have heq : Arrow.mk ((reindex.{w} (A := A)).inverse.map d.i) ≅
            Arrow.mk ((Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).to
              ((reindex.{w} (A := A)).inverse.obj d.Z)) :=
          Arrow.isoMk
            ((Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).uniqueUpToIso
              ((Functor.isInitialConst SmallSimplexOp.{w} initialIsInitial).isInitialObj
                (reindex.{w} (A := A)).inverse)).symm
            (Iso.refl _)
            (((Functor.isInitialConst SmallSimplexOp.{w} initialIsInitial).isInitialObj
              (reindex.{w} (A := A)).inverse).hom_ext _ _)
        exact HasLiftingProperty.of_arrow_iso_left heq p⟩
  have liftToR₃ (R : ProjectiveCofibrantReplacement X) :
      ∃ u : R.diagram ⟶ R₃.diagram, u ≫ R₃.hom = R.hom ∧ WeakEquivalence (colimMap u) := by
    have hR₃tf : (projectiveFibrations SimplexCategoryᵒᵖ A ⊓
        diagramWeakEquivalences SimplexCategoryᵒᵖ A) R₃.hom := by
      refine ⟨fun m ↦ ?_, R₃.weakEquivalence⟩
      have hIso : IsIso (((reindex.{w} (A := A)).unitIso.inv.app X).app m) :=
        (((evaluation SimplexCategoryᵒᵖ A).obj m).mapIso
          ((reindex.{w} (A := A)).unitIso.app X).symm).isIso_hom
      exact (fibrations A).comp_mem _ _ (hd_hp1 (AsSmall.up.obj m))
        ((fibrations A).of_isIso _)
    have hlift : HasLiftingProperty
        ((Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).to R.diagram) R₃.hom :=
      R.cofibrant R₃.hom hR₃tf
    let sq : CommSq ((Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).to R₃.diagram)
        ((Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).to R.diagram)
        R₃.hom R.hom := ⟨(Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).hom_ext _ _⟩
    let : sq.HasLift := hlift.sq_hasLift sq
    let u : R.diagram ⟶ R₃.diagram := sq.lift
    have hu : u ≫ R₃.hom = R.hom := sq.fac_right
    have huWeak : diagramWeakEquivalences SimplexCategoryᵒᵖ A u := fun m ↦
      (weakEquivalences A).of_postcomp _ _ (R₃.weakEquivalence m)
        (by rw [← NatTrans.comp_app, hu]; exact R.weakEquivalence m)
    have hαR := weakEquivalence_realizationToColimit T hT hComb R.diagram R.cofibrant
    have hα₃ := weakEquivalence_realizationToColimit T hT hComb R₃.diagram R₃.cofibrant
    have hRealU := weakEquivalence_realizationMap T hT
      (isReedyCofibrant_of_isProjectivelyCofibrant R.cofibrant)
      (isReedyCofibrant_of_isProjectivelyCofibrant R₃.cofibrant) u huWeak
    have hColU : WeakEquivalence (colimMap u) :=
      weakEquivalence_of_precomp_of_fac (f := realizationToColimit T R.diagram)
        (g := colimMap u) (fg := realizationMap T u ≫ realizationToColimit T R₃.diagram)
        (realizationToColimit_natural T u).symm
    exact ⟨u, hu, hColU⟩
  obtain ⟨u₁, hu₁, hw₁⟩ := liftToR₃ R₁
  obtain ⟨u₂, hu₂, hw₂⟩ := liftToR₃ R₂
  have : IsIso (L.map (colimMap u₁)) :=
    Localization.inverts L (weakEquivalences A) _ (mem_weakEquivalences _)
  have : IsIso (L.map (colimMap u₂)) :=
    Localization.inverts L (weakEquivalences A) _ (mem_weakEquivalences _)
  have hα₃ := weakEquivalence_realizationToColimit T hT hComb R₃.diagram R₃.cofibrant
  refine ⟨asIso (L.map (colimMap u₁)) ≪≫ (asIso (L.map (colimMap u₂))).symm, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc]
  rw [← gammaOfReplacement_comp_of_hom L T _ hα₃ u₁ hu₁,
    ← gammaOfReplacement_comp_of_hom L T _ hα₃ u₂ hu₂, IsIso.inv_hom_id_assoc]

/-- **HTT Corollary A.2.9.30 (Reedy cofibrant equivalence)**: if `X` is Reedy cofibrant, then the
canonical comparison `γ : hocolim X ⟶ L(|X|)` is an isomorphism in `H`. -/
theorem isIso_gamma (T : SimplicialTensorCotensor (C := A)) (hT : T.IsModelCompatible)
    (X : SimplexCategoryᵒᵖ ⥤ A)
    (hX : letI : IsLocallyPresentable.{w} A := hComb.isLocallyPresentable
      letI : HasColimitsOfSize.{0, 0} A := hasColimitsOfSizeShrink.{0, 0, w, w} A
      IsReedyCofibrant X) :
    letI : IsLocallyPresentable.{w} A := hComb.isLocallyPresentable
    letI : HasColimitsOfSize.{0, 0} A := hasColimitsOfSizeShrink.{0, 0, w, w} A
    IsIso (gamma L hComb T hT X) := by
  have := hComb.isLocallyPresentable
  let : HasColimitsOfSize.{0, 0} A := hasColimitsOfSizeShrink.{0, 0, w, w} A
  let : HasLimitsOfSize.{w, w} A := hasLimitsOfSize_of_isLocallyPresentable (C := A)
  let : HasLimitsOfSize.{0, 0} A := hasLimitsOfSizeShrink.{0, 0, w, w} A
  exact isIso_gammaOfReplacement L T hT hX (projectiveReplacement hComb X) _

/-- **HTT Corollary A.2.9.30** (tensor-choice-free summary): for any combinatorial simplicial model
category `A` and any simplicial object `X : SimplexCategoryᵒᵖ ⥤ A`, there exists a canonical
comparison morphism `γ : hocolim X ⟶ L(|X|)` in the homotopy category `H` which is an isomorphism
whenever `X` is Reedy cofibrant. -/
theorem corollary_A_2_9_30 (hSimp : IsSimplicialModelCategory.{w} A) :
    letI : IsLocallyPresentable.{w} A := hComb.isLocallyPresentable
    letI : HasColimitsOfSize.{0, 0} A := hasColimitsOfSizeShrink.{0, 0, w, w} A
    ∃ (T : SimplicialTensorCotensor (C := A)) (hT : T.IsModelCompatible),
      ∀ (X : SimplexCategoryᵒᵖ ⥤ A),
        (L.map (realizationToColimit T (projectiveReplacement hComb X).diagram) ≫
            gamma L hComb T hT X =
          L.map (realizationMap T (projectiveReplacement hComb X).hom)) ∧
        (IsReedyCofibrant X → IsIso (gamma L hComb T hT X)) := by
  have := hComb.isLocallyPresentable
  let : HasColimitsOfSize.{0, 0} A := hasColimitsOfSizeShrink.{0, 0, w, w} A
  obtain ⟨T, hT⟩ := hSimp
  exact ⟨T, hT, fun X ↦ ⟨gamma_fac L hComb T hT X, isIso_gamma L hComb T hT X⟩⟩

end CombinatorialSimplicial

end CorollaryA2930

/-! ## Section 5: Specialization to `SSet` and bridge to HTT Example A.2.9.31 -/

section SimplicialSetsBridge

open LeanFormalizations.Quasicategories (toKanHomotopyCategory)

/-- `SSet.{w}` with the Kan–Quillen model structure is a combinatorial model category. -/
theorem kanQuillen_isCombinatorialModelCategory :
    letI := kanQuillenModelCategory.{w}
    IsCombinatorialModelCategory.{w} SSet.{w} := by
  let := kanQuillenModelCategory.{w}
  have : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsLocallyPresentable.{w} SSet.{w} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  have : IsSmall.{w} SSet.modelCategoryQuillen.I.{w} := isSmall_ofHoms _
  refine IsCombinatorialModelCategory.of_rlp (I := SSet.modelCategoryQuillen.I.{w})
    (J := SSet.modelCategoryQuillen.J.{w}) ?_ SSet.modelCategoryQuillen.fibrations_eq.symm
  rw [← SSet.rlp_monomorphisms]
  ext X Y f
  constructor
  · intro h
    have : Fibration f := (SSet.modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ h)
    exact (mem_trivialFibrations_iff f).2 ⟨inferInstance, (weakEquivalence_iff f).2
      ((rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration f).1 h)⟩
  · intro h
    obtain ⟨hf, hw⟩ := (mem_trivialFibrations_iff f).1 h
    exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration f).2
      ((weakEquivalence_iff f).1 hw)

/-- The canonical `SimplicialTensorCotensor` structure on `SSet.{w}` coming from Cartesian
monoidal closed self-enrichment. -/
abbrev ssetTensorCotensor : SimplicialTensorCotensor (C := SSet.{w}) :=
  SimplicialTensorCotensor.ofEnriched (selfEnrichedTensors SSet.{w})
    (selfEnrichedCotensors fun K ↦
      ((internalHomAdjunction₂.adj K).ofNatIsoLeft
        ((BraidedCategory.curriedBraidingNatIso SSet.{w}).app K)).isLeftAdjoint)

/-- `ssetTensorCotensor` satisfies the simplicial model compatibility axiom for Kan–Quillen. -/
theorem ssetTensorCotensor_isModelCompatible :
    letI := kanQuillenModelCategory.{w}
    (ssetTensorCotensor.{w}).IsModelCompatible := by
  let := kanQuillenModelCategory.{w}
  have := kanQuillen_isMonoidalModelCategory.{w}
  have hE : IsEnrichedModelCategory SSet.{w} SSet.{w} := isEnrichedModelCategory_self
  have hPush : PushoutProductModelAxiom (selfEnrichedTensors SSet.{w}).tensorBifunctor :=
    (hE.tensor (selfEnrichedTensors SSet.{w})).2.2
  exact (ssetTensorCotensor.{w}).isModelCompatible_iff_pushoutProductModelAxiom.2 hPush


/-- Every simplicial object of simplicial sets (bisimplicial set) is Reedy cofibrant for the
Kan–Quillen model structure (HTT Example A.2.9.21). -/
theorem sset_isReedyCofibrant (F : SimplexCategoryᵒᵖ ⥤ SSet.{w}) :
    letI := kanQuillenModelCategory.{w}
    IsReedyCofibrant F := by
  let := kanQuillenModelCategory.{w}
  rw [isReedyCofibrant_iff_reedyCofibrations]
  intro ⟨⟨n⟩⟩
  rw [← cofibration_iff, SSet.modelCategoryQuillen.cofibration_iff]
  exact (BisimplicialReedy.mono_iff_literalRelativeLatching_mono
    ((Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).to F)).1
      (NatTrans.mono_of_mono_app _) n

/-- Canonical identification of `realization ssetTensorCotensor F` with
`BisimplicialDiagonal.realization F`. -/
@[expose] def sset_realizationIso (F : SimplexCategoryᵒᵖ ⥤ SSet.{w}) :
    realization ssetTensorCotensor.{w} F ≅ BisimplicialDiagonal.realization F := by
  let eTensor : (ssetTensorCotensor.{w}).tensor ≅ curriedTensor SSet.{w} :=
    selfEnrichedTensorsIso SSet.{w}
  let eWeight : coendWeight ssetTensorCotensor.{w} F SSet.stdSimplex.{w} ≅
      BisimplicialDiagonal.realizationWeight F :=
    Functor.isoWhiskerLeft F
      (Functor.isoWhiskerRight eTensor
        ((Functor.whiskeringLeft SimplexCategory SSet.{w} SSet.{w}).obj SSet.stdSimplex.{w}))
  exact {
    hom := coend.map eWeight.hom
    inv := coend.map eWeight.inv
    hom_inv_id := by
      apply coend.hom_ext
      intro m
      erw [coend.ι_map_assoc, coend.ι_map]
      rw [Category.comp_id]
      change (((eWeight.hom.app (op m)).app m) ≫ ((eWeight.inv.app (op m)).app m)) ≫ _ = _
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, eWeight.hom_inv_id,
        NatTrans.id_app, NatTrans.id_app, Category.id_comp]
    inv_hom_id := by
      apply coend.hom_ext
      intro m
      erw [coend.ι_map_assoc, coend.ι_map]
      rw [Category.comp_id]
      change (((eWeight.inv.app (op m)).app m) ≫ ((eWeight.hom.app (op m)).app m)) ≫ _ = _
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, eWeight.inv_hom_id,
        NatTrans.id_app, NatTrans.id_app, Category.id_comp] }

set_option backward.isDefEq.respectTransparency false in
/-- `sset_realizationIso` is natural in the bisimplicial set `F`. -/
@[reassoc]
theorem sset_realizationIso_natural {F G : SimplexCategoryᵒᵖ ⥤ SSet.{w}} (f : F ⟶ G) :
    realizationMap ssetTensorCotensor.{w} f ≫ (sset_realizationIso G).hom =
      (sset_realizationIso F).hom ≫ BisimplicialDiagonal.realizationMap f := by
  apply (cancel_mono (BisimplicialDiagonal.realizationIso G).hom).1
  rw [Category.assoc, Category.assoc, BisimplicialDiagonal.realizationIso_natural]
  apply weightedCoend_hom_ext
  intro m
  have hL : weightedCoendι ssetTensorCotensor.{w} F SSet.stdSimplex.{w} m ≫
        realizationMap ssetTensorCotensor.{w} f ≫
          (sset_realizationIso G).hom ≫ (BisimplicialDiagonal.realizationIso G).hom =
      (((ssetTensorCotensor.{w}).tensor.map (f.app (op m))).app (SSet.stdSimplex.{w}.obj m) ≫
        ((selfEnrichedTensorsIso SSet.{w}).hom.app (G.obj (op m))).app (SSet.stdSimplex.{w}.obj m)) ≫
        (coend.ι (BisimplicialDiagonal.realizationWeight G) m ≫
          (BisimplicialDiagonal.realizationIso G).hom) := by
    rw [weightedCoendι_map_assoc]
    unfold weightedCoendι sset_realizationIso
    simp only [Category.assoc, coend.ι_map_assoc]
    rfl
  have hR : weightedCoendι ssetTensorCotensor.{w} F SSet.stdSimplex.{w} m ≫
        (sset_realizationIso F).hom ≫
          (BisimplicialDiagonal.realizationIso F).hom ≫ BisimplicialDiagonal.diagonal.map f =
      ((selfEnrichedTensorsIso SSet.{w}).hom.app (F.obj (op m))).app (SSet.stdSimplex.{w}.obj m) ≫
        (coend.ι (BisimplicialDiagonal.realizationWeight F) m ≫
          (BisimplicialDiagonal.realizationIso F).hom) ≫ BisimplicialDiagonal.diagonal.map f := by
    unfold weightedCoendι sset_realizationIso
    simp only [Category.assoc, coend.ι_map_assoc]
    rfl
  have hnat : ((ssetTensorCotensor.{w}).tensor.map (f.app (op m))).app (SSet.stdSimplex.{w}.obj m) ≫
        ((selfEnrichedTensorsIso SSet.{w}).hom.app (G.obj (op m))).app (SSet.stdSimplex.{w}.obj m) =
      ((selfEnrichedTensorsIso SSet.{w}).hom.app (F.obj (op m))).app (SSet.stdSimplex.{w}.obj m) ≫
        (f.app (op m) ▷ SSet.stdSimplex.{w}.obj m) :=
    congrFun (congrArg NatTrans.app
      ((selfEnrichedTensorsIso SSet.{w}).hom.naturality (f.app (op m))))
      (SSet.stdSimplex.{w}.obj m)
  rw [hL, hR, hnat, Category.assoc]
  congr 1
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, a⟩
  change ((coend.ι (BisimplicialDiagonal.realizationWeight G) m ≫
        (BisimplicialDiagonal.realizationIso G).hom).app n) ((f.app (op m)).app n x, a) =
      (f.app n).app n (((coend.ι (BisimplicialDiagonal.realizationWeight F) m ≫
        (BisimplicialDiagonal.realizationIso F).hom).app n) (x, a))
  erw [BisimplicialDiagonal.realizationIso_hom_representative,
    BisimplicialDiagonal.realizationIso_hom_representative]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (f.naturality (SSet.stdSimplex.objEquiv a).op) n) x).symm

set_option backward.isDefEq.respectTransparency false in
private theorem selfEnrichedTensorsIso_fst (X : SSet.{w}) :
    ((selfEnrichedTensorsIso SSet.{w}).hom.app X).app Δ[0] ≫
        CartesianMonoidalCategory.fst X Δ[0] =
      (ssetTensorCotensor.{w}.tensorPointIso X).hom := by
  let eUnit : (Δ[0] : SSet.{w}) ≅ 𝟙_ SSet.{w} :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
      (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{w}))
  apply (ssetTensorCotensor.{w}.pointHomEquiv X X).injective
  have hdef : (ssetTensorCotensor.{w}.tensorPointIso X).hom =
      (ssetTensorCotensor.{w}.pointHomEquiv X X).symm (𝟙 X) := rfl
  rw [hdef, Equiv.apply_symm_apply]
  apply (eHomEquiv SSet.{w}).injective
  have hLHS : eHomEquiv SSet.{w} (ssetTensorCotensor.{w}.pointHomEquiv X X
      (((selfEnrichedTensorsIso SSet.{w}).hom.app X).app Δ[0] ≫
        CartesianMonoidalCategory.fst X Δ[0])) =
      eUnit.inv ≫ ssetTensorCotensor.{w}.tensorHom.homEquiv
        (((selfEnrichedTensorsIso SSet.{w}).hom.app X).app Δ[0] ≫
          CartesianMonoidalCategory.fst X Δ[0]) := by
    unfold SimplicialTensorCotensor.pointHomEquiv
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Iso.homCongr_apply, Iso.refl_hom,
      Category.comp_id]
    rfl
  rw [hLHS]
  have hAdj : ssetTensorCotensor.{w}.tensorHom.homEquiv
      (((selfEnrichedTensorsIso SSet.{w}).hom.app X).app Δ[0] ≫
        CartesianMonoidalCategory.fst X Δ[0]) =
      MonoidalClosed.curry (CartesianMonoidalCategory.fst X Δ[0]) := by
    rw [selfEnrichedTensorsIso, parametrizedLeftAdjointUniq]
    dsimp only [NatIso.ofComponents_hom_app, SimplicialTensorCotensor.ofEnriched,
      ssetTensorCotensor, ParametrizedAdjunction.homEquiv]
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app]
    change ((ihom.adjunction X).unit.app Δ[0] ≫ 𝟙 _) ≫
        (ihom X).map (CartesianMonoidalCategory.fst X Δ[0]) = _
    rw [Category.comp_id]
    exact ((ihom.adjunction X).homEquiv_unit (f := CartesianMonoidalCategory.fst X Δ[0])).symm
  rw [hAdj]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  change (X ◁ eUnit.inv) ≫ CartesianMonoidalCategory.fst X Δ[0] = (ρ_ X).hom ≫ 𝟙 X
  rw [Category.comp_id, CartesianMonoidalCategory.whiskerLeft_fst]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- `sset_realizationIso` intertwines `realizationToColimit` with
`BisimplicialDiagonal.realizationToColimit`. -/
@[reassoc]
theorem sset_realizationIso_realizationToColimit (F : SimplexCategoryᵒᵖ ⥤ SSet.{w}) :
    (sset_realizationIso F).hom ≫ BisimplicialDiagonal.realizationToColimit F =
      realizationToColimit ssetTensorCotensor.{w} F := by
  apply weightedCoend_hom_ext
  intro m
  rw [ι_realizationToColimit]
  have hL : weightedCoendι ssetTensorCotensor.{w} F SSet.stdSimplex.{w} m ≫
        (sset_realizationIso F).hom ≫ BisimplicialDiagonal.realizationToColimit F =
      ((selfEnrichedTensorsIso SSet.{w}).hom.app (F.obj (op m))).app (SSet.stdSimplex.{w}.obj m) ≫
        coend.ι (BisimplicialDiagonal.realizationWeight F) m ≫
          BisimplicialDiagonal.realizationToColimit F := by
    unfold weightedCoendι sset_realizationIso
    rw [coend.ι_map_assoc]
    rfl
  rw [hL]
  have hnat : ((ssetTensorCotensor.{w}).tensor.obj (F.obj (op m))).map
        (SSet.stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.{w}.obj m)) ≫
      ((selfEnrichedTensorsIso SSet.{w}).hom.app (F.obj (op m))).app Δ[0] =
    ((selfEnrichedTensorsIso SSet.{w}).hom.app (F.obj (op m))).app (SSet.stdSimplex.{w}.obj m) ≫
      (F.obj (op m) ◁ SSet.stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.{w}.obj m)) :=
    ((selfEnrichedTensorsIso SSet.{w}).hom.app (F.obj (op m))).naturality _
  have hLeg : coend.ι (BisimplicialDiagonal.realizationWeight F) m ≫
        BisimplicialDiagonal.realizationToColimit F =
      CartesianMonoidalCategory.fst (F.obj (op m)) (SSet.stdSimplex.{w}.obj m) ≫
        colimit.ι F (op m) := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    rintro ⟨x, a⟩
    exact BisimplicialDiagonal.realizationToColimit_representative F m k x a
  rw [hLeg, ← selfEnrichedTensorsIso_fst (F.obj (op m)), ← Category.assoc,
    ← Category.assoc ((ssetTensorCotensor.{w}.tensor.obj _).map _), ← Category.assoc, hnat]
  simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

/-- **HTT Example A.2.9.31 compatibility**: under `sset_realizationIso`, the canonical comparison
`gamma` of Corollary A.2.9.30 on `SSet.{w}` agrees with `BisimplicialDiagonal.weightedGamma` up to
a canonical isomorphism on homotopy colimits. -/
theorem sset_exists_iso_weightedGamma (F : SimplexCategoryᵒᵖ ⥤ SSet.{w}) :
    letI := kanQuillenModelCategory.{w}
    haveI : toKanHomotopyCategory.{w}.IsLocalization (weakEquivalences SSet.{w}) := by
      change toKanHomotopyCategory.{w}.IsLocalization simplicialGeometricWeakEquivalences
      infer_instance
    ∃ e : homotopyColimit toKanHomotopyCategory.{w} kanQuillen_isCombinatorialModelCategory.{w} F ≅
        BisimplicialDiagonal.homotopyColimit F,
      e.hom ≫ BisimplicialDiagonal.weightedGamma F =
        gamma toKanHomotopyCategory.{w} kanQuillen_isCombinatorialModelCategory.{w}
          ssetTensorCotensor.{w} ssetTensorCotensor_isModelCompatible.{w} F ≫
          toKanHomotopyCategory.{w}.map (sset_realizationIso F).hom := by
  let := kanQuillenModelCategory.{w}
  have : toKanHomotopyCategory.{w}.IsLocalization (weakEquivalences SSet.{w}) := by
    change toKanHomotopyCategory.{w}.IsLocalization simplicialGeometricWeakEquivalences
    infer_instance
  let R := projectiveReplacement kanQuillen_isCombinatorialModelCategory.{w} F
  have hProjTF : (projectiveFibrations SimplexCategoryᵒᵖ SSet.{w} ⊓
      diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{w})
      (BisimplicialDiagonal.projectiveResolutionTo F) := by
    have hmono (n : SimplexCategoryᵒᵖ) :
        (monomorphisms SSet.{w}).rlp ((BisimplicialDiagonal.projectiveResolutionTo F).app n) := by
      have htf := BisimplicialDiagonal.projectiveResolutionTo_trivialKanFibration F n
      exact SSet.rlp_monomorphisms.symm ▸ htf
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · exact (fibration_iff _).1 ((SSet.modelCategoryQuillen.fibration_iff _).2
        (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (hmono n)))
    · have : Fibration ((BisimplicialDiagonal.projectiveResolutionTo F).app n) :=
        (SSet.modelCategoryQuillen.fibration_iff _).2
          (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (hmono n))
      exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 (hmono n)
  have hlift : HasLiftingProperty
      ((Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).to R.diagram)
      (BisimplicialDiagonal.projectiveResolutionTo F) := R.cofibrant _ hProjTF
  let sq : CommSq
      ((Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).to
        (BisimplicialDiagonal.projectiveResolution F))
      ((Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).to R.diagram)
      (BisimplicialDiagonal.projectiveResolutionTo F) R.hom :=
    ⟨(Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).hom_ext _ _⟩
  let : sq.HasLift := hlift.sq_hasLift sq
  let u : R.diagram ⟶ BisimplicialDiagonal.projectiveResolution F := sq.lift
  have hu : u ≫ BisimplicialDiagonal.projectiveResolutionTo F = R.hom := sq.fac_right
  have huWeak : diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{w} u := fun n ↦
    (weakEquivalences SSet.{w}).of_postcomp _ _ (hProjTF.2 n)
      (by rw [← NatTrans.comp_app, hu]; exact R.weakEquivalence n)
  have hRealU : WeakEquivalence (realizationMap ssetTensorCotensor.{w} u) :=
    weakEquivalence_realizationMap ssetTensorCotensor.{w} ssetTensorCotensor_isModelCompatible.{w}
      (sset_isReedyCofibrant _) (sset_isReedyCofibrant _) u huWeak
  have hαR : WeakEquivalence (realizationToColimit ssetTensorCotensor.{w} R.diagram) :=
    weakEquivalence_realizationToColimit ssetTensorCotensor.{w}
      ssetTensorCotensor_isModelCompatible.{w} kanQuillen_isCombinatorialModelCategory.{w}
      R.diagram R.cofibrant
  have hαP : WeakEquivalence
      (realizationToColimit ssetTensorCotensor.{w} (BisimplicialDiagonal.projectiveResolution F)) := by
    rw [← sset_realizationIso_realizationToColimit]
    have : WeakEquivalence (sset_realizationIso (BisimplicialDiagonal.projectiveResolution F)).hom :=
      (weakEquivalence_iff _).2 ((weakEquivalences _).of_isIso _)
    have : WeakEquivalence
        (BisimplicialDiagonal.realizationToColimit (BisimplicialDiagonal.projectiveResolution F)) :=
      (weakEquivalence_iff _).2 (BisimplicialDiagonal.realizationToColimit_projectiveResolution_weak F)
    infer_instance
  have hColU : WeakEquivalence (colimMap u) :=
    weakEquivalence_of_precomp_of_fac (f := realizationToColimit ssetTensorCotensor.{w} R.diagram)
      (g := colimMap u)
      (fg := realizationMap ssetTensorCotensor.{w} u ≫
        realizationToColimit ssetTensorCotensor.{w} (BisimplicialDiagonal.projectiveResolution F))
      (realizationToColimit_natural ssetTensorCotensor.{w} u).symm
  have : IsIso (toKanHomotopyCategory.{w}.map (colimMap u)) :=
    Localization.inverts toKanHomotopyCategory.{w} (weakEquivalences SSet.{w}) _
      (mem_weakEquivalences _)
  have : IsIso (toKanHomotopyCategory.{w}.map
      (realizationToColimit ssetTensorCotensor.{w} R.diagram)) :=
    Localization.inverts toKanHomotopyCategory.{w} (weakEquivalences SSet.{w}) _
      (mem_weakEquivalences _)
  have : IsIso (toKanHomotopyCategory.{w}.map
      (BisimplicialDiagonal.realizationToColimit (BisimplicialDiagonal.projectiveResolution F))) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (BisimplicialDiagonal.realizationToColimit_projectiveResolution_weak F)
  refine ⟨asIso (toKanHomotopyCategory.{w}.map (colimMap u)), ?_⟩
  apply (cancel_epi (toKanHomotopyCategory.{w}.map
    (realizationToColimit ssetTensorCotensor.{w} R.diagram))).1
  calc
    toKanHomotopyCategory.{w}.map (realizationToColimit ssetTensorCotensor.{w} R.diagram) ≫
        (asIso (toKanHomotopyCategory.{w}.map (colimMap u))).hom ≫
          BisimplicialDiagonal.weightedGamma F
      = toKanHomotopyCategory.{w}.map
          (realizationToColimit ssetTensorCotensor.{w} R.diagram ≫ colimMap u) ≫
            BisimplicialDiagonal.weightedGamma F := by
          rw [asIso_hom, ← Category.assoc, ← toKanHomotopyCategory.{w}.map_comp]
    _ = toKanHomotopyCategory.{w}.map (realizationMap ssetTensorCotensor.{w} u ≫
          (sset_realizationIso (BisimplicialDiagonal.projectiveResolution F)).hom ≫
            BisimplicialDiagonal.realizationToColimit
              (BisimplicialDiagonal.projectiveResolution F)) ≫
            BisimplicialDiagonal.weightedGamma F := by
          rw [← realizationToColimit_natural, sset_realizationIso_realizationToColimit]
    _ = toKanHomotopyCategory.{w}.map (realizationMap ssetTensorCotensor.{w} u ≫
          (sset_realizationIso (BisimplicialDiagonal.projectiveResolution F)).hom) ≫
          toKanHomotopyCategory.{w}.map
            (BisimplicialDiagonal.realizationToColimit
              (BisimplicialDiagonal.projectiveResolution F)) ≫
            BisimplicialDiagonal.weightedGamma F := by
          rw [← Category.assoc (realizationMap _ u), toKanHomotopyCategory.{w}.map_comp,
            Category.assoc]
    _ = toKanHomotopyCategory.{w}.map (realizationMap ssetTensorCotensor.{w} u ≫
          (sset_realizationIso (BisimplicialDiagonal.projectiveResolution F)).hom) ≫
          toKanHomotopyCategory.{w}.map
            (BisimplicialDiagonal.realizationMap (BisimplicialDiagonal.projectiveResolutionTo F)) := by
          congr 1
          unfold BisimplicialDiagonal.weightedGamma
          rw [IsIso.hom_inv_id_assoc]
    _ = toKanHomotopyCategory.{w}.map
          (realizationMap ssetTensorCotensor.{w} u ≫
            realizationMap ssetTensorCotensor.{w} (BisimplicialDiagonal.projectiveResolutionTo F) ≫
              (sset_realizationIso F).hom) := by
          rw [← toKanHomotopyCategory.{w}.map_comp, Category.assoc, ← sset_realizationIso_natural]
    _ = toKanHomotopyCategory.{w}.map
          (realizationMap ssetTensorCotensor.{w} R.hom ≫ (sset_realizationIso F).hom) := by
          rw [← Category.assoc (realizationMap _ u),
            ← (realizationFunctor ssetTensorCotensor.{w}).map_comp, hu]
    _ = toKanHomotopyCategory.{w}.map (realizationToColimit ssetTensorCotensor.{w} R.diagram) ≫
          gamma toKanHomotopyCategory.{w} kanQuillen_isCombinatorialModelCategory.{w}
            ssetTensorCotensor.{w} ssetTensorCotensor_isModelCompatible.{w} F ≫
          toKanHomotopyCategory.{w}.map (sset_realizationIso F).hom := by
          rw [toKanHomotopyCategory.{w}.map_comp, ← Category.assoc, gamma_fac]

/-- **HTT Example A.2.9.31** recovered directly from Corollary A.2.9.30: for every bisimplicial
set `F : SimplexCategoryᵒᵖ ⥤ SSet.{w}`, the comparison `γ` of Corollary A.2.9.30 is an
isomorphism in the Kan homotopy category. -/
theorem sset_isIso_gamma (F : SimplexCategoryᵒᵖ ⥤ SSet.{w}) :
    letI := kanQuillenModelCategory.{w}
    haveI : toKanHomotopyCategory.{w}.IsLocalization (weakEquivalences SSet.{w}) := by
      change toKanHomotopyCategory.{w}.IsLocalization simplicialGeometricWeakEquivalences
      infer_instance
    IsIso (gamma toKanHomotopyCategory.{w} kanQuillen_isCombinatorialModelCategory.{w}
      ssetTensorCotensor.{w} ssetTensorCotensor_isModelCompatible.{w} F) := by
  let := kanQuillenModelCategory.{w}
  have : toKanHomotopyCategory.{w}.IsLocalization (weakEquivalences SSet.{w}) := by
    change toKanHomotopyCategory.{w}.IsLocalization simplicialGeometricWeakEquivalences
    infer_instance
  exact isIso_gamma toKanHomotopyCategory.{w} kanQuillen_isCombinatorialModelCategory.{w}
    ssetTensorCotensor.{w} ssetTensorCotensor_isModelCompatible.{w} F (sset_isReedyCofibrant F)

end SimplicialSetsBridge

/-! ## Section 6: Sharp negative witness without Reedy cofibrancy (`SSetᵒᵖ`) -/

section NegativeWitness

/-- Enriched cotensors on `A` give enriched tensors on `Aᵒᵖ`. -/
@[expose] def oppositeEnrichedTensors {A : Type u} [Category.{v} A]
    [EnrichedOrdinaryCategory SSet.{w} A] (R : EnrichedCotensors SSet.{w} A) :
    EnrichedTensors SSet.{w} Aᵒᵖ where
  tensor X K := op (R.cotensor X.unop K)
  unit X K := R.counit X.unop K
  represents X Y K L := by
    have hbij : Function.Bijective (fun f : L ⟶ (Y.unop ⟶[SSet.{w}] R.cotensor X.unop K) ↦
        (BraidedCategory.braiding K L).hom ≫ (f ⊗ₘ R.counit X.unop K) ≫
          eComp SSet.{w} Y.unop (R.cotensor X.unop K) X.unop) :=
      ((Iso.homCongr (BraidedCategory.braiding K L).symm (Iso.refl _)).bijective).comp
        (R.represents X.unop Y.unop K L)
    convert hbij using 1
    funext f
    exact tensorHom_eComp_op_eq SSet.{w} (R.counit X.unop K) f

/-- Enriched tensors on `A` give enriched cotensors on `Aᵒᵖ`. -/
@[expose] def oppositeEnrichedCotensors {A : Type u} [Category.{v} A]
    [EnrichedOrdinaryCategory SSet.{w} A] (T : EnrichedTensors SSet.{w} A) :
    EnrichedCotensors SSet.{w} Aᵒᵖ where
  cotensor Y K := op (T.tensor Y.unop K)
  counit Y K := T.unit Y.unop K
  represents Y X K L := by
    have hbij : Function.Bijective (fun f : L ⟶ (T.tensor Y.unop K ⟶[SSet.{w}] X.unop) ↦
        (BraidedCategory.braiding L K).hom ≫ (T.unit Y.unop K ⊗ₘ f) ≫
          eComp SSet.{w} Y.unop (T.tensor Y.unop K) X.unop) :=
      ((Iso.homCongr (BraidedCategory.braiding L K).symm (Iso.refl _)).bijective).comp
        (T.represents Y.unop X.unop K L)
    convert hbij using 1
    funext f
    exact tensorHom_eComp_op_eq SSet.{w} f (T.unit Y.unop K)

/-- The canonical simplicial tensor-cotensor structure on `SSet.{0}ᵒᵖ`. -/
@[expose] def ssetOpTensorCotensor : SimplicialTensorCotensor (C := SSet.{0}ᵒᵖ) :=
  SimplicialTensorCotensor.ofEnriched
    (oppositeEnrichedTensors (ssetTensorCotensor.{0}).enrichedCotensors)
    (oppositeEnrichedCotensors (ssetTensorCotensor.{0}).enrichedTensors)

private theorem eHomWhiskerLeft_op {A : Type u} [Category.{v} A]
    [EnrichedOrdinaryCategory SSet.{w} A] (X : Aᵒᵖ) {Z W : Aᵒᵖ} (p : Z ⟶ W) :
    eHomWhiskerLeft SSet.{w} X p = eHomWhiskerRight SSet.{w} p.unop X.unop := by
  simp only [eHomWhiskerLeft, eHomWhiskerRight, eHomEquiv]
  change (ρ_ _).inv ≫ (𝟙 _ ⊗ₘ EnrichedOrdinaryCategory.homEquiv p.unop) ≫
      eComp SSet.{w} X Z W = _
  rw [tensorHom_eComp_op_eq, rightUnitor_inv_braiding_assoc, tensorHom_id]
  rfl

private theorem eHomWhiskerRight_op {A : Type u} [Category.{v} A]
    [EnrichedOrdinaryCategory SSet.{w} A] {X Y : Aᵒᵖ} (i : X ⟶ Y) (W : Aᵒᵖ) :
    eHomWhiskerRight SSet.{w} i W = eHomWhiskerLeft SSet.{w} W.unop i.unop := by
  simp only [eHomWhiskerLeft, eHomWhiskerRight, eHomEquiv]
  change (λ_ _).inv ≫ (EnrichedOrdinaryCategory.homEquiv i.unop ⊗ₘ 𝟙 _) ≫
      eComp SSet.{w} X Y W = _
  rw [tensorHom_eComp_op_eq, leftUnitor_inv_braiding_assoc, id_tensorHom]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def mappingComparison_op_arrowIso {A : Type u} [Category.{v} A]
    [EnrichedOrdinaryCategory SSet.{w} A] {X Y Z W : Aᵒᵖ} (i : X ⟶ Y) (p : Z ⟶ W) :
    Arrow.mk (SimplicialTensorCotensor.mappingComparison.{w} i p) ≅
      Arrow.mk (SimplicialTensorCotensor.mappingComparison.{w} p.unop i.unop) := by
  have hL : ((eHomFunctor SSet.{w} Aᵒᵖ).obj (op X)).map p =
      ((eHomFunctor SSet.{w} A).map p.unop.op).app X.unop := eHomWhiskerLeft_op X p
  have hR : ((eHomFunctor SSet.{w} Aᵒᵖ).map i.op).app W =
      ((eHomFunctor SSet.{w} A).obj (op W.unop)).map i.unop := eHomWhiskerRight_op i W
  let pb : pullback (((eHomFunctor SSet.{w} Aᵒᵖ).obj (op X)).map p)
        (((eHomFunctor SSet.{w} Aᵒᵖ).map i.op).app W) ≅
      pullback (((eHomFunctor SSet.{w} A).obj (op W.unop)).map i.unop)
        (((eHomFunctor SSet.{w} A).map p.unop.op).app X.unop) :=
    pullbackSymmetry _ _ ≪≫ pullback.congrHom hR hL
  refine Arrow.isoMk (Iso.refl _) pb ?_
  dsimp only [SimplicialTensorCotensor.mappingComparison, Functor.PullbackObjObj.ofHasPullback]
  apply pullback.hom_ext
  · simp only [Iso.refl_hom, Category.id_comp, Category.assoc, Arrow.mk_hom, pb, Iso.trans_hom,
      pullback.congrHom_hom, pullback.lift_fst, Category.comp_id, pullbackSymmetry_hom_comp_fst,
      pullback.lift_snd]
    exact (eHomWhiskerLeft_op Y p).symm
  · simp only [Iso.refl_hom, Category.id_comp, Category.assoc, Arrow.mk_hom, pb, Iso.trans_hom,
      pullback.congrHom_hom, pullback.lift_snd, Category.comp_id, pullbackSymmetry_hom_comp_snd,
      pullback.lift_fst]
    exact (eHomWhiskerRight_op i Z).symm

/-- `ssetOpTensorCotensor` makes `SSet.{0}ᵒᵖ` (with the opposite Kan–Quillen model structure) a
simplicial model category. -/
theorem ssetOpTensorCotensor_isModelCompatible :
    letI := kanQuillenModelCategory.{0}
    ssetOpTensorCotensor.IsModelCompatible := by
  let := kanQuillenModelCategory.{0}
  have hSSet := ssetTensorCotensor_isModelCompatible.{0}
  refine ⟨fun X Y K L i j hi hj ↦ ?_, fun X Y K L i j hi hj hor ↦ ?_⟩
  · rw [cofibration_iff, ← trivialFibrations_llp]
    intro Z W p hp
    rw [ssetOpTensorCotensor.hasLiftingProperty_mappingComparison]
    have hlift : HasLiftingProperty j (SimplicialTensorCotensor.mappingComparison.{0} p.unop i.unop) := by
      rw [← ssetTensorCotensor.hasLiftingProperty_mappingComparison]
      have hp' : trivialCofibrations SSet.{0} p.unop := hp
      have hi' : fibrations SSet.{0} i.unop := (cofibration_iff i).1 hi
      have hpush : trivialCofibrations SSet.{0} (ssetTensorCotensor.pushoutProduct p.unop j) :=
        hSSet.2 p.unop j ((mem_trivialCofibrations_iff _).1 hp').1 hj
          (Or.inl ((mem_trivialCofibrations_iff _).1 hp').2)
      exact hasLiftingProperty_of_wfs _ _ hpush hi'
    exact HasLiftingProperty.of_arrow_iso_right j (mappingComparison_op_arrowIso i p).symm
  · rw [← fibrations_llp]
    intro Z W p hp
    rw [ssetOpTensorCotensor.hasLiftingProperty_mappingComparison]
    have hlift : HasLiftingProperty j (SimplicialTensorCotensor.mappingComparison.{0} p.unop i.unop) := by
      rw [← ssetTensorCotensor.hasLiftingProperty_mappingComparison]
      have hp' : Cofibration p.unop := (cofibration_iff p.unop).2 hp
      have hi' : fibrations SSet.{0} i.unop := (cofibration_iff i).1 hi
      rcases hor with hwi | hwj
      · have hitf : trivialFibrations SSet.{0} i.unop :=
          (mem_trivialFibrations_iff _).2 ⟨(fibration_iff _).2 hi', (weakEquivalences_op_iff _).1 hwi⟩
        exact hasLiftingProperty_of_wfs _ _ ((cofibration_iff _).1 (hSSet.1 p.unop j hp' hj)) hitf
      · exact hasLiftingProperty_of_wfs _ _ (hSSet.2 p.unop j hp' hj (Or.inr hwj)) hi'
    exact HasLiftingProperty.of_arrow_iso_right j (mappingComparison_op_arrowIso i p).symm

/-- Surjective monotone maps `n ⟶ ⦋1⦌` in `SimplexCategory`. -/
private abbrev IsSurj1 (n : SimplexCategory) (φ : n ⟶ ⦋1⦌) : Prop :=
  φ.toOrderHom 0 = 0 ∧ φ.toOrderHom (Fin.last n.len) = 1

private abbrev Surj1 (n : SimplexCategory) := { φ : n ⟶ ⦋1⦌ // IsSurj1 n φ }

private def constSimplex1 (k : SimplexCategory) (v : Fin 2) : (Δ[1] : SSet.{0}).obj (op k) :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const k ⦋1⦌ v)

private theorem map_constSimplex1 {k k' : SimplexCategory} (α : k' ⟶ k) (v : Fin 2) :
    (Δ[1] : SSet.{0}).map α.op (constSimplex1 k v) = constSimplex1 k' v := by
  rw [constSimplex1, constSimplex1, SSet.stdSimplex.map_objEquiv_symm]
  congr 1

private theorem const_one_of_zero_eq_one {n : SimplexCategory} (φ : n ⟶ ⦋1⦌)
    (h : φ.toOrderHom 0 = 1) (x : Fin (n.len + 1)) : φ.toOrderHom x = 1 :=
  le_antisymm (Fin.le_last _) (h ▸ φ.toOrderHom.monotone (Fin.zero_le x))

private theorem fin2_eq_zero_of_ne_one {a : Fin 2} (h : a ≠ 1) : a = 0 := by
  fin_cases a
  · rfl
  · exact (h rfl).elim

private theorem const_zero_of_not_surj_zero_ne_one {n : SimplexCategory} (φ : n ⟶ ⦋1⦌)
    (hns : ¬ IsSurj1 n φ) (h0 : φ.toOrderHom 0 ≠ 1) (x : Fin (n.len + 1)) : φ.toOrderHom x = 0 := by
  have hz : φ.toOrderHom 0 = 0 := fin2_eq_zero_of_ne_one h0
  have hl : φ.toOrderHom (Fin.last n.len) = 0 :=
    fin2_eq_zero_of_ne_one fun hl1 ↦ hns ⟨hz, hl1⟩
  exact le_antisymm (hl ▸ φ.toOrderHom.monotone (Fin.le_last x)) (Fin.zero_le _)

/-- Objectwise simplicial set `Y_n = (Surj1 n → Δ[1])` of the negative witness. -/
private def counterexampleObj (n : SimplexCategory) : SSet.{0} where
  obj k := Surj1 n → (Δ[1] : SSet.{0}).obj k
  map α := TypeCat.ofHom fun x φ ↦ (Δ[1] : SSet.{0}).map α (x φ)
  map_id k := by
    apply ConcreteCategory.hom_ext
    intro x
    funext φ
    exact ConcreteCategory.congr_hom ((Δ[1] : SSet.{0}).map_id k) (x φ)
  map_comp α β := by
    apply ConcreteCategory.hom_ext
    intro x
    funext φ
    exact ConcreteCategory.congr_hom ((Δ[1] : SSet.{0}).map_comp α β) (x φ)

open scoped Classical in
/-- Cosimplicial structure map `Y(f) : Y_m ⟶ Y_n` that sends constant-`1` composites to vertex `0`
and constant-`0` composites to vertex `1`. -/
private def counterexampleMap {m n : SimplexCategory} (f : m ⟶ n) :
    counterexampleObj m ⟶ counterexampleObj n where
  app k := TypeCat.ofHom fun x ψ ↦
    if h : IsSurj1 m (f ≫ ψ.val) then x ⟨f ≫ ψ.val, h⟩
    else if (f ≫ ψ.val).toOrderHom 0 = 1 then constSimplex1 k.unop 0
    else constSimplex1 k.unop 1
  naturality {k k'} α := by
    apply ConcreteCategory.hom_ext
    intro x
    funext ψ
    change (if h : IsSurj1 m (f ≫ ψ.val) then _ else _) =
      (Δ[1] : SSet.{0}).map α (if h : IsSurj1 m (f ≫ ψ.val) then _ else _)
    split_ifs
    · rfl
    · exact (map_constSimplex1 α.unop 0).symm
    · exact (map_constSimplex1 α.unop 1).symm

private theorem counterexampleMap_app_apply {m n : SimplexCategory} (f : m ⟶ n)
    (k : SimplexCategoryᵒᵖ) (x : (counterexampleObj m).obj k) (ψ : Surj1 n) :
    (counterexampleMap f).app k x ψ =
      if h : IsSurj1 m (f ≫ ψ.val) then x ⟨f ≫ ψ.val, h⟩
      else if (f ≫ ψ.val).toOrderHom 0 = 1 then constSimplex1 k.unop 0
      else constSimplex1 k.unop 1 :=
  rfl

/-- A cosimplicial simplicial set `Y : SimplexCategory ⥤ SSet.{0}` whose values `Y_n` are all
contractible (finite powers of `Δ[1]`), yet whose totalization `Tot(Y) = |Yᵒᵖ|ᵒᵖ` has no vertices,
providing a sharp negative witness in the simplicial model category `SSet.{0}ᵒᵖ` where
`IsReedyCofibrant` fails and `γ : hocolim Yᵒᵖ ⟶ |Yᵒᵖ|` is not an isomorphism. -/
def counterexampleCosimplicial : SimplexCategory ⥤ SSet.{0} where
  obj := counterexampleObj
  map := counterexampleMap
  map_id n := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro x
    funext ψ
    change (if h : IsSurj1 n (𝟙 n ≫ ψ.val) then _ else _) = x ψ
    have h : IsSurj1 n (𝟙 n ≫ ψ.val) := by simpa using ψ.property
    rw [dite_eq_left_of_eq_true (eq_true h)]
    congr 1
    exact Subtype.ext (Category.id_comp ψ.val)
  map_comp {l m n} f g := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro x
    funext ψ
    change (if h : IsSurj1 l ((f ≫ g) ≫ ψ.val) then _ else _) =
      (if hg : IsSurj1 m (g ≫ ψ.val) then _ else _)
    by_cases hg : IsSurj1 m (g ≫ ψ.val)
    · rw [dite_eq_left_of_eq_true (eq_true hg)]
      change (if h : IsSurj1 l ((f ≫ g) ≫ ψ.val) then _ else _) =
        (if hf : IsSurj1 l (f ≫ g ≫ ψ.val) then _ else _)
      simp only [Category.assoc]
    · rw [dite_eq_right_of_eq_false (eq_false hg)]
      by_cases hg0 : (g ≫ ψ.val).toOrderHom 0 = 1
      · simp only [hg0, ↓reduceIte]
        have hfg0 : ((f ≫ g) ≫ ψ.val).toOrderHom 0 = 1 :=
          const_one_of_zero_eq_one (g ≫ ψ.val) hg0 (f.toOrderHom 0)
        have hns : ¬ IsSurj1 l ((f ≫ g) ≫ ψ.val) := fun h ↦ by
          have := h.1.symm.trans hfg0; exact zero_ne_one this
        rw [dite_eq_right_of_eq_false (eq_false hns)]
        simp only [hfg0, ↓reduceIte]
      · simp only [hg0, ↓reduceIte]
        have hfgall : ∀ z, ((f ≫ g) ≫ ψ.val).toOrderHom z = 0 := fun z ↦
          const_zero_of_not_surj_zero_ne_one (g ≫ ψ.val) hg hg0 (f.toOrderHom z)
        have hns : ¬ IsSurj1 l ((f ≫ g) ≫ ψ.val) := fun h ↦ by
          have := h.2.symm.trans (hfgall (Fin.last l.len)); exact one_ne_zero this
        have hne : ((f ≫ g) ≫ ψ.val).toOrderHom 0 ≠ 1 := by
          rw [hfgall 0]; exact zero_ne_one
        rw [dite_eq_right_of_eq_false (eq_false hns)]
        simp only [hne, ↓reduceIte]

/-- Every level `counterexampleObj n` is contractible (weakly equivalent to `Δ[0]`). -/
private theorem weakEquivalence_counterexampleObj (n : SimplexCategory) :
    letI := kanQuillenModelCategory.{0}
    WeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (counterexampleObj n)) := by
  let := kanQuillenModelCategory.{0}
  let Y := counterexampleObj n
  let c : Y ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from Y
  let s : Δ[0] ⟶ Y :=
    { app k := TypeCat.ofHom fun _ _ ↦ constSimplex1 k.unop 0
      naturality {k k'} α := by
        apply ConcreteCategory.hom_ext
        intro _
        funext _
        exact (map_constSimplex1 α.unop 0).symm }
  have hsc : s ≫ c = 𝟙 Δ[0] := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let eUnit : (Δ[0] : SSet.{0}) ≅ 𝟙_ SSet.{0} :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
      (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{0}))
  -- Explicit simplicial homotopy `H : Δ[1] ⊗ Y ⟶ Y` via coordinatewise `min` on `Fin 2`.
  let H : Δ[1] ⊗ Y ⟶ Y :=
    { app k := TypeCat.ofHom fun p φ ↦
        SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.Hom.mk ⟨fun i ↦ min
            ((SSet.stdSimplex.objEquiv ((CartesianMonoidalCategory.fst Δ[1] Y).app k p)).toOrderHom i)
            ((SSet.stdSimplex.objEquiv ((CartesianMonoidalCategory.snd Δ[1] Y).app k p φ)).toOrderHom i),
            fun i j hij ↦ min_le_min
              ((SSet.stdSimplex.objEquiv ((CartesianMonoidalCategory.fst Δ[1] Y).app k p)).toOrderHom.monotone hij)
              ((SSet.stdSimplex.objEquiv ((CartesianMonoidalCategory.snd Δ[1] Y).app k p φ)).toOrderHom.monotone hij)⟩)
      naturality {k k'} α := by
        apply ConcreteCategory.hom_ext
        intro p
        funext φ
        apply SSet.stdSimplex.objEquiv.injective
        change SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.symm _) =
          SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map α (SSet.stdSimplex.objEquiv.symm _))
        rw [SSet.stdSimplex.map_objEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have hfst : (CartesianMonoidalCategory.fst Δ[1] Y).app k' ((Δ[1] ⊗ Y).map α p) =
            (Δ[1] : SSet.{0}).map α ((CartesianMonoidalCategory.fst Δ[1] Y).app k p) :=
          ConcreteCategory.congr_hom ((CartesianMonoidalCategory.fst Δ[1] Y).naturality α) p
        have hsnd : (CartesianMonoidalCategory.snd Δ[1] Y).app k' ((Δ[1] ⊗ Y).map α p) φ =
            (Δ[1] : SSet.{0}).map α ((CartesianMonoidalCategory.snd Δ[1] Y).app k p φ) :=
          congrFun (ConcreteCategory.congr_hom ((CartesianMonoidalCategory.snd Δ[1] Y).naturality α) p) φ
        have hmap (u : (Δ[1] : SSet.{0}).obj k) :
            SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map α u) =
              α.unop ≫ SSet.stdSimplex.objEquiv u := by
          conv_lhs => rw [← Equiv.symm_apply_apply SSet.stdSimplex.objEquiv u]
          rw [SSet.stdSimplex.map_objEquiv_symm, Equiv.apply_symm_apply]
        apply SimplexCategory.Hom.ext
        ext i
        change (min ((SSet.stdSimplex.objEquiv
            ((CartesianMonoidalCategory.fst Δ[1] Y).app k' ((Δ[1] ⊗ Y).map α p))).toOrderHom i)
            ((SSet.stdSimplex.objEquiv
              ((CartesianMonoidalCategory.snd Δ[1] Y).app k' ((Δ[1] ⊗ Y).map α p) φ)).toOrderHom i) : Fin 2).val =
          (min _ _ : Fin 2).val
        rw [hfst, hsnd, hmap, hmap]
        rfl }
  let ι₀ : Y ⟶ Δ[1] ⊗ Y :=
    CartesianMonoidalCategory.lift (c ≫ SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) (𝟙 Y)
  let ι₁ : Y ⟶ Δ[1] ⊗ Y :=
    CartesianMonoidalCategory.lift (c ≫ SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) (𝟙 Y)
  let pr : Δ[1] ⊗ Y ⟶ Y := CartesianMonoidalCategory.snd Δ[1] Y
  have hH0 : ι₀ ≫ H = c ≫ s := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro x
    funext φ
    apply SSet.stdSimplex.objEquiv.injective
    change SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.symm _) =
      SSet.stdSimplex.objEquiv (constSimplex1 k.unop 0)
    rw [constSimplex1, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hfst : (CartesianMonoidalCategory.fst Δ[1] Y).app k (ι₀.app k x) =
        constSimplex1 k.unop 0 := by
      have hf := ConcreteCategory.congr_hom
        (NatTrans.congr_app (CartesianMonoidalCategory.lift_fst
          (c ≫ SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) (𝟙 Y)) k) x
      change (CartesianMonoidalCategory.fst Δ[1] Y).app k (ι₀.app k x) =
        (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))).app k (c.app k x) at hf
      rw [hf]
      have hc : c.app k x = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const k.unop ⦋0⦌ 0) := by
        apply SSet.stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext
        ext j
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((SSet.stdSimplex.objEquiv (c.app k x)).toOrderHom j).isLt)
      rw [hc]
      apply SSet.stdSimplex.objEquiv.injective
      rw [constSimplex1, Equiv.apply_symm_apply]
      apply SimplexCategory.Hom.ext
      ext j
      rfl
    apply SimplexCategory.Hom.ext
    ext i
    change (min ((SSet.stdSimplex.objEquiv
        ((CartesianMonoidalCategory.fst Δ[1] Y).app k (ι₀.app k x))).toOrderHom i) _ : Fin 2).val =
      (0 : Fin 2).val
    rw [hfst, constSimplex1, Equiv.apply_symm_apply]
    exact congrArg Fin.val (min_eq_left (Fin.zero_le _))
  have hH1 : ι₁ ≫ H = 𝟙 Y := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro x
    funext φ
    apply SSet.stdSimplex.objEquiv.injective
    change SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.symm _) =
      SSet.stdSimplex.objEquiv (x φ)
    rw [Equiv.apply_symm_apply]
    have hfst : (CartesianMonoidalCategory.fst Δ[1] Y).app k (ι₁.app k x) =
        constSimplex1 k.unop 1 := by
      have hf := ConcreteCategory.congr_hom
        (NatTrans.congr_app (CartesianMonoidalCategory.lift_fst
          (c ≫ SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) (𝟙 Y)) k) x
      change (CartesianMonoidalCategory.fst Δ[1] Y).app k (ι₁.app k x) =
        (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))).app k (c.app k x) at hf
      rw [hf]
      have hc : c.app k x = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const k.unop ⦋0⦌ 0) := by
        apply SSet.stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext
        ext j
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((SSet.stdSimplex.objEquiv (c.app k x)).toOrderHom j).isLt)
      rw [hc]
      apply SSet.stdSimplex.objEquiv.injective
      rw [constSimplex1, Equiv.apply_symm_apply]
      apply SimplexCategory.Hom.ext
      ext j
      rfl
    have hsnd : (CartesianMonoidalCategory.snd Δ[1] Y).app k (ι₁.app k x) = x :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (CartesianMonoidalCategory.lift_snd
          (c ≫ SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) (𝟙 Y)) k) x
    apply SimplexCategory.Hom.ext
    ext i
    change (min ((SSet.stdSimplex.objEquiv
        ((CartesianMonoidalCategory.fst Δ[1] Y).app k (ι₁.app k x))).toOrderHom i)
        ((SSet.stdSimplex.objEquiv
          ((CartesianMonoidalCategory.snd Δ[1] Y).app k (ι₁.app k x) φ)).toOrderHom i) : Fin 2).val =
      ((SSet.stdSimplex.objEquiv (x φ)).toOrderHom i).val
    rw [hfst, hsnd, constSimplex1, Equiv.apply_symm_apply]
    exact congrArg Fin.val (min_eq_right (Fin.le_last _))
  have hpr0 : ι₀ ≫ pr = 𝟙 Y := CartesianMonoidalCategory.lift_snd _ _
  have hpr1 : ι₁ ≫ pr = 𝟙 Y := CartesianMonoidalCategory.lift_snd _ _
  have hι₀_eq : ι₀ = (λ_ Y).inv ≫ (eUnit.inv ⊗ₘ 𝟙 Y) ≫
      (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ⊗ₘ 𝟙 Y) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, Category.assoc, Category.assoc,
        CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.tensorHom_fst_assoc,
        ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)))
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [CartesianMonoidalCategory.lift_snd, Category.assoc, Category.assoc,
        CartesianMonoidalCategory.tensorHom_snd, Category.comp_id,
        CartesianMonoidalCategory.tensorHom_snd, Category.comp_id]
      simp [CartesianMonoidalCategory.leftUnitor_inv_snd]
  have hι₀_weak : WeakEquivalence ι₀ := by
    rw [hι₀_eq]
    have hM := kanQuillen_isMonoidalModelCategory.{0}
    have hδ : SSet.anodyneExtensions (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) :=
      (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).2
        ⟨SSet.stdSimplex.isTerminalObj₀.mono_from _, simplicialGeometricWeakEquivalences_stdSimplex _⟩
    have htriv : trivialCofibrations SSet.{0} (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) :=
      (mem_trivialCofibrations_iff _).2
        ⟨(SSet.modelCategoryQuillen.cofibration_iff _).2
            (SSet.stdSimplex.isTerminalObj₀.mono_from _),
          (weakEquivalence_iff _).2
            ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 hδ).2⟩
    have hY_cof : Cofibration (initial.to Y) :=
      (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
    let P := Functor.PushoutObjObj.ofIsInitialRight (curriedTensor SSet.{0})
      (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) (initial.to Y) initialIsInitial
    have hP : trivialCofibrations SSet.{0} P.ι :=
      (hM.tensor.2.2 _ _ P ((mem_trivialCofibrations_iff _).1 htriv).1 hY_cof).2
        (Or.inl ((mem_trivialCofibrations_iff _).1 htriv).2)
    have hWeak1 : WeakEquivalence (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ⊗ₘ 𝟙 Y) := by
      have heq : P.ι = SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ⊗ₘ 𝟙 Y := by
        change (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) ▷ Y = _
        rw [tensorHom_id]
      rw [← heq]
      exact ((mem_trivialCofibrations_iff _).1 hP).2
    have hWeak2 : WeakEquivalence (eUnit.inv ⊗ₘ 𝟙 Y) :=
      (weakEquivalence_iff _).2 ((weakEquivalences _).of_isIso _)
    have hWeak3 : WeakEquivalence (λ_ Y).inv :=
      (weakEquivalence_iff _).2 ((weakEquivalences _).of_isIso _)
    exact inferInstance
  have hpr_weak : WeakEquivalence pr := weakEquivalence_of_precomp_of_fac hpr0
  have hι₁_weak : WeakEquivalence ι₁ := weakEquivalence_of_postcomp_of_fac hpr1
  -- In the localization `Q`, `Q(ι₀) = Q(ι₁)` since both are right inverses of the iso `Q(pr)`.
  let Q := (weakEquivalences SSet.{0}).Q
  have : IsIso (Q.map pr) := Localization.inverts Q (weakEquivalences SSet.{0}) _ (mem_weakEquivalences _)
  have hQι : Q.map ι₀ = Q.map ι₁ := by
    apply (cancel_mono (Q.map pr)).1
    rw [← Q.map_comp, ← Q.map_comp, hpr0, hpr1]
  have hQcs : Q.map c ≫ Q.map s = 𝟙 (Q.obj Y) := by
    rw [← Q.map_comp, ← hH0, Q.map_comp, hQι, ← Q.map_comp, hH1, Q.map_id]
  have hQsc : Q.map s ≫ Q.map c = 𝟙 (Q.obj Δ[0]) := by
    rw [← Q.map_comp, hsc, Q.map_id]
  have : IsIso (Q.map c) := ⟨⟨Q.map s, hQcs, hQsc⟩⟩
  exact (weakEquivalence_iff_localization_isIso c).2 inferInstance

/-- The explicit projectively cofibrant replacement `const (op Δ[0]) ⟶ counterexampleCosimplicial.op`
in `SimplexCategoryᵒᵖ ⥤ SSet.{0}ᵒᵖ`. Since `op Δ[0]` is initial in `SSet.{0}ᵒᵖ`, the constant
diagram at `op Δ[0]` is initial and hence projectively cofibrant. -/
def counterexampleReplacement :
    letI := kanQuillenModelCategory.{0}
    ProjectiveCofibrantReplacement counterexampleCosimplicial.op := by
  letI := kanQuillenModelCategory.{0}
  refine ⟨(Functor.const SimplexCategoryᵒᵖ).obj (op Δ[0]),
    { app n := (SSet.stdSimplex.isTerminalObj₀.from (counterexampleObj n.unop)).op
      naturality {m n} a := Quiver.Hom.unop_inj (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) },
    fun n ↦ (weakEquivalence_iff _).1 ((weakEquivalences_op_iff _).2 (weakEquivalence_counterexampleObj n.unop)),
    ?_⟩
  have hInitObj : IsInitial (op (Δ[0] : SSet.{0})) :=
    SSet.stdSimplex.isTerminalObj₀.op
  have hInitDiag : IsInitial ((Functor.const SimplexCategoryᵒᵖ).obj (op (Δ[0] : SSet.{0}))) :=
    Functor.isInitialConst SimplexCategoryᵒᵖ hInitObj
  have hIso : IsIso ((Functor.isInitialConst SimplexCategoryᵒᵖ (initialIsInitial (C := SSet.{0}ᵒᵖ))).to
      ((Functor.const SimplexCategoryᵒᵖ).obj (op (Δ[0] : SSet.{0})))) := by
    have heq : (Functor.isInitialConst SimplexCategoryᵒᵖ (initialIsInitial (C := SSet.{0}ᵒᵖ))).to
        ((Functor.const SimplexCategoryᵒᵖ).obj (op (Δ[0] : SSet.{0}))) =
        ((Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).uniqueUpToIso hInitDiag).hom :=
      (Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).hom_ext _ _
    rw [heq]
    infer_instance
  rw [IsProjectivelyCofibrant, projectiveCofibrations_iff]
  intro U V p _ _
  infer_instance

/-- The augmentation `α : |const (op Δ[0])| ⟶ colimit (const (op Δ[0]))` is an isomorphism
(between initial objects of `SSet.{0}ᵒᵖ`), hence a weak equivalence. -/
theorem counterexample_weakEquivalence_alpha :
    letI := kanQuillenModelCategory.{0}
    letI : HasColimitsOfSize.{0, 0} SSet.{0}ᵒᵖ :=
      hasColimitsOfSize_opposite_iff.2 (inferInstance : HasLimitsOfSize.{0, 0} SSet.{0})
    WeakEquivalence (realizationToColimit ssetOpTensorCotensor counterexampleReplacement.diagram) := by
  let := kanQuillenModelCategory.{0}
  let : HasColimitsOfSize.{0, 0} SSet.{0}ᵒᵖ :=
    hasColimitsOfSize_opposite_iff.2 (inferInstance : HasLimitsOfSize.{0, 0} SSet.{0})
  have hInitObj : IsInitial (op (Δ[0] : SSet.{0})) :=
    SSet.stdSimplex.isTerminalObj₀.op
  have hInitDiag : IsInitial counterexampleReplacement.diagram :=
    Functor.isInitialConst SimplexCategoryᵒᵖ hInitObj
  have hLeftReal : (realizationFunctor ssetOpTensorCotensor).IsLeftAdjoint :=
    (realizationAdjunction ssetOpTensorCotensor).isLeftAdjoint
  have hInitReal : IsInitial (realization ssetOpTensorCotensor counterexampleReplacement.diagram) :=
    hInitDiag.isInitialObj (realizationFunctor ssetOpTensorCotensor)
  have hInitColim : IsInitial (colimit counterexampleReplacement.diagram) :=
    hInitDiag.isInitialObj colim
  have : IsIso (realizationToColimit ssetOpTensorCotensor counterexampleReplacement.diagram) := by
    have heq : realizationToColimit ssetOpTensorCotensor counterexampleReplacement.diagram =
        (hInitReal.uniqueUpToIso hInitColim).hom := hInitReal.hom_ext _ _
    rw [heq]
    infer_instance
  exact (weakEquivalence_iff _).2 ((weakEquivalences _).of_isIso _)

/-- For ANY `SimplicialTensorCotensor` on `SSet.{0}ᵒᵖ`, the geometric realization of
`counterexampleCosimplicial.op` (dual to `Tot(counterexampleCosimplicial)`) has no 0-simplices. -/
theorem isEmpty_realization_counterexample (T : SimplicialTensorCotensor (C := SSet.{0}ᵒᵖ)) :
    letI : HasColimitsOfSize.{0, 0} SSet.{0}ᵒᵖ :=
      hasColimitsOfSize_opposite_iff.2 (inferInstance : HasLimitsOfSize.{0, 0} SSet.{0})
    IsEmpty (((realization T counterexampleCosimplicial.op).unop).obj (op ⦋0⦌)) := by
  let : HasColimitsOfSize.{0, 0} SSet.{0}ᵒᵖ :=
    hasColimitsOfSize_opposite_iff.2 (inferInstance : HasLimitsOfSize.{0, 0} SSet.{0})
  refine ⟨fun x₀ ↦ ?_⟩
  let f : realization T counterexampleCosimplicial.op ⟶ op (Δ[0] : SSet.{0}) :=
    (SSet.yonedaEquiv.symm x₀).op
  let eUnit : (Δ[0] : SSet.{0}) ≅ 𝟙_ SSet.{0} :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
      (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{0}))
  let η (m : SimplexCategory) : (SSet.stdSimplex.{0}.obj m) ⟶ counterexampleObj m :=
    (λ_ _).inv ≫ (eUnit.inv ⊗ₘ 𝟙 _) ≫
      MonoidalClosed.uncurry (T.tensorHom.homEquiv
        (weightedCoendι T counterexampleCosimplicial.op SSet.stdSimplex.{0} m ≫ f))
  have hnat : ∀ ⦃m n : SimplexCategory⦄ (a : m ⟶ n),
      η m ≫ counterexampleMap a = SSet.stdSimplex.map a ≫ η n := by
    intro m n a
    have hcoend := congrArg (· ≫ f)
      (weightedCoendι_condition T counterexampleCosimplicial.op SSet.stdSimplex.{0} a)
    rw [Category.assoc, Category.assoc] at hcoend
    have hhom := congrArg T.tensorHom.homEquiv hcoend
    rw [T.tensorHom.homEquiv_naturality_one, T.tensorHom.homEquiv_naturality_two] at hhom
    have hwh : eHomWhiskerRight SSet.{0} (counterexampleMap a).op (op (Δ[0] : SSet.{0})) =
        (ihom (Δ[0] : SSet.{0})).map (counterexampleMap a) := by
      rw [eHomWhiskerRight_op]
      apply MonoidalClosed.uncurry_injective
      rw [← Category.id_comp ((ihom _).map _), MonoidalClosed.uncurry_natural_right,
        MonoidalClosed.uncurry_id_eq_ev]
      change MonoidalClosed.uncurry ((ρ_ _).inv ≫
          (𝟙 _ ⊗ₘ MonoidalClosed.curry ((ρ_ _).hom ≫ counterexampleMap a)) ≫
          MonoidalClosed.comp _ _ _) = _
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose_eq]
      simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
        whisker_exchange_assoc]
      rw [whiskerLeft_id, id_whiskerRight, Category.id_comp]
      change _ ≫ _ ≫ _ ≫
          MonoidalClosed.uncurry (MonoidalClosed.curry ((ρ_ _).hom ≫ counterexampleMap a)) = _
      rw [MonoidalClosed.uncurry_curry, ← rightUnitor_tensor_inv_assoc,
        ← rightUnitor_inv_naturality_assoc]
      dsimp only [Functor.id_obj]
      rw [Iso.inv_hom_id_assoc]
    let gm : SSet.stdSimplex.{0}.obj m ⟶ (ihom (Δ[0] : SSet.{0})).obj (counterexampleObj m) :=
      T.tensorHom.homEquiv (weightedCoendι T counterexampleCosimplicial.op SSet.stdSimplex.{0} m ≫ f)
    let gn : SSet.stdSimplex.{0}.obj n ⟶ (ihom (Δ[0] : SSet.{0})).obj (counterexampleObj n) :=
      T.tensorHom.homEquiv (weightedCoendι T counterexampleCosimplicial.op SSet.stdSimplex.{0} n ≫ f)
    have hhom' : gm ≫ (ihom (Δ[0] : SSet.{0})).map (counterexampleMap a) =
        SSet.stdSimplex.map a ≫ gn := by
      change gm ≫ eHomWhiskerRight SSet.{0} (counterexampleMap a).op (op (Δ[0] : SSet.{0})) =
        SSet.stdSimplex.map a ≫ gn at hhom
      rw [← hwh]
      exact hhom
    have hunc := congrArg MonoidalClosed.uncurry hhom'
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left] at hunc
    dsimp only [η]
    change (λ_ _).inv ≫ (eUnit.inv ⊗ₘ 𝟙 _) ≫ MonoidalClosed.uncurry gm ≫ counterexampleMap a =
      SSet.stdSimplex.map a ≫ (λ_ _).inv ≫ (eUnit.inv ⊗ₘ 𝟙 _) ≫ MonoidalClosed.uncurry gn
    rw [hunc, ← Category.assoc (eUnit.inv ⊗ₘ _), ← Category.assoc ((λ_ _).inv),
      ← Category.assoc (SSet.stdSimplex.map a), ← Category.assoc ((SSet.stdSimplex.map a) ≫ _)]
    congr 1
  -- Evaluate `η ⦋1⦌` on the identity 1-simplex of `Δ[1]`.
  let id1 : (Δ[1] : SSet.{0}).obj (op ⦋1⦌) := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let id0 : (Δ[0] : SSet.{0}).obj (op ⦋0⦌) := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  let ψ1 : Surj1 ⦋1⦌ := ⟨𝟙 ⦋1⦌, rfl, rfl⟩
  let e : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv (((η ⦋1⦌).app (op ⦋1⦌) id1) ψ1)
  -- Naturality on `δ 0 : ⦋0⦌ ⟶ ⦋1⦌` (which maps `0 ↦ 1`) forces `e 1 = 0`.
  have he1 : e.toOrderHom 1 = 0 := by
    have h0 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (hnat (SimplexCategory.δ (0 : Fin 2))) (op ⦋0⦌)) id0
    have h0' := congrFun h0 ψ1
    have hL : ((counterexampleMap (SimplexCategory.δ (0 : Fin 2))).app (op ⦋0⦌)
        ((η ⦋0⦌).app (op ⦋0⦌) id0)) ψ1 = constSimplex1 ⦋0⦌ 0 := by
      rw [counterexampleMap_app_apply]
      have hns : ¬ IsSurj1 ⦋0⦌ (SimplexCategory.δ (0 : Fin 2) ≫ ψ1.val) := fun h ↦ by
        have := h.1.symm.trans h.2; exact zero_ne_one this
      have h0eq : (SimplexCategory.δ (0 : Fin 2) ≫ ψ1.val).toOrderHom 0 = 1 := rfl
      rw [dite_eq_right_of_eq_false (eq_false hns)]
      simp only [h0eq, ↓reduceIte]
    have hR : ((η ⦋1⦌).app (op ⦋0⦌) ((SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))).app (op ⦋0⦌) id0)) ψ1 =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 2) ≫ e) := by
      have hfac : (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))).app (op ⦋0⦌) id0 =
          (Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op id1 := by
        apply SSet.stdSimplex.objEquiv.injective
        dsimp only [id1]
        rw [SSet.stdSimplex.map_objEquiv_symm, Category.comp_id]
        rfl
      rw [hfac]
      have hnat1 := ConcreteCategory.congr_hom
        ((η ⦋1⦌).naturality (SimplexCategory.δ (0 : Fin 2)).op) id1
      have hnat1' := congrFun hnat1 ψ1
      change ((Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op ≫ (η ⦋1⦌).app (op ⦋0⦌)) id1 ψ1 = _
      rw [hnat1']
      apply SSet.stdSimplex.objEquiv.injective
      rw [Equiv.apply_symm_apply]
      change SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op
        (((η ⦋1⦌).app (op ⦋1⦌) id1) ψ1)) = _
      conv_lhs => rw [← Equiv.symm_apply_apply SSet.stdSimplex.objEquiv (((η ⦋1⦌).app (op ⦋1⦌) id1) ψ1)]
      rw [SSet.stdSimplex.map_objEquiv_symm, Equiv.apply_symm_apply]
      rfl
    have hEq := hL.symm.trans (h0'.trans hR)
    have hEq' := congrArg (fun u ↦ (SSet.stdSimplex.objEquiv u).toOrderHom 0) hEq
    change (0 : Fin 2) = e.toOrderHom 1 at hEq'
    exact hEq'.symm
  -- Naturality on `δ 1 : ⦋0⦌ ⟶ ⦋1⦌` (which maps `0 ↦ 0`) forces `e 0 = 1`.
  have he0 : e.toOrderHom 0 = 1 := by
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (hnat (SimplexCategory.δ (1 : Fin 2))) (op ⦋0⦌)) id0
    have h1' := congrFun h1 ψ1
    have hL : ((counterexampleMap (SimplexCategory.δ (1 : Fin 2))).app (op ⦋0⦌)
        ((η ⦋0⦌).app (op ⦋0⦌) id0)) ψ1 = constSimplex1 ⦋0⦌ 1 := by
      rw [counterexampleMap_app_apply]
      have hns : ¬ IsSurj1 ⦋0⦌ (SimplexCategory.δ (1 : Fin 2) ≫ ψ1.val) := fun h ↦ by
        have := h.1.symm.trans h.2; exact zero_ne_one this
      have hne : (SimplexCategory.δ (1 : Fin 2) ≫ ψ1.val).toOrderHom 0 ≠ 1 := by decide
      rw [dite_eq_right_of_eq_false (eq_false hns)]
      simp only [hne, ↓reduceIte]
    have hR : ((η ⦋1⦌).app (op ⦋0⦌) ((SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))).app (op ⦋0⦌) id0)) ψ1 =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2) ≫ e) := by
      have hfac : (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))).app (op ⦋0⦌) id0 =
          (Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op id1 := by
        apply SSet.stdSimplex.objEquiv.injective
        dsimp only [id1]
        rw [SSet.stdSimplex.map_objEquiv_symm, Category.comp_id]
        rfl
      rw [hfac]
      have hnat1 := ConcreteCategory.congr_hom
        ((η ⦋1⦌).naturality (SimplexCategory.δ (1 : Fin 2)).op) id1
      have hnat1' := congrFun hnat1 ψ1
      change ((Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op ≫ (η ⦋1⦌).app (op ⦋0⦌)) id1 ψ1 = _
      rw [hnat1']
      apply SSet.stdSimplex.objEquiv.injective
      rw [Equiv.apply_symm_apply]
      change SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op
        (((η ⦋1⦌).app (op ⦋1⦌) id1) ψ1)) = _
      conv_lhs => rw [← Equiv.symm_apply_apply SSet.stdSimplex.objEquiv (((η ⦋1⦌).app (op ⦋1⦌) id1) ψ1)]
      rw [SSet.stdSimplex.map_objEquiv_symm, Equiv.apply_symm_apply]
      rfl
    have hEq := hL.symm.trans (h1'.trans hR)
    have hEq' := congrArg (fun u ↦ (SSet.stdSimplex.objEquiv u).toOrderHom 0) hEq
    change (1 : Fin 2) = e.toOrderHom 0 at hEq'
    exact hEq'.symm
  have hmono : e.toOrderHom 0 ≤ e.toOrderHom 1 := e.toOrderHom.monotone (Fin.zero_le 1)
  rw [he0, he1] at hmono
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hmono

private theorem not_weakEquivalence_from_isEmpty {E : SSet.{0}}
    (hE : IsEmpty (E.obj (op ⦋0⦌))) :
    letI := kanQuillenModelCategory.{0}
    ¬ WeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from E) := by
  let := kanQuillenModelCategory.{0}
  intro hw
  have hFib : Fibration (SSet.stdSimplex.isTerminalObj₀.from E) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro A B j hj
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    refine ⟨fun {f g} sq ↦ ?_⟩
    have hv : (SSet.horn.{0} (n + 1) i).obj (op ⦋0⦌) := by
      refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i), ?_⟩
      rw [SSet.mem_horn_iff_notMem_range]
      refine ⟨Fin.succAbove i 0, Fin.succAbove_ne i 0, ?_⟩
      rintro ⟨x, hx⟩
      have hx' : i = Fin.succAbove i 0 := hx
      exact (Fin.succAbove_ne i 0) hx'.symm
    exact hE.elim (f.app (op ⦋0⦌) hv)
  have hTF : trivialFibrations SSet.{0} (SSet.stdSimplex.isTerminalObj₀.from E) :=
    (mem_trivialFibrations_iff _).2 ⟨hFib, hw⟩
  have hCof : cofibrations SSet.{0} (initial.to (Δ[0] : SSet.{0})) :=
    (cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)
  have hlift : HasLiftingProperty (initial.to (Δ[0] : SSet.{0}))
      (SSet.stdSimplex.isTerminalObj₀.from E) := hasLiftingProperty_of_wfs _ _ hCof hTF
  let sq : CommSq (initial.to E) (initial.to (Δ[0] : SSet.{0}))
      (SSet.stdSimplex.isTerminalObj₀.from E) (𝟙 Δ[0]) :=
    ⟨initial.hom_ext _ _⟩
  let : sq.HasLift := hlift.sq_hasLift sq
  exact hE.elim (sq.lift.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))

/-- Without Reedy cofibrancy, the geometric realization map `β : |R.diagram| ⟶ |X|` need not be
a weak equivalence. -/
theorem counterexample_not_weakEquivalence_beta :
    letI := kanQuillenModelCategory.{0}
    letI : HasColimitsOfSize.{0, 0} SSet.{0}ᵒᵖ :=
      hasColimitsOfSize_opposite_iff.2 (inferInstance : HasLimitsOfSize.{0, 0} SSet.{0})
    ¬ WeakEquivalence (realizationMap ssetOpTensorCotensor counterexampleReplacement.hom) := by
  let := kanQuillenModelCategory.{0}
  let : HasColimitsOfSize.{0, 0} SSet.{0}ᵒᵖ :=
    hasColimitsOfSize_opposite_iff.2 (inferInstance : HasLimitsOfSize.{0, 0} SSet.{0})
  intro hw
  have hInitObj : IsInitial (op (Δ[0] : SSet.{0})) :=
    SSet.stdSimplex.isTerminalObj₀.op
  have hLeftReal : (realizationFunctor ssetOpTensorCotensor).IsLeftAdjoint :=
    (realizationAdjunction ssetOpTensorCotensor).isLeftAdjoint
  have hInitReal : IsInitial (realization ssetOpTensorCotensor counterexampleReplacement.diagram) :=
    (Functor.isInitialConst SimplexCategoryᵒᵖ hInitObj).isInitialObj
      (realizationFunctor ssetOpTensorCotensor)
  let e : (realization ssetOpTensorCotensor counterexampleReplacement.diagram).unop ≅ Δ[0] :=
    (hInitReal.uniqueUpToIso hInitObj).unop.symm
  have hwUnop : WeakEquivalence
      (realizationMap ssetOpTensorCotensor counterexampleReplacement.hom).unop :=
    (weakEquivalences_op_iff _).1 hw
  have hIsoWeak : WeakEquivalence e.hom := (weakEquivalence_iff _).2 ((weakEquivalences _).of_isIso _)
  have hComp : (realizationMap ssetOpTensorCotensor counterexampleReplacement.hom).unop ≫ e.hom =
      SSet.stdSimplex.isTerminalObj₀.from
        (realization ssetOpTensorCotensor counterexampleCosimplicial.op).unop :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hwTerm : WeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from
      (realization ssetOpTensorCotensor counterexampleCosimplicial.op).unop) := by
    rw [← hComp]
    infer_instance
  exact not_weakEquivalence_from_isEmpty
    (isEmpty_realization_counterexample ssetOpTensorCotensor) hwTerm

/-- Sharp negative witness for HTT Corollary A.2.9.30: in the simplicial model category `SSet.{0}ᵒᵖ`,
for the non-Reedy-cofibrant simplicial object `counterexampleCosimplicial.op`, the canonical
comparison `γ : hocolim X ⟶ L(|X|)` is **not** an isomorphism in the homotopy category. -/
theorem counterexample_not_isIso_gamma :
    letI := kanQuillenModelCategory.{0}
    letI : HasColimitsOfSize.{0, 0} SSet.{0}ᵒᵖ :=
      hasColimitsOfSize_opposite_iff.2 (inferInstance : HasLimitsOfSize.{0, 0} SSet.{0})
    ¬ IsIso (gammaOfReplacement (weakEquivalences SSet.{0}ᵒᵖ).Q
        ssetOpTensorCotensor counterexampleReplacement counterexample_weakEquivalence_alpha) := by
  let := kanQuillenModelCategory.{0}
  let : HasColimitsOfSize.{0, 0} SSet.{0}ᵒᵖ :=
    hasColimitsOfSize_opposite_iff.2 (inferInstance : HasLimitsOfSize.{0, 0} SSet.{0})
  intro hIso
  have hα := counterexample_weakEquivalence_alpha
  have hIsoα : IsIso ((weakEquivalences SSet.{0}ᵒᵖ).Q.map
      (realizationToColimit ssetOpTensorCotensor counterexampleReplacement.diagram)) :=
    Localization.inverts (weakEquivalences SSet.{0}ᵒᵖ).Q (weakEquivalences SSet.{0}ᵒᵖ) _
      (mem_weakEquivalences _)
  have hIsoβ : IsIso ((weakEquivalences SSet.{0}ᵒᵖ).Q.map
      (realizationMap ssetOpTensorCotensor counterexampleReplacement.hom)) := by
    rw [← gammaOfReplacement_fac (weakEquivalences SSet.{0}ᵒᵖ).Q
      ssetOpTensorCotensor counterexampleReplacement hα]
    infer_instance
  exact counterexample_not_weakEquivalence_beta
    ((weakEquivalence_iff_localization_isIso _).2 hIsoβ)


/-- Consequently, `counterexampleCosimplicial.op` is **not** Reedy cofibrant in
`SimplexCategoryᵒᵖ ⥤ SSet.{0}ᵒᵖ` (by contraposition of `isIso_gammaOfReplacement`). -/
theorem counterexample_not_isReedyCofibrant :
    letI := kanQuillenModelCategory.{0}
    letI : HasColimitsOfSize.{0, 0} SSet.{0}ᵒᵖ :=
      hasColimitsOfSize_opposite_iff.2 (inferInstance : HasLimitsOfSize.{0, 0} SSet.{0})
    ¬ IsReedyCofibrant counterexampleCosimplicial.op := by
  let := kanQuillenModelCategory.{0}
  let : HasColimitsOfSize.{0, 0} SSet.{0}ᵒᵖ :=
    hasColimitsOfSize_opposite_iff.2 (inferInstance : HasLimitsOfSize.{0, 0} SSet.{0})
  let : HasLimitsOfSize.{0, 0} SSet.{0}ᵒᵖ :=
    hasLimitsOfSize_opposite_iff.2 (inferInstance : HasColimitsOfSize.{0, 0} SSet.{0})
  intro hReedy
  exact counterexample_not_isIso_gamma
    (isIso_gammaOfReplacement (weakEquivalences SSet.{0}ᵒᵖ).Q ssetOpTensorCotensor
      ssetOpTensorCotensor_isModelCompatible hReedy counterexampleReplacement
      counterexample_weakEquivalence_alpha)

end NegativeWitness


end

end HigherToposTheory.SimplicialHomotopyColimitRealization
