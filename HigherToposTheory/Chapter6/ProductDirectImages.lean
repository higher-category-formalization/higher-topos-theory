module

public import HigherToposTheory.Chapter5.ProductAdjunctions
public import HigherToposTheory.Chapter6.ProductFunctor
public import HigherToposTheory.Chapter6.ProductInfinityTopos
public import HigherToposTheory.Chapter7.ClosedComplementSubtopos

import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.ProductLimits
import HigherToposTheory.Chapter7.ProperGeometricMorphisms
import LeanFormalizations.Quasicategories.CategoricalInverses
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.CoproductHomotopyDimension
import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty

/-!
# Direct image functors on a product of ∞-topoi

Let `X = ∏ Xᵢ` be a small product of ∞-topoi and `jᵢ : Xᵢ ⟶ X` the right adjoint of the projection.
It puts an object of `Xᵢ` in place `i` and final objects in the other places. For an ∞-topos `Y`,
restriction along the `jᵢ` is an equivalence from `Fun_*(X, Y)` to the product of the `Fun_*(Xᵢ, Y)`
(`categoricalEquivalences_directImageRestriction_pi`). This is the universal property of `X` as a
coproduct of the `Xᵢ` in the ∞-category of ∞-topoi and direct image functors.

The inverse sends a family `(gᵢ)` to the functor `x ↦ ∏ gᵢ(xᵢ)`, where the product is taken in `Y`.
The two composites are computed separately, for functors with a parameter space:

- `areHomotopic_productFunctor`: a right adjoint functor `e : X ⟶ Y` is homotopic to
  `x ↦ ∏ e(jᵢ(xᵢ))`. An object `x` is the product of the `jᵢ(xᵢ)`, and `e` preserves this product.
- `areHomotopic_factorInclusion_productFunctor`: if every `gᵢ` preserves final objects, the
  restriction of `x ↦ ∏ gᵢ(xᵢ)` along `jᵢ` is homotopic to `gᵢ`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory.ClosedComplementSubtopos (IsGeometricMorphism functorOfVertex
  geometricMorphisms isGeometricMorphism_comp isLeftExact_comp)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

open SliceClassification

noncomputable section

/-! ### Products in the homotopy category -/

section Bijective

/-- A right adjoint functor of ordinary categories preserves families which exhibit an object as a
product. -/
private theorem bijective_rightAdjoint {A B : Type*} [Category A] [Category B] {L : A ⥤ B}
    {R : B ⥤ A} (adj : L ⊣ R) {ι : Type*} {x : B} {z : ι → B} (w : ∀ i, x ⟶ z i)
    (h : ∀ b, Function.Bijective fun (f : b ⟶ x) (i : ι) ↦ f ≫ w i) (a : A) :
    Function.Bijective fun (f : a ⟶ R.obj x) (i : ι) ↦ f ≫ R.map (w i) := by
  have h' := (Function.Bijective.piMap fun i ↦ (adj.homEquiv a (z i)).bijective).comp
    ((h (L.obj a)).comp (adj.homEquiv a x).symm.bijective)
  refine Eq.mpr (congrArg Function.Bijective (funext fun f ↦ funext fun i ↦ ?_)) h'
  refine Eq.symm ((adj.homEquiv_naturality_right _ _).trans ?_)
  rw [Equiv.apply_symm_apply]

/-- Precomposition with the unit of an adjunction is a bijection in the homotopy category. -/
private theorem bijective_unit {A X : SSet.{u}} [A.Quasicategory] [X.Quasicategory] {l : A ⟶ X}
    {r : X ⟶ A} (η : AdjunctionUnitTransformation l r) (hη : η.IsUnit) (a : A _⦋0⦌) (x : X _⦋0⦌) :
    Function.Bijective
      fun g : HomotopyCategory.mk (l.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk x ↦
        (homMk (homEdge η a) ≫ (mapHomotopyCategory r).map g :
          HomotopyCategory.mk a ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) x)) := by
  refine Eq.mpr (congrArg Function.Bijective (funext fun g ↦ ?_))
    ((ordinaryAdjunction η hη).homEquiv (HomotopyCategory.mk a) (HomotopyCategory.mk x)).bijective
  exact (congrArg (· ≫ _) (ordinaryAdjunction_unit_app η hη a).symm).trans
    (Adjunction.homEquiv_unit ..).symm

variable {ι : Type u} {X : ι → SSet.{u}}

/-- An object `x` of a product `∏ X i` is, in the homotopy category, the product of the objects
which have the component of `x` in place `i` and final objects elsewhere. -/
private theorem bijective_comp_units [(∏ᶜ X).Quasicategory]
    (hX : ∀ i, (X i).Quasicategory) {t : ∀ j, X j _⦋0⦌}
    (η : ∀ i, AdjunctionUnitTransformation (Pi.π X i) (factorInclusion t i))
    (hη : ∀ i, (η i).IsUnit)
    (h x : (∏ᶜ X) _⦋0⦌) : Function.Bijective
      fun (f : HomotopyCategory.mk h ⟶ HomotopyCategory.mk x) (i : ι) ↦
        (f ≫ homMk (homEdge (η i) x) : HomotopyCategory.mk h ⟶
          HomotopyCategory.mk ((Pi.π X i ≫ factorInclusion t i).app (op ⦋0⦌) x)) := by
  have h' := (Function.Bijective.piMap fun i ↦
    bijective_unit (η i) (hη i) h ((Pi.π X i).app (op ⦋0⦌) x)).comp
      (pi_homotopyCategory_bijective hX h x)
  refine Eq.mpr (congrArg Function.Bijective (funext fun f ↦ funext fun i ↦ ?_)) h'
  obtain ⟨e, rfl⟩ := exists_homMk_eq f
  exact homEdge_naturality (η i) e

/-- The Yoneda lemma: composition with an isomorphism is characterized by bijectivity. -/
private theorem isIso_of_bijective {C : SSet.{u}} {x y : C _⦋0⦌}
    (c : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
    (h : ∀ a : C _⦋0⦌, Function.Bijective
      fun f : HomotopyCategory.mk a ⟶ HomotopyCategory.mk x ↦ f ≫ c) : IsIso c := by
  obtain ⟨s, hs⟩ := (h y).2 (𝟙 _)
  refine ⟨s, (h x).1 ?_, hs⟩
  change (c ≫ s) ≫ c = 𝟙 _ ≫ c
  rw [Category.assoc, show s ≫ c = 𝟙 _ from hs, Category.comp_id, Category.id_comp]

private theorem bijective_congr_edges {C : SSet.{u}} {κ : Type*} {P P' : C _⦋0⦌} {Q Q' : κ → C _⦋0⦌}
    (a : ∀ i, Edge P (Q i)) (a' : ∀ i, Edge P' (Q' i)) (ha : ∀ i, (a i).edge = (a' i).edge)
    (hP : P = P') (y : C _⦋0⦌) (h : Function.Bijective
      fun (g : HomotopyCategory.mk y ⟶ HomotopyCategory.mk P') (i : κ) ↦ g ≫ homMk (a' i)) :
    Function.Bijective
      fun (g : HomotopyCategory.mk y ⟶ HomotopyCategory.mk P) (i : κ) ↦ g ≫ homMk (a i) := by
  subst hP
  obtain rfl : Q = Q' := funext fun i ↦
    (a i).tgt_eq.symm.trans ((congrArg (C.δ 0) (ha i)).trans (a' i).tgt_eq)
  obtain rfl : a = a' := funext fun i ↦ Edge.ext (ha i)
  exact h

end Bijective

/-! ### Transformations with a parameter -/

private theorem _root_.SSet.const_app_zero {A K : SSet.{u}} (k : K _⦋0⦌) (a : A _⦋0⦌) :
    (SSet.const (X := A) k).app (op ⦋0⦌) a = k := by
  simp

section Parameter

variable {A K Y : SSet.{u}}

/-- The functor `A ⟶ Y` at a vertex `k` of the parameter space of `e : A ⊗ K ⟶ Y`. -/
abbrev parameterFunctor (e : A ⊗ K ⟶ Y) (k : K _⦋0⦌) : A ⟶ Y :=
  lift (𝟙 A) (SSet.const k) ≫ e

/-- A transformation `f ⟶ g` between functors `A ⟶ A` gives a transformation of functors with
parameters. -/
private def parameterHomotopy {f g : A ⟶ A} (H : SSet.Homotopy f g) (e : A ⊗ K ⟶ Y) :
    SSet.Homotopy ((f ▷ K) ≫ e) ((g ▷ K) ≫ e) :=
  homotopyPostcomp e
    { h := lift ((fst A K ▷ (Δ[1] : SSet.{u})) ≫ H.h) (fst _ _ ≫ snd A K)
      h₀ := by
        change SSet.ι₀ ≫ _ = f ▷ K
        have h := H.h₀
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.ι₀_comp_assoc, h]
          simp
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
          simp
      h₁ := by
        change SSet.ι₁ ≫ _ = g ▷ K
        have h := H.h₁
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.ι₁_comp_assoc, h]
          simp
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
          simp
      rel := ((SSet.Subcomplex.isInitialBot (X := A ⊗ K)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }

private theorem parameterHomotopy_homEdge {f g : A ⟶ A} (H : SSet.Homotopy f g) (e : A ⊗ K ⟶ Y)
    (z : (A ⊗ K : SSet.{u}) _⦋0⦌) : (homEdge (parameterHomotopy H e) z).edge =
      ((homEdge H z.1).map (parameterFunctor e z.2)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  refine (homEdge_yoneda _ _).trans ?_
  have h : SSet.yonedaEquiv.symm (homEdge H z.1).edge ≫ parameterFunctor e z.2 =
      (lift (SSet.const z.1) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h) ≫ parameterFunctor e z.2 :=
    congrArg (· ≫ parameterFunctor e z.2) (homEdge_yoneda H z.1)
  refine Eq.trans ?_ (h.symm.trans (SSet.yonedaEquiv_symm_comp _ _))
  change lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u})) ≫
    lift ((fst A K ▷ (Δ[1] : SSet.{u})) ≫ H.h) (fst _ _ ≫ snd A K) ≫ e = _
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ e) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
    rw [← Category.assoc]
    refine congrArg (· ≫ H.h) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp [SSet.const_comp]
      rfl
    · simp
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const]
    simp [SSet.const_comp]
    rfl

end Parameter

/-! ### Reconstruction of a right adjoint functor on a product -/

section Product

variable {ι : Type u} {X : ι → SSet.{u}} {Y K : SSet.{u}} [Y.Quasicategory]

/-- **A right adjoint functor on a product is determined by its restrictions to the factors.** -/
theorem areHomotopic_productFunctor (hX : ∀ i, (X i).Quasicategory) {t : ∀ j, X j _⦋0⦌}
    (ht : ∀ j, IsFinal (X j) (t j)) {m : (∏ᶜ fun _ : ι ↦ Y) ⟶ Y}
    (hm : IsQuasicategoryLeftAdjoint (Pi.lift fun _ : ι ↦ 𝟙 Y) m) (e : (∏ᶜ X) ⊗ K ⟶ Y)
    (he : ∀ k, ∃ l, IsQuasicategoryLeftAdjoint l (parameterFunctor e k)) :
    AreHomotopic e
      ((Pi.lift fun i ↦ ((Pi.π X i ≫ factorInclusion t i) ▷ K) ≫ e) ≫ m) := by
  have := quasicategory_pi_of_factors hX
  choose η hη using fun i ↦ (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
    (isQuasicategoryLeftAdjoint_π hX ht i)
  obtain ⟨ε, hbij, hγ⟩ := exists_productTransformations hm
  let b : (∏ᶜ X) ⊗ K ⟶ ∏ᶜ fun _ : ι ↦ Y :=
    Pi.lift fun i ↦ ((Pi.π X i ≫ factorInclusion t i) ▷ K) ≫ e
  have hid : ((𝟙 (∏ᶜ X)) ▷ K) ≫ e = e := by rw [id_whiskerRight, Category.id_comp]
  have hb (i : ι) : ((Pi.π X i ≫ factorInclusion t i) ▷ K) ≫ e = b ≫ Pi.π (fun _ : ι ↦ Y) i :=
    (Pi.lift_comp_π (fun i ↦ ((Pi.π X i ≫ factorInclusion t i) ▷ K) ≫ e) i).symm
  let β (i : ι) : SSet.Homotopy e (b ≫ Pi.π (fun _ : ι ↦ Y) i) :=
    homotopyOfEq (parameterHomotopy (η i) e) hid (hb i)
  obtain ⟨γ, h⟩ := hγ e b β
  refine areHomotopic_of_homotopy γ fun z ↦ isIso_of_bijective _ fun y ↦ ?_
  refine (Function.Bijective.of_comp_iff' (hbij y (b.app (op ⦋0⦌) z)) _).1 ?_
  obtain ⟨l, hl⟩ := he z.2
  obtain ⟨θ, hθ⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hl
  have h' := bijective_rightAdjoint (ordinaryAdjunction θ hθ)
    (fun i ↦ homMk (homEdge (η i) z.1))
    (fun h ↦ bijective_comp_units hX η hη (HomotopyCategory.objEquiv h) z.1)
    (HomotopyCategory.mk y)
  have h'' := bijective_congr_edges (fun i ↦ homEdge (β i) z)
    (fun i ↦ (homEdge (η i) z.1).map (parameterFunctor e z.2))
    (fun i ↦ (homotopyOfEq_homEdge _ _ _ z).trans (parameterHomotopy_homEdge (η i) e z))
    (congrArg (fun k ↦ e.app (op ⦋0⦌) (z.1, k)) (SSet.const_app_zero z.2 z.1)).symm y h'
  refine Eq.mpr (congrArg Function.Bijective (funext fun g ↦ funext fun i ↦ ?_)) h''
  exact (Category.assoc _ _ _).trans (congrArg (g ≫ ·) (h z i))

/-- **A family of functors on the factors is recovered from the functor on the product.** -/
theorem areHomotopic_factorInclusion_productFunctor {t : ∀ j, X j _⦋0⦌} {m : (∏ᶜ fun _ : ι ↦ Y) ⟶ Y}
    (hm : IsQuasicategoryLeftAdjoint (Pi.lift fun _ : ι ↦ 𝟙 Y) m) (e : ∀ i, X i ⊗ K ⟶ Y)
    (he : ∀ i k, IsFinal Y ((parameterFunctor (e i) k).app (op ⦋0⦌) (t i))) (i : ι) :
    AreHomotopic ((factorInclusion t i ▷ K) ≫
      (Pi.lift fun j ↦ (Pi.π X j ▷ K) ≫ e j) ≫ m) (e i) := by
  classical
  obtain ⟨ε, hbij, -⟩ := exists_productTransformations hm
  let c : X i ⊗ K ⟶ ∏ᶜ fun _ : ι ↦ Y :=
    (factorInclusion t i ▷ K) ≫ Pi.lift fun j ↦ (Pi.π X j ▷ K) ≫ e j
  have hc (j : ι) : c ≫ Pi.π (fun _ : ι ↦ Y) j =
      ((factorInclusion t i ≫ Pi.π X j) ▷ K) ≫ e j := by
    rw [Category.assoc, Pi.lift_comp_π, ← Category.assoc, ← comp_whiskerRight]
  have hci : c ≫ Pi.π (fun _ : ι ↦ Y) i = e i := by
    rw [hc, factorInclusion_π_self, id_whiskerRight, Category.id_comp]
  rw [← Category.assoc]
  refine Eq.mpr (congrArg (AreHomotopic (c ≫ m)) hci.symm) ?_
  refine areHomotopic_of_homotopy (homotopyPrecomp c (ε i)) fun z ↦ ?_
  rw [homEdge_homotopyPrecomp]
  refine isIso_of_bijective _ fun y ↦ ?_
  have hT (j : ι) (hj : i ≠ j) : Limits.IsTerminal (HomotopyCategory.mk
      ((Pi.π (fun _ : ι ↦ Y) j).app (op ⦋0⦌) (c.app (op ⦋0⦌) z))) := by
    refine (((SimplicialMap.isHFinal_iff_isFinal _).2 ?_).isTerminal_homotopyCategory).some
    have h₁ := ConcreteCategory.congr_hom (congr_app (hc j) (op ⦋0⦌)) z
    have h₂ := ConcreteCategory.congr_hom (congr_app (factorInclusion_π_of_ne t hj) (op ⦋0⦌)) z.1
    have h₃ : (Pi.π (fun _ : ι ↦ Y) j).app (op ⦋0⦌) (c.app (op ⦋0⦌) z) =
        (parameterFunctor (e j) z.2).app (op ⦋0⦌) (t j) :=
      h₁.trans (congrArg₂ (fun x k ↦ (e j).app (op ⦋0⦌) (x, k))
        (h₂.trans (SSet.const_app_zero (t j) z.1)) (SSet.const_app_zero z.2 (t j)).symm)
    exact h₃ ▸ he j z.2
  constructor
  · intro f g h
    refine (hbij y (c.app (op ⦋0⦌) z)).1 (funext fun j ↦ ?_)
    by_cases hj : i = j
    · subst hj
      exact h
    · exact (hT j hj).hom_ext _ _
  · intro f
    obtain ⟨g, hg⟩ := (hbij y (c.app (op ⦋0⦌) z)).2 fun j ↦
      if hj : i = j then (by subst hj; exact f) else (hT j hj).from _
    refine ⟨g, (congrFun hg i).trans ?_⟩
    simp

end Product

/-! ### Direct image functors on a product of ∞-topoi -/

section DirectImages

variable {A K Y : SSet.{u}}

/-- The functor at a vertex `k` of a family of functors. -/
private theorem functorOfVertex_app (c : K ⟶ (ihom A).obj Y) (k : K _⦋0⦌) :
    functorOfVertex (c.app (op ⦋0⦌) k) = parameterFunctor (uncurry c) k := by
  have h : SSet.yonedaEquiv.symm (c.app (op ⦋0⦌) k) = SSet.yonedaEquiv.symm k ≫ c :=
    (SSet.yonedaEquiv_symm_comp k c).symm
  change lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫ uncurry _ = _
  rw [h, uncurry_natural_left, ← Category.assoc]
  refine congrArg (· ≫ uncurry c) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc]
    ext n x
    simp

private theorem whiskerRight_parameterFunctor {X A : SSet.{u}} (j : X ⟶ A) (e : A ⊗ K ⟶ Y)
    (k : K _⦋0⦌) : parameterFunctor ((j ▷ K) ≫ e) k = j ≫ parameterFunctor e k := by
  change lift (𝟙 X) (SSet.const k) ≫ (j ▷ K) ≫ e = j ≫ lift (𝟙 A) (SSet.const k) ≫ e
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ e) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp
  · simp [SSet.comp_const]

/-- Composition with a direct image functor `j : X ⟶ A`, as a functor
`Fun_*(A, Y) ⟶ Fun_*(X, Y)`. -/
@[expose] def directImageRestriction {X A : SSet.{u}} {j : X ⟶ A} (hj : IsGeometricMorphism j)
    (Y : SSet.{u}) : (geometricMorphisms A Y : SSet.{u}) ⟶ (geometricMorphisms X Y : SSet.{u}) :=
  Subcomplex.lift ((geometricMorphisms A Y).ι ≫ (pre j).app Y)
    (range_le_fullSubcategory_of_vertices _ _ fun g ↦ by
      change IsGeometricMorphism (functorOfVertex
        (((geometricMorphisms A Y).ι ≫ (pre j).app Y).app (op ⦋0⦌) g))
      have h : functorOfVertex (((geometricMorphisms A Y).ι ≫ (pre j).app Y).app (op ⦋0⦌) g) =
          j ≫ functorOfVertex g.1 := by
        rw [functorOfVertex_app, uncurry_pre_app, whiskerRight_parameterFunctor]
        exact congrArg (j ≫ ·) (functorOfVertex_app (geometricMorphisms A Y).ι g).symm
      rw [h]
      exact isGeometricMorphism_comp hj ((mem_fullSubcategory_obj_zero _ _).1 g.2))

theorem directImageRestriction_ι {X A : SSet.{u}} {j : X ⟶ A} (hj : IsGeometricMorphism j)
    (Y : SSet.{u}) : directImageRestriction hj Y ≫ (geometricMorphisms X Y).ι =
      (geometricMorphisms A Y).ι ≫ (pre j).app Y :=
  Subcomplex.lift_ι _ _

private theorem areHomotopic_geometricMorphisms [Y.Quasicategory]
    {f g : K ⟶ (geometricMorphisms A Y : SSet.{u})}
    (h : AreHomotopic (uncurry (f ≫ (geometricMorphisms A Y).ι))
      (uncurry (g ≫ (geometricMorphisms A Y).ι))) : AreHomotopic f g := by
  have : ((ihom A).obj Y).Quasicategory := functorSimplicialSet_quasicategory A Y
  refine areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ ?_
  rw [areHomotopic_iff_areLeftHomotopic] at h ⊢
  have h' := (areLeftHomotopic_curry_iff _ _).2 h
  rwa [curry_uncurry, curry_uncurry] at h'

/-- Functors with parameters to a product, composed with a functor out of the product. -/
private theorem parameterFunctor_lift {ι : Type u} {D : ι → SSet.{u}} {Z : SSet.{u}}
    (e : ∀ i, A ⊗ K ⟶ D i) (m : ∏ᶜ D ⟶ Z) (k : K _⦋0⦌) :
    parameterFunctor (Pi.lift e ≫ m) k = Pi.lift (fun i ↦ parameterFunctor (e i) k) ≫ m := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) (Pi.hom_ext _ _ fun i ↦ ?_))
  rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]

end DirectImages

section Topoi

variable {ι : Type (u + 1)} [Small.{u} ι] {X : ι → SSet.{u + 1}} {Y : SSet.{u + 1}}

/-- **Direct images out of a product of ∞-topoi.** A direct image functor `∏ X i ⟶ Y` is the same as
a family of direct image functors `X i ⟶ Y`: restriction along the right adjoints
`X i ⟶ ∏ X i` of the projections is an equivalence `Fun_*(∏ X i, Y) ⟶ ∏ Fun_*(X i, Y)`. -/
theorem categoricalEquivalences_directImageRestriction_pi
    (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i)) (hY : IsInfinityTopos.{u, u + 1} Y)
    {t : ∀ j, X j _⦋0⦌} (ht : ∀ j, IsFinal (X j) (t j))
    (hj : ∀ i, IsGeometricMorphism (factorInclusion t i)) :
    categoricalEquivalences (Pi.lift fun i ↦ directImageRestriction (hj i) Y) := by
  have hXq (i : ι) := (hX i).quasicategory_carrier
  have := hY.quasicategory_carrier
  have hq (Z : SSet.{u + 1}) : (geometricMorphisms Z Y : SSet.{u + 1}).Quasicategory := by
    have : ((ihom Z).obj Y).Quasicategory := functorSimplicialSet_quasicategory Z Y
    exact inferInstanceAs (fullSubcategory _ _ : SSet.{u + 1}).Quasicategory
  have := hq (∏ᶜ X)
  have := quasicategory_pi_of_factors fun i ↦ hq (X i)
  -- the right adjoint of the diagonal
  obtain ⟨m, hm⟩ : ∃ m, IsQuasicategoryLeftAdjoint (Pi.lift fun _ : ι ↦ 𝟙 Y) m := by
    obtain ⟨ψ, hψ⟩ := exists_geometricMorphism_pi (fun _ : ι ↦ hY) hY fun _ ↦
      ProperGeometricMorphisms.identityGeometricMorphism hY
    refine ⟨ψ.pushforward, ?_⟩
    have h : ψ.inverseImage = Pi.lift fun _ : ι ↦ 𝟙 Y :=
      Pi.hom_ext _ _ fun i ↦ (hψ i).trans (Pi.lift_comp_π (fun _ : ι ↦ 𝟙 Y) i).symm
    exact h ▸ ψ.adjunction
  let P : SSet.{u + 1} := (geometricMorphisms (∏ᶜ X) Y : SSet.{u + 1})
  let Q (i : ι) : SSet.{u + 1} := (geometricMorphisms (X i) Y : SSet.{u + 1})
  let T : P ⟶ ∏ᶜ Q := Pi.lift fun i ↦ directImageRestriction (hj i) Y
  have hT (i : ι) : T ≫ Pi.π Q i = directImageRestriction (hj i) Y := Pi.lift_comp_π _ _
  -- evaluation of a family of functors, and the resulting functor on the product
  let e (i : ι) : X i ⊗ ∏ᶜ Q ⟶ Y := uncurry (Pi.π Q i ≫ (geometricMorphisms (X i) Y).ι)
  have he (i : ι) (k : (∏ᶜ Q) _⦋0⦌) : IsGeometricMorphism (parameterFunctor (e i) k) := by
    rw [← functorOfVertex_app]
    exact (mem_fullSubcategory_obj_zero _ _).1 ((Pi.π Q i).app (op ⦋0⦌) k).2
  let r : (∏ᶜ X) ⊗ ∏ᶜ Q ⟶ Y := (Pi.lift fun i ↦ (Pi.π X i ▷ ∏ᶜ Q) ≫ e i) ≫ m
  have hr (k : (∏ᶜ Q) _⦋0⦌) : IsGeometricMorphism (parameterFunctor r k) := by
    rw [parameterFunctor_lift]
    choose l hl hl' using fun i ↦ he i k
    have h : (Pi.lift fun i ↦ parameterFunctor ((Pi.π X i ▷ ∏ᶜ Q) ≫ e i) k) =
        Limits.Pi.map fun i ↦ parameterFunctor (e i) k := Pi.hom_ext _ _ fun i ↦ by
      rw [Pi.lift_comp_π, Pi.map_π, whiskerRight_parameterFunctor]
    rw [h]
    refine ⟨(Pi.lift fun _ : ι ↦ 𝟙 Y) ≫ Limits.Pi.map l,
      isQuasicategoryLeftAdjoint_comp _ _ _ _ hm (isQuasicategoryLeftAdjoint_piMap hl), ?_⟩
    refine (isLeftExact_pi_iff hXq (IsInfinityTopos.admitsFiniteColimits_op hY) _).2 fun i ↦ ?_
    rw [Category.assoc, Pi.map_π, ← Category.assoc, Pi.lift_comp_π, Category.id_comp]
    exact hl' i
  let R : ∏ᶜ Q ⟶ P := Subcomplex.lift (curry r)
    (range_le_fullSubcategory_of_vertices _ _ fun k ↦ by
      change IsGeometricMorphism (functorOfVertex ((curry r).app (op ⦋0⦌) k))
      rw [functorOfVertex_app, uncurry_curry]
      exact hr k)
  have hR : R ≫ (geometricMorphisms (∏ᶜ X) Y).ι = curry r := Subcomplex.lift_ι _ _
  refine (categoricalEquivalences_iff_exists_inverse T).2
    ⟨R, ?_, ?_⟩
  · rw [← areHomotopic_iff_functionSpaceIsoClass_eq]
    refine AreHomotopic.symm (areHomotopic_geometricMorphisms ?_)
    have h := areHomotopic_productFunctor hXq ht hm (uncurry (geometricMorphisms (∏ᶜ X) Y).ι)
      fun k ↦ by
        rw [← functorOfVertex_app]
        obtain ⟨l, hl, -⟩ := (mem_fullSubcategory_obj_zero _ _).1 k.2
        exact ⟨l, hl⟩
    rw [Category.id_comp, Category.assoc, hR, uncurry_natural_left, uncurry_curry]
    refine Eq.mpr (congrArg (AreHomotopic _) ?_) h
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) (Pi.hom_ext _ _ fun i ↦ ?_))
    rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, whisker_exchange_assoc,
      ← uncurry_natural_left, ← Category.assoc T, hT, directImageRestriction_ι, uncurry_pre_app,
      comp_whiskerRight, Category.assoc]
  · rw [← areHomotopic_iff_functionSpaceIsoClass_eq]
    refine (areHomotopic_pi_iff fun i ↦ hq (X i)).2 fun i ↦ areHomotopic_geometricMorphisms ?_
    have h := areHomotopic_factorInclusion_productFunctor (t := t) hm e (fun i k ↦ by
      obtain ⟨l, hl, -⟩ := he i k
      exact hl.isFinal_map (ht i)) i
    have h₁ : ((R ≫ T) ≫ Pi.π Q i) ≫ (geometricMorphisms (X i) Y).ι =
        curry r ≫ (pre (factorInclusion t i)).app Y := by
      rw [Category.assoc R, hT, Category.assoc, directImageRestriction_ι, ← Category.assoc, hR]
    refine Eq.mpr (congrArg₂ AreHomotopic ((congrArg uncurry h₁).trans ?_)
      (congrArg (fun f ↦ uncurry (f ≫ (geometricMorphisms (X i) Y).ι))
        (Category.id_comp (Pi.π Q i)))) h
    rw [uncurry_pre_app, uncurry_curry]

end Topoi

end

end HigherToposTheory
