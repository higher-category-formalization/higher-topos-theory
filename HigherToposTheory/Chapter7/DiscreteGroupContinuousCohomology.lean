module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# Continuous and ordinary cohomology of discrete groups

For the finite cyclic group calculations needed in HTT Warning 7.2.2.31
(April 2017, printed p. 736 / PDF p. 754), compare Mathlib's invariant
homogeneous continuous cochain complex of a discrete group with its ordinary
inhomogeneous group cochain complex. The change of variables is given by
successive partial products and consecutive quotients. The comparison uses
the actual differentials and gives an isomorphism of the underlying
cohomology modules.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopRep ContRepresentation BigOperators

universe u

namespace HigherToposTheory.DiscreteGroupContinuousCohomology

variable {R G : Type u} [CommRing R] [TopologicalSpace R] [Group G]
  [TopologicalSpace G] [DiscreteTopology G]

/-- Evaluate the iterated continuous-map object on a tuple of group elements. -/
def resolutionEval (A : TopRep.{u} R G) :
    (n : ℕ) → A.resolutionX n → (Fin n → G) → A
  | 0, a, _ => a
  | n + 1, a, x => resolutionEval A n (a (x 0)) (Fin.tail x)

/-- Since the group is discrete, an arbitrary tuple function curries to an
actual iterated continuous map. -/
def resolutionCurry (A : TopRep.{u} R G) :
    (n : ℕ) → ((Fin n → G) → A) → A.resolutionX n
  | 0, F => F Fin.elim0
  | n + 1, F => ⟨fun g ↦ resolutionCurry A n (fun x ↦ F (Fin.cons g x)),
      continuous_of_discreteTopology⟩

/-- Evaluation determines the actual iterated continuous map. -/
theorem resolutionEval_injective (A : TopRep.{u} R G) (n : ℕ) :
    Function.Injective (resolutionEval A n) := by
  induction n with
  | zero => intro a b h; exact congrFun h Fin.elim0
  | succ n ih =>
    intro a b h
    apply ContinuousMap.ext
    intro g
    apply ih
    funext x
    exact congrFun h (Fin.cons g x)

/-- Evaluation of a curried tuple function recovers that function. -/
@[simp]
theorem resolutionEval_curry (A : TopRep.{u} R G) (n : ℕ) (F : (Fin n → G) → A)
    (x : Fin n → G) : resolutionEval A n (resolutionCurry A n F) x = F x := by
  induction n with
  | zero => exact congrArg F (funext fun i ↦ Fin.elim0 i)
  | succ n ih =>
    change resolutionEval A n (resolutionCurry A n fun y ↦ F (Fin.cons (x 0) y)) (Fin.tail x) = F x
    rw [ih, Fin.cons_self_tail]

/-- Evaluation is linear in the iterated continuous cochain. -/
def resolutionTupleEquiv (A : TopRep.{u} R G) (n : ℕ) :
    A.resolutionX n ≃ₗ[R] ((Fin n → G) → A) where
  toFun := resolutionEval A n
  invFun := resolutionCurry A n
  left_inv σ := resolutionEval_injective A n (funext fun x ↦ resolutionEval_curry A n _ x)
  right_inv F := funext fun x ↦ resolutionEval_curry A n F x
  map_add' a b := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext x
      change resolutionEval A n (a (x 0) + b (x 0)) (Fin.tail x) =
        resolutionEval A n (a (x 0)) (Fin.tail x) + resolutionEval A n (b (x 0)) (Fin.tail x)
      exact congrFun (ih _ _) _
  map_smul' r a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext x
      change resolutionEval A n (r • a (x 0)) (Fin.tail x) =
        r • resolutionEval A n (a (x 0)) (Fin.tail x)
      exact congrFun (ih _) _

/-- Evaluation of the actual coinduced group action acts by simultaneous inverse
translation, followed by the original coefficient action. -/
theorem resolutionEval_action (A : TopRep.{u} R G) (n : ℕ) (σ : A.resolutionX n)
    (g : G) (x : Fin n → G) :
    resolutionEval A n ((A.resolutionX n).ρ g σ) x =
      A.ρ g (resolutionEval A n σ (fun i ↦ g⁻¹ * x i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change resolutionEval A n ((A.resolutionX n).ρ g (σ (g⁻¹ * x 0))) (Fin.tail x) = _
    rw [ih]
    rfl

/-- The actual differential at resolution degree `n` evaluates as the alternating
sum of all functions obtained by deleting one entry of the tuple. -/
theorem resolutionEval_d (A : TopRep.{u} R G) (n : ℕ) (σ : A.resolutionX n)
    (x : Fin (n + 1) → G) :
    resolutionEval A (n + 1) ((A.d n).hom σ) x =
      ∑ i : Fin (n + 1), (-1 : R) ^ i.val • resolutionEval A n σ (fun j ↦ x (i.succAbove j)) := by
  induction n with
  | zero => simp [resolutionEval, TopRep.d_zero]
  | succ n ih =>
    have he : resolutionEval A (n + 2) ((A.d (n + 1)).hom σ) x =
        resolutionEval A (n + 1) σ (Fin.tail x) -
          resolutionEval A (n + 1) ((A.d n).hom (σ (x 0))) (Fin.tail x) := by
      rw [TopRep.d_succ]
      change resolutionEval A (n + 1) (σ - (A.d n).hom (σ (x 0))) (Fin.tail x) = _
      exact congrFun ((resolutionTupleEquiv A (n + 1)).map_sub σ ((A.d n).hom (σ (x 0)))) _
    rw [he, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    have hh (i : Fin (n + 1)) :
        resolutionEval A (n + 1) σ (fun j ↦ x (i.succ.succAbove j)) =
          resolutionEval A n (σ (x 0)) (fun j ↦ Fin.tail x (i.succAbove j)) := by
      change resolutionEval A n (σ (x (i.succ.succAbove 0)))
          (fun j ↦ x (i.succ.succAbove j.succ)) = _
      simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.tail]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.zero_succAbove, Fin.val_succ, pow_succ,
      mul_neg_one, neg_smul, hh, Finset.sum_neg_distrib, sub_eq_add_neg, Fin.tail]
    rfl

/-- Diagonal invariance gives ordinary equivariance of evaluation of a homogeneous cochain. -/
theorem homogeneousEval_translate (A : TopRep.{u} R G) (n : ℕ)
    (σ : A.homogeneousCochains.X n) (g : G) (x : Fin (n + 1) → G) :
    resolutionEval A (n + 1) σ.val (fun i ↦ g * x i) =
      A.ρ g (resolutionEval A (n + 1) σ.val x) := by
  have h := resolutionEval_action A (n + 1) σ.val g (fun i ↦ g * x i)
  rw [σ.property g] at h
  simpa only [inv_mul_cancel_left] using h

/-- Convert an inhomogeneous function into the actual invariant homogeneous continuous
cochain by taking consecutive quotients and translating by the first coordinate. -/
def homogeneousCochainOfFunction (A : TopRep.{u} R G) (n : ℕ) (F : (Fin n → G) → A) :
    A.homogeneousCochains.X n :=
  ⟨resolutionCurry A (n + 1) (fun x ↦ A.ρ (x 0) (F (fun i ↦ (x i.castSucc)⁻¹ * x i.succ))), by
    intro g
    apply resolutionEval_injective A (n + 1)
    funext x
    rw [resolutionEval_action, resolutionEval_curry, resolutionEval_curry]
    rw [ContRepresentation.apply_apply, mul_inv_cancel_left]
    congr 2
    funext i
    simp [mul_inv_rev, mul_assoc]⟩

/-- Evaluation on partial products gives a genuine linear equivalence between the
actual invariant homogeneous cochains and inhomogeneous tuple functions. -/
def inhomogeneousCochainEquiv (A : TopRep.{u} R G) (n : ℕ) :
    A.homogeneousCochains.X n ≃ₗ[R] ((Fin n → G) → A) where
  toFun σ x := resolutionEval A (n + 1) σ.val (Fin.partialProd x)
  invFun := homogeneousCochainOfFunction A n
  left_inv σ := by
    apply Subtype.ext
    apply resolutionEval_injective A (n + 1)
    funext x
    change resolutionEval A (n + 1) (resolutionCurry A (n + 1) (fun y ↦ A.ρ (y 0)
        (resolutionEval A (n + 1) σ.val (Fin.partialProd (fun i ↦ (y i.castSucc)⁻¹ * y i.succ))))) x = _
    rw [resolutionEval_curry]
    have h := homogeneousEval_translate A n σ (x 0) (Fin.partialProd (fun i ↦ (x i.castSucc)⁻¹ * x i.succ))
    change resolutionEval A (n + 1) σ.val
      (x 0 • Fin.partialProd (fun i ↦ (x i.castSucc)⁻¹ * x i.succ)) = _ at h
    rw [Fin.partialProd_left_inv] at h
    exact h.symm
  right_inv F := by
    funext x
    change resolutionEval A (n + 1) (resolutionCurry A (n + 1) (fun y ↦
      A.ρ (y 0) (F (fun i ↦ (y i.castSucc)⁻¹ * y i.succ)))) (Fin.partialProd x) = _
    rw [resolutionEval_curry]
    simp only [Fin.partialProd_zero, Fin.partialProd_right_inv, map_one]
    rfl
  map_add' σ τ := funext fun x ↦
    congrFun ((resolutionTupleEquiv A (n + 1)).map_add σ.val τ.val) (Fin.partialProd x)
  map_smul' r σ := funext fun x ↦
    congrFun ((resolutionTupleEquiv A (n + 1)).map_smul r σ.val) (Fin.partialProd x)

/-- The actual ordinary representation underlying a continuous representation. -/
abbrev ordinaryRep (A : TopRep.{u} R G) : Rep.{u} R G := Rep.of A.ρ.toRepresentation

/-- The comparison intertwines the genuine homogeneous and Mathlib inhomogeneous differentials. -/
theorem inhomogeneousCochainEquiv_d (A : TopRep.{u} R G) (n : ℕ)
    (σ : A.homogeneousCochains.X n) :
    inhomogeneousCochainEquiv A (n + 1) ((A.homogeneousCochains.d n (n + 1)) σ) =
      (groupCohomology.inhomogeneousCochains (ordinaryRep A)).d n (n + 1)
        (inhomogeneousCochainEquiv A n σ) := by
  funext g
  rw [groupCohomology.inhomogeneousCochains.d_def]
  change resolutionEval A (n + 2) ((A.homogeneousCochains.d n (n + 1)).hom σ).val (Fin.partialProd g) =
    A.ρ (g 0) (resolutionEval A (n + 1) σ.val (Fin.partialProd (Fin.tail g))) +
      ∑ j : Fin (n + 1), (-1 : R) ^ (j.val + 1) •
        resolutionEval A (n + 1) σ.val (Fin.partialProd (Fin.contractNth j (· * ·) g))
  rw [homogeneousCochains.d_apply, resolutionEval_d, Fin.sum_univ_succ]
  have hfirst : (fun i ↦ Fin.partialProd g i.succ) =
      fun i ↦ g 0 * Fin.partialProd (Fin.tail g) i := funext fun i ↦ Fin.partialProd_succ' g i
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.zero_succAbove, Fin.val_succ, hfirst,
    homogeneousEval_translate]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Fin.partialProd_contractNth]
  rfl

/-- The homogeneous continuous complex with the topologies forgotten. -/
abbrev underlyingHomogeneousCochains (A : TopRep.{u} R G) : CochainComplex (ModuleCat.{u} R) ℕ :=
  ((forget₂ (TopModuleCat.{u} R) (ModuleCat.{u} R)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj A.homogeneousCochains

/-- The actual continuous homogeneous and ordinary inhomogeneous complexes are
isomorphic after forgetting the coefficient topologies. -/
def continuousOrdinaryCochainsIso (A : TopRep.{u} R G) :
    underlyingHomogeneousCochains A ≅ groupCohomology.inhomogeneousCochains (ordinaryRep A) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (inhomogeneousCochainEquiv A n).toModuleIso) ?_
  rintro i j (h : i + 1 = j)
  subst j
  ext σ g
  exact (congrFun (inhomogeneousCochainEquiv_d A i σ) g).symm

/-- For a discrete group the underlying module of Mathlib continuous cohomology is
isomorphic to Mathlib ordinary group cohomology. -/
def continuousOrdinaryCohomologyIso (A : TopRep.{u} R G) (n : ℕ) :
    (forget₂ (TopModuleCat.{u} R) (ModuleCat.{u} R)).obj (continuousCohomology n A) ≅
      groupCohomology (ordinaryRep A) n :=
  ((A.homogeneousCochains.sc n).mapHomologyIso
    (forget₂ (TopModuleCat.{u} R) (ModuleCat.{u} R))).symm ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) n).mapIso
      (continuousOrdinaryCochainsIso A)

end HigherToposTheory.DiscreteGroupContinuousCohomology
