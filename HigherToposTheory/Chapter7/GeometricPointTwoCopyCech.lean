module

public import HigherToposTheory.Chapter7.GeometricPointHypercoverComponents
public import HigherToposTheory.Chapter7.GeometricPointEtaleDescent
public import LeanFormalizations.Quasicategories.CodiscreteNerveVertexLabels
public import Mathlib.AlgebraicTopology.SimplicialSet.Splitting
import all HigherToposTheory.Chapter7.HypercoverFiniteRefinement

/-! The two-to-one étale cover as an original split Čech refinement on the point basis. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Limits Opposite AlgebraicGeometry SSet
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.GeometricPointEtale

universe u
variable (K : Type u) [Field K] [IsSepClosed K]

open HypercoverFiniteRefinement StrictLocalLifting

abbrev pointCech (A : Type u) : Chart.{u}ᵒᵖ ⥤ SSet.{u} :=
  (Functor.const _).obj (nerve (Codiscrete A))

def pointCechAugmentation (A : Type u) : pointCech A ⟶ representableSSet star where
  app V :=
    { app _ := TypeCat.ofHom fun _ ↦ Discrete.eqToHom (Subsingleton.elim V.unop.as star.as) }
  naturality _ V _ := by
    ext n x
    exact Subsingleton.elim (α := V.unop ⟶ star) _ _

theorem pointCech_boundary {A : Type u} [Nonempty A] (n : ℕ)
    (a : (∂Δ[n] : SSet.{u}) ⟶ nerve (Codiscrete A)) :
    ∃ l : Δ[n] ⟶ nerve (Codiscrete A), (SSet.boundary n).ι ≫ l = a := by
  cases n with
  | zero =>
    exact ⟨SSet.const (Codiscrete.equivFun.symm fun _ ↦ Classical.choice inferInstance),
      SSet.boundary.hom_ext₀⟩
  | succ n =>
    let l := (codiscreteNerveHomEquivVertices Δ[n + 1] A).symm fun x ↦
      codiscreteNerveHomEquivVertices (∂Δ[n + 1] : SSet.{u}) A a
        ⟨x, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩
    refine ⟨l, (codiscreteNerveHomEquivVertices _ A).injective ?_⟩
    funext x
    rw [codiscreteNerveHomEquivVertices_comp_apply, Equiv.apply_symm_apply]
    rfl

theorem pointCech_local {A : Type u} [Nonempty A] (J : GrothendieckTopology Chart.{u}) :
    StrictLocalAcyclic J (pointCechAugmentation A) := by
  intro n
  rw [locallyLift_iff_exists]
  intro T a b _
  obtain ⟨l, hl⟩ := pointCech_boundary n a
  refine ⟨⊤, J.top_mem T, fun V g _ ↦ ⟨l, ?_, ?_⟩⟩
  · change _ = a ≫ 𝟙 _
    rw [hl, Category.comp_id]
  · ext d x
    exact Subsingleton.elim (α := V ⟶ star) _ _

def pointCechSplitting (A : Type u) : (levels (pointCech A)).Splitting where
  N n := (Functor.const _).obj ((nerve (Codiscrete A)).nonDegenerate n)
  ι n := (Functor.const _).map ((nerve (Codiscrete A)).splitting.ι n)
  isColimit' d := by
    apply evaluationJointlyReflectsColimits
    intro T
    refine (isColimitMapCoconeCofanMkEquiv ((evaluation Chart.{u}ᵒᵖ (Type u)).obj T) _ _).symm ?_
    exact (nerve (Codiscrete A)).splitting.isColimit d

private theorem basisConstant_coproduct (A : Type u) :
    IsCoproductOfRepresentables ((Functor.const Chart.{u}ᵒᵖ).obj A) := by
  apply SplitHypercoverResolution.isCoproductOfRepresentables_of_bijective _
    (fun _ : A ↦ (star : Chart.{u})) (fun a ↦ a)
  intro T
  change Function.Bijective (fun x : Σ _ : A, T.unop ⟶ star ↦ x.1)
  exact ⟨fun ⟨a, g⟩ ⟨b, h⟩ e ↦ by
    change a = b at e
    subst b
    exact congrArg (Sigma.mk a) (Subsingleton.elim (α := T.unop ⟶ star) g h),
    fun a ↦ ⟨⟨a, Discrete.eqToHom (Subsingleton.elim _ _)⟩, rfl⟩⟩

omit [IsSepClosed K] in
theorem pointCech_split (A : Type u) [Nonempty A] : IsSplitHypercover (topology K)
    (pointCechAugmentation A) :=
  ⟨⟨pointCech_local (topology K), fun _ ↦ basisConstant_coproduct _⟩,
    pointCechSplitting A, fun n ↦ basisConstant_coproduct ((nerve (Codiscrete A)).nonDegenerate n)⟩

/-- The split Čech object indexed by copies of the actual point. -/
def pointCechHypercover (A : Type u) [Nonempty A] : PointHypercover K :=
  ⟨Over.mk (pointCechAugmentation A), pointCech_split K A⟩

theorem pointCech_finite (A : Type u) [Finite A] (V : Chart.{u}) (n : ℕ) :
    Finite (((pointCech A).obj (op V)).obj (op ⦋n⦌)) := by
  exact Finite.of_injective Codiscrete.equivFun Codiscrete.equivFun.injective

def pointCechRefinement {A B : Type u} [Nonempty A] [Nonempty B] (f : A ⟶ B) :
    pointCechHypercover K A ⟶ pointCechHypercover K B :=
  ObjectProperty.homMk
    (Over.homMk ((Functor.const _).map (nerveMap (Codiscrete.functor fun a ↦ f a.as)))
      (by ext V n x; exact Subsingleton.elim (α := V.unop ⟶ star) _ _))

abbrev twoCopies := ULift.{u} Bool
abbrev oneCopy := PUnit.{u + 1}

def foldCopies : twoCopies.{u} ⟶ oneCopy.{u} :=
  TypeCat.ofHom fun _ ↦ PUnit.unit

/-- Degree zero of the original Čech object is exactly its set of copies. -/
def pointCechZero (A : Type u) : ((pointCech A).obj (op star)).obj (op ⦋0⦌) ≃ A :=
  Codiscrete.equivFun.trans
    { toFun := fun w ↦ w 0
      invFun := fun a _ ↦ a
      left_inv := fun w ↦ funext fun i ↦ congrArg w (Fin.eq_zero i).symm
      right_inv := fun _ ↦ rfl }

omit [IsSepClosed K] in
theorem pointCechZero_refinement {A B : Type u} [Nonempty A] [Nonempty B] (f : A ⟶ B) (x) :
    pointCechZero B (((pointCechRefinement K f).hom.left.app (op star)).app (op ⦋0⦌) x) =
      f (pointCechZero A x) := rfl

omit [IsSepClosed K] in
set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero scheme morphism of this original refinement is the given reindexing
of the actual copies. -/
theorem pointCechZero_schemeRefinement {A B : Type u} [Nonempty A] [Nonempty B] (f : A ⟶ B) :
    ((schemeHypercoverDiagram K).map (pointCechRefinement K f)).app (op ⦋0⦌) ≫
        copiesMap K (pointCechZero B).toIso.hom =
      copiesMap K (pointCechZero A).toIso.hom ≫ copiesMap K f := by
  let g := ((pointCechRefinement K f).hom.left.app (op star)).app (op ⦋0⦌)
  change (copiesFunctor K).map g ≫ (copiesFunctor K).map (pointCechZero B).toIso.hom =
    (copiesFunctor K).map (pointCechZero A).toIso.hom ≫ (copiesFunctor K).map f
  rw [← (copiesFunctor K).map_comp, ← (copiesFunctor K).map_comp]
  apply congrArg ((copiesFunctor K).map)
  apply ConcreteCategory.hom_ext
  exact pointCechZero_refinement K f

def cechComponentLabel (A : Type u) [Nonempty A] (a : A) :
    ((schemeComponentDiagram K).obj (pointCechHypercover K A)).obj (op ⦋0⦌) :=
  copyLabel K _ ((pointCechZero A).symm a)

/-- On the literal split refinement of the actual two-to-one cover, the distinct
original geometric labels are identified. -/
theorem pointCechRefinement_moving :
    let l := cechComponentLabel K twoCopies (ULift.up false)
    let r := cechComponentLabel K twoCopies (ULift.up true)
    l ≠ r ∧
      ((schemeComponentDiagram K).map (pointCechRefinement K foldCopies)).app (op ⦋0⦌) l =
        ((schemeComponentDiagram K).map (pointCechRefinement K foldCopies)).app (op ⦋0⦌) r := by
  dsimp only
  constructor
  · intro h
    have e := (copyLabel K _).injective h
    exact Bool.false_ne_true (congrArg ULift.down ((pointCechZero twoCopies).symm.injective e))
  · let f := ((pointCechRefinement K foldCopies).hom.left.app (op star)).app (op ⦋0⦌)
    change (copiesMap K f).left.continuous.connectedComponentsMap (copyLabel K _ _) =
      (copiesMap K f).left.continuous.connectedComponentsMap (copyLabel K _ _)
    let a := (pointCechZero twoCopies).symm (ULift.up false)
    let b := (pointCechZero twoCopies).symm (ULift.up true)
    have h : f a = f b := by
      apply (pointCechZero oneCopy).injective
      exact (pointCechZero_refinement K foldCopies a).trans
        ((Subsingleton.elim _ _).trans (pointCechZero_refinement K foldCopies b).symm)
    exact (copyLabel_natural K f a).symm.trans ((congrArg (copyLabel K _) h).trans
      (copyLabel_natural K f b))

end HigherToposTheory.HypercoverInitiality.GeometricPointEtale
