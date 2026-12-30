module

public import HigherToposTheory.Chapter1.HomotopyColimitOpposite
public import HigherToposTheory.Chapter1.InjectiveDiagramCofiberedRestriction
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

/-!
# Projective cofibrations and restriction along discrete fibrations

The dual of [HTT Lemma A.2.8.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=852),
as announced in Remark A.2.8.11 (April 2017, printed p. 834). Restriction along a functor
fibered in sets preserves projective cofibrations. The proof is the cofibered statement
for the opposite of the given diagrams.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite

universe u v w z

namespace HigherToposTheory

variable {J : Type u} {K : Type v} [SmallCategory J] [SmallCategory K]

/-- A lift of an arrow `f` into `g.obj y` to an arrow into `y`, with its source in the
strict object fiber over the source of `f`. -/
structure FiberedArrowLift (g : J ⥤ K) (y : J) {c : K} (f : c ⟶ g.obj y) where
  source : CofiberedObjectFiber g c
  hom : source.val ⟶ y
  over : eqToHom source.property.symm ≫ g.map hom = f

/-- Being fibered in sets is the unique incoming arrow lifting property,
including uniqueness of the lifted source. -/
@[expose] def IsFiberedInSets (g : J ⥤ K) : Prop :=
  ∀ (y : J) {c : K} (f : c ⟶ g.obj y), Nonempty (Unique (FiberedArrowLift g y f))

/-- Incoming lifts along `g` are the outgoing lifts along the opposite functor. -/
private def fiberedArrowLiftEquivOp (g : J ⥤ K) (y : J) {c : K} (f : c ⟶ g.obj y) :
    FiberedArrowLift g y f ≃ CofiberedArrowLift g.op (op y) f.op where
  toFun a := ⟨⟨op a.source.val, congrArg op a.source.property⟩, a.hom.op, by
    simpa [eqToHom_op] using congrArg Quiver.Hom.op a.over⟩
  invFun b := ⟨⟨b.target.val.unop, congrArg Opposite.unop b.target.property⟩, b.hom.unop, by
    have h := congrArg Quiver.Hom.unop b.over
    simpa [eqToHom_unop] using h⟩
  left_inv a := by cases a; rfl
  right_inv b := by cases b; rfl

/-- A functor is fibered in sets exactly when its opposite is cofibered in sets. -/
theorem isCofiberedInSets_op_iff (g : J ⥤ K) : IsCofiberedInSets g.op ↔ IsFiberedInSets g := by
  constructor
  · intro h y c f
    obtain ⟨_⟩ := h (op y) (d := op c) f.op
    exact ⟨(fiberedArrowLiftEquivOp g y f).unique⟩
  · intro h x d f
    obtain ⟨_⟩ := h x.unop (c := d.unop) f.unop
    exact ⟨(fiberedArrowLiftEquivOp g x.unop f.unop).symm.unique⟩

/-- **The dual of HTT Lemma A.2.8.10.** Restriction along a functor fibered in sets
preserves projective cofibrations. Only products indexed by the object fibers are used. -/
theorem IsFiberedInSets.projectiveCofibrations_restriction {g : J ⥤ K} (hg : IsFiberedInSets g)
    {A : Type w} [Category.{z} A] [HasProducts.{u} A] [ModelCategory A] {F G : K ⥤ A}
    (i : F ⟶ G) (hi : projectiveCofibrations K A i) :
    projectiveCofibrations J A (Functor.whiskerLeft g i) := by
  have : HasCoproducts.{u} Aᵒᵖ := fun S ↦ hasCoproductsOfShape_opposite S
  rw [← injectiveFibrations_natTransOp_iff] at hi ⊢
  exact ((isCofiberedInSets_op_iff g).2 hg).injectiveFibrations_restriction (NatTrans.op i) hi

/-- The comma projection has a unique incoming lift of each base arrow. The lifted object
is obtained by precomposing with the image of the base arrow. -/
theorem costructuredArrow_proj_isFiberedInSets {C D : Type u} [SmallCategory C]
    [SmallCategory D] (f : C ⥤ D) (d : D) :
    IsFiberedInSets (CostructuredArrow.proj f d) := by
  intro x c k
  refine ⟨{ default := ⟨⟨CostructuredArrow.mk (f.map k ≫ x.hom), rfl⟩,
      CostructuredArrow.homMk k rfl, by simp⟩, uniq := ?_ }⟩
  rintro ⟨⟨⟨y, ⟨⟨⟩⟩, g⟩, hy⟩, a, ha⟩
  change y = c at hy
  subst c
  have hk : a.left = k := by simpa using ha
  have hg : f.map k ≫ x.hom = g := by simpa only [hk] using CostructuredArrow.w a
  subst g
  have h : a = CostructuredArrow.homMk k rfl := CostructuredArrow.hom_ext _ _ hk
  subst a
  rfl

end HigherToposTheory
