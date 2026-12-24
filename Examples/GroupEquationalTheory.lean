module

import HigherToposTheory.Chapter5.EquationalTheoryIndCategories
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Groups as an equational theory

Groups are the models of the equational theory with one sort, with a binary operation, a constant
and a unary operation, and with associativity, the left unit law and the left inverse law as
equations. The category of models is equivalent to Mathlib's category of groups, and a group is
finitely presented in the usual sense if and only if the corresponding model is finitely presented.
So the case of groups in HTT Example 5.3.0.1 is an instance of the statement for equational
theories.
-/

open CategoryTheory HigherToposTheory AlgebraicSignature

universe u

namespace GroupEquationalTheory

/-- The unique sort. -/
abbrev pt : PUnit.{u + 1} := ⟨⟩

/-- The operations of a group. -/
inductive Operation : List PUnit.{u + 1} → PUnit.{u + 1} → Type u
  | mul : Operation [pt, pt] pt
  | one : Operation [] pt
  | inv : Operation [pt] pt

/-- The signature of groups. -/
abbrev signature : AlgebraicSignature.{u} := ⟨PUnit, Operation⟩

private abbrev Tm (X : PUnit.{u + 1} → Type u) : Type u := signature.Term X pt

private def mulTm {X : PUnit.{u + 1} → Type u} (a b : Tm X) : Tm X :=
  .app (S := signature) Operation.mul (Fin.cons a (Fin.cons b finZeroElim))
private def oneTm {X : PUnit.{u + 1} → Type u} : Tm X :=
  .app (S := signature) Operation.one finZeroElim
private def invTm {X : PUnit.{u + 1} → Type u} (a : Tm X) : Tm X :=
  .app (S := signature) Operation.inv (Fin.cons a finZeroElim)

private def x₀ {l : List PUnit.{u + 1}} : Tm (Variables (S := signature) (pt :: l)) :=
  .var (.mk (S := signature) (l := pt :: l) ⟨0, l.length.succ_pos⟩)
private def x₁ {l : List PUnit.{u + 1}} : Tm (Variables (S := signature) (pt :: pt :: l)) :=
  .var (.mk (S := signature) (l := pt :: pt :: l) ⟨1, by simp⟩)
private def x₂ {l : List PUnit.{u + 1}} : Tm (Variables (S := signature) (pt :: pt :: pt :: l)) :=
  .var (.mk (S := signature) (l := pt :: pt :: pt :: l) ⟨2, by simp⟩)

/-- The equations `(xy)z = x(yz)`, `1x = x` and `x⁻¹x = 1`. -/
inductive Axiom : (l : List PUnit.{u + 1}) → signature.{u}.Equation (Variables l) → Prop
  | assoc : Axiom [pt, pt, pt] ⟨pt, mulTm (mulTm x₀ x₁) x₂, mulTm x₀ (mulTm x₁ x₂)⟩
  | one_mul : Axiom [pt] ⟨pt, mulTm oneTm x₀, x₀⟩
  | inv_mul : Axiom [pt] ⟨pt, mulTm (invTm x₀) x₀, oneTm⟩

/-- The equational theory of groups. -/
abbrev theory : EquationalTheory.{u} := ⟨signature, fun l ↦ {e | Axiom l e}⟩

section

variable (M : theory.{u}.Model)

private instance : signature.Structure M.carrier := M.str

private def mulOf (a b : M pt) : M pt :=
  Structure.op (S := signature) (M := M.carrier) Operation.mul (Fin.cons a (Fin.cons b finZeroElim))
private def oneOf : M pt :=
  Structure.op (S := signature) (M := M.carrier) Operation.one finZeroElim
private def invOf (a : M pt) : M pt :=
  Structure.op (S := signature) (M := M.carrier) Operation.inv (Fin.cons a finZeroElim)

variable {M}

private theorem op_mul (x : ∀ i : Fin [pt.{u}, pt].length, M.carrier ([pt, pt].get i)) :
    Structure.op (S := signature) (M := M.carrier) Operation.mul x =
      mulOf M (x (0 : Fin 2)) (x (1 : Fin 2)) :=
  congrArg _ (funext fun i : Fin 2 ↦ by fin_cases i <;> rfl)

private theorem op_one (x : ∀ i : Fin [].length, M.carrier (([] : List PUnit.{u + 1}).get i)) :
    Structure.op (S := signature) (M := M.carrier) Operation.one x = oneOf M :=
  congrArg _ (funext fun i : Fin 0 ↦ i.elim0)

private theorem op_inv (x : ∀ i : Fin [pt.{u}].length, M.carrier ([pt].get i)) :
    Structure.op (S := signature) (M := M.carrier) Operation.inv x = invOf M (x (0 : Fin 1)) :=
  congrArg _ (funext fun i : Fin 1 ↦ by fin_cases i; rfl)

private theorem realize_mulTm {X : PUnit.{u + 1} → Type u} (v : ∀ s, X s → M s) (a b : Tm X) :
    (mulTm a b).realize v = mulOf M (a.realize v) (b.realize v) := op_mul _

private theorem realize_oneTm {X : PUnit.{u + 1} → Type u} (v : ∀ s, X s → M s) :
    (oneTm : Tm X).realize v = oneOf M := op_one _

private theorem realize_invTm {X : PUnit.{u + 1} → Type u} (v : ∀ s, X s → M s) (a : Tm X) :
    (invTm a).realize v = invOf M (a.realize v) := op_inv _

private def values {l : List PUnit.{u + 1}} (y : Fin l.length → M pt) :
    ∀ s, Variables (S := signature) l s → M s
  | _, .mk i => y i

/-- The group structure on a model. -/
@[reducible] def groupOfModel (M : theory.{u}.Model) : Group (M pt) :=
  letI : Mul (M pt) := ⟨mulOf M⟩
  letI : Inv (M pt) := ⟨invOf M⟩
  letI : One (M pt) := ⟨oneOf M⟩
  Group.ofLeftAxioms
    (fun a b c ↦ by
      have h := M.holds Axiom.assoc (values (l := [pt, pt, pt]) ![a, b, c])
      simp only [Equation.Holds, realize_mulTm] at h
      exact h)
    (fun a ↦ by
      have h := M.holds Axiom.one_mul (values (l := [pt]) ![a])
      simp only [Equation.Holds, realize_mulTm, realize_oneTm] at h
      exact h)
    (fun a ↦ by
      have h := M.holds Axiom.inv_mul (values (l := [pt]) ![a])
      simp only [Equation.Holds, realize_mulTm, realize_invTm, realize_oneTm] at h
      exact h)

end

/-- The operations of a group as a structure for the signature. -/
@[reducible] def groupStructure (G : Type u) [Group G] : signature.{u}.Structure fun _ ↦ G where
  op {l s} (o : Operation l s) := match o with
    | .mul => fun x ↦ x (0 : Fin 2) * x (1 : Fin 2)
    | .one => fun _ ↦ 1
    | .inv => fun x ↦ (x (0 : Fin 1))⁻¹

/-- The model given by a group. -/
def ofGroup (G : Type u) [Group G] : theory.{u}.Model where
  carrier _ := G
  str := groupStructure G
  holds he v := by
    cases he with
    | assoc => exact mul_assoc (G := G) _ _ _
    | one_mul => exact one_mul (M := G) _
    | inv_mul => exact inv_mul_cancel (G := G) _

/-- Groups as models of the theory. -/
def groupsToModels : GrpCat.{u} ⥤ theory.{u}.Model where
  obj G := ofGroup G
  map {G H} f :=
    { app := fun _ ↦ f
      app_op := by
        intro l s o x
        change Operation l s at o
        cases o with
        | mul => exact MonoidHom.map_mul f.hom (x (0 : Fin 2) : G) (x (1 : Fin 2) : G)
        | one => exact MonoidHom.map_one f.hom
        | inv => exact MonoidHom.map_inv f.hom (x (0 : Fin 1) : G) }

instance : groupsToModels.{u}.IsEquivalence where
  faithful := ⟨fun {G H f g} h ↦ by
    ext x
    exact congrArg (fun k : ofGroup G ⟶ ofGroup H ↦ k.app pt x) h⟩
  full := ⟨fun {G H} φ ↦ by
    let φ' : ofGroup G ⟶ ofGroup H := φ
    exact ⟨GrpCat.ofHom (MonoidHom.mk' (φ'.app pt : G → H) fun a b ↦
      φ'.app_op Operation.mul (Fin.cons a (Fin.cons b finZeroElim))), rfl⟩⟩
  essSurj := ⟨fun M ↦ by
    let := groupOfModel M
    let f : ofGroup (M pt) ⟶ M :=
      { app := fun _ ↦ id
        app_op := by
          intro l s o x
          change Operation l s at o
          cases o with
          | mul => exact (op_mul (M := M) x).symm
          | one => exact (op_one (M := M) x).symm
          | inv => exact (op_inv (M := M) x).symm }
    have : IsIso f := EquationalTheory.Model.isIso_of_bijective f fun _ ↦ Function.bijective_id
    let e : ofGroup (M pt) ≅ M := asIso f
    exact ⟨GrpCat.of (M pt), ⟨e⟩⟩⟩

/-- The two notions of finite presentation agree. Both characterize the finitely presentable
objects. -/
theorem isFinitelyPresented_iff (G : GrpCat.{u}) :
    EquationalTheory.IsFinitelyPresented (groupsToModels.obj G) ↔ Group.IsFinitelyPresented G := by
  have : Fact (Cardinal.aleph0.{u}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  rw [← EquationalTheory.isFinitelyPresentable_iff,
    ← isFinitelyPresentable_iff_finitelyPresentedGroup]
  exact isCardinalPresentable_iff_of_isEquivalence G Cardinal.aleph0.{u} groupsToModels

end GroupEquationalTheory
