module

import HigherToposTheory.Chapter3.MarkedBarCofanRelabelLifting
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Order.Fin.Basic

open CategoryTheory Limits HigherToposTheory

namespace HigherToposTheory.Examples.MarkedBarCofanRelabelValues

noncomputable section

-- Actual coproducts of heterogeneous types, using their literal sigma legs.
private def sigmaCofanIsColimit {J : Type} (F : J → Type) :
    IsColimit (Cofan.mk (Σ j, F j) (fun j ↦ TypeCat.ofHom (Sigma.mk j))) := by
  refine Cofan.IsColimit.mk _ (fun s ↦ TypeCat.ofHom (fun x ↦ s.inj x.1 x.2)) ?_ ?_
  · intro s i
    rfl
  · intro s m hm
    apply ConcreteCategory.hom_ext
    rintro ⟨i, x⟩
    exact ConcreteCategory.congr_hom (hm i) x

private def projection : (Bool × Bool) ⟶ Bool := TypeCat.ofHom Prod.fst

-- A lift against this genuinely noninjective split surjection on Type for any injection.
private theorem liftAgainstProjection {U V : Type} (i : U ⟶ V)
    (hi : Function.Injective i) : HasLiftingProperty i projection := by
  classical
  refine ⟨fun {a b} sq ↦ ?_⟩
  let l : V ⟶ Bool × Bool := TypeCat.ofHom
    (fun v ↦ (b v, Function.extend i (fun u ↦ (a u).2) (fun _ ↦ false) v))
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply ConcreteCategory.hom_ext
    intro u
    apply Prod.ext
    · exact (ConcreteCategory.congr_hom sq.w u).symm
    · change Function.extend i (fun u ↦ (a u).2) (fun _ ↦ false) (i u) = (a u).2
      exact hi.extend_apply _ _ u
  · apply ConcreteCategory.hom_ext
    intro v
    rfl

private def emptyInitial : IsInitial (PEmpty : Type) := by
  refine IsInitial.ofUniqueHom (fun _ ↦ TypeCat.ofHom PEmpty.elim) (fun _ _ ↦ ?_)
  apply ConcreteCategory.hom_ext
  intro x
  exact x.elim

-- Index insertion skips label 0; old summands have sizes 1 and 2,
-- target summands have sizes 1, 2 and 3. Thus the reindex is genuinely dependent.
private abbrev E (i : Fin 2) := Fin (i.val + 1)
private abbrev F (t : Fin 3) := Fin (t.val + 1)
private abbrev A := Σ i, E i
private abbrev B := Σ t, F t
private def index : Fin 2 → Fin 3 := Fin.succ
private def summand (i : Fin 2) : E i ⟶ F (index i) := TypeCat.ofHom Fin.castSucc
private def relabel : A ⟶ B :=
  TypeCat.ofHom (fun x ↦ ⟨index x.1, summand x.1 x.2⟩)

theorem projection_not_injective : ¬ Function.Injective projection := by
  intro h
  have e : (false, false) = (false, true) := h rfl
  exact (by decide : false ≠ true) (congrArg Prod.snd e)

theorem relabel_not_surjective : ¬ Function.Surjective relabel := by
  intro h
  obtain ⟨⟨i, x⟩, e⟩ := h (⟨0, 0⟩ : B)
  exact Fin.succ_ne_zero i (congrArg (fun t : B ↦ t.1) e)

theorem actual_relabel_lifting : HasLiftingProperty relabel projection :=
  hasLiftingProperty_of_cofan_relabel
    (E := E) (F := F)
    (fun i ↦ TypeCat.ofHom (Sigma.mk i)) (fun t ↦ TypeCat.ofHom (Sigma.mk t))
    (sigmaCofanIsColimit E) (sigmaCofanIsColimit F)
    index (Fin.succ_injective 2) summand relabel (fun _ ↦ rfl)
    projection emptyInitial
    (fun i ↦ liftAgainstProjection (summand i) (fun x y h ↦ by
      have hv := congrArg (fun z : F (index i) ↦ z.val) h
      exact Fin.ext hv))
    (fun t ↦ liftAgainstProjection (emptyInitial.to (F t)) (fun x _ _ ↦ x.elim))

private def bottom : B ⟶ Bool := TypeCat.ofHom (fun x ↦ decide (x.1 = 2))
private def top : A ⟶ Bool × Bool :=
  TypeCat.ofHom (fun x ↦ (bottom (relabel x), decide (x.1 = 0)))

private theorem square : CommSq top relabel projection bottom := ⟨rfl⟩

-- The chosen lift must preserve both *different* old summand labels;
-- the previously absent label 0 and the unused point of label 2 have first
-- coordinates fixed by the actual bottom map.
theorem moving_lift_values : ∃ l : B ⟶ Bool × Bool,
    (l ⟨1, 0⟩).2 = true ∧ (l ⟨2, 0⟩).2 = false ∧
      (l ⟨0, 0⟩).1 = false ∧ (l ⟨2, 2⟩).1 = true := by
  let l := (actual_relabel_lifting.sq_hasLift square).exists_lift.some
  refine ⟨l.l, ?_, ?_, ?_, ?_⟩
  · have h := congrArg Prod.snd (ConcreteCategory.congr_hom l.fac_left (⟨0, 0⟩ : A))
    change (l.l (⟨1, 0⟩ : B)).2 = true at h
    exact h
  · have h := congrArg Prod.snd (ConcreteCategory.congr_hom l.fac_left (⟨1, 0⟩ : A))
    change (l.l (⟨2, 0⟩ : B)).2 = false at h
    exact h
  · have h := ConcreteCategory.congr_hom l.fac_right (⟨0, 0⟩ : B)
    change (l.l (⟨0, 0⟩ : B)).1 = false at h
    exact h
  · have h := ConcreteCategory.congr_hom l.fac_right (⟨2, 2⟩ : B)
    change (l.l (⟨2, 2⟩ : B)).1 = true at h
    exact h

private def emptyIndex : PEmpty.{1} → Fin 3 := PEmpty.elim
private abbrev EmptyE (_ : PEmpty.{1}) : Type := PUnit.{1}
private def emptyRelabel : (Σ i, EmptyE i) ⟶ B := TypeCat.ofHom (fun x ↦ x.1.elim)

-- Empty original index remains permitted: only newly adjoined summands need lifting.
theorem empty_index_lifting : HasLiftingProperty emptyRelabel projection :=
  hasLiftingProperty_of_cofan_relabel
    (E := EmptyE) (F := F)
    (fun i ↦ TypeCat.ofHom (Sigma.mk i)) (fun t ↦ TypeCat.ofHom (Sigma.mk t))
    (sigmaCofanIsColimit EmptyE) (sigmaCofanIsColimit F)
    emptyIndex (fun x _ _ ↦ x.elim) (fun i ↦ i.elim) emptyRelabel (fun i ↦ i.elim)
    projection emptyInitial (fun i ↦ i.elim)
    (fun t ↦ liftAgainstProjection (emptyInitial.to (F t)) (fun x _ _ ↦ x.elim))

end
end HigherToposTheory.Examples.MarkedBarCofanRelabelValues
