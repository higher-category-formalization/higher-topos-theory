module

public import HigherToposTheory.Chapter1.OrderedSimplex

/-!
# Simplicial diagrams on finite nonempty linear orders

[HTT Remark A.2.7.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=846)
identifies the simplex category with the category of finite nonempty linear
orders and monotone maps. Restriction on simplicial diagrams has a
quasi-inverse for any coefficient category. For the representables of the
larger indexing category, the resulting simplicial sets are the ordered
simplices of HTT Notation A.2.7.2.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

namespace HigherToposTheory

universe u v w

/-- Send a standard ordinal to the same finite linear order in the carrier
universe of the target. The image of each simplex operator acts on lifted values. -/
def finiteOrdinalFunctor : SimplexCategory ⥤ NonemptyFinLinOrd.{u} where
  obj n := NonemptyFinLinOrd.of (ULift.{u} (Fin (n.len + 1)))
  map f := NonemptyFinLinOrd.ofHom
    ⟨fun x ↦ ULift.up (f.toOrderHom x.down), fun _ _ h ↦ f.toOrderHom.monotone h⟩

instance : finiteOrdinalFunctor.{u}.Full where
  map_surjective f := by
    refine ⟨SimplexCategory.Hom.mk
      ⟨fun x ↦ (f (ULift.up x)).down, fun _ _ h ↦ f.hom.hom.monotone h⟩, ?_⟩
    apply NonemptyFinLinOrd.hom_ext
    ext x
    rfl

instance : finiteOrdinalFunctor.{u}.Faithful where
  map_injective {m n} {f g} h := by
    ext x
    exact congrArg (fun k : finiteOrdinalFunctor.{u}.obj m ⟶ finiteOrdinalFunctor.{u}.obj n ↦
      (k (ULift.up x)).down.val) h

instance : finiteOrdinalFunctor.{u}.EssSurj where
  mem_essImage J := by
    let n := Fintype.card J - 1
    have hJ : Fintype.card J = n + 1 :=
      (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.mpr inferInstance)).symm
    exact ⟨⦋n⦌, ⟨NonemptyFinLinOrd.Iso.mk
      (ULift.orderIso.trans (Fintype.orderIsoFinOfCardEq J hJ))⟩⟩

noncomputable instance : finiteOrdinalFunctor.{u}.IsEquivalence where

/-- **HTT Remark A.2.7.1.** The simplex category is equivalent to the
category of all finite nonempty linear orders and monotone maps. -/
noncomputable def finiteOrdinalEquivalence : SimplexCategory ≌ NonemptyFinLinOrd.{u} :=
  finiteOrdinalFunctor.asEquivalence

/-- Restriction along the finite ordinals is an equivalence of diagram
categories for arbitrary coefficients. -/
noncomputable abbrev finiteOrderedSimplicialDiagramEquivalence (C : Type v) [Category.{w} C] :
    (NonemptyFinLinOrd.{u}ᵒᵖ ⥤ C) ≌ SimplicialObject C :=
  finiteOrdinalEquivalence.{u}.op.symm.congrLeft

/-- The actual ordered simplices, functorial by postcomposition of monotone maps. -/
def finiteOrderedSimplexFunctor : NonemptyFinLinOrd.{u} ⥤ SSet.{u} where
  obj J := orderedSimplex J
  map f := nerveMap f.hom.hom.toFunctor

/-- The restriction of the Yoneda embedding of finite nonempty linear orders
takes a finite order to its actual ordered simplex. The comparison is natural
in both the simplex operator and the finite order. -/
noncomputable def finiteOrderedSimplexYonedaIso :
    yoneda ⋙ (finiteOrderedSimplicialDiagramEquivalence (Type u)).functor ≅
      finiteOrderedSimplexFunctor.{u} :=
  NatIso.ofComponents (fun J ↦
    NatIso.ofComponents (fun n ↦
      Equiv.toIso
        ((ConcreteCategory.homEquiv (C := NonemptyFinLinOrd.{u})
          (X := finiteOrdinalFunctor.{u}.obj n.unop) (Y := J)).trans
          ((OrderIso.arrowCongr
            (ULift.orderIso : ULift.{u} (Fin (n.unop.len + 1)) ≃o Fin (n.unop.len + 1))
            (OrderIso.refl J)).toEquiv.trans (orderedSimplexEquiv (J := J) n.unop).symm)))
      (by intros; rfl))
    (by intros; ext n s; rfl)

end HigherToposTheory
