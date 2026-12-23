module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRestrictedContinuousSharp
import all HigherToposTheory.Chapter3.MarkedPresheafBarRestrictedContinuousSharp
import all HigherToposTheory.Chapter3.MarkedPresheafBarRealizedFatContinuity
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictedDerivedSharpExcision
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatFunctor

section

open CategoryTheory Limits Opposite SSet

universe u

namespace HigherToposTheory

open MarkedSimplicialPresheafDiagram MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {D : SmallSimplicialCategory.{u}} (F G : MarkedSimplicialPresheafDiagram D)

private abbrev extendedLabelSharp :=
  (relativeExtendedFatLabelDiagram F).op ⋙ markedSharpEndSourceFunctor G

private def transportSharpFunctor {C E : Type*} [Category* C] [Category* E]
    (L : C ⥤ E) (X : C → E) (e : ∀ A, L.obj A ≅ X A) : C ⥤ E where
  obj := X
  map {A B} f := (e A).inv ≫ L.map f ≫ (e B).hom
  map_id A := by rw [L.map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp f g := by
    rw [L.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

private def transportSharpFunctorIso {C E : Type*} [Category* C] [Category* E]
    (L : C ⥤ E) (X : C → E) (e : ∀ A, L.obj A ≅ X A) : L ≅ transportSharpFunctor L X e :=
  NatIso.ofComponents e (fun f ↦ by
    change _ = (e _).hom ≫ (e _).inv ≫ L.map f ≫ (e _).hom
    rw [Iso.hom_inv_id_assoc])

private def restrictedLabelSharp : (Over D)ᵒᵖ ⥤ SSet.{u} :=
  transportSharpFunctor (extendedLabelSharp F G)
    (fun A ↦ markedRestrictedFatSharpEnd A.unop.hom F G)
    (fun A ↦ markedRestrictedFatSharpEndIso A.unop.hom F G)

private theorem restrictedLabelSharp_map {A B : Over D} (p : A ⟶ B) :
    (restrictedLabelSharp F G).map p.op =
      markedRestrictedFatSharpEndLabelMap F G (show Over.mk A.hom ⟶ Over.mk B.hom from p) := by
  let f := markedRestrictedFatSharpEndIso A.hom F G
  let e := markedRestrictedFatSharpEndIso B.hom F G
  let T := relativeExtendedFatLabelDiagram F
  let S := markedSharpEndSourceFunctor G
  change e.inv ≫ (T.op ⋙ S).map p.op ≫ f.hom =
    e.inv ≫ markedSharpEndPrecomp (relativeExtendedFatLabelMap F p) G ≫ f.hom
  have h₁ : (T.op ⋙ S).map p.op = S.map (T.map p).op := rfl
  have h₂ : S.map (T.map p).op = markedSharpEndPrecomp (T.map p) G := rfl
  have h₃ : T.map p = relativeExtendedFatLabelMap F p := rfl
  rw [h₁, h₂, h₃]

private def extendedLabelToRestrictedSharpIso :
    extendedLabelSharp F G ≅ restrictedLabelSharp F G :=
  transportSharpFunctorIso (extendedLabelSharp F G)
    (fun A ↦ markedRestrictedFatSharpEnd A.unop.hom F G)
    (fun A ↦ markedRestrictedFatSharpEndIso A.unop.hom F G)

private theorem composedRestrictedLabelSharp_map {C : Type*} [Category* C] (L : C ⥤ Over D)
    {X Y : C} (p : X ⟶ Y) (z : L.obj X ⟶ L.obj Y) (h : L.map p = z) :
    (L.op ⋙ restrictedLabelSharp F G).map p.op =
      markedRestrictedFatSharpEndLabelMap F G
        (show Over.mk (L.obj X).hom ⟶ Over.mk (L.obj Y).hom from z) := by
  change (restrictedLabelSharp F G).map (L.map p).op = _
  rw [h]
  exact restrictedLabelSharp_map F G z

end
end HigherToposTheory
