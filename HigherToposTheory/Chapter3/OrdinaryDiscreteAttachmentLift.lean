module

public import HigherToposTheory.Chapter3.OrdinaryWalkingAttachmentLift
import HigherToposTheory.Chapter1.WeakSaturationMinimality

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A functor out of an empty category into an ordinary category with
only identities lifts on the left of every object-surjective functor. -/
theorem hasLiftingProperty_of_isEmpty_to_discrete {A B X Y : Cat.{u, u}}
    (f : A ⟶ B) (p : X ⟶ Y) [IsEmpty A]
    (hp : Function.Surjective p.toFunctor.obj)
    (hB : ∀ {a b : B} (g : a ⟶ b), ∃ e : a = b, g = eqToHom e) :
    HasLiftingProperty f p := by
  refine ⟨fun {u v} sq ↦ ?_⟩
  let Z (a : B) := (hp (v.toFunctor.obj a)).choose
  let he (a : B) : p.toFunctor.obj (Z a) = v.toFunctor.obj a := (hp _).choose_spec
  let k {a b : B} (g : a ⟶ b) : Z a ⟶ Z b := eqToHom (congrArg Z (hB g).choose)
  let L : B ⥤ X :=
    { obj := Z
      map := k
      map_id := by
        intro a
        simp [k]
      map_comp := by
        intro a b c g g'
        obtain ⟨ea, rfl⟩ := hB g
        obtain ⟨eb, rfl⟩ := hB g'
        subst b
        subst c
        simp [k] }
  have hLeft : f ≫ L.toCatHom = u := by
    apply Cat.ext
    refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun a b g ↦ ?_)
    · exact False.elim (isEmptyElim a)
    · exact False.elim (isEmptyElim a)
  have hRight : L.toCatHom ≫ p = v := by
    apply Cat.ext
    refine CategoryTheory.Functor.ext he (fun a b g ↦ ?_)
    obtain ⟨e, rfl⟩ := hB g
    subst b
    change p.toFunctor.map (eqToHom (congrArg Z ((hB (𝟙 a)).choose))) =
      eqToHom (he a) ≫ v.toFunctor.map (𝟙 a) ≫ eqToHom (he a).symm
    simp only [eqToHom_map, v.toFunctor.map_id, Category.id_comp, eqToHom_trans]
  exact ⟨⟨L.toCatHom, hLeft, hRight⟩⟩

/-- A functor from the empty category into a discrete category is sent
to a Bergner cofibration by the original discrete enrichment. -/
theorem weakSaturation_bergnerGenerators_discrete_of_isEmpty_to_discrete {A B : Cat.{u, u}}
    (f : A ⟶ B) [IsEmpty A]
    (hB : ∀ {a b : B} (g : a ⟶ b), ∃ e : a = b, g = eqToHom e) :
    weakSaturation.{u} JoyalBergner.bergnerGenerators (discreteSimplicialMap f) := by
  let := JoyalBergner.isLocallyPresentable_smallSimplicialCategory.{u}
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
  intro P Q q hq
  apply (Adjunction.hasLiftingProperty_iff discreteSimplicialEnrichmentAdjunction f q).2
  exact hasLiftingProperty_of_isEmpty_to_discrete f _
    ((JoyalBergner.bergnerGenerators_rlp_iff q).1 hq).1 hB

end

end HigherToposTheory
