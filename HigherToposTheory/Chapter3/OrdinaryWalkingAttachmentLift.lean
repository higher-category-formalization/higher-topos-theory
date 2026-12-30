module

public import HigherToposTheory.Chapter3.DiscreteEnrichmentColimits
public import HigherToposTheory.Chapter2.JoyalBergnerComparison
import all HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import HigherToposTheory.Chapter1.WeakSaturationMinimality

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A B X Y : Cat.{u, u}} (f : A ⟶ B) (p : X ⟶ Y)
  [f.toFunctor.Faithful] [p.toFunctor.Full]

/-- The ordinary lift for an inclusion which fixes objects and whose
codomain has no pair of composable nonidentity arrows. The chosen lift
agrees with the prescribed old arrows. -/
theorem hasLiftingProperty_of_bijective_obj_no_composable_arrows
    (hObj : Function.Bijective f.toFunctor.obj)
    (hShape : ∀ {a b c : B} (g : a ⟶ b) (h : b ⟶ c),
      (∃ e : a = b, g = eqToHom e) ∨ (∃ e : b = c, h = eqToHom e)) :
    HasLiftingProperty f p := by
  classical
  refine ⟨fun {u v} sq ↦ ?_⟩
  let e : A ≃ B := Equiv.ofBijective f.toFunctor.obj hObj
  let F := f.toFunctor
  let P := p.toFunctor
  let U := u.toFunctor
  let V := v.toFunctor
  have w : U ⋙ P = F ⋙ V := congrArg Cat.Hom.toFunctor sq.w
  let W (b : B) : X := U.obj (e.symm b)
  let η (b : B) : F.obj (e.symm b) = b := e.apply_symm_apply b
  let ε (a : A) : e.symm (F.obj a) = a := e.symm_apply_apply a
  let H (b : B) : P.obj (W b) = V.obj b :=
    (Functor.congr_obj w (e.symm b)).trans (congrArg V.obj (η b))
  let image {b c : B} (g : e.symm b ⟶ e.symm c) : b ⟶ c :=
    eqToHom (η b).symm ≫ F.map g ≫ eqToHom (η c)
  have image_inj {b c : B} : Function.Injective (image (b := b) (c := c)) := by
    intro g h hh
    apply F.map_injective
    apply (cancel_epi (eqToHom (η b).symm)).1
    apply (cancel_mono (eqToHom (η c))).1
    simpa only [Category.assoc] using hh
  let liftMap {b c : B} (g : b ⟶ c) : W b ⟶ W c :=
    if h : ∃ t, image t = g then U.map h.choose
    else P.preimage (eqToHom (H b) ≫ V.map g ≫ eqToHom (H c).symm)
  have liftMap_image {b c : B} (g : e.symm b ⟶ e.symm c) : liftMap (image g) = U.map g := by
    let h : ∃ t, image t = image g := ⟨g, rfl⟩
    change (if ht : ∃ t, image t = image g then U.map ht.choose else _) = _
    rw [dite_eq_left h]
    exact congrArg U.map (image_inj h.choose_spec)
  have liftMap_id (b : B) : liftMap (𝟙 b) = 𝟙 (W b) := by
    have h : image (𝟙 (e.symm b)) = 𝟙 b := by
      change eqToHom (η b).symm ≫ F.map (𝟙 _) ≫ eqToHom (η b) = _
      rw [F.map_id, Category.id_comp, eqToHom_trans]
      rfl
    rw [← h, liftMap_image, U.map_id]
  let L : B ⥤ X :=
    { obj := W
      map := liftMap
      map_id := liftMap_id
      map_comp := by
        intro a b c g h
        rcases hShape g h with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
        · subst b
          simp only [eqToHom_refl, Category.id_comp, liftMap_id]
        · subst c
          simp only [eqToHom_refl, Category.comp_id, liftMap_id] }
  have fac_left : F ⋙ L = U := by
    let h (a : A) : (F ⋙ L).obj a = U.obj a := congrArg U.obj (ε a)
    refine CategoryTheory.Functor.ext h (fun a b g ↦ ?_)
    let t := eqToHom (ε a) ≫ g ≫ eqToHom (ε b).symm
    have ht : image t = F.map g := by
      change eqToHom (η (F.obj a)).symm ≫ F.map t ≫ eqToHom (η (F.obj b)) = _
      simp only [t, F.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      simp
    change liftMap (F.map g) = eqToHom (h a) ≫ U.map g ≫ eqToHom (h b).symm
    rw [← ht, liftMap_image]
    dsimp only [t]
    rw [U.map_comp, U.map_comp, eqToHom_map, eqToHom_map]
  have fac_right : L ⋙ P = V := by
    refine CategoryTheory.Functor.ext H (fun a b g ↦ ?_)
    change P.map (liftMap g) = eqToHom (H a) ≫ V.map g ≫ eqToHom (H b).symm
    by_cases h : ∃ t, image t = g
    · obtain ⟨t, rfl⟩ := h
      rw [liftMap_image]
      have ht := CategoryTheory.Functor.congr_hom w t
      change P.map (U.map t) = eqToHom (Functor.congr_obj w (e.symm a)) ≫
        V.map (F.map t) ≫ eqToHom (Functor.congr_obj w (e.symm b)).symm at ht
      rw [ht]
      simp only [image, V.map_comp, eqToHom_map, Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans]
    · change P.map (if h : ∃ t, image t = g then U.map h.choose else
          P.preimage (eqToHom (H a) ≫ V.map g ≫ eqToHom (H b).symm)) = _
      rw [dite_eq_right h, P.map_preimage]
  exact ⟨⟨L.toCatHom, Cat.ext fac_left, Cat.ext fac_right⟩⟩

/-- In degree zero the right lifting class of the Bergner generators
is full, because its maps on original homs admit simplicial sections. -/
theorem simplicialEnrichmentVertices_full_of_bergnerGenerators_rlp
    {K L : SmallSimplicialCategory.{u}} (q : K ⟶ L) (hq : JoyalBergner.bergnerGenerators.rlp q) :
    ((simplicialEnrichmentVertices.map q).toFunctor).Full where
  map_surjective {a b} u := by
    obtain ⟨s, hs⟩ := exists_section_of_rlp_monomorphisms
      (((JoyalBergner.bergnerGenerators_rlp_iff q).1 hq).2 a b)
    exact ⟨s.app (op ⦋0⦌) u, congrArg (fun q' ↦ q'.app (op ⦋0⦌) u) hs⟩

/-- A faithful inclusion with bijective objects and no composable
nonidentity arrows in its target is a Bergner cofibration on discrete
enrichment. -/
theorem weakSaturation_bergnerGenerators_discrete_of_no_composable_arrows
    {K L : Cat.{u, u}} (f : K ⟶ L) [f.toFunctor.Faithful]
    (hObj : Function.Bijective f.toFunctor.obj)
    (hShape : ∀ {a b c : L} (g : a ⟶ b) (h : b ⟶ c),
      (∃ e : a = b, g = eqToHom e) ∨ (∃ e : b = c, h = eqToHom e)) :
    weakSaturation.{u} JoyalBergner.bergnerGenerators (discreteSimplicialMap f) := by
  let := JoyalBergner.isLocallyPresentable_smallSimplicialCategory.{u}
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
  intro P Q q hq
  refine (Adjunction.hasLiftingProperty_iff discreteSimplicialEnrichmentAdjunction f q).2 ?_
  let := simplicialEnrichmentVertices_full_of_bergnerGenerators_rlp q hq
  exact hasLiftingProperty_of_bijective_obj_no_composable_arrows f _ hObj hShape

end

end HigherToposTheory
