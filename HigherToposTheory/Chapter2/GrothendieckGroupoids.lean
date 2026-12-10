module

public import HigherToposTheory.Chapter2.NerveLeftFibrations
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic

/-!
# Grothendieck constructions of groupoid-valued functors

The projection from the ordinary Grothendieck construction of a
groupoid-valued diagram is cofibered in groupoids (HTT Example 2.1.1.2).
An ordinary base arrow lifts by an identity in the destination fiber.
The comparison of hom sets is bijective because the transported fiber
component of the first arrow is invertible.
-/

public section

open CategoryTheory

universe u v

namespace HigherToposTheory

variable {D : Type u} [Category.{v} D]

/-- The ordinary projection of a groupoid-valued Grothendieck construction is
cofibered in groupoids (HTT Example 2.1.1.2). -/
theorem cofiberedInGroupoids_grothendieck_forget (χ : D ⥤ Grpd.{v, u}) :
    CofiberedInGroupoids (Grothendieck.forget (χ ⋙ Grpd.forgetToCat)) := by
  let F := χ ⋙ Grpd.forgetToCat
  change CofiberedInGroupoids (Grothendieck.forget F)
  constructor
  · intro x y f
    exact ⟨⟨y, (F.map f).toFunctor.obj x.fiber⟩, ⟨f, 𝟙 _⟩, rfl, Category.comp_id f⟩
  · intro x y f z
    have groupoid : IsGroupoid (F.obj z.base) :=
      inferInstanceAs (IsGroupoid (Grpd.forgetToCat.obj (χ.obj z.base)))
    constructor
    · intro g h he
      have hb : g.base = h.base := congrArg (fun s => s.val.2) he
      have hc : f ≫ g = f ≫ h := congrArg (fun s => s.val.1) he
      obtain ⟨k, gFiber⟩ := g
      obtain ⟨l, hFiber⟩ := h
      change k = l at hb
      subst l
      have hs : (f ≫ (⟨k, gFiber⟩ : y ⟶ z)).fiber =
          (f ≫ (⟨k, hFiber⟩ : y ⟶ z)).fiber := by
        have hf := Grothendieck.congr hc
        let a := (F.map (f.base ≫ k)).toFunctor.obj x.fiber
        change _ = eqToHom (rfl : a = a) ≫ _ at hf
        rw [eqToHom_refl] at hf
        exact hf.trans (Category.id_comp _)
      have : IsIso ((F.map k).toFunctor.map f.fiber) := groupoid.all_isIso _
      refine Grothendieck.ext _ _ rfl ?_
      rw [Grothendieck.comp_fiber, Grothendieck.comp_fiber] at hs
      have hFiberEq : gFiber = hFiber := (cancel_epi _).mp ((cancel_epi _).mp hs)
      exact (Category.id_comp _).trans hFiberEq
    · rintro ⟨⟨g, k⟩, he⟩
      change y.base ⟶ z.base at k
      change f.base ≫ k = g.base at he
      have hsource :
          (F.map g.base).toFunctor.obj x.fiber =
            (F.map k).toFunctor.obj ((F.map f.base).toFunctor.obj x.fiber) := by
        rw [← he]
        simp
      let a := eqToHom hsource ≫ (F.map k).toFunctor.map f.fiber
      have : IsIso a := groupoid.all_isIso _
      let h : y ⟶ z := ⟨k, inv a ≫ g.fiber⟩
      refine ⟨h, Subtype.ext (Prod.ext (Grothendieck.ext (f ≫ h) g he ?_) rfl)⟩
      simpa only [a, Grothendieck.comp_fiber, h, Category.assoc, eqToHom_trans_assoc]
        using IsIso.hom_inv_id_assoc a g.fiber

/-- The nerve of the projection of a groupoid-valued Grothendieck construction
is a left fibration. -/
theorem isLeftFibration_nerveMap_grothendieck_forget (χ : D ⥤ Grpd.{v, u}) :
    IsLeftFibration (nerveMap (Grothendieck.forget (χ ⋙ Grpd.forgetToCat))) :=
  (cofiberedInGroupoids_iff_isLeftFibration_nerveMap _).mp
    (cofiberedInGroupoids_grothendieck_forget χ)

end HigherToposTheory
