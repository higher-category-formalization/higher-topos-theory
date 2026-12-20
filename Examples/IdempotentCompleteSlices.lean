module

import HigherToposTheory.Chapter4.StrongRetractionColimit
import HigherToposTheory.Chapter5.IdempotentCompleteSlices
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# The nonidentity idempotent in both slices of the walking retract

Use the original point diagram at the retract object `Y`. The unique arrows to
and from `Y` attach the same nonidentity idempotent to the two slices. The
extensions restrict to those attached diagrams by equality of simplicial maps.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)
open scoped Simplicial

namespace HigherToposTheory.Examples

open WalkingRetract

private abbrev star : WalkingIdempotent.{0} := SingleObj.star _
private abbrev ε : star ⟶ star := ULift.up WalkingIdempotentEnd.idempotent

private theorem idemFunctor_ext {F G : WalkingIdempotent.{0} ⥤ WalkingRetract}
    (h : F.obj star = G.obj star)
    (he : F.map ε = eqToHom h ≫ G.map ε ≫ eqToHom h.symm) : F = G := by
  refine CategoryTheory.Functor.ext (fun a ↦ by cases a; exact h) ?_
  rintro ⟨⟩ ⟨⟩ ⟨_ | _⟩
  · change F.map (𝟙 star) = eqToHom h ≫ G.map (𝟙 star) ≫ eqToHom h.symm
    simp
  · exact he

private theorem idemPlus_extend (F : Idempotent IdemPlus.{0}) :
    ∃ G : StrongRetractionDiagram IdemPlus.{0}, idemToIdemPlus ≫ G = F := by
  let f := (nerveFunctor.preimage
    (X := Cat.of WalkingIdempotent.{0}) (Y := Cat.of WalkingRetract) F).toFunctor
  have hf : nerveMap f = F := nerveFunctor.map_preimage
    (X := Cat.of WalkingIdempotent.{0}) (Y := Cat.of WalkingRetract) F
  suffices h : ∃ g : WalkingRetract ⥤ WalkingRetract, f = idemInclusion.{0} ⋙ g by
    obtain ⟨g, hg⟩ := h
    exact ⟨nerveMap g, (congrArg nerveMap hg).symm.trans hf⟩
  cases hx : f.obj star with
  | X =>
    rcases hom_X_X (eqToHom hx.symm ≫ f.map ε ≫ eqToHom hx) with he | he
    · refine ⟨(CategoryTheory.Functor.const WalkingRetract).obj X, idemFunctor_ext hx ?_⟩
      simpa [Category.assoc] using congrArg (fun a ↦ eqToHom hx ≫ a ≫ eqToHom hx.symm) he
    · refine ⟨𝟭 WalkingRetract, idemFunctor_ext hx ?_⟩
      change f.map ε = eqToHom hx ≫ e ≫ eqToHom hx.symm
      simpa [Category.assoc] using congrArg (fun a ↦ eqToHom hx ≫ a ≫ eqToHom hx.symm) he
  | Y =>
    refine ⟨(CategoryTheory.Functor.const WalkingRetract).obj Y, idemFunctor_ext hx ?_⟩
    have he := hom_Y_Y (eqToHom hx.symm ≫ f.map ε ≫ eqToHom hx)
    simpa [Category.assoc] using congrArg (fun a ↦ eqToHom hx ≫ a ≫ eqToHom hx.symm) he

private abbrev diagram : (Δ[0] : SSet.{0}) ⟶ IdemPlus.{0} := nervePoint Y

example :
    ∃ (F : Idempotent (simplicialOvercategory diagram))
      (F' : Idempotent (simplicialUndercategory diagram))
      (G : StrongRetractionDiagram (simplicialOvercategory diagram))
      (G' : StrongRetractionDiagram (simplicialUndercategory diagram)),
      F ≫ simplicialOvercategoryProjection diagram = idemToIdemPlus ∧
      F' ≫ simplicialUndercategoryProjection diagram = idemToIdemPlus ∧
      idemToIdemPlus ≫ G = F ∧ idemToIdemPlus ≫ G' = F' ∧
      idemToIdemPlus.app (op ⦋1⦌) (ComposableArrows.mk₁ ε) ≠
        ComposableArrows.mk₁ (𝟙 X) := by
  have := isIso_simplicialOvercategoryProjection_nerve_of_isTerminal isTerminalY.{0}
  have : IsIso (simplicialUndercategoryProjection diagram) := by
    change IsIso (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm (nerveVertex Y)))
    rw [SSet.yonedaEquiv_symm_zero]
    exact isIso_simplicialUndercategoryProjection_nerve_of_isInitial isInitialY.{0}
  let F := idemToIdemPlus ≫ inv (simplicialOvercategoryProjection diagram)
  let F' := idemToIdemPlus ≫ inv (simplicialUndercategoryProjection diagram)
  obtain ⟨over, under⟩ := idempotentComplete_slices diagram idemPlus_extend
  obtain ⟨G, hG⟩ := over F
  obtain ⟨G', hG'⟩ := under F'
  refine ⟨F, F', G, G', by simp [F], by simp [F'], hG, hG', ?_⟩
  change (nerveMap idemInclusion.{0}).app (op ⦋1⦌) (ComposableArrows.mk₁ ε) ≠ _
  rw [nerveMap_app_mk₁, idemInclusion_map_idempotent]
  intro h
  have he := CategoryTheory.Functor.congr_hom h (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  change e = 𝟙 X ≫ 𝟙 X ≫ 𝟙 X at he
  exact e_ne_id (by simpa only [Category.id_comp] using he)

end HigherToposTheory.Examples
