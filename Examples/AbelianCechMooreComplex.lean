module

import HigherToposTheory.Chapter5.AbelianCechMooreComplex
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Data.ZMod.Basic

/-!
# Normalized Čech complexes of abelian groups

Discriminating cases for `HigherToposTheory.Chapter5.AbelianCechMooreComplex`, taken from
[Hub #4093](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4093).

* The reduction `ℤ ↠ ℤ/2` is epi, so its normalized Čech augmentation is a quasi-isomorphism.
  After `Hom(ℤ/2, -)` it is not: every homomorphism `ℤ/2 → ℤ` vanishes, while the identity of
  `ℤ/2` does not. So `ℤ/2` is not projective.
* The non-epi `0 → ℤ` has a normalized Čech augmentation that is not a quasi-isomorphism.
* A moving map of arrows over the first projection `ℤ × ℤ → ℤ`, which negates the second
  coordinate of the source and fixes the target, acts on the normalized complex by that
  negation in degree zero and on the kernel in degree one. It is not the identity in either
  degree.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology
open HigherToposTheory.AbelianCechMooreComplex

namespace HigherToposTheory.Examples.AbelianCechMooreComplex

/-- The reduction `ℤ → ℤ/2`. -/
abbrev reduction : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ZMod 2) :=
  AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))

instance : Epi reduction :=
  (AddCommGrpCat.epi_iff_surjective _).2 fun y => by
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective (n := 2) (y : ZMod 2)
    exact ⟨x, hx⟩

/-- The normalized Čech augmentation of the epimorphism `ℤ ↠ ℤ/2` is a quasi-isomorphism. -/
example : QuasiIso (cechAugmentation (Arrow.mk reduction)) :=
  (quasiIso_cechAugmentation_iff _).2 (inferInstanceAs (Epi reduction))

/-- Every homomorphism `ℤ/2 → ℤ` is zero. -/
theorem hom_zmod_two_int_eq_zero (g : ZMod 2 →+ ℤ) : g = 0 := by
  ext x
  have h : (2 : ℤ) • g x = 0 := by
    rw [← map_zsmul, show (2 : ℤ) • x = 0 from by
      rw [zsmul_eq_mul]
      exact (show ((2 : ℤ) : ZMod 2) = 0 from rfl) ▸ zero_mul x, map_zero]
  simpa using h

/-- `Hom(ℤ/2, -)` does not carry `ℤ ↠ ℤ/2` to an epimorphism. -/
theorem not_epi_hom_reduction :
    ¬ Epi ((preadditiveCoyoneda.obj (op (AddCommGrpCat.of (ZMod 2)))).map reduction) := by
  rw [AddCommGrpCat.epi_iff_surjective]
  rintro hsurj
  obtain ⟨g, hg⟩ := hsurj (𝟙 (AddCommGrpCat.of (ZMod 2)))
  let g' : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of ℤ := g
  have hg' : (g' ≫ reduction).hom (1 : ZMod 2) = 1 :=
    congrArg (fun φ : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of (ZMod 2) => φ.hom 1) hg
  have hzero : g'.hom (1 : ZMod 2) = 0 := by
    rw [hom_zmod_two_int_eq_zero g'.hom]
    rfl
  change reduction.hom (g'.hom 1) = 1 at hg'
  rw [hzero, map_zero] at hg'
  exact absurd hg' (by decide)

/-- After `Hom(ℤ/2, -)`, the normalized Čech augmentation of `ℤ ↠ ℤ/2` is no longer a
quasi-isomorphism, although `ℤ ↠ ℤ/2` is epi. -/
example : ¬ QuasiIso (normalizedAugmentation
    ((SimplicialObject.Augmented.whiskeringObj _ AddCommGrpCat
      (preadditiveCoyoneda.obj (op (AddCommGrpCat.of (ZMod 2))))).obj
        (Arrow.mk reduction).augmentedCechNerve)) := by
  rw [quasiIso_mappedAugmentation_iff]
  exact not_epi_hom_reduction

/-- Consequently `ℤ/2` is not projective among abelian groups. -/
example : ¬ Projective (AddCommGrpCat.of (ZMod 2)) := by
  intro h
  have := (projective_iff_quasiIso_homCechAugmentation _).1 h reduction
  rw [quasiIso_mappedAugmentation_iff] at this
  exact not_epi_hom_reduction this

/-- The zero map `0 → ℤ`. -/
abbrev fromZero : AddCommGrpCat.of PUnit ⟶ AddCommGrpCat.of ℤ := 0

/-- The normalized Čech augmentation of the non-epi `0 → ℤ` is not a quasi-isomorphism. -/
example : ¬ QuasiIso (cechAugmentation (Arrow.mk fromZero)) := by
  rw [quasiIso_cechAugmentation_iff, AddCommGrpCat.epi_iff_surjective]
  rintro hsurj
  obtain ⟨x, hx⟩ := hsurj (1 : ℤ)
  change (0 : ℤ) = 1 at hx
  exact absurd hx (by decide)

/-- The first projection `ℤ × ℤ → ℤ`. -/
abbrev firstProj : AddCommGrpCat.of (ℤ × ℤ) ⟶ AddCommGrpCat.of ℤ :=
  AddCommGrpCat.ofHom (AddMonoidHom.fst ℤ ℤ)

/-- Negation of the second coordinate. -/
abbrev negSecond : AddCommGrpCat.of (ℤ × ℤ) ⟶ AddCommGrpCat.of (ℤ × ℤ) :=
  AddCommGrpCat.ofHom ((AddMonoidHom.fst ℤ ℤ).prod (-AddMonoidHom.snd ℤ ℤ))

/-- The moving map of arrows `(negSecond, 𝟙)` from the first projection to itself. -/
abbrev moving : Arrow.mk firstProj ⟶ Arrow.mk firstProj :=
  Arrow.homMk negSecond (𝟙 _) (by ext; rfl)

theorem negSecond_ne_id : negSecond ≠ 𝟙 _ := by
  intro h
  have := congrArg (fun φ => φ.hom ((0 : ℤ), (1 : ℤ))) h
  exact absurd this (by decide)

/-- The second coordinate inclusion `ℤ → ℤ × ℤ` lands in the kernel of the first projection. -/
noncomputable abbrev intoKernel : AddCommGrpCat.of ℤ ⟶ kernel firstProj :=
  kernel.lift _ (AddCommGrpCat.ofHom (AddMonoidHom.inr ℤ ℤ)) (by ext; rfl)

/-- The map of normalized Čech complexes induced by `moving` is `negSecond` in degree zero, and
in degree one it is the induced map of kernels, which negates the second-coordinate kernel
element. Neither component is the identity. -/
example :
    (normalizedIso (Arrow.mk firstProj)).inv.f 0 ≫
        ((normalizedMooreComplex _).map (Arrow.mapCechNerve moving)).f 0 ≫
          (normalizedIso (Arrow.mk firstProj)).hom.f 0 = negSecond ∧
      negSecond ≠ 𝟙 _ ∧
      ((degreeOneIso (Arrow.mk firstProj)).inv ≫
          ((normalizedMooreComplex _).map (Arrow.mapCechNerve moving)).f 1 ≫
            (degreeOneIso (Arrow.mk firstProj)).hom) ≫ kernel.ι firstProj =
        kernel.ι firstProj ≫ negSecond ∧
      intoKernel ≫ kernel.ι firstProj ≫ negSecond ≠ intoKernel ≫ kernel.ι firstProj := by
  have nat := normalizedIso_hom_naturality moving
  refine ⟨?_, negSecond_ne_id, ?_, ?_⟩
  · have h0 := congrArg (fun φ => (normalizedIso _).inv.f 0 ≫ φ.f 0) nat
    simp only [HomologicalComplex.comp_f] at h0
    rw [h0, ← Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
      HomologicalComplex.id_f, Category.id_comp]
    rfl
  · have h1 : ((normalizedMooreComplex _).map (Arrow.mapCechNerve moving)).f 1 ≫
        (degreeOneIso (Arrow.mk firstProj)).hom =
          (degreeOneIso (Arrow.mk firstProj)).hom ≫
            kernel.map firstProj firstProj negSecond (𝟙 _) moving.w.symm :=
      congrArg (fun φ => φ.f 1) nat
    rw [Category.assoc, Category.assoc, reassoc_of% h1, Iso.inv_hom_id_assoc]
    simp
  · rw [kernel.lift_ι_assoc, kernel.lift_ι]
    intro h
    have := congrArg (fun φ => φ.hom (1 : ℤ)) h
    exact absurd this (by decide)

end HigherToposTheory.Examples.AbelianCechMooreComplex
