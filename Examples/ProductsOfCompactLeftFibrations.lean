module

import all Examples.KappaCompactLeftFibrations
import all HigherToposTheory.Chapter5.CompactOpenSpaces
import HigherToposTheory.Chapter5.CompactLeftFibrationLimits

/-!
# Finite and infinite products of compact left fibrations

Over the nerve of the opens of `ℕ`, the opens containing a fixed `U` form a left fibration, and the
product over the base of the left fibrations for a family `U i` consists of the opens containing
all `U i`. The points `{n + 1}` have compact left fibrations. Finite products of them are compact,
as HTT Lemma 5.3.4.8 (3) says for `κ = ℵ₀`. The product over all `n` is the left fibration of the
opens containing the whole ray, which is not compact. So the bound on the size of the index cannot
be dropped.
-/

open CategoryTheory CategoryTheory.Limits MorphismProperty Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.ProductsOfCompactLeftFibrations

open KappaCompactLeftFibrations

noncomputable section

/-- A map to the nerve of the opens lifts to the opens containing `U` as soon as the first vertex
of every simplex contains `U`. -/
private theorem exists_lift {K : SSet.{0}} (f : K ⟶ B) (U : Opens ℕ)
    (h : ∀ (d : SimplexCategoryᵒᵖ) (s : K.obj d), U ≤ (f.app d s).obj 0) :
    ∃ l : K ⟶ (under U).left, l ≫ (under U).hom = f := by
  let : Mono (under U).hom := mono_underProjection U
  let t := SSet.Subcomplex.toRange (under U).hom
  have : IsIso t := by infer_instance
  have hf : SSet.Subcomplex.range f ≤ SSet.Subcomplex.range (under U).hom := by
    rintro d _ ⟨s, rfl⟩
    exact (underProjection_app_range U _).2 ⟨homOfLE (h d s)⟩
  refine ⟨SSet.Subcomplex.lift f hf ≫ inv t, ?_⟩
  have ht : inv t ≫ (under U).hom = (SSet.Subcomplex.range (under U).hom).ι := by
    rw [IsIso.inv_comp_eq]
    rfl
  rw [Category.assoc, ht]
  rfl

private theorem le_of_lift {K : SSet.{0}} {f : K ⟶ B} {U : Opens ℕ}
    (l : K ⟶ (under U).left) (hl : l ≫ (under U).hom = f)
    {d : SimplexCategoryᵒᵖ} (s : K.obj d) : U ≤ (f.app d s).obj 0 := by
  subst hl
  obtain ⟨g⟩ := (underProjection_app_range U _).1 ⟨l.app d s, rfl⟩
  exact leOfHom g

private instance (U : Opens ℕ) (K : Over B) : Subsingleton (K ⟶ under U) where
  allEq f g := by
    let : Mono (under U).hom := mono_underProjection U
    exact Over.OverMorphism.ext
      ((cancel_mono (under U).hom).1 ((Over.w f).trans (Over.w g).symm))

/-- Opens containing every `U i` are the opens containing the union. -/
private theorem nonempty_iso_pi {I : Type} (U : I → Opens ℕ) :
    Nonempty (under (⨆ i, U i) ≅ ∏ᶜ fun i ↦ under (U i)) := by
  have hproj (i : I) : Nonempty (under (⨆ i, U i) ⟶ under (U i)) := by
    obtain ⟨l, hl⟩ := exists_lift (under (⨆ i, U i)).hom (U i)
      fun _ s ↦ (le_iSup U i).trans (le_of_lift (𝟙 _) (Category.id_comp _) s)
    exact ⟨Over.homMk l hl⟩
  have hlift : Nonempty ((∏ᶜ fun i ↦ under (U i)) ⟶ under (⨆ i, U i)) := by
    obtain ⟨l, hl⟩ := exists_lift (∏ᶜ fun i ↦ under (U i)).hom (⨆ i, U i)
      fun _ s ↦ iSup_le fun i ↦ le_of_lift (Pi.π (fun i ↦ under (U i)) i).left (Over.w _) s
    exact ⟨Over.homMk l hl⟩
  obtain ⟨b⟩ := hlift
  exact ⟨⟨Pi.lift fun i ↦ (hproj i).some, b, Subsingleton.elim _ _,
    Pi.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _⟩⟩

private theorem compact_iff_of_iso {P Q : Over B} (e : P ≅ Q) (hP : leftFibrations P.hom) :
    IsKappaCompactLeftFibration.{0, 1, 0} κ P ↔ IsKappaCompactLeftFibration.{0, 1, 0} κ Q := by
  have hQ : leftFibrations Q.hom := by
    rw [← Over.w e.inv]
    exact leftFibrations.comp_mem _ _ (leftFibrations.of_isIso _) hP
  exact (LeftFibrationCovariantZigzag.of_iso e hQ).isKappaCompactLeftFibration_iff hP hQ

private def point (n : ℕ) : Opens ℕ := ⟨{n + 1}, isOpen_discrete _⟩

private theorem compact_point (n : ℕ) : IsKappaCompactLeftFibration.{0, 1, 0} κ (under (point n)) :=
  under_compact (U := point n) isCompact_singleton

private theorem iSup_point : ⨆ n, point n = ray := by
  ext x
  simp only [Opens.coe_iSup, Set.mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    obtain rfl : x = n + 1 := hn
    exact Nat.succ_pos n
  · intro hx
    exact ⟨x - 1, (Nat.succ_pred_eq_of_pos hx).symm⟩

/-- Finitely many points have a compact product. -/
theorem compact_finite_product (I : Type) [Finite I] (n : I → ℕ) :
    IsKappaCompactLeftFibration.{0, 1, 0} κ (∏ᶜ fun i ↦ under (point (n i))) :=
  .piObj (compact_point 0).1 (hasCardinalLT_of_finite I κ le_rfl) fun i ↦ compact_point (n i)

/-- The product of the compact left fibrations of all points of the ray is not compact. -/
theorem not_compact_infinite_product :
    ¬ IsKappaCompactLeftFibration.{0, 1, 0} κ (∏ᶜ fun n : ℕ ↦ under (point n)) := by
  obtain ⟨e⟩ := nonempty_iso_pi point
  rw [← compact_iff_of_iso e (left_under _), iSup_point]
  exact under_ray_not_compact

-- The lemma on products recovers that the open `{1, 2}` is a compact object.
example : IsKappaCompactObject.{0, 1, 0} κ (nerveVertex (point 0 ⊔ point 1) : B _⦋0⦌) := by
  rw [isKappaCompactObject_iff_isKappaCompactLeftFibration, sup_comm]
  obtain ⟨e⟩ := nonempty_iso_pi fun b : Bool ↦ point (cond b 1 0)
  have h := (compact_iff_of_iso e (left_under _)).2 (compact_finite_product Bool _)
  rwa [iSup_bool_eq] at h

end

end HigherToposTheory.Examples.ProductsOfCompactLeftFibrations
