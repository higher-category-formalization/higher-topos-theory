module

import HigherToposTheory.Chapter7.NisnevichMayerVietoris
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Yoneda

/-!
# A nonmonic binary descent example

In the category of types, let the inclusion of the point `false` into
`Bool` be the first arrow. The second arrow sends two elements of `Fin 3`
to `false` and one to `true`. For the representable presheaf of maps
to `Bool`, the diagonal and the first-arrow part of the self-overlap are
jointly separating. The two cross-overlap equations force the values at
the first two elements to agree.

The elementary finite calculation follows
[the native source handoff on Hub #3771](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3771#issuecomment-7976993217).
The categorical caller uses the actual chosen pullbacks in `Type`
and the actual Yoneda presheaf.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open HigherToposTheory.NisnevichBinaryDescent

namespace HigherToposTheory.Examples.NisnevichBinaryDescent

def p (i : Fin 3) : Bool := decide (i = 2)

theorem not_injective : ¬ Function.Injective p := by
  intro h
  exact (by decide : (0 : Fin 3) ≠ 1) (h (by decide : p 0 = p 1))

theorem unique_glue (u : Bool) (v : Fin 3 → Bool) :
    (v 0 = u ∧ v 1 = u) ↔
    ∃! f : Bool → Bool, f false = u ∧ ∀ i, f (p i) = v i := by
  constructor
  · rintro ⟨h₀, h₁⟩
    let f : Bool → Bool := fun b ↦ if b then v 2 else u
    refine ⟨f, ⟨rfl, ?_⟩, ?_⟩
    · intro i
      have h : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
      rcases h i with rfl | rfl | rfl
      · exact h₀.symm
      · exact h₁.symm
      · rfl
    · intro g hg
      funext b
      cases b
      · exact hg.1
      · exact hg.2 2
  · rintro ⟨f, hf, _⟩
    exact ⟨(hf.2 0).symm.trans hf.1, (hf.2 1).symm.trans hf.1⟩

/-- Agreement on the diagonal alone does not force descent of arbitrary
sections along the nonmonic cover leg. -/
theorem bad_local_section :
    ∃ v : Fin 3 → Bool, (∀ i, v i = v i) ∧
      ∃ i k, p i = p k ∧ v i ≠ v k := by
  refine ⟨(fun i ↦ decide (i = 1)), fun _ ↦ rfl, 0, 1, ?_, ?_⟩ <;> decide

noncomputable section

def jHom : PUnit.{1} ⟶ Bool := TypeCat.ofHom (fun _ ↦ false)

def pHom : Fin 3 ⟶ Bool := TypeCat.ofHom p

abbrev F : (Type 0)ᵒᵖ ⥤ Type 0 := yoneda.obj Bool

instance : Mono jHom := (CategoryTheory.mono_iff_injective jHom).mpr
  (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- The second cover morphism is genuinely nonmonic in the category
of types. -/
theorem pHom_not_mono : ¬ Mono pHom := by
  intro h
  exact not_injective ((CategoryTheory.mono_iff_injective pHom).mp h)

private theorem pullback_point_ext {X Y Z : Type} (f : X ⟶ Z) (g : Y ⟶ Z)
    {a b : pullback f g} (h₁ : pullback.fst f g a = pullback.fst f g b)
    (h₂ : pullback.snd f g a = pullback.snd f g b) : a = b :=
  PullbackCone.IsLimit.type_ext (pullbackIsPullback f g) h₁ h₂

/-- Every point of the self-overlap lies in the diagonal or the part
over the first cover leg. -/
theorem self_overlap_point_cover (r : R pHom) :
    (∃ i : Fin 3, δ pHom i = r) ∨ ∃ s : S jHom pHom, sR jHom pHom s = r := by
  have he : pHom (r₁ pHom r) = pHom (r₂ pHom r) :=
    ConcreteCategory.congr_hom (pullback.condition (f := pHom) (g := pHom)) r
  cases hp : pHom (r₁ pHom r) with
  | false =>
    right
    let s : Types.PullbackObj jHom (r₁ pHom ≫ pHom) :=
      ⟨⟨PUnit.unit, r⟩, by simpa [jHom] using hp.symm⟩
    exact ⟨(Types.pullbackIsoPullback jHom (r₁ pHom ≫ pHom)).inv s, by
      exact Types.pullbackIsoPullback_inv_snd_apply _ _ s⟩
  | true =>
    left
    have hi : r₁ pHom r = 2 := of_decide_eq_true hp
    have hj : r₂ pHom r = 2 := of_decide_eq_true (he.symm.trans hp)
    refine ⟨2, pullback_point_ext pHom pHom ?_ ?_⟩
    · have h : δ pHom ≫ r₁ pHom = 𝟙 _ := by simp [δ, r₁]
      exact (ConcreteCategory.congr_hom h 2).trans hi.symm
    · have h : δ pHom ≫ r₂ pHom = 𝟙 _ := by simp [δ, r₂]
      exact (ConcreteCategory.congr_hom h 2).trans hj.symm

/-- The presheaf of maps to Bool is separated for the actual two-arrow
self-overlap covering pair. -/
theorem diagonal_separated : DiagonalSeparated jHom pHom F := by
  intro a b hd hs
  apply ConcreteCategory.hom_ext
  intro r
  rcases self_overlap_point_cover r with ⟨i, rfl⟩ | ⟨s, rfl⟩
  · exact ConcreteCategory.congr_hom hd i
  · exact ConcreteCategory.congr_hom hs s

/-- Compatible local morphisms into Bool glue uniquely over the literal
binary covering family. -/
theorem binary_sheaf : BinarySheaf jHom pHom F := by
  intro u v h
  change PUnit.{1} ⟶ Bool at u
  change Fin 3 ⟶ Bool at v
  have h0 : v 0 = u PUnit.unit := by
    have eq := h.2.1 (T := PUnit) (𝟙 _) (TypeCat.ofHom fun _ ↦ (0 : Fin 3)) (by
      ext x
      rfl)
    exact (ConcreteCategory.congr_hom eq PUnit.unit).symm
  have h1 : v 1 = u PUnit.unit := by
    have eq := h.2.1 (T := PUnit) (𝟙 _) (TypeCat.ofHom fun _ ↦ (1 : Fin 3)) (by
      ext x
      rfl)
    exact (ConcreteCategory.congr_hom eq PUnit.unit).symm
  obtain ⟨f, hf, hu⟩ := (unique_glue (u PUnit.unit) (fun i ↦ v i)).mp ⟨h0, h1⟩
  refine ⟨TypeCat.ofHom f, ⟨?_, ?_⟩, ?_⟩
  · apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    exact hf.1
  · apply ConcreteCategory.hom_ext
    intro i
    exact hf.2 i
  · intro g hg
    change Bool ⟶ Bool at g
    apply ConcreteCategory.hom_ext
    intro b
    exact congrFun (hu (fun a ↦ g a) ⟨
      ConcreteCategory.congr_hom hg.1 PUnit.unit, ConcreteCategory.congr_hom hg.2⟩) b

/-- The actual finite binary presieve satisfies the usual sheaf condition. -/
theorem binary_presieve_isSheafFor : (binaryPresieve jHom pHom).IsSheafFor F :=
  (binarySheaf_iff_isSheafFor jHom pHom F).1 binary_sheaf

/-- The diagonal and the first-arrow part form a separating presieve in the
usual Mathlib sense. -/
theorem separating_presieve_isSeparatedFor :
    (binaryPresieve (δ pHom) (sR jHom pHom)).IsSeparatedFor F := by
  intro x a b ha hb
  apply diagonal_separated
  · exact (ha _ (Presieve.ofArrows.mk WalkingPair.left)).trans
      (hb _ (Presieve.ofArrows.mk WalkingPair.left)).symm
  · exact (ha _ (Presieve.ofArrows.mk WalkingPair.right)).trans
      (hb _ (Presieve.ofArrows.mk WalkingPair.right)).symm

/-- For the actual Yoneda presheaf and the actual self-overlap, the
diagonal restrictions of two distinct sections can coincide. This
detects why the second separating arrow is needed. -/
theorem diagonal_only_not_separating :
    ∃ a b : F.obj (op (R pHom)),
      restrict F (δ pHom) a = restrict F (δ pHom) b ∧ a ≠ b := by
  let v : Fin 3 ⟶ Bool := TypeCat.ofHom (fun i ↦ decide (i = 1))
  refine ⟨restrict F (r₁ pHom) v, restrict F (r₂ pHom) v, ?_, ?_⟩
  · simp [restrict_comp, δ, r₁, r₂]
  · intro e
    change r₁ pHom ≫ v = r₂ pHom ≫ v at e
    let t : Types.PullbackObj pHom pHom := ⟨⟨0, 1⟩, by decide⟩
    let r := (Types.pullbackIsoPullback pHom pHom).inv t
    have h₀ : r₁ pHom r = 0 := Types.pullbackIsoPullback_inv_fst_apply _ _ t
    have h₁ : r₂ pHom r = 1 := Types.pullbackIsoPullback_inv_snd_apply _ _ t
    have h := ConcreteCategory.congr_hom e r
    change v (r₁ pHom r) = v (r₂ pHom r) at h
    rw [h₀, h₁] at h
    exact (by decide : v 0 ≠ v 1) h

/-- The actual square evaluated by the Yoneda presheaf is a pullback,
although the right cover leg is nonmonic. -/
noncomputable def actual_sectionConeIsLimit : IsLimit (sectionCone jHom pHom F) :=
  sectionConeIsLimit jHom pHom F diagonal_separated binary_sheaf


/-- The actual mapped opposite square satisfies the stock pullback predicate. -/
theorem actual_square_isPullback : ((coverSquare jHom pHom).op.map F).IsPullback := by
  apply Square.IsPullback.mk
  exact actual_sectionConeIsLimit

end

end HigherToposTheory.Examples.NisnevichBinaryDescent
