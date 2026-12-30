module

public import HigherToposTheory.Chapter5.FreeCocompletionProperty
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import all HigherToposTheory.Chapter5.FreeCocompletionProperty
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence

/-!
# Recognition of free cocompletions on homotopy classes of functors

Condition (2) of [HTT Proposition 5.3.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=430)
(April 2017, printed p. 412) asks for an equivalence of functor categories. We show that it is
enough to know, for every target `D`, that restriction along `j` is a bijection on homotopy classes
of functors (`IsFreeCocompletion.of_exists_of_unique`). The reason is that `Fun(X, D)` has the same
colimits as `D`, computed pointwise, so the hypothesis for the target `Fun(X, D)` is the statement
about homotopy classes of maps from `X` to the functor categories. The converse is
`IsFreeCocompletion.exists_extension` and `IsFreeCocompletion.areHomotopic_of_comp`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (exists_coherentCylinder_of_functionSpaceIsoClass_eq
  functionSpaceIsoClass_eq_of_coherentCylinder)
open scoped Simplicial

universe v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Exchanging the variables of a family of functors -/

/-- A family of functors `C ⟶ D` parametrized by `X`, as a functor from `C` to `Fun(X, D)`. -/
private def flipFamily {X C D : SSet.{v}} (b : X ⟶ (ihom C).obj D) : C ⟶ (ihom X).obj D :=
  curry ((β_ X C).hom ≫ uncurry b)

private theorem flipFamily_flipFamily {X C D : SSet.{v}} (b : X ⟶ (ihom C).obj D) :
    flipFamily (flipFamily b) = b := by
  rw [flipFamily, flipFamily, uncurry_curry, SymmetricCategory.symmetry_assoc, curry_uncurry]

private theorem flipFamily_pre {X C P D : SSet.{v}} (j : C ⟶ P) (b : X ⟶ (ihom P).obj D) :
    flipFamily (b ≫ (pre j).app D) = j ≫ flipFamily b := by
  rw [flipFamily, flipFamily, uncurry_pre_app, ← curry_natural_left,
    BraidedCategory.braiding_naturality_right_assoc]

private theorem flipFamily_eval {X C D : SSet.{v}} (b : X ⟶ (ihom C).obj D) (x : X _⦋0⦌) :
    flipFamily b ≫ evalAtVertex x D = (functionSpaceVertexEquiv C D).symm (b.app (op ⦋0⦌) x) := by
  obtain ⟨f, hf⟩ := (functionSpaceVertexEquiv C D).surjective (b.app (op ⦋0⦌) x)
  rw [← hf, Equiv.symm_apply_apply, comp_evalAtVertex, flipFamily, uncurry_curry, ← Category.assoc]
  have h : lift (SSet.const x) (𝟙 C) ≫ (β_ X C).hom =
      lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫
        C ◁ (SSet.const x : (Δ[0] : SSet.{v}) ⟶ X) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  have hu := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint f Δ[0]
  have hc : (SSet.const x : (Δ[0] : SSet.{v}) ⟶ X) ≫ b =
      SSet.yonedaEquiv.symm (functionSpaceVertexEquiv C D f) := by
    rw [SSet.const_comp, SSet.yonedaEquiv_symm_zero, hf]
  have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{v}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h0, Category.id_comp] at hu
  rw [h, Category.assoc, ← uncurry_natural_left, hc, hu, lift_fst_assoc, Category.id_comp]

private theorem AreHomotopic.flipFamily {X C D : SSet.{v}} [D.Quasicategory]
    {b b' : X ⟶ (ihom C).obj D} (h : AreHomotopic b b') :
    AreHomotopic (flipFamily b) (HigherToposTheory.flipFamily b') := by
  rw [areHomotopic_iff_functionSpaceIsoClass_eq] at h ⊢
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
  let σ : X ⊗ (C ⊗ coherentIso.{v}) ⟶ C ⊗ (X ⊗ coherentIso.{v}) :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
  have key (t : (coherentIso.{v}) _⦋0⦌) (a : X ⟶ (ihom C).obj D)
      (ha : lift (𝟙 X) (SSet.const t) ≫ H = a) :
      lift (𝟙 C) (SSet.const t) ≫ curry (σ ≫ uncurry H) = HigherToposTheory.flipFamily a := by
    subst ha
    rw [HigherToposTheory.flipFamily, ← curry_natural_left, uncurry_natural_left,
      ← Category.assoc, ← Category.assoc]
    congr 2
  exact functionSpaceIsoClass_eq_of_coherentCylinder _ (key _ _ h₀) (key _ _ h₁)

private theorem areHomotopic_flipFamily_iff {X C D : SSet.{v}} [D.Quasicategory]
    {b b' : X ⟶ (ihom C).obj D} :
    AreHomotopic (flipFamily b) (flipFamily b') ↔ AreHomotopic b b' :=
  ⟨fun h ↦ by simpa only [flipFamily_flipFamily] using h.flipFamily, AreHomotopic.flipFamily⟩

/-! ### Colimits in functor categories -/

variable {𝒦 : ObjectProperty SSet.{v}} {C P D : SSet.{v}} [D.Quasicategory]

private theorem admits_ihom (hD : AdmitsColimitsIndexedBy 𝒦 D) (X : SSet.{v}) :
    AdmitsColimitsIndexedBy 𝒦 ((ihom X).obj D) := fun _ hK d ↦
  exists_colimitDiagram_functorSimplicialSet d fun _ ↦ hD hK _

private theorem isColimitDiagram_flipFamily_iff (hD : AdmitsColimitsIndexedBy 𝒦 D) {X K : SSet.{v}}
    (hK : 𝒦 K) (b : X ⟶ (ihom C).obj D) (q : simplicialRightCone K ⟶ C) :
    IsColimitDiagram (q ≫ flipFamily b) ↔ ∀ x : X _⦋0⦌,
      IsColimitDiagram (q ≫ (functionSpaceVertexEquiv C D).symm (b.app (op ⦋0⦌) x)) := by
  refine (isColimitDiagram_functorSimplicialSet_iff (q ≫ flipFamily b) fun _ ↦ hD hK _).trans
    (forall_congr' fun x ↦ ?_)
  rw [← flipFamily_eval]
  exact Iff.of_eq (congrArg (IsColimitDiagram (K := K)) (Category.assoc _ _ _))

/-! ### The criterion -/

/-- **Recognition of free cocompletions.** Let `P` admit the colimits indexed by `𝒦` and let
`j : C ⟶ P` carry the diagrams in `R`, whose shapes belong to `𝒦`, to colimit diagrams. If for
every target `D` with these colimits each functor `C ⟶ D` carrying `R` to colimit diagrams extends
to a functor on `P` preserving the colimits indexed by `𝒦`, and this functor is unique up to
homotopy, then `j` has the universal property of HTT Proposition 5.3.6.2. -/
theorem IsFreeCocompletion.of_exists_of_unique {R : DiagramCollection C} {j : C ⟶ P}
    (hP : P.Quasicategory) (hA : AdmitsColimitsIndexedBy 𝒦 P) (hR : ∀ x ∈ R, 𝒦 x.1)
    (hj : CarriesToColimits R j)
    (hex : ∀ (D : SSet.{v}) [D.Quasicategory], AdmitsColimitsIndexedBy 𝒦 D → ∀ g : C ⟶ D,
      CarriesToColimits R g → ∃ f : P ⟶ D, PreservesColimitsIndexedBy 𝒦 f ∧ AreHomotopic (j ≫ f) g)
    (huniq : ∀ (D : SSet.{v}) [D.Quasicategory], AdmitsColimitsIndexedBy 𝒦 D → ∀ f f' : P ⟶ D,
      PreservesColimitsIndexedBy 𝒦 f → PreservesColimitsIndexedBy 𝒦 f' →
        AreHomotopic (j ≫ f) (j ≫ f') → AreHomotopic f f') :
    IsFreeCocompletion 𝒦 R j := by
  refine (IsFreeCocompletion.iff_restriction hR).2 ⟨hP, hA, hj, fun D _ hD ↦ ?_⟩
  let A := functorsPreservingColimits 𝒦 P D
  let B := functorsCarryingToColimits R D
  let ρ : (A : SSet.{v}) ⟶ B := freeCocompletionRestriction hR hj D
  have hρ : ρ ≫ B.ι = A.ι ≫ (pre j).app D := freeCocompletionRestriction_ι hR hj D
  let : (A : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  let : (B : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  refine (categoricalEquivalences_iff_postcomposition ρ).2 fun X ↦ ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨a, rfl⟩ := functionSpaceIsoClass_surjective _ _ x
    obtain ⟨a', rfl⟩ := functionSpaceIsoClass_surjective _ _ y
    rw [post_functionSpaceIsoClass, post_functionSpaceIsoClass,
      ← areHomotopic_iff_functionSpaceIsoClass_eq] at hxy
    rw [← areHomotopic_iff_functionSpaceIsoClass_eq]
    apply AreHomotopic.of_comp_isFullyFaithful (e := A.ι) (isFullyFaithful_fullSubcategory_ι _)
    have hpres (a : X ⟶ (A : SSet.{v})) : PreservesColimitsIndexedBy 𝒦 (flipFamily (a ≫ A.ι)) :=
      fun K hK q hq ↦ (isColimitDiagram_flipFamily_iff hD hK _ q).2 fun x ↦
        (mem_fullSubcategory_obj_zero _ _).1 (a.app (op ⦋0⦌) x).property hK q hq
    refine areHomotopic_flipFamily_iff.1
      (huniq _ (admits_ihom hD X) _ _ (hpres a) (hpres a') ?_)
    rw [← flipFamily_pre, ← flipFamily_pre, areHomotopic_flipFamily_iff, Category.assoc,
      Category.assoc, ← hρ]
    simpa only [Category.assoc] using hxy.comp_right B.ι
  · intro y
    obtain ⟨b, rfl⟩ := functionSpaceIsoClass_surjective _ _ y
    obtain ⟨f, hf, hfb⟩ := hex _ (admits_ihom hD X) (flipFamily (b ≫ B.ι)) fun K q hq ↦
      (isColimitDiagram_flipFamily_iff hD (hR _ hq) _ q).2 fun x ↦
        (mem_fullSubcategory_obj_zero _ _).1 (b.app (op ⦋0⦌) x).property q hq
    let a : X ⟶ (A : SSet.{v}) := Subcomplex.lift (flipFamily f)
      (range_le_fullSubcategory_of_vertices _ _ fun x K hK q hq ↦
        (isColimitDiagram_flipFamily_iff hD hK (flipFamily f) q).1
          (by rw [flipFamily_flipFamily]; exact hf hK q hq) x)
    refine ⟨functionSpaceIsoClass a, ?_⟩
    rw [post_functionSpaceIsoClass, ← areHomotopic_iff_functionSpaceIsoClass_eq]
    apply AreHomotopic.of_comp_isFullyFaithful (e := B.ι) (isFullyFaithful_fullSubcategory_ι _)
    refine areHomotopic_flipFamily_iff.1 ?_
    have ha : a ≫ A.ι = flipFamily f := Subcomplex.lift_ι _ _
    rw [Category.assoc, hρ, ← Category.assoc, ha, flipFamily_pre, flipFamily_flipFamily]
    exact hfb

end

end HigherToposTheory
