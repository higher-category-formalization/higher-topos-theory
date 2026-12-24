module

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter6.EtaleCoproducts
import HigherToposTheory.Chapter6.EtaleOverCoproducts
import HigherToposTheory.Chapter6.EtaleProductProjections
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter7.CoproductHomotopyDimension
import HigherToposTheory.Chapter7.GeometricMorphismClasses
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.OpenSubsetSlices

/-!
# The coproduct of two copies of the ∞-topos of spaces

Let `𝒮` be the ∞-topos of spaces.

* The cone point of a coproduct diagram of two copies of `𝒮` in `RTop^ét` is equivalent to `𝒮 × 𝒮`.
* The inclusion with inverse image `(K₀, K₁) ↦ K_b` is étale over the object `U` with `U_b` a point
  and the other component empty: the slice `(𝒮 × 𝒮)_{/U}` is equivalent to `𝒮` by the projection.
* The fold map `𝒮 ⊔ 𝒮 ⟶ 𝒮`, whose inverse image is the diagonal functor `K ↦ (K, K)`, is étale,
  because its restrictions to the two copies of `𝒮` are identities.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

namespace HigherToposTheory.Examples.EtaleCoproducts

private abbrev Two : Type 1 := ULift.{1} Bool

/-- The underlying ∞-category of the coproduct. -/
private abbrev twoCopies : SSet.{1} := ∏ᶜ fun _ : Two ↦ spaces.{0}

private abbrev point : spaces.{0} _⦋0⦌ := spaces.ofKan onePointSpace

private abbrev empty : spaces.{0} _⦋0⦌ := spaces.ofKan presheaves.emptySpace

private theorem isInitial_empty :
    LeanFormalizations.Quasicategories.IsInitial spaces.{0} empty := by
  refine (isInitial_spaces_iff_isEmpty _).2 ?_
  rw [spaces.vertexEquiv_ofKan]
  exact inferInstanceAs (IsEmpty PEmpty)

/-- The object of `𝒮 × 𝒮` with a point in place `b` and the empty space in the other place. -/
private def U (b : Two) : (Δ[0] : SSet.{1}) ⟶ twoCopies :=
  Pi.lift fun c ↦ SSet.const (if b = c then point else empty)

/-- The slice of `𝒮 × 𝒮` over `(point, ∅)` or `(∅, point)` is `𝒮`, by the projection to the
factor with the point. -/
example (b : Two) : categoricalEquivalences
    (simplicialOvercategoryProjection (U b) ≫ Pi.π (fun _ : Two ↦ spaces.{0}) b) :=
  (exists_sliceEquivalence_π (fun _ ↦ isInfinityTopos_spaces) b
    (U := fun c ↦ if b = c then point else empty) (by simpa using isFinal_onePointSpace)
    fun c hc ↦ by simpa [hc] using isInitial_empty).1

/-- The inverse image `K ↦ (K, K)` of the fold map is étale. -/
theorem isEtaleInverseImage_diagonal :
    IsEtaleInverseImage (Pi.lift fun _ : Two ↦ 𝟙 spaces.{0}) := by
  refine (isEtaleInverseImage_pi_iff isInfinityTopos_spaces fun _ ↦ isInfinityTopos_spaces).2
    fun b ↦ ?_
  rw [Pi.lift_comp_π]
  exact EtaleSliceFibration.GeometricMorphism.isEtale_of_categoricalEquivalences_pushforward
    (identityGeometricMorphism isInfinityTopos_spaces) (categoricalEquivalences.id_mem _)

/-- The ∞-topos of spaces as an object of `RTop^ét`. -/
private def spacesVertex : (rTopEt.{0} : SSet.{2}) _⦋0⦌ :=
  ⟨toposVertex isInfinityTopos_spaces, mem_rTopEt_vertex _⟩

private theorem vertexCarrier_spacesVertex : vertexCarrier spacesVertex.1.1 = spaces.{0} :=
  congrArg Subtype.val (Equiv.apply_symm_apply catInfinity.vertexEquiv.{1}
    (toSmallQuasicategory isInfinityTopos_spaces))

/-- The coproduct of two copies of `𝒮` in `RTop^ét` is `𝒮 × 𝒮`. -/
example : ∃ q : simplicialJoin (nerve (Discrete (ULift.{2} Bool))) (Δ[0] : SSet.{2}) ⟶
      (rTopEt.{0} : SSet.{2}),
    colimitConeDiagram q = discreteDiagram (fun _ ↦ spacesVertex) ∧ IsCoproductDiagram q ∧
      ∃ e : vertexCarrier (colimitConeApex q).1.1 ⟶ twoCopies, categoricalEquivalences e := by
  obtain ⟨q, hb, hq⟩ := admitsSmallCoproducts_rTopEt.{0} (ULift.{2} Bool) fun _ ↦ spacesVertex
  have hQ := preservesSmallCoproducts_rTopEt_ι.{0} _ q hq
  refine ⟨q, hb, hq, ?_⟩
  let σ : Two ≃ ULift.{2} Bool := Equiv.ulift.trans Equiv.ulift.symm
  choose φ hφ using fun i : Two ↦ exists_geometricMorphism_edgePushforward
    (colimitConeLeg (q ≫ rTopEt.{0}.ι) (discreteVertex (σ i)))
  obtain ⟨ψ, hψ, -⟩ := hQ.exists_equivalence_pi σ φ hφ
  have hv (i : Two) : vertexCarrier ((colimitConeDiagram (q ≫ rTopEt.{0}.ι)).app (op ⦋0⦌)
      (discreteVertex (σ i))).1 = spaces.{0} := by
    refine Eq.trans ?_ vertexCarrier_spacesVertex
    refine congrArg (fun x : (rTopEt.{0} : SSet.{2}) _⦋0⦌ ↦ vertexCarrier x.1.1) ?_
    exact (congrArg (fun f ↦ f.app (op ⦋0⦌) (discreteVertex (σ i))) hb).trans
      (discreteDiagram_app_zero _ _)
  exact ⟨ψ.pushforward ≫ (Pi.mapIso fun i ↦ eqToIso (hv i)).hom,
    categoricalEquivalences.comp_mem _ _ hψ (SSet.categoricalEquivalences.of_isIso _)⟩

end HigherToposTheory.Examples.EtaleCoproducts
