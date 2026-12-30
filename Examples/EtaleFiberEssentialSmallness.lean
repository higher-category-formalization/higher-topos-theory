module

import HigherToposTheory.Chapter6.EtaleFiberEssentialSmallness
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences

/-!
# Examples for HTT Remark 6.3.5.26 (essential smallness of étale fibers)

On the ∞-topos `P = printedPresheaves (Fin 3)` of presheaves on three discrete points, consider
the nonconstant presheaf `probe` with value `Fin i` at point `i` and the moving transposition
automorphism `f` swapping points `0` and `1`. For any étale geometric morphism
`π : P_{/probe} ⟶ P`, the restriction map `Fun*(P_{/probe}, P) ⟶ Fun*(P, P)` factors as a
categorical equivalence followed by a left fibration whose fiber over the moving inverse image
`f.inverseImage` is essentially `0`-small (`IsEssentiallySmallSpace.{0}`).
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

namespace HigherToposTheoryExamples.EtaleFiberEssentialSmallness

private abbrev Index : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (Fin 3)
private abbrev LiftedIndex : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj Index.op
private abbrev P : SSet.{1} := printedPresheaves Index

private theorem presheafTopos : IsInfinityTopos.{0, 1} P := by
  let e : PresheafAmbient.presheaves.{0, 1} Index ≅ P := uliftFunctorSelfIso.{1} P
  refine ⟨Index, inferInstance, e.hom, e.inv, isQuasicategoryLeftAdjoint_of_iso e, ?_,
    isLeftExact_of_isIso e.hom, Cardinal.aleph0, ?_⟩
  · exact ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1
  · rw [e.hom_inv_id]
    refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
    · intro K _ _ d
      obtain ⟨c, hc, hCol⟩ := exists_colimitDiagram_functorSpaces (d ≫ e.hom)
      change simplicialRightCone K ⟶ P at c
      change simplicialRightConeDiagram.app K ≫ c = d ≫ e.hom at hc
      refine ⟨c ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hCol⟩
      rw [← Category.assoc, hc, Category.assoc, e.hom_inv_id, Category.comp_id]
    · intro K _ _ c hc
      exact (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc

private def indexIso (σ : Equiv.Perm (Fin 3)) : LiftedIndex ≅ LiftedIndex :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso (Equiv.ulift.trans (σ.trans Equiv.ulift.symm)))
    (by intros; rfl)

private def reindex (σ : Equiv.Perm (Fin 3)) : P ≅ P where
  hom := (pre (indexIso σ).hom).app spaces
  inv := (pre (indexIso σ).inv).app spaces
  hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app]
  inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]

private def permute (σ : Equiv.Perm (Fin 3)) : GeometricMorphism.{0, 1} P P where
  sourceTopos := presheafTopos
  targetTopos := presheafTopos
  pushforward := (reindex σ).hom
  inverseImage := (reindex σ).inv
  adjunction := isQuasicategoryLeftAdjoint_of_iso (reindex σ).symm
  leftExact := isLeftExact_of_isIso (reindex σ).inv

private abbrev f := permute (Equiv.swap 0 1)

private def spaceAt (i : Fin 3) : spaces.{0} _⦋0⦌ :=
  spaces.ofKan (KanCat.of ((SimplicialObject.const (Type 0)).obj (Fin i.val)))

private theorem spaceAt_injective : Function.Injective spaceAt := by
  intro i j h
  apply Fin.ext
  simpa [spaceAt, spaces.vertexEquiv_ofKan] using
    congrArg (fun x ↦ Nat.card ((spaces.vertexEquiv x).obj _⦋0⦌)) h

private def probeDiagram : LiftedIndex ⟶ spaces.{0} where
  app n := ↾fun i ↦ (SSet.const (X := LiftedIndex) (spaceAt i.down)).app n i
  naturality m n φ := by
    ext i
    exact ConcreteCategory.congr_hom
      ((SSet.const (X := LiftedIndex) (spaceAt i.down)).naturality φ) i

private def probe : P _⦋0⦌ := functionSpaceVertexEquiv LiftedIndex spaces probeDiagram

private def value (i : Fin 3) (x : P _⦋0⦌) : spaces.{0} _⦋0⦌ :=
  ((functionSpaceVertexEquiv LiftedIndex spaces).symm x).app (op ⦋0⦌) (ULift.up i)

private theorem inverseImage_ne_id : f.inverseImage ≠ 𝟙 P := by
  have hInv : value 0 (f.inverseImage.app (op ⦋0⦌) probe) = spaceAt 1 := by
    change value 0 (((pre (indexIso (Equiv.swap 0 1)).inv).app spaces).app (op ⦋0⦌) probe) = _
    rw [probe, functionSpaceVertexEquiv_pre]
    change spaceAt ((Equiv.swap 0 1).symm 0) = spaceAt 1
    congr 1
  have hZero : value 0 probe = spaceAt 0 := by
    simp [value, probe, probeDiagram]
  intro h
  rw [h] at hInv
  exact absurd (spaceAt_injective (hZero.symm.trans hInv)) (by decide)

-- Condition (2) of HTT Remark 6.3.5.26 on the moving slice `P_{/probe} ⟶ P`, evaluated at the
-- moving geometric automorphism `f` (`f.inverseImage ≠ 𝟙 P`).
example :
    ∃ (π : GeometricMorphism.{0, 1}
        (simplicialOvercategory (SSet.const probe : (Δ[0] : SSet.{1}) ⟶ P)) P)
      (E : SSet.{1})
      (c : (inverseImageFunctors
        (simplicialOvercategory (SSet.const probe : (Δ[0] : SSet.{1}) ⟶ P)) P : SSet.{1}) ⟶ E)
      (q : E ⟶ (inverseImageFunctors P P : SSet.{1})),
      f.inverseImage ≠ 𝟙 P ∧
      categoricalEquivalences c ∧ IsLeftFibration q ∧
      c ≫ q = inverseImageRestriction (IsInverseImageFunctor.of_geometricMorphism π) P ∧
      ∀ φ : (inverseImageFunctors P P : SSet.{1}) _⦋0⦌,
        IsEssentiallySmallSpace.{0}
          (pullback q (SSet.const φ : (Δ[0] : SSet.{1}) ⟶ _)) := by
  obtain ⟨π, -, -, hπ, -⟩ := exists_isClassifyingToposForSections presheafTopos probe
  have : (simplicialOvercategory (SSet.const probe : (Δ[0] : SSet.{1}) ⟶ P)).Quasicategory :=
    π.leftExact.2.1
  obtain ⟨E, c, q, hc, hq, hfac, hfib⟩ :=
    exists_leftFibration_essentiallySmallFibers_inverseImageRestriction_slice
      presheafTopos π hπ presheafTopos
  exact ⟨π, E, c, q, inverseImage_ne_id, hc, hq, hfac, hfib⟩

end HigherToposTheoryExamples.EtaleFiberEssentialSmallness
