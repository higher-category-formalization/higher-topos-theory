module

import HigherToposTheory.Chapter6.ConvergentPostnikovEquivalenceCriterion
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences

/-!
# Examples for HTT Remark 6.3.6.8

The presheaves on three discrete points form an ∞-topos `P`, and the transposition of the first two
points induces a geometric automorphism `f` of `P`. It moves an actual presheaf: the inverse image
of the presheaf with value `Fin i` at the point `i` has the value `Fin 1` at the point `0`. Its
inverse image is fully faithful and essentially surjective on all objects, so:

1. `f.inverseImage` carries every Postnikov tower in `P` to a Postnikov tower in `P`, and
   `f.pushforward` carries the underlying pretower of every Postnikov tower in `P` to a Postnikov
   pretower in `P`.
2. The convergent-Postnikov-tower step of HTT Remark 6.3.6.8 applies to `f`: whenever Postnikov
   towers in `P` are convergent, `f^*` and `f_*` are categorical equivalences.
3. The conditional forms relative to Proposition 6.3.6.6 (`TruncatedEssentialSurjectivity`) and
   relative to `HasGerbeDelooping` apply to `f`, using only essential surjectivity on `1`-truncated
   objects.
-/

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

namespace HigherToposTheoryExamples.ConvergentPostnikovEquivalenceCriterion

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

/-- The inverse image of the transposition moves the probe presheaf. -/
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

private theorem geometricEquivalence_inverseImage :
    SimplicialMap.IsFullyFaithful f.inverseImage ∧
      SimplicialMap.IsEssentiallySurjective f.inverseImage :=
  (SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso (reindex (Equiv.swap 0 1)).inv)

-- The convergent-Postnikov-tower step of Remark 6.3.6.8 applies to the moving geometric
-- automorphism `f`: if Postnikov towers in `P` converge, `f` is an equivalence of ∞-topoi.
example (hConv : PostnikovTowers.HasConvergentPostnikovTowers P) :
    f.inverseImage ≠ 𝟙 P ∧ categoricalEquivalences f.inverseImage ∧
      categoricalEquivalences f.pushforward :=
  ⟨inverseImage_ne_id, f.categoricalEquivalences_of_hasConvergentPostnikovTowers_of_essSurj
    hConv hConv geometricEquivalence_inverseImage.1
    fun _ _ _ ↦ geometricEquivalence_inverseImage.2.mem_essImage _⟩

-- Remark 6.3.6.8, relative to Proposition 6.3.6.6, for the same moving geometric automorphism:
-- only essential surjectivity on `1`-truncated objects is used.
example (h6366 : TruncatedEssentialSurjectivity.{0, 1})
    (hConv : PostnikovTowers.HasConvergentPostnikovTowers P) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward :=
  f.categoricalEquivalences_of_hasConvergentPostnikovTowers h6366 hConv hConv
    geometricEquivalence_inverseImage.1
    fun _ _ ↦ geometricEquivalence_inverseImage.2.mem_essImage _

-- Remark 6.3.6.8, relative to `HasGerbeDelooping`, for the same moving geometric automorphism.
example (hConv : PostnikovTowers.HasConvergentPostnikovTowers P)
    (hDeloop : HasGerbeDelooping P) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward :=
  f.categoricalEquivalences_of_hasConvergentPostnikovTowers_of_hasGerbeDelooping hConv hConv
    geometricEquivalence_inverseImage.1
    (fun _ _ ↦ geometricEquivalence_inverseImage.2.mem_essImage _) hDeloop

end HigherToposTheoryExamples.ConvergentPostnikovEquivalenceCriterion
