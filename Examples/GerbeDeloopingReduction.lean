module

import HigherToposTheory.Chapter6.GerbeDeloopingReduction
import HigherToposTheory.Chapter6.GeometricMorphismComposition
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresheafSequentialColimits

/-!
HTT Proposition 6.3.6.6 relative to the gerbe-delooping boundary, on a moving geometric
morphism. The presheaves on three discrete points form an ∞-topos `P`, and the transposition
of the first two points gives a geometric automorphism `f` of `P` whose inverse image moves an
actual presheaf. The hypotheses of the reduction other than the boundary hold for `f`: its
inverse image is fully faithful and essentially surjective on `1`-truncated objects. The
truncation input holds unconditionally in `P` at every object and every level `k ≥ 2`. The only
remaining input is the gerbe-delooping boundary `HasGerbeDelooping P`, which is not proved
here; relative to it, the inverse image of `f` is essentially surjective on `n`-truncated
objects for every `n`.
-/

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private abbrev Index : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (Fin 3)
private abbrev LiftedIndex : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj Index.op
private abbrev P : SSet.{1} := printedPresheaves Index

private theorem adjunction_of_iso {X Y : SSet.{1}} [Y.Quasicategory] (e : X ≅ Y) :
    IsQuasicategoryLeftAdjoint e.hom e.inv := by
  let : InnerFibration e.hom := (isCartesianFibration_of_isIso e.hom).innerFibration
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration e.hom
  exact isQuasicategoryLeftAdjoint_section_trivial
    (trivialKanFibrations.of_isIso e.inv) e.hom e.hom_inv_id

private theorem leftExact_of_iso {X Y : SSet.{1}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) [IsIso f] : IsLeftExact f := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2
    (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map f))

private theorem presheafTopos : IsInfinityTopos.{0, 1} P := by
  let e : PresheafAmbient.presheaves.{0, 1} Index ≅ P := uliftFunctorSelfIso.{1} P
  refine ⟨Index, inferInstance, e.hom, e.inv, adjunction_of_iso e, ?_,
    leftExact_of_iso e.hom, Cardinal.aleph0, ?_⟩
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
  adjunction := adjunction_of_iso (reindex σ).symm
  leftExact := leftExact_of_iso (reindex σ).inv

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

private theorem inverseImage_probe : value 0 (f.inverseImage.app (op ⦋0⦌) probe) = spaceAt 1 := by
  change value 0 (((pre (indexIso (Equiv.swap 0 1)).inv).app spaces).app (op ⦋0⦌) probe) = _
  rw [probe, functionSpaceVertexEquiv_pre]
  change spaceAt ((Equiv.swap 0 1).symm 0) = spaceAt 1
  congr 1

private theorem value_probe : value 0 probe = spaceAt 0 := by
  simp [value, probe, probeDiagram]

private theorem isFullyFaithful_inverseImage : SimplicialMap.IsFullyFaithful f.inverseImage :=
  ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso (reindex (Equiv.swap 0 1)).inv)).1

private theorem mem_essImage_inverseImage (x : P _⦋0⦌) :
    (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x) := by
  refine ⟨HomotopyCategory.mk ((reindex (Equiv.swap 0 1)).hom.app (op ⦋0⦌) x), ⟨eqToIso ?_⟩⟩
  change HomotopyCategory.mk (((reindex (Equiv.swap 0 1)).hom ≫
    (reindex (Equiv.swap 0 1)).inv).app (op ⦋0⦌) x) = _
  rw [Iso.hom_inv_id]
  rfl

-- The geometric automorphism `f` moves the probe presheaf, so its inverse image is not the
-- identity. Its inverse image is fully faithful and essentially surjective on `1`-truncated
-- objects, every object of `P` has a `(k - 1)`-truncation with `k`-connective unit for each
-- `k ≥ 2`, and relative to the gerbe-delooping boundary the inverse image is essentially
-- surjective on `n`-truncated objects for every `n`.
example :
    value 0 (f.inverseImage.app (op ⦋0⦌) probe) ≠ value 0 probe ∧
    f.inverseImage ≠ 𝟙 P ∧
    SimplicialMap.IsFullyFaithful f.inverseImage ∧
    (∀ x : P _⦋0⦌, IsTruncatedObject 1 x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x)) ∧
    (∀ (k : ℕ), 2 ≤ k → ∀ x : P _⦋0⦌, ∃ (u : P _⦋0⦌) (η : Edge x u),
      IsTruncatedObject ((k : ℤ) - 1) u ∧
      IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) η) ∧
    (HasGerbeDelooping P → ∀ (n : ℤ) (x : P _⦋0⦌), IsTruncatedObject n x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x)) := by
  have hMove : value 0 (f.inverseImage.app (op ⦋0⦌) probe) ≠ value 0 probe := by
    rw [inverseImage_probe, value_probe]
    exact fun h ↦ absurd (spaceAt_injective h) (by decide)
  refine ⟨hMove, fun h ↦ hMove (by rw [h]; rfl), isFullyFaithful_inverseImage,
    fun x _ ↦ mem_essImage_inverseImage x,
    fun k hk x ↦ presheafTopos.exists_truncation_edge_pred k hk x, fun hDeloop ↦ ?_⟩
  exact f.essSurj_truncated_of_hasGerbeDelooping isFullyFaithful_inverseImage
    (fun x _ ↦ mem_essImage_inverseImage x) hDeloop
